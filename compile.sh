#!/usr/bin/env bash
# Build and check the Lean 4 formalization of
# "The exponent 3/4 for the exceptional sets of the equations K/n = 1/x+1/y+1/z" (D. Trybushnyi, 2026, arXiv:2611.14167v3):
# a complete formal proof of Theorem 1.1, E_K(N) <= N exp(-((log N)^3/K)^{1/4}/220) for N >= 2^{2^77} and
# 4 <= K <= (log N)^3/2^72, of Theorem 8.3 (Theorem A: the constant 1/(9.7 M^{1/4}) for every M >= 2^18 K in its
# range), of Remark D.5, of Corollary D.4 (K = 4) and of Proposition 9.1. Start reading at Challenge.lean
# (the statements from Mathlib definitions only), then README.md.
#
#   ./compile.sh                  toolchain, Mathlib cache, build, axiom audits, source scan
#   ./compile.sh --lean4checker   ... + kernel replay of every project module (the toolchain's leanchecker)
#   ./compile.sh --comparator     ... + Comparator: Solution against Challenge, replayed by Lean's kernel,
#                                     con-ron and NanoDa, as the Palomar registry does (needs bwrap)
#   ./compile.sh --all            all of the above
#   ./compile.sh --no-cache       build Mathlib from source instead of downloading its cache (hours)
#
# Needs bash, git and curl. Installs elan (the Lean version manager) into ~/.elan if no `lake` is found;
# elan then installs the Lean version pinned in `lean-toolchain`. Logs go to ./logs/.
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$(pwd)

L4C=0; COMP=0; CACHE=1
for a in "$@"; do
  case "$a" in
    --lean4checker) L4C=1 ;;
    --comparator) COMP=1 ;;
    --all) L4C=1; COMP=1 ;;
    --no-cache) CACHE=0 ;;
    -h|--help) sed -n '2,17p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "unknown option: $a (see --help)" >&2; exit 2 ;;
  esac
done

LOG="$ROOT/logs"; WORK="$ROOT/.lake/kb"; mkdir -p "$LOG" "$WORK"
T0=$(date +%s)
step() { printf '\n== [%s] %s\n' "$(date +%H:%M:%S)" "$*"; }
die()  { printf '\nFAILED: %s\n' "$*" >&2; exit 1; }
OK=()

# ---------------------------------------------------------------------------------------------- toolchain
step "Toolchain"
for t in git curl; do command -v "$t" >/dev/null || die "'$t' is required"; done
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lake >/dev/null; then
  echo "installing elan into ~/.elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi
command -v lake >/dev/null || die "lake not found after installing elan"
lean --version            # elan installs the toolchain of ./lean-toolchain on first use
lake --version

# ---------------------------------------------------------------------------------------------- Mathlib
step "Dependencies (Mathlib v4.37.1, pinned in lake-manifest.json)"
if [ "$CACHE" = 1 ]; then
  lake exe cache get 2>&1 | tee "$LOG/cache.log" | tail -n 5 \
    || echo "warning: the Mathlib cache could not be fetched; Mathlib will be compiled (hours)"
else
  echo "--no-cache: Mathlib will be compiled from source by lake build (hours)"
fi

# ---------------------------------------------------------------------------------------------- build
step "Build (lake build)"
NMOD=$(find ErdosStraus -name '*.lean' | wc -l | tr -d ' ')
echo "$NMOD project modules"
lake build 2>&1 | tee "$LOG/build.log" | grep --line-buffered -E 'Built (ErdosStraus|Challenge|Solution)|^✖|^error|Build completed' || true
grep -q 'Build completed successfully' "$LOG/build.log" || die "lake build failed, see logs/build.log"
# Challenge.lean states the headline results with deliberate `sorry`; nothing else may use it.
if grep -E "declaration uses .sorry." "$LOG/build.log" | grep -qv '^warning: Challenge.lean:'; then
  die "a declaration outside Challenge.lean uses sorry (logs/build.log)"; fi
OK+=("build: $NMOD modules")

# ---------------------------------------------------------------------------------------------- source scan
step "Source scan"
if grep -rnwE 'sorry|admit|native_decide|implemented_by|unsafe|axiom|extern' \
     --include='*.lean' ErdosStraus Solution.lean ImprovedStatementAudit.lean > "$LOG/scan.log"; then
  cat "$LOG/scan.log"; die "forbidden token in the sources (logs/scan.log)"
fi
echo "no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern (Challenge.lean excepted: statements only)"
OK+=("source scan: clean")

# ---------------------------------------------------------------------------------------------- audit file
ALLOWED='propext|Classical\.choice|Quot\.sound'
step "Statement audit (ImprovedStatementAudit.lean)"
lake env lean ImprovedStatementAudit.lean > "$LOG/audit.log" 2>&1 || { cat "$LOG/audit.log"; die "audit file failed"; }
grep -E "error|sorry" "$LOG/audit.log" && die "audit file reports an error"
NPRINT=$(grep -c '^#print axioms' ImprovedStatementAudit.lean)
FLAT=$(tr '\n' ' ' < "$LOG/audit.log")
NDEP=$(printf '%s' "$FLAT" | grep -oE "depends on axioms: \[[^]]*\]" | wc -l | tr -d ' ')
[ "$NDEP" = "$NPRINT" ] || die "expected $NPRINT axiom reports, got $NDEP (logs/audit.log)"
BAD=$(printf '%s' "$FLAT" | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
      | sed 's/^ *//; s/ *$//' | grep -vE "^($ALLOWED)$" || true)
[ -z "$BAD" ] || die "unexpected axioms: $BAD"
grep -oE "'[^']*' depends on axioms: \[[^]]*\]" "$LOG/audit.log" | sed 's/^/  /'
OK+=("statement audit: $NPRINT headline statements, axioms within {propext, Classical.choice, Quot.sound}")

# ---------------------------------------------------------------------------------------------- all declarations
step "Axioms of every declaration of every module"
MODS=$(find ErdosStraus -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
{
  echo 'import Lean.Elab.Command'
  for m in $MODS; do echo "import $m"; done
  cat <<'EOF'
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  for idx in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    unless (`ErdosStraus).isPrefixOf mod do continue
    let names := env.header.moduleData[idx]!.constNames
    total := total + names.size
    let ((), st) := ((names.forM fun n => Lean.CollectAxioms.collect n).run env).run {}
    let bad := st.axioms.filter (fun a => !ok.contains a)
    if bad.isEmpty then
      logInfo m!"KB-AX-OK {mod} {names.size}"
    else
      let mut who : Array Name := #[]
      for n in names do
        let ((), s1) := ((Lean.CollectAxioms.collect n).run env).run {}
        if s1.axioms.any (fun a => !ok.contains a) then who := who.push n
      logInfo m!"KB-AX-BAD {mod} {bad} {who}"
  logInfo m!"KB-AX-TOTAL {total}"
EOF
} > "$WORK/AxiomAudit.lean"
lake env lean "$WORK/AxiomAudit.lean" > "$LOG/axioms.log" 2>&1 || { tail -n 20 "$LOG/axioms.log"; die "axiom audit failed"; }
grep -q 'KB-AX-BAD' "$LOG/axioms.log" && { grep 'KB-AX-BAD' "$LOG/axioms.log"; die "declarations with other axioms"; }
NOKM=$(grep -c 'KB-AX-OK' "$LOG/axioms.log" || true)
NDECL=$(grep -oE 'KB-AX-TOTAL [0-9]+' "$LOG/axioms.log" | awk '{print $2}')
[ "$NOKM" = "$NMOD" ] || die "audited $NOKM modules, expected $NMOD (logs/axioms.log)"
echo "$NDECL declarations in $NOKM modules, all within {propext, Classical.choice, Quot.sound}"
OK+=("axiom audit: $NDECL declarations in $NOKM modules")

# ---------------------------------------------------------------------------------------------- lean4checker
L4CBIN="$(lean --print-prefix)/bin/leanchecker"
if [ "$L4C" = 1 ]; then
  step "leanchecker: kernel replay of every project module"
  [ -x "$L4CBIN" ] || die "the toolchain does not bundle leanchecker"
  : > "$LOG/lean4checker.log"; n=0
  for m in $MODS Solution; do
    n=$((n+1)); printf '\r  [%d/%d] %-60s' "$n" "$((NMOD+1))" "$m"
    lake env "$L4CBIN" "$m" >> "$LOG/lean4checker.log" 2>&1 || { echo; die "leanchecker failed on $m (logs/lean4checker.log)"; }
  done
  echo
  OK+=("leanchecker: $NMOD modules and Solution replayed")
fi

# ---------------------------------------------------------------------------------------------- comparator
if [ "$COMP" = 1 ]; then
  step "Comparator: Solution against Challenge (Lean kernel, con-ron, NanoDa)"
  bash scripts/verify-comparator.sh > "$LOG/comparator.log" 2>&1 || { tail -n 30 "$LOG/comparator.log"; die "comparator failed (logs/comparator.log)"; }
  grep -E 'kernel accepts|Your solution is okay' "$LOG/comparator.log" | sed 's/^/  /'
  grep -q 'Your solution is okay' "$LOG/comparator.log" || die "comparator did not accept (logs/comparator.log)"
  OK+=("comparator: Solution matches Challenge, accepted by Lean's kernel, con-ron and NanoDa")
fi

# ---------------------------------------------------------------------------------------------- summary
step "Summary"
for s in "${OK[@]}"; do echo "  ok  $s"; done
T=$(( $(date +%s) - T0 ))
printf '\nALL CHECKS PASSED in %dm%02ds  (%s, %s)\n' $((T/60)) $((T%60)) "$(lean --version | head -n1)" "$(uname -sm)"
