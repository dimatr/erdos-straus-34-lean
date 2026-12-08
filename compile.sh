#!/usr/bin/env bash
# Build and check the Lean 4 formalization of
# "The exponent 3/4 for the exceptional sets of the equations K/n = 1/x+1/y+1/z" (D. Trybushnyi, 2026, arXiv:2611.14167v2):
# a complete formal proof of Theorem 1.1, E_K(N) <= N exp(-((log N)^3/K)^{1/4}/220) for N >= 2^{2^77} and
# 4 <= K <= (log N)^3/2^72, of Theorem E.1 (the constant 1/(9.7 M^{1/4}) for every M >= 2^18 K in its range),
# of Corollary E.2 (K = 4) and of Proposition 9.1. Start reading at
# ImprovedStatementAudit.lean (the statements from Mathlib definitions only), then README.md.
#
#   ./compile.sh                  toolchain, Mathlib cache, build, axiom audits, source scan
#   ./compile.sh --lean4checker   ... + kernel replay of every project module (lean4checker)
#   ./compile.sh --fresh          ... + lean4checker --fresh: replay of the whole environment, Mathlib included
#   ./compile.sh --all            all of the above
#   ./compile.sh --no-cache       build Mathlib from source instead of downloading its cache (hours)
#
# Needs bash, git and curl. Installs elan (the Lean version manager) into ~/.elan if no `lake` is found;
# elan then installs the Lean version pinned in `lean-toolchain`. Logs go to ./logs/.
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$(pwd)

L4C=0; FRESH=0; CACHE=1
for a in "$@"; do
  case "$a" in
    --lean4checker) L4C=1 ;;
    --fresh) FRESH=1 ;;
    --all) L4C=1; FRESH=1 ;;
    --no-cache) CACHE=0 ;;
    -h|--help) sed -n '2,15p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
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
step "Dependencies (Mathlib v4.22.0, pinned in lake-manifest.json)"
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
lake build 2>&1 | tee "$LOG/build.log" | grep --line-buffered -E 'Built ErdosStraus|^✖|^error|Build completed' || true
grep -q 'Build completed successfully' "$LOG/build.log" || die "lake build failed, see logs/build.log"
if grep -q "declaration uses 'sorry'" "$LOG/build.log"; then die "a declaration uses sorry (logs/build.log)"; fi
OK+=("build: $NMOD modules")

# ---------------------------------------------------------------------------------------------- source scan
step "Source scan"
if grep -rnwE 'sorry|admit|native_decide|implemented_by|unsafe|axiom|extern' \
     --include='*.lean' ErdosStraus ImprovedStatementAudit.lean > "$LOG/scan.log"; then
  cat "$LOG/scan.log"; die "forbidden token in the sources (logs/scan.log)"
fi
echo "no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern"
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
L4CBIN="$WORK/lean4checker/.lake/build/bin/lean4checker"
if [ "$L4C" = 1 ] || [ "$FRESH" = 1 ]; then
  step "lean4checker (v4.22.0)"
  if [ ! -x "$L4CBIN" ]; then
    rm -rf "$WORK/lean4checker"
    git -c advice.detachedHead=false clone -q --depth 1 -b v4.22.0 https://github.com/leanprover/lean4checker "$WORK/lean4checker"
    cp lean-toolchain "$WORK/lean4checker/lean-toolchain"
    (cd "$WORK/lean4checker" && lake build lean4checker > "$LOG/lean4checker-build.log" 2>&1) \
      || die "could not build lean4checker (logs/lean4checker-build.log)"
  fi
fi
if [ "$L4C" = 1 ]; then
  step "lean4checker: kernel replay of every project module"
  : > "$LOG/lean4checker.log"; n=0
  for m in $MODS; do
    n=$((n+1)); printf '\r  [%d/%d] %-60s' "$n" "$NMOD" "$m"
    lake env "$L4CBIN" "$m" >> "$LOG/lean4checker.log" 2>&1 || { echo; die "lean4checker failed on $m (logs/lean4checker.log)"; }
  done
  echo
  OK+=("lean4checker: $NMOD modules replayed")
fi
if [ "$FRESH" = 1 ]; then
  step "lean4checker --fresh: the whole environment, Mathlib included (about 30 min)"
  mkdir -p "$WORK/lib"
  { for m in $MODS; do echo "import $m"; done; } > "$WORK/KbAll.lean"
  lake env lean -o "$WORK/lib/KbAll.olean" "$WORK/KbAll.lean" || die "could not compile the root module"
  LP=$(lake env printenv LEAN_PATH)
  LEAN_PATH="$WORK/lib:$LP" "$L4CBIN" --fresh KbAll > "$LOG/fresh.log" 2>&1 \
    || { tail -n 20 "$LOG/fresh.log"; die "lean4checker --fresh failed (logs/fresh.log)"; }
  OK+=("lean4checker --fresh: whole environment replayed")
fi

# ---------------------------------------------------------------------------------------------- summary
step "Summary"
for s in "${OK[@]}"; do echo "  ok  $s"; done
T=$(( $(date +%s) - T0 ))
printf '\nALL CHECKS PASSED in %dm%02ds  (%s, %s)\n' $((T/60)) $((T%60)) "$(lean --version | head -n1)" "$(uname -sm)"
