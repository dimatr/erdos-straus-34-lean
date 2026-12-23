# Verification record

## Version 4 (2026-12-23)

A run of `./compile.sh --all` on 2026-12-23 in a fresh clone of branch `palomar` (commit `6945503`, tree
`b7d6077909c5`), Linux x86_64, 2 cores, 8 GB, with Mathlib's build files in the local cache. It builds the 105 library
modules with `Challenge`, `Solution` and `ImprovedStatementAudit`, scans the sources, runs the statement and axiom
audits, replays every module and `Solution` with the toolchain's `leanchecker`, and runs Comparator
(`scripts/verify-comparator.sh` from the Palomar template), which checks `Solution` against `Challenge` and replays
the proofs in Lean's kernel, con-ron and NanoDa:

```
== [10:22:54] Toolchain
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
Lake version 5.0.0-src+6be762c (Lean version 4.37.1)
== [10:22:59] Dependencies (Mathlib v4.37.1, pinned in lake-manifest.json)
== [10:25:57] Build (lake build)
== [10:30:05] Source scan
no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern (Challenge.lean excepted: statements only)
== [10:30:05] Statement audit (ImprovedStatementAudit.lean)
  'ErdosStraus34.thm_A' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.thm_main' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.thm_main_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.thm_main_59' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.thm_main_39' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.cor_ES' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.cor_ES_59' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.cor_ES_68' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.cor_ES_77' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus34.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
== [10:30:10] Axioms of every declaration of every module
2856 declarations in 106 modules, all within {propext, Classical.choice, Quot.sound}
== [10:30:19] leanchecker: kernel replay of every project module
== [10:36:40] Comparator: Solution against Challenge (Lean kernel, con-ron, NanoDa)
  con-ron kernel accepts the solution
  nanoda kernel accepts the solution
  Lean default kernel accepts the solution
  Your solution is okay!
== [10:39:51] Summary
  ok  build: 105 modules
  ok  source scan: clean
  ok  statement audit: 10 headline statements, axioms within {propext, Classical.choice, Quot.sound}
  ok  axiom audit: 2856 declarations in 106 modules
  ok  leanchecker: 105 modules and Solution replayed
  ok  comparator: Solution matches Challenge, accepted by Lean's kernel, con-ron and NanoDa
ALL CHECKS PASSED in 16m57s  (Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release), Linux x86_64)
```

## Version 3 (2026-12-08)

A run of `./compile.sh --lean4checker` on 2026-12-08 in a fresh copy of this directory, Linux x86_64, 2 cores, with
Mathlib's build files already present in the local cache (`lake exe cache get` found nothing to download), so the time
below is the build of the 105 project modules and the checks, plus 1 s to unpack the cached Mathlib files. Summary
and statement audit:

```
== [14:13:38] Toolchain
Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)
Lake version 5.0.0-src+ba2cbbf (Lean version 4.22.0)
== [14:13:38] Dependencies (Mathlib v4.22.0, pinned in lake-manifest.json)
== [14:13:44] Build (lake build)
== [14:21:27] Source scan
no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern
== [14:21:27] Statement audit (ImprovedStatementAudit.lean)
  'main_bound_M' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_59' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_39' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES_59' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES_68' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES_77' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus.Barrier.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
  'barrier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
== [14:21:52] Axioms of every declaration of every module
2537 declarations in 105 modules, all within {propext, Classical.choice, Quot.sound}
== [14:22:50] lean4checker (v4.22.0)
== [14:22:50] lean4checker: kernel replay of every project module
== [14:27:44] Summary
  ok  build: 105 modules
  ok  source scan: clean
  ok  statement audit: 11 headline statements, axioms within {propext, Classical.choice, Quot.sound}
  ok  axiom audit: 2537 declarations in 105 modules
  ok  lean4checker: 105 modules replayed
ALL CHECKS PASSED in 14m06s  (Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release), Linux x86_64)
```

`lean4checker --fresh` (the whole environment, Mathlib included) was run for version 1 (below), not for versions 2
and 3. Version 3 formalizes arXiv:2611.14167v2 with its constants (Theorem 1.1, Remark E.8, Theorem E.1 for every `M ≥ 2¹⁸ K`,
Corollary E.2); every declaration not reachable from the audit statements was removed.

## Version 2 (2026-10-12)

A run of `./compile.sh --lean4checker` on 2026-10-12 in a fresh copy of this directory, Linux x86_64, 2 cores, with
Mathlib's build files already present in the local cache (`lake exe cache get` found nothing to download), so the time
below is the build of the 114 project modules and the checks. Summary and statement audit:

```
== [12:28:31] Toolchain
Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)
Lake version 5.0.0-src+ba2cbbf (Lean version 4.22.0)
== [12:28:31] Dependencies (Mathlib v4.22.0, pinned in lake-manifest.json)
== [12:28:37] Build (lake build)
== [12:51:33] Source scan
no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern
== [12:51:33] Statement audit (ImprovedStatementAudit.lean)
  'ErdosStraus.BoxA.erdos_straus_EK_uniformZ' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_full' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_full_ES' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus.Uniform.erdos_straus_EK_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus.Barrier.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
  'barrier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
== [12:52:05] Axioms of every declaration of every module
3171 declarations in 114 modules, all within {propext, Classical.choice, Quot.sound}
== [12:54:59] lean4checker (v4.22.0)
== [12:55:25] lean4checker: kernel replay of every project module
== [13:11:08] Summary
  ok  build: 114 modules
  ok  source scan: clean
  ok  statement audit: 8 headline statements, axioms within {propext, Classical.choice, Quot.sound}
  ok  axiom audit: 3171 declarations in 114 modules
  ok  lean4checker: 114 modules replayed
ALL CHECKS PASSED in 42m37s  (Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release), Linux x86_64)
```

`lean4checker --fresh` (the whole environment, Mathlib included) was run for version 1 (below), not for version 2.
Version 2 adds the 36 modules of `ErdosStraus/BoxA/` and Theorem A(a) to `ImprovedStatementAudit.lean`; the 78 modules
of version 1 are unchanged.

## Version 1

A clean run of `./compile.sh --all` on 2026-10-04: empty directory, empty `$HOME` (elan and Lean installed by the
script), Linux x86_64, 2 cores. Build about 7 min, total 42 min. Summary and statement audit:

```
== [17:54:52] Toolchain
Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)
Lake version 5.0.0-src+ba2cbbf (Lean version 4.22.0)
== [17:55:15] Dependencies (Mathlib v4.22.0, pinned in lake-manifest.json)
== [17:57:10] Build (lake build)
== [18:03:52] Source scan
no sorry, admit, native_decide, implemented_by, unsafe, axiom or extern
== [18:03:52] Statement audit (ImprovedStatementAudit.lean)
  'ErdosStraus.Uniform.erdos_straus_EK_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'main_bound_ES' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ErdosStraus.Barrier.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
  'barrier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
== [18:04:05] Axioms of every declaration of every module
2218 declarations in 78 modules, all within {propext, Classical.choice, Quot.sound}
== [18:05:06] lean4checker (v4.22.0)
== [18:05:11] lean4checker: kernel replay of every project module
== [18:11:04] lean4checker --fresh: the whole environment, Mathlib included (about 30 min)
== [18:37:08] Summary
  ok  build: 78 modules
  ok  source scan: clean
  ok  statement audit: 5 headline statements, axioms within {propext, Classical.choice, Quot.sound}
  ok  axiom audit: 2218 declarations in 78 modules
  ok  lean4checker: 78 modules replayed
  ok  lean4checker --fresh: whole environment replayed
ALL CHECKS PASSED in 42m16s  (Lean (version 4.22.0, x86_64-unknown-linux-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release), Linux x86_64)
```

Packaging updated on 2026-10-06: `README.md` rewritten (what this is, where to start reading), `LICENSE` added and
the header comment of `compile.sh` extended. The Lean sources, `ImprovedStatementAudit.lean`, `lakefile.lean`,
`lean-toolchain`, `lake-manifest.json` and the commands run by `compile.sh` are byte-identical to the run above.

