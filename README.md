# Lean 4 formalization: the exponent 3/4 for `K/n = 1/x + 1/y + 1/z` (version 4)

## What this is

This is the complete formal proof, in Lean 4 with Mathlib, of the main results of

> D. Trybushnyi, *The exponent 3/4 for the exceptional sets of the equations K/n = 1/x+1/y+1/z* (2026), arXiv:2611.14167v3.

It proves Theorem 1.1, Theorem 8.3 (Theorem A), Remark D.5 and Corollary D.4 with the constants of the paper, and
Proposition 9.1 (the barrier for square sieve weights). Appendix F of the paper describes the formalization and lists the
few places where a formal statement differs from the text.

Version 4 ports version 3 (Lean 4.22.0) to Lean 4.37.1 and the module system, and splits the headline statements into
`Challenge.lean` (statements only, Mathlib definitions only) and `Solution.lean` (the same statements, proved), checked
against each other by Comparator as the [Palomar registry](https://palomar-registry.org/) requires. The statements and
the proofs are those of version 3; the port changed only names and tactic details that Mathlib and Lean changed in
between.

To trust the result you need to trust only Lean's kernel and Mathlib's definitions, and to check that the formal
statements say what the paper says. `Challenge.lean` is written for that check (see *Where to start reading*). No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` or `extern` occurs. Every
declaration depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All numerical
inequalities are proved in the kernel from rational bounds on `log 2` and `e`, with no floating-point evaluation.

**Theorem 1.1.** For `N ≥ 2^{2^77}` and `4 ≤ K ≤ (log N)³/2⁷²`,

    E_K(N) ≤ N exp(-((log N)³/K)^{1/4} / 220).

**Theorem 8.3 (Theorem A).** Let `K ≥ 4`, `h = ⌊log₂ N⌋ ≥ 4096`, and let `M ≥ 2¹⁸ K` be an integer with `M h ≥ 2⁹⁷` and
`2⁵³ M ≤ h³`. Then

    E_K(N) ≤ N exp(-(log N)^{3/4} / (9.7 M^{1/4})).

**Remark D.5.** For `18 ≤ s ≤ 56`, `N ≥ 2^{2^{95−s}}` and `4 ≤ K ≤ (log N)³/2^{54+s}` (the case `M = 2^s K`):

    E_K(N) ≤ N exp(-((log N)³/K)^{1/4} / C)    whenever 9.7⁴ · 2^s ≤ C⁴,

so Theorem 1.1 holds with `(c, B, N₀) = (1/220, 2⁷², 2^{2^77})`, `(1/4970, 2⁹⁰, 2^{2^59})` and
`(1/159000, 2¹¹⁰, 2^{2^39})`.

**Corollary D.4.** For `N ≥ 2^{2^59}` the same holds at `K = 4` with `M = max(2²⁰, ⌈2⁹⁷/h⌉)`; the constant
`9.7 M^{1/4}` is at most `7024`, `1477` and `311` for `N ≥ 2^{2^59}`, `2^{2^68}` and `2^{2^77}`.

`E_K(N)` is `#{2 ≤ n ≤ N : no positive integers x, y, z with K/n = 1/x + 1/y + 1/z in ℚ}`. Thresholds `N ≥ 2^{2^m}`
are written `2^m ≤ ⌊log₂ N⌋` in the formal statements; this is equivalent and keeps the numerals small.

Lean 4.37.1, Mathlib v4.37.1, every file in the module system. 105 library modules with 19,029 lines, plus
`Challenge.lean`, `Solution.lean` and `ImprovedStatementAudit.lean`. (Version 3: Lean 4.22.0, 18,761 lines; version 2
had 114 modules and 25,504 lines.)
- 65 modules (top level and `ErdosStraus/Annealed/`) for the sieve, the polymer gas, the cluster bounds, Brun's sieve
  and the prime estimates;
- 9 modules in `ErdosStraus/Uniform/` for the divisor reduction, Brun's factor `λ_K`, the mass of `F₀`, the level bound
  and the real form;
- 30 modules in `ErdosStraus/BoxA/` for the whole Type II family: the Key Lemma, one triple per event, the core and its
  mass, the numerics of the cluster bound, the assembly and the headline statements;
- `ErdosStraus/Barrier.lean` for Proposition 9.1.

## Compile

```
./compile.sh                  # build, source scan, statement audit, axiom audit
./compile.sh --lean4checker   # + kernel replay of every module with the toolchain's leanchecker
./compile.sh --comparator     # + Comparator: Solution against Challenge, three kernels (as Palomar runs it)
./compile.sh --all            # all of the above
```

Requirements: Linux or macOS (on Windows use WSL), with `bash`, `git` and `curl`. You need about 9 GB of disk (for
Mathlib, its build cache and the Lean toolchain) and 8 GB of RAM. If `lake` is not installed, the script installs elan
into `~/.elan`, which then installs Lean 4.37.1. Logs go to `logs/`. The script stops at the first failure and
otherwise ends with `ALL CHECKS PASSED`. `VERIFICATION.md` records a clean run.

| option | adds |
|---|---|
| (none) | toolchain, Mathlib cache (`lake exe cache get`), `lake build`, source scan, statement audit, axiom audit of every declaration |
| `--lean4checker` | the toolchain's `leanchecker` replays every project module and `Solution` in the kernel |
| `--comparator` | `scripts/verify-comparator.sh` (from the Palomar template): `lake comparator` checks that `Solution` proves exactly the statements of `Challenge` with the standard axioms, replaying the proofs in Lean's kernel, con-ron and NanoDa; needs `bwrap` (bubblewrap) |
| `--all` | both |
| `--no-cache` | compile Mathlib from source instead of downloading its cache (several hours) |

## Where to start reading

1. **`Challenge.lean`.** If you read one file, read this one (147 lines). It states the headline results with Mathlib
   definitions only, each followed by a deliberate `sorry`:
   - `Representable K n` is `K/n = 1/x+1/y+1/z` with positive integers, in `ℚ`;
   - `EK K N` is the exceptional count `#{2 ≤ n ≤ N : ¬ Representable K n}`;
   - `cU M = 1/(9.7 M^{1/4})` is the constant, and `MES h = max(2²⁰, ⌈2⁹⁷/h⌉)`;
   - `u`, `sieveFamily`, `sieveWeight` are the events and the sieve weight of Proposition 9.1.

   The theorems are `thm_main` (Theorem 1.1), `thm_A` (Theorem A), `thm_main_gen`, `thm_main_59`, `thm_main_39`
   (Remark D.5), `cor_ES`, `cor_ES_59`, `cor_ES_68`, `cor_ES_77` (Corollary D.4) and `barrier` (Proposition 9.1), in
   the namespace `ErdosStraus34`. Compare these statements with the paper; nothing else needs to be read to know what
   was proved. `Solution.lean` repeats them verbatim with proofs from the library, and Comparator (`comparator.json`)
   checks that the two agree. `ImprovedStatementAudit.lean` checks by `rfl` that the Mathlib-only definitions equal the
   library's own and prints the axioms of every headline result.
2. **`ErdosStraus/BoxA/StageM.lean`** and **`ErdosStraus/BoxA/Headline.lean`.** `erdos_straus_EK_M` is Theorem A;
   `thm_main_gen` (with `thm_main`, `thm_main_59`, `thm_main_39`), `cor_ES` and `cor_ES_59/68/77` derive
   Theorem 1.1, Remark D.5 and Corollary D.4 from it.
3. **The proof, in the order of the paper:**

| step | paper | file | main declarations |
|---|---|---|---|
| Type II certificates | Lemma `lem:typeII` | `Defs.lean` | `representable_of_event` |
| the sieve as a polymer gas | §2 | `Polymer.lean`, `Gas.lean` | `Polymer.decomposition` |
| real Kotecký–Preiss bound (Dobrushin) | §3 | `KP.lean` | `KP.dobrushin`, `KP.kp_real` |
| truncated inclusion–exclusion | Prop. `prop:cond` | `Conditional.lean` | `Conditional.tail_bound` |
| divisor reduction | Lemma `lem:reduce` | `Uniform/Reduce.lean` | `E_le_reduce` |
| clusters in a random order | §4, §5 | `Annealed/FrShape.lean`, `Annealed/FrFubD.lean`, `Annealed/FrSums.lean` | `exists_perm_le`, `fubini_shapeD` |
| Key Lemma, whole family | §6 | `BoxA/KeyFull.lean`, `BoxA/CondFull.lean` | `key_lemma_fullB`, `A2Full_explicit` |
| events of the family, diagonal | Prop. `prop:evfull` | `BoxA/CondOKF.lean`, `BoxA/PruneF.lean` | `famOKE_condF`, `diag_Full`, `mass_prunedCF` |
| one triple per event | Lemma `lem:dedup` | `BoxA/DedupF.lean` | `dedup_inj`, `prio_sub_dedup` |
| the core is injective | Lemma `lem:coreinj` | `BoxA/InjW.lean`, `BoxA/FamZ.lean` | `inj_WW`, `noDup_WF0`, `coreZ_inj` |
| step costs, averaged step cost | Lemmas `lem:stepcost`, `lem:avgcost` | `BoxA/NumX.lean`, `BoxA/NumF.lean` | `costF_log_le2X`, `arith_main24X`, `hW_free24F` |
| the gas: `−0.995 μ`, `8.001 μ` | Prop. `prop:gasfree` | `BoxA/KPF.lean` | `kp_free_cond24F`, `r2_free_cond24F` |
| Brun's sieve with `λ_K` | Lemma `lem:brun`, Cor. `cor:good` | `Uniform/BrunK.lean`, `Annealed/AffineBrun*.lean` | `rough_affineFU`, `good_affineFU` |
| mass along one progression (`443`) | Lemma `lem:massprog` | `Uniform/MassProg.lean` | `massprog` |
| coprime pairs in a class | Lemma `lem:wpairs` | `Annealed/WeightedPairs.lean` | `W_simple` |
| the mass of `F₀` (`187900`, `L³/53`) | Prop. `prop:massF0` | `Uniform/MassK.lean`, `Annealed/FrMass.lean` | `mass_fullFU`, `countT` |
| the divisor sum (`0.6`) | Lemma `lem:gain` | `Annealed/DivSumPhi.lean`, `Annealed/DivSumGain.lean` | `divsum_phi_gain`, `trunc_divsum` |
| Mertens from below | Lemma `lem:mertlow` | `Mertens6.lean` | `mertens1_lower'`, `tail_recip_ge`, `prod_one_add_ge` |
| the wide regions | Lemma `lem:countW`, Prop. `prop:masscore` | `BoxA/MassW.lean`, `BoxA/MassBa*.lean` | `count_W`, `mass_FamWaS` |
| mass of the core, full family (`2¹⁸`) | Props. `prop:masscore`, `prop:massfull` | `BoxA/FamZ.lean` | `mass_coreZ_raw`, `mass_ge_XFKZ` |
| one class | Prop. `prop:oneclass` | `BoxA/ClassKZ.lean`, `Annealed/FrClass2.lean` | `class_bound_genF` |
| one level, sum over `s` | Props. `prop:onelevel`, `prop:sums` | `Uniform/Level.lean` | `rcls_bound`, `levelU` |
| choice of the level, exponent | Lemmas `lem:chooseL`, `lem:exponent`, `lem:L0K` | `Uniform/Level.lean`, `Annealed/FrBoot1.lean`, `BoxA/StageM.lean` | `EthU_le`, `core_realM`, `L0M_props` |
| Theorem A | §8.3 | `Uniform/Final.lean`, `BoxA/StageM.lean` | `final_atU`, `erdos_straus_EK_M` |
| Theorem 1.1, Remark D.5, Corollary D.4 | §1, §8, App. D | `BoxA/Headline.lean` | `thm_main_gen`, `thm_main`, `cor_ES` |
| barrier | Prop. 9.1 | `Barrier.lean` | `Barrier.barrier`, `Barrier.christoffel` |

Declaration names omit the namespace prefixes `ErdosStraus`, `ErdosStraus.Annealed`, `ErdosStraus.Free`,
`ErdosStraus.FreeBoot`, `ErdosStraus.Uniform` and `ErdosStraus.BoxA`.

## What `compile.sh` checks

* **Build.** The package builds from an empty directory against the pinned Mathlib (`lake-manifest.json`).
* **Source scan.** None of the forbidden tokens listed above occurs in the sources.
* **Statement audit.** `Challenge.lean` and `Solution.lean` build; `ImprovedStatementAudit.lean` compiles, its `rfl`
  bridges hold, and each of its `#print axioms` reports lists only `propext`, `Classical.choice` and `Quot.sound`.
* **Axiom audit.** The same condition holds for every declaration of every module.
* **Kernel replays** (`--lean4checker`, `--all`). `leanchecker` replays each module.
* **Comparator** (`--comparator`, `--all`). The registry check: same names and types in `Challenge` and `Solution`,
  only the standard axioms, and the exported proofs accepted by Lean's kernel, con-ron and NanoDa.

## Layout

```
Challenge.lean                start here: the headline statements from Mathlib definitions only (with sorry)
Solution.lean                 the same statements, proved from the library
ImprovedStatementAudit.lean   rfl bridges to the library's definitions; #print axioms of every headline result
comparator.json               the declarations Comparator compares (Palomar)
formalization.yaml            registry metadata: sources, authorship, AI use, scope, fidelity (Palomar)
scripts/                      Palomar template checks: source scan, metadata, Comparator
ErdosStraus/                  the development (namespaces ErdosStraus, ...Annealed, ...Free, ...FreeBoot,
                              ...Uniform, ...BoxA, ...Barrier)
  Defs, Core, Family, ...     events, Type II certificates, parameters
  Polymer, Gas, KP            the polymer gas and the real Kotecký–Preiss bound
  Conditional, Transfer, ...  truncated inclusion-exclusion and the transfer to residue classes
  Mertens*.lean               the elementary prime estimates
  Annealed/                   the conditional events, the cluster bounds, Brun's sieve, the divisor sum
  Uniform/                    divisor reduction, Euler products, Brun with λ_K, the mass of F₀, class and level bounds
  BoxA/                       the whole Type II family: Key Lemma, deduplication, the core and its mass, the gas,
                              Theorem A, Theorem 1.1, Corollary D.4
  Barrier.lean                Proposition 9.1 of the paper
compile.sh                    build and check everything (see above)
VERIFICATION.md               log of a clean run of ./compile.sh --all
lakefile.lean, lean-toolchain, lake-manifest.json   Lean 4.37.1, Mathlib v4.37.1, pinned
LICENSE                       Apache License 2.0 (as Mathlib)
```

## Authorship and the use of AI

Author and maintainer: Dmytro Trybushnyi. The mathematics, the paper and this formalization were developed with Claude
(Anthropic) working as an agent under the author's direction; the author chose the method and reviewed the work. The
correctness of the results rests on the Lean kernel check of the statements in `Challenge.lean`, not on the AI. The
paper's statement on the use of AI tools and `formalization.yaml` give the details.

## Citation

D. Trybushnyi, *Lean 4 formalization: the exponent 3/4 for the exceptional sets of K/n = 1/x + 1/y + 1/z*, version 4
(2026). Formalization of the paper above (arXiv:2611.14167v3). Earlier versions are archived on Zenodo: version 3
doi:10.5281/zenodo.24976623 (Lean 4.22.0, for arXiv:2611.14167v2); all versions doi:10.5281/zenodo.23188521;
version 2 doi:10.5281/zenodo.24017156; version 1 doi:10.5281/zenodo.23188522. The source, with its history, is at
https://github.com/dimatr/erdos-straus-34-lean.
