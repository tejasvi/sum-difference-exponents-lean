# Certified upper bounds for two sum-difference exponents, in Lean

This repository is a Lean 4 and Mathlib proof of the set forms of Theorems 1.1 and 1.2 (for abelian groups `G : Type`, without
2-torsion for Theorem 1.1)
and of the bound in Remark 1.5
(with the exact exponent `C` of Theorem 1.1) of the paper *Certified upper bounds for two sum-difference exponents*, version 4
([doi:10.5281/zenodo.23716680](https://doi.org/10.5281/zenodo.23716680); concept DOI of all versions
[10.5281/zenodo.23509963](https://doi.org/10.5281/zenodo.23509963)).

For finite subsets `A`, `B` of an abelian group and `P ⊆ A × B`, write `A −_P B = {a − b : (a, b) ∈ P}` and
`A +_P B = {a + b : (a, b) ∈ P}`. Katz and Tao proved in 1999 that, for finite sets of real numbers,
`|A −_P B| ≤ N^{11/6}` whenever `|A|`, `|B|` and `|A +_P B|` are at most `N`. By an argument of Bourgain, bounds of
this kind give lower bounds for the dimension of Kakeya sets, although the Kakeya bounds obtained in this way are no
longer the best known in any dimension. The least exponent that works for all finite sets of real numbers is constant
3b of Tao's list of optimization constants and, in the entropy form, the constant `C({0, 1, ∞}; −1)` of Problem 6.30
(the arithmetic Kakeya conjecture) of Georgiev, Gómez-Serrano, Tao and Wagner (arXiv:2511.02864). The best upper bound recorded in these two sources is `11/6` (Tao's list accessed October 19, 2026;
arXiv:2511.02864 checked December 3, 2026). The
compared theorems are:

- **Theorem 1.1** (`set_ineq_prod`, `set_ineq'`, `lambda_sum`). In every abelian group `G : Type` without
  2-torsion, in particular in `ℝ`, `|A −_P B| ≤ |A|^{λ_X} |B|^{λ_Y} |A +_P B|^{λ_S}` for explicit rational exponents
  `λ_X ≈ 0.706543`, `λ_Y ≈ 0.648446` and `λ_S ≈ 0.472307`. Hence `|A −_P B| ≤ max(|A|, |B|, |A +_P B|)^C` with
  `C = λ_X + λ_Y + λ_S`, and `lambda_sum` states this sum and `C < 1.8272963`; `C = 1.82729621…`, below
  `11/6 = 1.8333…`.
- **Theorem 1.2** (`thm12_set`, `lambda_sum`). In every abelian group `G : Type`,
  `|A −_P B| ≤ |A|^{882/1259} |B|^{1609/2518} |A +_P B|^{2467/5036}`, and the exponents add up to
  `9213/5036 < 1.8294282`.
- **Remark 1.5** (`ap_differences_pos_card_le_int`, a bound for Erdős Problem #1097). A finite set `A` of integers determines at
  most `|A|^C` distinct positive common differences `d` of three-term progressions `a, a + d, a + 2d` in `A`, with
  the exponent `C` of Theorem 1.1. The paper states the bound `|A|^{1.8272963}`, which follows since
  `C < 1.8272963`. This improves the exponent `11/6` given by Katz and Tao's bound.

The paper states Theorem 1.1 for torsion-free abelian groups. By its Remark 3.3 the proof needs only that doubling is
injective, and the Lean set statements of Theorem 1.1 assume exactly that (`x + x = 0` implies `x = 0`), a condition that holds in every
torsion-free group. The statements use only Mathlib's definitions, and Lean's kernel checks their proofs, which use
only Lean's three standard axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were
written with the help of generative AI tools (publicly available models). The author is responsible for the statements
in `Challenge.lean` and for their correspondence with the paper.

## Main statements

`Challenge.lean` states the six Lean theorems with `sorry`. `Solution.lean` imports the proofs and proves the
arithmetic lemma `lambda_sum` of Theorem 1.1 itself, and `comparator.json` lists the theorems. The exponents of
Theorem 1.1 are the exact rationals
`λ_X = 925252334339885103560423126733856553 / 1309548008918246261431347658091038786`,
`λ_Y = 424585766727935297449756583005066048 / 654774004459123130715673829045519393` and
`λ_S = 1237016505223052067896560048548494601 / 2619096017836492522862695316182077572`; their sum is
`C = 4785864240814563464816432634036471899 / 2619096017836492522862695316182077572` (Appendix B of the paper).

| Lean | statement | paper | file |
|---|---|---|---|
| `EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq_prod` | for `G` without 2-torsion and `P ⊆ A ×ˢ B`: `#(A −_P B) ≤ #A^λ_X · #B^λ_Y · #(A +_P B)^λ_S` | Theorem 1.1(b) | `EntropyBounds/GlueG/BridgeCL3B6SC.lean` |
| `EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq'` | the same hypotheses: `#(A −_P B) ≤ max(#A, #B, #(A +_P B))^C` | Theorem 1.1, the bound in the form (1.1), with the exact `C` | `EntropyBounds/GlueG/Certs/CL3B6SC/Final.lean` |
| `EntropyBounds.GlueG.Certs.CL3B6SC.lambda_sum` | `λ_X + λ_Y + λ_S = C` and `C < 1.8272963`, with the exact rationals | Theorem 1.1 | `Solution.lean` |
| `EntropyBounds.GlueZ.Certs.C3BALL.thm12_set` | for every abelian `G : Type` and `P ⊆ A ×ˢ B`: `#(A −_P B) ≤ #A^{882/1259} · #B^{1609/2518} · #(A +_P B)^{2467/5036}` | Theorem 1.2(b) | `EntropyBounds/GlueZ/Thm12.lean` |
| `EntropyBounds.GlueZ.Certs.C3BALL.lambda_sum` | `882/1259 + 1609/2518 + 2467/5036 = 9213/5036` and `9213/5036 < 1.8294282` | Theorem 1.2 | `EntropyBounds/GlueZ/Thm12.lean` |
| `EntropyBounds.GlueG.Certs.CL3B6SC.ap_differences_pos_card_le_int` | for finite `A ⊆ ℤ`: `#{d ∈ A − A : d > 0, ∃ a ∈ A, a + d ∈ A ∧ a + 2d ∈ A} ≤ #A^C` | Remark 1.5 | `EntropyBounds/GlueG/Erdos1097.lean` |

Here `#s` is the cardinality of a finite set; `A −_P B` and `A +_P B` are the images of `P` under `q ↦ q.1 − q.2` and
`q ↦ q.1 + q.2`; the cardinalities are cast to `ℝ`; and `x ^ y` with real `y` is the real power. `G : Type` is a type
in the lowest universe of types, `Type 0`, with `AddCommGroup G` and `DecidableEq G`.

### Scope

The paper also proves Theorem 1.3 (`|X − Y| ≤ |X + Y|^λ` with `λ = 20486493787/14418560416 < 1.42084184`, for
finite subsets `X`, `Y` of a torsion-free abelian group) and Corollary 1.4 (the sum-difference constant `C_3a` of
Gyarmati, Hennecart and Ruzsa is less than `1.29619190`, in the readings of Section 4.4 of the paper). The paper reports
Lean proofs of both in the full project named under Provenance, but they are not in this repository. In our build of
that project, after porting it to Lean's module system (we did not build it unported), the largest process used about
41 GB (38 GiB) of memory, more than the 32 GB of Palomar's own 16-CPU verification runners, and one module for Theorem 1.3,
`EntropyBounds/TwoSet/TorsionFree.lean`, did not compile (the certificate module
`EntropyBounds.TwoSet.Certs.R7A5.Final` did build). The entropy forms of Theorems 1.1 and 1.2 (part (a) of each) are proved here but not compared.

## Proof outline

Both proofs add up entropy inequalities among integer combinations of the coordinates of several copies of a random
pair `(X, Y)`, with rational weights found by linear programming (Section 3 of the paper). Programs translated the
certificates into Lean source. Each row of a certificate becomes a lemma, proved from general lemmas about entropy.
Two sets of forms with the same closure are shown to determine each other by explicit derivations, and the kernel
checks the derivations by evaluation. The tactic `linear_combination` checks the weighted sum of the rows, and each
inequality proved by the copy lemma in the certificate of Theorem 1.1 becomes a Lean theorem about arbitrary
finitely-valued random variables. The compared statements do not mention the certificates, so the translation need not
be trusted.

A certificate gives the entropy inequality for pairs `(X, Y)` for which `x − y` is injective on the support. The set
form follows as in Lemma 3.1 of the paper: choose one pair of `P` for each difference and take the uniform law on the
chosen pairs (`EntropyBounds/GlueG/SetForm.lean` for the max form, `SetFormProd.lean` for the product form). Remark
1.5 applies the max form of Theorem 1.1 to `P = {(a_d + 2d, a_d)}`, with `a_d` chosen for each common difference `d`.
The differences `2d` are distinct, and the sums lie in `{2a : a ∈ A}`.

The proofs build on Kleinwaks' Lean library for sum-difference inequalities (directory `SumDifference/`), which was
ported to Lean `v4.35.0-rc3` and Mathlib `c55e6e786f49` without changing its statements (see `NOTICE`). That library
is registered in Palomar as PALOMAR-2026-09-30-000021, from an earlier commit of Kleinwaks' repository
(`9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989`). It proves Kleinwaks' exponent `1.454277…` for
`|X − Y| ≤ |X + Y|^λ` and Kleinwaks' bound for `C_3a`, not the theorems compared here.

## Trust base

Lean's kernel, Lean 4 `v4.35.0-rc3` and Mathlib at commit `c55e6e786f49471c72fbddbec5415808896aec1e` (see
`lean-toolchain` and `lake-manifest.json`). `Challenge.lean` uses no definitions from this repository. The only `sorry`
terms are the proofs of the six theorems in `Challenge.lean`, and no Lean file declares an `axiom` or uses
`native_decide` or `implemented_by` outside comments. `Axioms.lean` prints the axioms of the compared theorems other
than `lambda_sum` of Theorem 1.1, which `Solution.lean` proves; `lake comparator` checks the axioms of all six.

## Building

```sh
lake exe cache get     # Mathlib's prebuilt files
lake build             # about 14 minutes on 16 CPUs once Mathlib is in place
lake env lean Axioms.lean
```

Each of the 23 theorems named in `Axioms.lean` depends on `propext`, `Classical.choice` and `Quot.sound` only. The
thirteen slowest modules are `EntropyBounds/Glue/Certs/CL3B6SC/Lemmas.lean` and the identification modules of the
certificates: `Ids0`–`Ids4` of the certificate of Theorem 1.1, once over `ℝ` (`Glue/`) and once for groups without
2-torsion (`GlueG/`), and `Ids0`–`Ids1` of the certificate of Theorem 1.2 (`GlueZ/`). The four of them measured alone, before the chain, needed up
to about 7.1 GB (6.6 GiB) of memory, and each after the first imports the previous one (see Provenance), so Lake
compiles them one at a time. In a clean build on 16 CPUs, the largest process used 6.6 GB (6.2 GiB), and all processes
of the build together peaked at about 8.7 GB (8.1 GiB; summed proportional set sizes, which count shared pages once,
sampled every 2 seconds).

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks
that the statements are identical and that only the permitted axioms occur, and it replays the Solution export through
nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built, `lake comparator` printed "Your
solution is okay!" after 8 min 12 s. With `--paranoid` it also ran Lean's paranoid kernel, lean4lean, con-leche and
con-ron, and every checker accepted the export (25 minutes).

## Negative controls

`lake comparator` rejects a Solution whose imported proof of `thm12_set` in `EntropyBounds/GlueZ/Thm12.lean` is
replaced by `sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which the exponent `1609/2518` of
`thm12_set` is changed to `1609/2519` ("Challenge and solution theorem statement do not match:
'EntropyBounds.GlueZ.Certs.C3BALL.thm12_set'"), and a Challenge in which `lambda_sum` of
`EntropyBounds.GlueG.Certs.CL3B6SC` states `C < 1.8272962` ("Challenge and solution theorem statement do not match:
'EntropyBounds.GlueG.Certs.CL3B6SC.lambda_sum'").

## Provenance

This repository is the part of the directory `lean` needed to build the compared theorems, with Kleinwaks' library
kept whole, from
[tejasvi/sum-difference-exponents](https://github.com/tejasvi/sum-difference-exponents/tree/9b39a721f25575058605ae71e6697f53fb161cfe)
(tag `v4`, commit `9b39a721f25575058605ae71e6697f53fb161cfe`, archived with the paper as
[doi:10.5281/zenodo.23716681](https://doi.org/10.5281/zenodo.23716681)). That part is Kleinwaks' ported library
`SumDifference/` (21 modules) and 56 of the 147 modules of `EntropyBounds/`. Left out are:

- the modules for Theorem 1.3 and Corollary 1.4 (`EntropyBounds/TwoSet/`, 88 modules);
- three of the six modules of `EntropyBounds/Iid/` (`Ident`, `NonShannon` and `Support`), which are used only by the
  modules for Theorem 1.3 and Corollary 1.4;
- the directory `tools/`, with the programs that generated the certificate modules;
- the nested `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` of `third_party/kleinwaks_sum_difference/`,
  whose originals are in Kleinwaks' repository at the commit named in `NOTICE`; that directory's licence and citation file are
  kept.

`Axioms.lean` loses the lines for the omitted theorems.

For the Palomar registry, the source files were ported to Lean's module system (four files of `SumDifference/` already
used it). Each source file starts with a `module` header after its leading comment, if any, imports modules with
`public import` and opens an `@[expose] public section`.

Twelve import lines were also added, to keep the memory of the build within the registry's runners. In the order
`Glue.Certs.CL3B6SC.Lemmas`, `Glue.Certs.CL3B6SC.Ids0`–`Ids4`, `GlueG.Certs.CL3B6SC.Ids0`–`Ids4`,
`GlueZ.Certs.C3BALL.Ids0`–`Ids1` (all under `EntropyBounds`), each module after the first now imports the one before
it. The proofs do not need the imported declarations: these modules compiled without them before the chain was
added. Because of the module headers and these lines, the generators in
the original repository no longer reproduce the generated modules byte for byte. Comments in the sources that name
`tools/` refer to that directory of the original repository.

Nothing else in the proofs changed. `lakefile.toml` gains the libraries `Challenge` and `Solution`, and its first
comment names only Problem 6.30. `NOTICE` describes the port. `Challenge.lean`, `Solution.lean`, `comparator.json`,
`formalization.yaml`, `CITATION.cff`, `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README are new,
and `LICENSE` is the licence file of the original repository. `Solution.lean` also proves `lambda_sum` of
`EntropyBounds.GlueG.Certs.CL3B6SC`, by `norm_num`.

## Citation and licence

Please cite the paper (T. S. Tomar, *Certified upper bounds for two sum-difference exponents*, Zenodo,
[doi:10.5281/zenodo.23509963](https://doi.org/10.5281/zenodo.23509963)) and Kleinwaks' work (see `NOTICE`). The code
is licensed under the Apache License 2.0 (`LICENSE`). The files in `SumDifference/` are Kleinwaks' work, as modified
for the port described in `NOTICE`, under the Apache License 2.0 (`third_party/kleinwaks_sum_difference/LICENSE`).
