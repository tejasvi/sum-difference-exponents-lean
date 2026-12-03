module

public import Mathlib

/-!
# Certified upper bounds for two sum-difference exponents: the statements

For finite sets `A`, `B` in an abelian group and `P ⊆ A × B`, write `A −_P B = {a − b : (a, b) ∈ P}` and
`A +_P B = {a + b : (a, b) ∈ P}`. Katz and Tao proved in 1999 that, for finite sets of real numbers,
`|A −_P B| ≤ N^{11/6}` whenever `|A|, |B|, |A +_P B| ≤ N`.

* `EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq_prod`, `set_ineq'` and `lambda_sum` (Theorem 1.1 of the paper, with its
  Remark 3.3): in every abelian group `G : Type` without 2-torsion, in particular in `ℝ`,
  `|A −_P B| ≤ |A|^{λ_X} |B|^{λ_Y} |A +_P B|^{λ_S}` for three explicit rational exponents, and hence
  `|A −_P B| ≤ max(|A|, |B|, |A +_P B|)^C` with
  `C = 4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 = 1.82729621…`, the sum of the
  three exponents; `lambda_sum` states that sum and `C < 1.8272963`.
* `EntropyBounds.GlueZ.Certs.C3BALL.thm12_set` and `lambda_sum` (Theorem 1.2): in every abelian group `G : Type`,
  `|A −_P B| ≤ |A|^{882/1259} |B|^{1609/2518} |A +_P B|^{2467/5036}`, where the exponents add up to
  `9213/5036 < 1.8294282`.
* `EntropyBounds.GlueG.Certs.CL3B6SC.ap_differences_pos_card_le_int` (Remark 1.5, a bound for Erdős Problem #1097):
  for every finite set `A` of integers, the number of positive common differences `d` of three-term progressions
  `a, a + d, a + 2d` in `A` is at most `|A|^C`, with the exponent `C` above.

The statements use only Mathlib's definitions: `#s` is the cardinality of a finite set `s`, `A ×ˢ B` the product of
finite sets, `P.image f` the image, `A - A` the pointwise difference, and `x ^ y` for real `y` the real power. The
statements are copied from the files that prove them. `Solution.lean` imports the proofs, and `comparator.json` lists
the compared theorems.
-/

@[expose] public section

open Finset

namespace EntropyBounds.GlueG.Certs.CL3B6SC

/-- **The product form of the set inequality** in an abelian group `G : Type` without 2-torsion. -/
theorem set_ineq_prod {G : Type} [AddCommGroup G] [DecidableEq G] (h2 : ∀ x : G, x + x = 0 → x = 0)
    (A B : Finset G) (P : Finset (G × G)) (hP : P ⊆ A ×ˢ B) :
    (#(P.image fun q => q.1 - q.2) : ℝ)
      ≤ (#A : ℝ) ^ (925252334339885103560423126733856553 / 1309548008918246261431347658091038786 : ℝ)
        * (#B : ℝ) ^ (424585766727935297449756583005066048 / 654774004459123130715673829045519393 : ℝ)
        * (#(P.image fun q => q.1 + q.2) : ℝ) ^ (1237016505223052067896560048548494601 / 2619096017836492522862695316182077572 : ℝ) := by
  sorry

section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- **The max form of the set inequality** in an abelian group `G : Type` without 2-torsion, with the exponent
`C = 1.82729621…`. -/
theorem set_ineq' (h2 : ∀ x : G, x + x = 0 → x = 0) (A B : Finset G) (P : Finset (G × G))
    (hP : P ⊆ A ×ˢ B) :
    (#(P.image fun q => q.1 - q.2) : ℝ)
      ≤ (max (max (#A : ℝ) (#B : ℝ)) (#(P.image fun q => q.1 + q.2) : ℝ)) ^ (4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 : ℝ) := by
  sorry

end

open Pointwise in
/-- **A bound for Erdős Problem #1097** (integers): the number of positive common differences of three-term
progressions in a finite set `A ⊆ ℤ` is at most `|A|^C`. -/
theorem ap_differences_pos_card_le_int (A : Finset ℤ) :
    (#((A - A).filter (fun d => 0 < d ∧ ∃ a ∈ A, a + d ∈ A ∧ a + 2 * d ∈ A)) : ℝ)
      ≤ (#A : ℝ) ^ (4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 : ℝ) := by
  sorry

/-- `λ_X + λ_Y + λ_S = C` and `C < 1.8272963` (Theorem 1.1 of the paper). -/
theorem lambda_sum :
    (925252334339885103560423126733856553 / 1309548008918246261431347658091038786 : ℝ)
        + 424585766727935297449756583005066048 / 654774004459123130715673829045519393
        + 1237016505223052067896560048548494601 / 2619096017836492522862695316182077572
      = 4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 ∧
    (4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 : ℝ) < 1.8272963 := by
  sorry

end EntropyBounds.GlueG.Certs.CL3B6SC

namespace EntropyBounds.GlueZ.Certs.C3BALL

/-- The exponents of Theorem 1.2 add up to `9213/5036 < 1.8294282`. -/
theorem lambda_sum :
    (882 / 1259 : ℝ) + 1609 / 2518 + 2467 / 5036 = 9213 / 5036 ∧ (9213 / 5036 : ℝ) < 1.8294282 := by
  sorry

/-- **Theorem 1.2, statement (b)**: the set form in every abelian group `G : Type`. -/
theorem thm12_set {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (P : Finset (G × G))
    (hP : P ⊆ A ×ˢ B) :
    (#(P.image fun q => q.1 - q.2) : ℝ)
      ≤ (#A : ℝ) ^ (882 / 1259 : ℝ) * (#B : ℝ) ^ (1609 / 2518 : ℝ)
        * (#(P.image fun q => q.1 + q.2) : ℝ) ^ (2467 / 5036 : ℝ) := by
  sorry

end EntropyBounds.GlueZ.Certs.C3BALL
