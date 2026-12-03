module

public import EntropyBounds.GlueG.BridgeCL3B6SC
public import EntropyBounds.GlueG.Certs.CL3B6SC.Final
public import EntropyBounds.GlueG.Erdos1097
public import EntropyBounds.GlueZ.Thm12

/-!
# Certified upper bounds for two sum-difference exponents: the proofs

The theorems that `Challenge.lean` states are proved under the same names in `EntropyBounds/GlueG/BridgeCL3B6SC.lean`
(`set_ineq_prod`), `EntropyBounds/GlueG/Certs/CL3B6SC/Final.lean` (`set_ineq'`), `EntropyBounds/GlueG/Erdos1097.lean`
(`ap_differences_pos_card_le_int`) and `EntropyBounds/GlueZ/Thm12.lean` (`lambda_sum`, `thm12_set`); this module
imports them. `lambda_sum` of the namespace `EntropyBounds.GlueG.Certs.CL3B6SC`, the exact arithmetic of the
exponents of Theorem 1.1, is proved here. `comparator.json` lists them.
-/

@[expose] public section

namespace EntropyBounds.GlueG.Certs.CL3B6SC

/-- `λ_X + λ_Y + λ_S = C` and `C < 1.8272963` (Theorem 1.1 of the paper). -/
theorem lambda_sum :
    (925252334339885103560423126733856553 / 1309548008918246261431347658091038786 : ℝ)
        + 424585766727935297449756583005066048 / 654774004459123130715673829045519393
        + 1237016505223052067896560048548494601 / 2619096017836492522862695316182077572
      = 4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 ∧
    (4785864240814563464816432634036471899 / 2619096017836492522862695316182077572 : ℝ) < 1.8272963 := by
  norm_num

end EntropyBounds.GlueG.Certs.CL3B6SC
