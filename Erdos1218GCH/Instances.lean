module

public import Erdos1218GCH.SmallCofinality

/-!
# Named instances below the open case of Erdős 1218

Under GCH, `ℵ_{o+1} ↛ (ℵ_o, 4, 4, …)³` whenever `ℵ_o` is a limit cardinal with
`cf ℵ_o ≤ ℵ₁` (`Erdos1218.Small.gch_not_rel_succ_of_cof_le_aleph_one`). This file records the
two smallest such indices, `o = ω` and `o = ω₁`. Problem 1218 itself is the case
`o = ω_{ω+1}`, where `cf ℵ_o = ℵ_{ω+1}`, and stays open.
-/

@[expose] public section

open Cardinal Ordinal Combinatorics

namespace Erdos1218.Small

/-- `cf ℵ_{ω₁} = ℵ₁`. -/
theorem cof_aleph_omega_one : (ℵ_ (ω_ 1) : Cardinal.{0}).ord.cof = ℵ₁ := by
  rw [ord_aleph, cof_omega (isSuccLimit_omega _)]
  simp

/-- **Under GCH**, `ℵ_{ω₁+1} ↛ (ℵ_{ω₁}, 4, 4, …)³`. -/
theorem gch_not_rel_aleph_omega_one_succ (hGCH : Cardinal.GCH) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ 1 + 1)) 3 ω (targets (ℵ_ (ω_ 1)) 4) :=
  gch_not_rel_succ_of_cof_le_aleph_one hGCH (isSuccLimit_omega _)
    cof_aleph_omega_one.le

end Erdos1218.Small
