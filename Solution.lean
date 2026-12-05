module

public import Erdos1218GCH

/-!
# Erdős Problem 1218 under GCH: proofs

Each declaration below has the same name and statement as its counterpart in `Challenge.lean`.
The definitions come from `Erdos1218GCH.Defs` and `Erdos1218GCH.FCDefs`. The proofs come from
`Erdos1218GCH.EHR1168` (Erdős 1168 under GCH), `Erdos1218GCH.CofinalityLift`,
`Erdos1218GCH.GCHGlue` and `Erdos1218GCH.GCH1218` (the pair relation), and
`Erdos1218GCH.SmallCofinality` and `Erdos1218GCH.Instances` (stepping-up).
-/

@[expose] public section

open Cardinal Ordinal Combinatorics

namespace Erdos1218

theorem erdos_1218.variants.pairs_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets (ℵ_ (ω_ (ω + 1))) 3) :=
  Research.negative_finset_pairs_1218_of_GCH

theorem erdos_1218.variants.small_cofinality_under_GCH :
    GCH → ∀ o : Ordinal.{0}, Order.IsSuccLimit o → (ℵ_ o).ord.cof ≤ ℵ₁ →
      ¬ cardinalPartitionRel (ℵ_ (o + 1)) 3 ω (targets (ℵ_ o) 4) :=
  fun hGCH _ ho hcf => Small.gch_not_rel_succ_of_cof_le_aleph_one hGCH ho hcf

theorem erdos_1218.variants.aleph_omega_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω + 1)) 3 ω (targets (ℵ_ ω) 4) :=
  Small.gch_not_rel_aleph_omega_succ

theorem erdos_1218.variants.aleph_omega_one_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ 1 + 1)) 3 ω (targets (ℵ_ (ω_ 1)) 4) :=
  Small.gch_not_rel_aleph_omega_one_succ

end Erdos1218
