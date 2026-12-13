module

public import Erdos1218GCH.SmallCofinality
public import Erdos1218GCH.Instances

/-!
# Erdős 1218: every Formal Conjectures lane, inventoried in Lean

Formal Conjectures `1218.lean` (checked 2026-12-13) contains exactly two
research declarations: the open main statement `erdos_1218` under GCH, and
`erdos_1218.variants.same_first_target`, proved in ZFC and registered as
PALOMAR-2026-12-05-000069 from `Svyable/erdos-1218-palomar`.  This file does
not reprove either.  It records, in this repository's definitions:

* the exact FC main statement as a named proposition, and its equivalence
  under GCH with the restricted stepping-down instance of Erdős 1167
  (`Small.restricted_step_iff_corrected_1218`) — so the main lane is
  conditional on exactly that step, nothing vaguer;
* the FC test lemmas about `targets` and cofinality at `β = ω_{ω+1}`;
* monotone weakenings of the proved pair and small-cofinality lanes.

Labels: everything here is classical/conditional.  The main statement
remains open; no theorem below asserts it unconditionally.
-/

@[expose] public section

open Cardinal Ordinal Combinatorics

namespace Erdos1218.AllVariants

/-- The exact Formal Conjectures main statement of Erdős 1218, as a
proposition.  Open. -/
def MainStatement : Prop :=
  GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4)

/-- The restricted stepping-down instance of Erdős 1167 that the main
statement is equivalent to, under GCH. -/
def RestrictedStep : Prop :=
  cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
    cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets (ℵ_ (ω_ (ω + 1))) 3)

/-- **Conditional equivalence, exact residual.**  Under GCH, the FC main
statement holds if and only if the restricted 1167 step holds.  This is
`Small.restricted_step_iff_corrected_1218` restated against the named FC
statement; it does not settle either side. -/
theorem mainStatement_iff_restrictedStep (hGCH : GCH) :
    (¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (targets (ℵ_ (ω_ (ω + 1))) 4)) ↔ RestrictedStep :=
  (Small.restricted_step_iff_corrected_1218 hGCH).symm

/-- The main statement follows from GCH plus the restricted step. -/
theorem mainStatement_of_restrictedStep (hStep : RestrictedStep) : MainStatement :=
  fun hGCH => (mainStatement_iff_restrictedStep hGCH).2 hStep

/-- Conversely, the main statement yields the restricted step under GCH:
the step is not a stronger assumption than 1218 itself. -/
theorem restrictedStep_of_mainStatement (h : MainStatement) (hGCH : GCH) :
    RestrictedStep :=
  (mainStatement_iff_restrictedStep hGCH).1 (h hGCH)

/-- FC test lemma: colour `0` has target `κ₀`. -/
theorem targets_zero (κ₀ κ : Cardinal.{0}) :
    targets κ₀ κ (enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨0, by simp [omega0_pos]⟩) =
      κ₀ := by
  simp only [targets]
  erw [typein_enum]
  simp

/-- FC test lemma: colour `1` has target `κ`. -/
theorem targets_one (κ₀ κ : Cardinal.{0}) :
    targets κ₀ κ (enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨1, by simp [one_lt_omega0]⟩) =
      κ := by
  simp only [targets]
  erw [typein_enum]
  simp

/-- FC test lemma: with `β = ω_{ω+1}`, `ℵ_β` has cofinality `ℵ_{ω+1}`.
This is why the small-cofinality lane (`cf ≤ ℵ₁`) cannot reach `β`. -/
theorem cof_omega_omega_add_one : (ω_ (ω_ (ω + 1))).cof = ℵ_ (ω + 1) := by
  rw [cof_omega (isSuccLimit_omega _), cof_omega_add_one]

/-- The cofinality at `β` strictly exceeds the small-cofinality threshold
`ℵ₁`: the exact arithmetic reason `o = ω_{ω+1}` is the residual case. -/
theorem aleph_one_lt_cof_beta : ℵ₁ < (ℵ_ (ω_ (ω + 1))).ord.cof := by
  rw [ord_aleph, cof_omega_omega_add_one]
  exact aleph_lt_aleph.2 (by exact one_lt_omega0.trans (lt_add_one ω))

/-- Monotone weakening of the proved pair lane: under GCH, raising the
first pair target above `ℵ_β` keeps the negative relation. -/
theorem pairs_under_GCH_mono (hGCH : GCH) {κ₀ : Cardinal.{0}}
    (hκ₀ : ℵ_ (ω_ (ω + 1)) ≤ κ₀) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets κ₀ 3) :=
  fun h => Research.negative_finset_pairs_1218_of_GCH hGCH
    (h.mono (targets_mono 3 hκ₀))

/-- Monotone weakening of the small-cofinality lane: raising the first
triple target keeps the negative relation, for every limit `o` with
`cf ℵ_o ≤ ℵ₁`, under GCH. -/
theorem small_cofinality_under_GCH_mono (hGCH : GCH) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) (hcf : (ℵ_ o).ord.cof ≤ ℵ₁)
    {κ₀ : Cardinal.{0}} (hκ₀ : ℵ_ o ≤ κ₀) :
    ¬ cardinalPartitionRel (ℵ_ (o + 1)) 3 ω (targets κ₀ 4) :=
  fun h => Small.gch_not_rel_succ_of_cof_le_aleph_one hGCH ho hcf
    (h.mono (targets_mono 4 hκ₀))

end Erdos1218.AllVariants

#print axioms Erdos1218.AllVariants.mainStatement_iff_restrictedStep
#print axioms Erdos1218.AllVariants.mainStatement_of_restrictedStep
#print axioms Erdos1218.AllVariants.pairs_under_GCH_mono
#print axioms Erdos1218.AllVariants.small_cofinality_under_GCH_mono
