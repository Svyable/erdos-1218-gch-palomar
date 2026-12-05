module

public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Definitions for Erdős Problem 1218

`cardinalPartitionRel` and `targets` are copied, with their bodies unchanged, from the
Formal Conjectures project (Apache-2.0, The Formal Conjectures Authors):

* `Combinatorics.cardinalPartitionRel` in
  `FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean`;
* `Erdos1218.targets` in `FormalConjectures/ErdosProblems/1218.lean`.

They are restated here because a Palomar `Challenge` may import only Lean core and the pinned
Mathlib closure. `Challenge.lean` repeats them verbatim, and Comparator checks that the two
copies agree.
-/

@[expose] public section

open Cardinal Ordinal

namespace Combinatorics

universe u

/--
`cardinalPartitionRel μ r γ ν` asserts the multicolour $r$-uniform partition relation
$$\mu \to (\nu_\alpha)_{\alpha < \gamma}^r.$$

For every type `A` with `#A = μ` and every colouring `col` of the $r$-element finite subsets of
`A` by `γ.ToType`, there are a colour `i` and a set `H : Set A` with `#H = ν i` such that every
$r$-element subset of `H` receives colour `i`.
-/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

/-- A negative partition relation stays negative when a target grows: a subset of a homogeneous
set is homogeneous. -/
theorem cardinalPartitionRel.mono {μ : Cardinal.{u}} {r : ℕ} {γ : Ordinal.{u}}
    {ν ν' : γ.ToType → Cardinal.{u}} (h : cardinalPartitionRel μ r γ ν')
    (hν : ∀ i, ν i ≤ ν' i) : cardinalPartitionRel μ r γ ν := by
  intro A hA col
  obtain ⟨i, H, hH, hhom⟩ := h A hA col
  obtain ⟨H', hH'H, hH'⟩ := le_mk_iff_exists_subset.1 (hH ▸ hν i)
  exact ⟨i, H', hH', fun s hs hsH ↦ hhom s hs (hsH.trans hH'H)⟩

end Combinatorics

namespace Erdos1218

open Combinatorics

/-- Targets for a partition relation with $\aleph_0$ colours: colour $0$ has target $\kappa_0$,
and every other colour has target $\kappa$. This is $(\kappa_0,\kappa,\kappa,\ldots)$. -/
noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

/-- Raising the first target raises every target. -/
theorem targets_mono {κ₀ κ₀' : Cardinal.{0}} (κ : Cardinal.{0}) (h : κ₀ ≤ κ₀') (i) :
    targets κ₀ κ i ≤ targets κ₀' κ i := by
  unfold targets
  split_ifs <;> simp [h]

end Erdos1218
