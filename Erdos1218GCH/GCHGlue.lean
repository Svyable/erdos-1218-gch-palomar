module

public import Erdos1218GCH.CofinalityLift
public import Erdos1218GCH.FCDefs

/-!
# Gluing Erdős 1168 under GCH to the cofinality lift for 1218

Research branch only; no Palomar submission and no priority claim.

This file proves, from the Erdős–Hajnal–Rado relation at `ℵ_{ω+1}` (Erdős 1168, which holds
under GCH [EHR65]) and with `β = ω_{ω+1}`:

* the negative pair relation `ℵ_β ↛ (ℵ_β, 3, 3, …)²` for `Sym2` colourings
  (`negative_pairs_1218_of_1168`);
* the same relation in the `Finset` form of `cardinalPartitionRel`
  (`negative_finset_pairs_1218_of_1168`);
* the corrected 1218 relation `ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` under GCH, conditional on the
  restricted stepping-down instance of 1167 (`corrected_1218_of_1168_of_restricted_step`).

The last hypothesis is the genuine open step and is not discharged here. The input from 1168
is kept as a hypothesis in this file, so this module depends on no external proof.

References:
* Erdős–Hajnal–Rado (1965), https://doi.org/10.1007/BF01886396
* The reduction in https://erdosproblems.ai/wiki/research/erdos_1219/connections
* 1168 under GCH, Lean proof by Ian Qvist:
  https://github.com/lefttosolve2/open-math-agents/pull/3357

AI-assisted development.
-/

@[expose] public section

open Cardinal Ordinal Set Combinatorics

namespace Erdos1218.Research

/-- `PairRamseyOn` on the initial ordinal is literally the Formal Conjectures
`CardinalCountableColorRamsey`. -/
theorem pairRamseyOn_iff_cardinalCountableColorRamsey (κ : Cardinal.{0}) :
    PairRamseyOn κ.ord.ToType κ ↔ CardinalCountableColorRamsey κ :=
  Iff.rfl

/-- The colour of `ω.ToType` with index `n`. -/
noncomputable def natColour (n : ℕ) : (ω : Ordinal.{0}).ToType :=
  enum (α := (ω : Ordinal.{0}).ToType) (· < ·)
    ⟨(n : Ordinal), by rw [type_toType]; exact natCast_lt_omega0 n⟩

theorem typein_natColour (n : ℕ) :
    typein (α := (ω : Ordinal.{0}).ToType) (· < ·) (natColour n) = n :=
  typein_enum _ _

/-- Two descriptions of the same two-element finset give the same unordered pair. -/
theorem sym2_eq_of_pair_eq {A : Type} [DecidableEq A] {x y a b : A} (hxy : x ≠ y)
    (h : ({x, y} : Finset A) = {a, b}) : s(a, b) = s(x, y) := by
  have hx : x ∈ ({a, b} : Finset A) := h ▸ by simp
  have hy : y ∈ ({a, b} : Finset A) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- One direction of the bridge between the two styles: the positive `Finset` pair relation
with targets `(κ, 3, 3, …)` gives the positive `Sym2` relation on any type of size `κ`. -/
theorem pairRamseyOn_of_cardinalPartitionRel {A : Type} {κ : Cardinal.{0}} (hA : #A = κ)
    (h : cardinalPartitionRel κ 2 ω (targets κ 3)) : PairRamseyOn A κ := by
  classical
  intro c
  have hpair (s : Finset A) (hs : s.card = 2) :
      ∃ x y : A, x ≠ y ∧ s = {x, y} := Finset.card_eq_two.mp hs
  let col : {s : Finset A // s.card = 2} → (ω : Ordinal.{0}).ToType := fun s =>
    natColour (c s(((hpair s.1 s.2).choose), (hpair s.1 s.2).choose_spec.choose))
  have hcol (x y : A) (hxy : x ≠ y) (hs : ({x, y} : Finset A).card = 2) :
      col ⟨{x, y}, hs⟩ = natColour (c s(x, y)) := by
    have hspec := (hpair {x, y} hs).choose_spec.choose_spec
    exact congrArg (fun q => natColour (c q)) (sym2_eq_of_pair_eq hxy hspec.2)
  have hcard2 (x y : A) (hxy : x ≠ y) : ({x, y} : Finset A).card = 2 :=
    Finset.card_pair hxy
  have hsub (H : Set A) (x y : A) (hx : x ∈ H) (hy : y ∈ H) :
      (↑({x, y} : Finset A) : Set A) ⊆ H := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  obtain ⟨i, H, hH, hhom⟩ := h A hA col
  have hedge (x y : A) (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
      natColour (c s(x, y)) = i := by
    rw [← hcol x y hxy (hcard2 x y hxy)]
    exact hhom _ _ (hsub H x y hx hy)
  have htyp (x y : A) (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
      (c s(x, y) : Ordinal) = typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i := by
    rw [← hedge x y hx hy hxy, typein_natColour]
  by_cases hi : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0
  · refine Or.inl ⟨H, fun x hx y hy hxy => ?_, ?_⟩
    · have := htyp x y hx hy hxy
      rw [hi] at this
      exact_mod_cast this
    · simpa [targets, hi] using hH
  · have h3 : #H = 3 := by simpa [targets, hi] using hH
    obtain ⟨m, hm⟩ : ∃ m : ℕ, typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = m :=
      Ordinal.lt_omega0.mp (typein_lt_self i)
    have hm0 : m ≠ 0 := by rintro rfl; exact hi (by simpa using hm)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    obtain ⟨e⟩ : Nonempty (Fin 3 ≃ H) :=
      Cardinal.eq.mp ((Cardinal.mk_fin 3).trans h3.symm)
    have hmem (k : Fin 3) : (e k : A) ∈ H := (e k).2
    have hne {k l : Fin 3} (hkl : k ≠ l) : (e k : A) ≠ e l := fun h =>
      hkl (e.injective (Subtype.ext h))
    have hval (a b : A) (ha : a ∈ H) (hb : b ∈ H)
        (hab : a ≠ b) : c s(a, b) = n + 1 := by
      have := htyp a b ha hb hab
      rw [hm] at this
      exact_mod_cast this
    have h01 : (e 0 : A) ≠ e 1 := hne (by decide)
    have h02 : (e 0 : A) ≠ e 2 := hne (by decide)
    have h12 : (e 1 : A) ≠ e 2 := hne (by decide)
    exact Or.inr ⟨n, e 0, e 1, e 2, h01, h02, h12, hval _ _ (hmem 0) (hmem 1) h01,
      hval _ _ (hmem 0) (hmem 2) h02, hval _ _ (hmem 1) (hmem 2) h12⟩

/-- From 1168 at `ℵ_{ω+1}`, the `Sym2` pair relation fails at `ℵ_{ω_{ω+1}}`. -/
theorem negative_pairs_1218_of_1168
    (h1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ¬ PairRamseyOn (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.ToType (ℵ_ (ω_ (ω + 1))) :=
  negative_pairs_1218 h1168

/-- From 1168 at `ℵ_{ω+1}`, the `Finset` pair relation
`ℵ_β ↛ (ℵ_β, 3, 3, …)²` fails, `β = ω_{ω+1}`. This is the hypothesis `hPair` of
`corrected_1218_of_restricted_step`. -/
theorem negative_finset_pairs_1218_of_1168
    (h1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets (ℵ_ (ω_ (ω + 1))) 3) := fun h =>
  negative_pairs_1218_of_1168 h1168
    (pairRamseyOn_of_cardinalPartitionRel (Cardinal.mk_ord_toType _) h)

/-- GCH gives the cardinal arithmetic used by `corrected_1218_of_restricted_step`. -/
theorem two_pow_aleph_of_GCH (hGCH : Cardinal.GCH) (o : Ordinal.{0}) :
    (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (o + 1) := by
  rw [hGCH o, Order.succ_eq_add_one]

/-- Under GCH, with 1168 at `ℵ_{ω+1}` supplied, the corrected 1218 relation
`ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` follows from the restricted stepping-down instance of 1167.
Only `hStep` remains open. -/
theorem corrected_1218_of_1168_of_restricted_step (hGCH : Cardinal.GCH)
    (h1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}))
    (hStep : cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
      cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
        (targets (ℵ_ (ω_ (ω + 1))) 3)) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (targets (ℵ_ (ω_ (ω + 1))) 4) :=
  corrected_1218_of_restricted_step (two_pow_aleph_of_GCH hGCH _)
    (negative_finset_pairs_1218_of_1168 h1168) hStep

end Erdos1218.Research
