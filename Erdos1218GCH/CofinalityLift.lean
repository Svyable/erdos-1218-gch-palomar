module

public import Erdos1218GCH.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.NormNum

/-!
# Cofinality lifting for countable pair partition relations

Research branch only. The proof drafts below need a successful Lean build and axiom
audit before being claimed as formal results. They are not part of the existing
Palomar submission. The argument is classical; no priority claim is made.

References:
* Erdős–Hajnal–Rado (1965), https://doi.org/10.1007/BF01886396
* The reduction in https://erdosproblems.ai/wiki/research/erdos_1219/connections
* Existing 1168-under-GCH proof:
  https://github.com/lefttosolve2/open-math-agents/pull/3357

AI-assisted development. No third-party proof code is copied.
-/

@[expose] public section

open Cardinal Ordinal Set Combinatorics

namespace Erdos1218.Research

/-- The countable pair Ramsey property on an arbitrary vertex type. On
the initial ordinal of `κ`, this is the body of the Formal Conjectures
`CardinalCountableColorRamsey κ` definition. -/
def PairRamseyOn (A : Type) (κ : Cardinal.{0}) : Prop :=
  ∀ col : Sym2 A → ℕ,
    (∃ H : Set A,
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → col s(x, y) = 0) ∧ #H = κ) ∨
    (∃ (n : ℕ) (x y z : A),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧ col s(x, z) = n + 1 ∧ col s(y, z) = n + 1)

/-- Pull a colouring back along a map, assigning zero to a collapsed pair.
A full-sized homogeneous set must have a full-sized image. A positive
triangle cannot collapse any of its three edges. -/
theorem pairRamseyOn_of_large_image {A B : Type} {κ θ : Cardinal.{0}}
    (f : A → B) (himage : ∀ H : Set A, #H = κ → #(f '' H) = θ)
    (h : PairRamseyOn A κ) : PairRamseyOn B θ := by
  classical
  intro c
  let d : Sym2 A → ℕ :=
    Sym2.lift ⟨fun x y => if f x = f y then 0 else c s(f x, f y),
      fun x y => by
        change (if f x = f y then 0 else c s(f x, f y)) =
          (if f y = f x then 0 else c s(f y, f x))
        by_cases hxy : f x = f y
        · rw [if_pos hxy, if_pos hxy.symm]
        · rw [if_neg hxy, if_neg (Ne.symm hxy), Sym2.eq_swap]⟩
  have hd (x y : A) :
      d s(x, y) = if f x = f y then 0 else c s(f x, f y) := by
    rfl
  obtain ⟨H, hzero, hH⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩ := h d
  · refine Or.inl ⟨f '' H, ?_, himage H hH⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun he => hne (congrArg f he)
    have hz := hzero x hx y hy hxy
    rwa [hd, if_neg hne] at hz
  · have transfer (a b : A) (hab : d s(a, b) = n + 1) :
        f a ≠ f b ∧ c s(f a, f b) = n + 1 := by
      by_cases he : f a = f b
      · rw [hd, if_pos he] at hab
        omega
      · exact ⟨he, by simpa only [hd, if_neg he] using hab⟩
    obtain ⟨hne1, hc1⟩ := transfer x y h1
    obtain ⟨hne2, hc2⟩ := transfer x z h2
    obtain ⟨hne3, hc3⟩ := transfer y z h3
    exact Or.inr ⟨n, f x, f y, f z, hne1, hne2, hne3, hc1, hc2, hc3⟩

/-- Full-cardinality subsets of an infinite initial ordinal are cofinal. -/
theorem isCofinal_of_full_card {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (H : Set κ.ord.ToType) (hH : #H = κ) : IsCofinal H := by
  intro a
  by_contra hn
  have hsub : H ⊆ Iic a := by
    intro x hx
    exact (lt_of_not_ge (fun hax => hn ⟨x, hx, hax⟩)).le
  have hsmall : #(Iic a : Set κ.ord.ToType) < κ := by
    have h := Cardinal.mk_Iic_lt a
      (by rw [Cardinal.mk_ord_toType, type_toType])
      (by rwa [Cardinal.mk_ord_toType])
    simpa only [Cardinal.mk_ord_toType] using h
  have hlarge := Cardinal.mk_le_mk_of_subset hsub
  rw [hH] at hlarge
  exact (not_lt_of_ge hlarge) hsmall

/-- A chosen cofinal set of minimum cardinality provides a map that sends
every full-cardinality subset onto a subset of size equal to cofinality. -/
theorem exists_large_image_map (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ f : κ.ord.ToType → κ.ord.cof.ord.ToType,
      ∀ H : Set κ.ord.ToType, #H = κ → #(f '' H) = κ.ord.cof := by
  classical
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hSc
  let p : κ.ord.ToType → S := fun x =>
    ⟨(hS x).choose, (hS x).choose_spec.1⟩
  have hp (x : κ.ord.ToType) : x ≤ (p x).val := (hS x).choose_spec.2
  have hEq : #S = #(κ.ord.cof.ord.ToType) := by
    rw [Cardinal.mk_ord_toType, hSc]
  let e : S ≃ κ.ord.cof.ord.ToType := (Cardinal.eq.mp hEq).some
  refine ⟨e ∘ p, ?_⟩
  intro H hH
  have hHC := isCofinal_of_full_card hκ H hH
  have hC : IsCofinal ((Subtype.val : S → κ.ord.ToType) '' (p '' H)) := by
    intro a
    obtain ⟨x, hx, hax⟩ := hHC a
    exact ⟨(p x).val, ⟨p x, ⟨x, hx, rfl⟩, rfl⟩, hax.trans (hp x)⟩
  have hlow := Order.cof_le hC
  rw [Cardinal.mk_image_eq Subtype.val_injective, Ordinal.cof_toType] at hlow
  have hcard : #(p '' H) = κ.ord.cof :=
    le_antisymm ((Cardinal.mk_set_le _).trans_eq hSc) hlow
  have him : (e ∘ p) '' H = e '' (p '' H) := (Set.image_image e p H).symm
  rw [him, Cardinal.mk_image_eq e.injective]
  exact hcard

/-- Negative pair relations with a full-sized zero target lift from
cofinality to the cardinal itself. This is the contrapositive of the
positive transfer along the cofinal map. -/
theorem negative_pairs_of_cofinality (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (h : ¬ PairRamseyOn κ.ord.cof.ord.ToType κ.ord.cof) :
    ¬ PairRamseyOn κ.ord.ToType κ := by
  obtain ⟨f, hf⟩ := exists_large_image_map κ hκ
  intro hpos
  exact h (pairRamseyOn_of_large_image f hf hpos)

/-- The particular cofinality occurring in Problem 1218. The hypothesis
is the pair Ramsey statement from 1168, negated; no GCH proof is assumed
to be imported into this module. -/
theorem negative_pairs_1218
    (h : ¬ PairRamseyOn (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType (ℵ_ (ω + 1))) :
    ¬ PairRamseyOn (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.ToType
      (ℵ_ (ω_ (ω + 1))) := by
  apply negative_pairs_of_cofinality _ (aleph0_le_aleph _)
  have hc : (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.cof = ℵ_ (ω + 1) := by
    rw [ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_add_one]
  rwa [hc]

/-- The precise conditional last step for 1218. The hypotheses explicitly
separate the negative pair relation and the still-open restricted instance
of 1167 from the arithmetic and target normalization. -/
theorem corrected_1218_of_restricted_step
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1)) = ℵ_ (ω_ (ω + 1) + 1))
    (hPair : ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
      (targets (ℵ_ (ω_ (ω + 1))) 3))
    (hStep : cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
      cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
        (targets (ℵ_ (ω_ (ω + 1))) 3)) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  intro h
  apply hPair
  apply hStep
  have htargets : (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) =
      targets (ℵ_ (ω_ (ω + 1))) 4 := by
    funext i
    unfold targets
    split_ifs
    · exact Cardinal.add_one_of_aleph0_le (aleph0_le_aleph _)
    · norm_num
  rwa [hpow, htargets]


end Erdos1218.Research
