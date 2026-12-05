module

public import Mathlib.Order.Basic
public import Mathlib.Order.Lattice

/-!
# Lexicographic stepping-up from pairs to triples: the positive colours

Toward the restricted stepping-down step of Erdős 1167 used in `corrected_1218`
(`hStep`), we formalise the half of the Erdős–Hajnal–Rado stepping-up construction that does
work.

Order `ι → Bool` lexicographically. For `f ≠ g` let `δ f g` be the first coordinate where they
differ. Given a symmetric pair colouring `c` of `ι`, colour an increasing triple `f < g < h` by
`(c (δ f g) (δ g h), δ f g < δ g h)`.

`no_four_of_no_triangle` proves that if colour `n` of `c` has no triangle, then no four
increasing functions are homogeneous in colour `(n, t)`, for either direction `t`.

What this does *not* give is the colour-0 half (no homogeneous set of size `κ` in the colour
of `(0, t)`). `research/HSTEP-ANALYSIS.md` shows that this half fails for the colouring that
the cofinality lift produces, so `hStep` needs a different construction.
-/

@[expose] public section

namespace Erdos1218.SteppingUp

variable {ι : Type*} [LinearOrder ι]

/-- `i` is the first coordinate where `f` and `g` differ. -/
def IsSplit (f g : ι → Bool) (i : ι) : Prop := (∀ j < i, f j = g j) ∧ f i ≠ g i

/-- Strict lexicographic order on `ι → Bool`. -/
def LexLt (f g : ι → Bool) : Prop := ∃ i, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true

theorem IsSplit.symm {f g : ι → Bool} {i : ι} (h : IsSplit f g i) : IsSplit g f i :=
  ⟨fun j hj => (h.1 j hj).symm, fun e => h.2 e.symm⟩

theorem IsSplit.unique {f g : ι → Bool} {i i' : ι} (h : IsSplit f g i) (h' : IsSplit f g i') :
    i = i' := by
  rcases lt_trichotomy i i' with hl | rfl | hl
  · exact absurd (h'.1 i hl) h.2
  · rfl
  · exact absurd (h.1 i' hl) h'.2

/-- The comparison facts for `f < g < h`: the two splits differ, and the split of `f, h` is
the smaller of them. -/
theorem split_trans {f g h : ι → Bool} {i₁ i₂ : ι}
    (h₁ : (∀ j < i₁, f j = g j) ∧ f i₁ = false ∧ g i₁ = true)
    (h₂ : (∀ j < i₂, g j = h j) ∧ g i₂ = false ∧ h i₂ = true) :
    i₁ ≠ i₂ ∧ IsSplit f h (min i₁ i₂) := by
  have hne : i₁ ≠ i₂ := by
    rintro rfl
    rw [h₁.2.2] at h₂
    exact Bool.noConfusion h₂.2.1
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [min_eq_left hl.le]
    refine ⟨fun j hj => (h₁.1 j hj).trans (h₂.1 j (hj.trans hl)), ?_⟩
    rw [h₁.2.1, ← h₂.1 i₁ hl, h₁.2.2]
    decide
  · rw [min_eq_right hl.le]
    refine ⟨fun j hj => (h₁.1 j (hj.trans hl)).trans (h₂.1 j hj), ?_⟩
    rw [h₁.1 i₂ hl, h₂.2.1, h₂.2.2]
    decide

variable (δ : (ι → Bool) → (ι → Bool) → ι)

/-- `δ` returns the first coordinate where two functions differ. -/
def IsDelta : Prop := ∀ f g i, IsSplit f g i → δ f g = i

/-- The stepped-up colour of an increasing triple. -/
def stepCol (c : ι → ι → ℕ) (f g h : ι → Bool) : ℕ × Prop :=
  (c (δ f g) (δ g h), δ f g < δ g h)

theorem delta_of_lexLt {δ} (hδ : IsDelta δ) {f g : ι → Bool} (hfg : LexLt f g) :
    ∃ i, δ f g = i ∧ (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true := by
  obtain ⟨i, hi⟩ := hfg
  refine ⟨i, hδ f g i ⟨hi.1, ?_⟩, hi⟩
  rw [hi.2.1, hi.2.2]
  decide

/-- For `f < g < h`, the splits differ and `δ f h = min (δ f g) (δ g h)`. -/
theorem delta_trans {δ} (hδ : IsDelta δ) {f g h : ι → Bool} (hfg : LexLt f g)
    (hgh : LexLt g h) : δ f g ≠ δ g h ∧ δ f h = min (δ f g) (δ g h) := by
  obtain ⟨i₁, e₁, h₁⟩ := delta_of_lexLt hδ hfg
  obtain ⟨i₂, e₂, h₂⟩ := delta_of_lexLt hδ hgh
  obtain ⟨hne, hs⟩ := split_trans h₁ h₂
  rw [e₁, e₂]
  exact ⟨hne, hδ f h _ hs⟩

/-- **Stepping up kills 4-sets in the positive colours.** If colour `n` of the symmetric pair
colouring `c` has no triangle, then no four lexicographically increasing functions have all
four triples of the same stepped-up colour `(n, t)`. -/
theorem no_four_of_no_triangle {δ} (hδ : IsDelta δ) (c : ι → ι → ℕ) (hc : ∀ x y, c x y = c y x)
    (n : ℕ) (htri : ∀ x y z, x < y → y < z → c x y = n → c y z = n → c x z = n → False)
    {a b d e : ι → Bool} (hab : LexLt a b) (hbd : LexLt b d) (hde : LexLt d e) (t : Prop)
    (habd : c (δ a b) (δ b d) = n ∧ (δ a b < δ b d ↔ t))
    (habe : c (δ a b) (δ b e) = n ∧ (δ a b < δ b e ↔ t))
    (hade : c (δ a d) (δ d e) = n ∧ (δ a d < δ d e ↔ t))
    (hbde : c (δ b d) (δ d e) = n ∧ (δ b d < δ d e ↔ t)) : False := by
  obtain ⟨n12, ad⟩ := delta_trans hδ hab hbd
  obtain ⟨n23, be⟩ := delta_trans hδ hbd hde
  by_cases ht : t
  · have h12 : δ a b < δ b d := habd.2.mpr ht
    have h23 : δ b d < δ d e := hbde.2.mpr ht
    rw [ad, min_eq_left h12.le] at hade
    exact htri _ _ _ h12 h23 habd.1 hbde.1 hade.1
  · have h21 : δ b d < δ a b := lt_of_le_of_ne (not_lt.mp (mt habd.2.mp ht)) n12.symm
    have h32 : δ d e < δ b d := lt_of_le_of_ne (not_lt.mp (mt hbde.2.mp ht)) n23.symm
    rw [be, min_eq_right h32.le] at habe
    exact htri _ _ _ h32 h21 (by rw [hc]; exact hbde.1) (by rw [hc]; exact habd.1)
      (by rw [hc]; exact habe.1)

end Erdos1218.SteppingUp
