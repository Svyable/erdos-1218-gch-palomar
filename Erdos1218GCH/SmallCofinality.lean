module

public import Erdos1218GCH.GCH1218
public import Erdos1218GCH.SteppingUp
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The triple relation of Erdős 1218 at small cofinality, and what `hStep` really is

Research branch only; no Palomar submission and no priority claim.

Two things are proved here, with standard axioms only.

1. `restricted_step_iff_corrected_1218`: under GCH the hypothesis `hStep` of
   `corrected_1218_of_GCH_of_restricted_step` is *equivalent* to the corrected 1218 relation
   itself. Its conclusion `ℵ_β → (ℵ_β, 3, 3, …)²` is false under GCH
   (`negative_finset_pairs_1218_of_GCH`), so `hStep` just says that its premise fails, and its
   premise is the positive 1218 relation. The step reduces nothing: proving `hStep` *is*
   solving Erdős 1218.

2. `not_rel_of_fibres` and its corollaries: the Erdős–Hajnal–Rado lexicographic stepping-up
   works for the colour-`0` target when every colour-`0` pair of the pair colouring lies in
   one fibre of a map into `ℕ → Bool` with small fibres. This gives, in ZFC,
   `2 ^ κ ↛ (κ, 4, 4, …)³` for every strong limit `κ` with `cf κ ≤ 2 ^ ℵ₀`
   (`not_rel_of_isStrongLimit_of_cof_le`), and under GCH the 1218-type relation
   `ℵ_{o+1} ↛ (ℵ_o, 4, 4, …)³` for every limit `o` with `cf ℵ_o ≤ ℵ₁`, for instance
   `o = ω` and `o = ω₁` (`gch_not_rel_succ_of_cof_le_aleph_one`). For `o = ω_{ω+1}` the
   cofinality is `ℵ_{ω+1} > ℵ₁`; that is exactly the open case. These small-cofinality cases
   are classical (Erdős–Hajnal–Rado 1965); the formal proofs are ours.

The colouring: order `ι → Bool` lexicographically, let `dl f g` be the first coordinate where
`f, g` differ, and fix `π : ι → (ℕ → Bool)`. A triple `f < g < h` with `d₁ = dl f g`,
`d₂ = dl g h` gets colour `0` if `π d₁ = π d₂`, and otherwise colour
`2 * dl (π d₁) (π d₂) + [d₁ < d₂] + 1`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Cardinal Ordinal Set Combinatorics

namespace Erdos1218.Small

open Erdos1218.SteppingUp Erdos1218.Research

section Delta

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]

open scoped Classical in
/-- The first coordinate where `f` and `g` differ (an arbitrary point if `f = g`). -/
noncomputable def dl (f g : ι → Bool) : ι :=
  if h : ∃ i, f i ≠ g i then wellFounded_lt.min {i | f i ≠ g i} h else Classical.arbitrary ι

theorem isSplit_dl {f g : ι → Bool} (hfg : f ≠ g) : IsSplit f g (dl f g) := by
  classical
  have h : ∃ i, f i ≠ g i := by
    by_contra hn
    push Not at hn
    exact hfg (funext hn)
  unfold dl
  rw [dif_pos h]
  refine ⟨fun j hj => ?_, wellFounded_lt.min_mem {i | f i ≠ g i} h⟩
  by_contra hne
  exact (wellFounded_lt.not_lt_min {i | f i ≠ g i} hne) hj

theorem isDelta_dl : IsDelta (dl (ι := ι)) := by
  intro f g i hs
  have hfg : f ≠ g := fun e => hs.2 (e ▸ rfl)
  exact (isSplit_dl hfg).unique hs

theorem dl_comm (f g : ι → Bool) : dl f g = dl g f := by
  by_cases hfg : f = g
  · rw [hfg]
  · exact isDelta_dl g f _ (isSplit_dl hfg).symm |>.symm

end Delta

section Colouring

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (π : ι → ℕ → Bool)

open scoped Classical in
/-- The pair colouring of `ι` behind the construction: `0` inside a fibre of `π`, and
`1 + (first difference of the two labels)` across fibres. -/
noncomputable def pc (u v : ι) : ℕ := if π u = π v then 0 else dl (π u) (π v) + 1

theorem pc_comm (u v : ι) : pc π u v = pc π v u := by
  unfold pc
  by_cases h : π u = π v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), dl_comm]

/-- Every positive colour of `pc` is triangle-free: three labels cannot pairwise differ at the
same coordinate of `ℕ → Bool`. -/
theorem pc_no_triangle (k : ℕ) (x y z : ι) (hxy : pc π x y = k + 1) (hyz : pc π y z = k + 1)
    (hxz : pc π x z = k + 1) : False := by
  have key : ∀ u v, pc π u v = k + 1 → π u k ≠ π v k := by
    intro u v huv
    unfold pc at huv
    split_ifs at huv with h
    have hk : dl (π u) (π v) = k := by omega
    have := (isSplit_dl h).2
    rwa [hk] at this
  have h1 := key x y hxy
  have h2 := key y z hyz
  have h3 := key x z hxz
  revert h1 h2 h3
  cases π x k <;> cases π y k <;> cases π z k <;> simp

open scoped Classical in
/-- The code of an increasing triple `f < g < h`. -/
noncomputable def code (f g h : ι → Bool) : ℕ :=
  if π (dl f g) = π (dl g h) then 0
  else 2 * dl (π (dl f g)) (π (dl g h)) + (if dl f g < dl g h then 1 else 0) + 1

theorem decode {f g h : ι → Bool} {m : ℕ} (hc : code π f g h = m) (hm : m ≠ 0) :
    pc π (dl f g) (dl g h) = (m - 1) / 2 + 1 ∧ (dl f g < dl g h ↔ (m - 1) % 2 = 1) := by
  unfold code at hc
  unfold pc
  split_ifs at hc ⊢ with h1 h2
  · omega
  · exact ⟨by omega, iff_of_true h2 (by omega)⟩
  · exact ⟨by omega, iff_of_false h2 (by omega)⟩

/-- The colouring of 3-sets of `Lex (ι → Bool)`. -/
noncomputable def col (s : {s : Finset (Lex (ι → Bool)) // s.card = 3}) :
    (ω : Ordinal.{0}).ToType :=
  natColour (code π (ofLex (s.1.orderEmbOfFin s.2 0)) (ofLex (s.1.orderEmbOfFin s.2 1))
    (ofLex (s.1.orderEmbOfFin s.2 2)))

theorem card_three {a b c : Lex (ι → Bool)} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Lex (ι → Bool))).card = 3 :=
  Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩

theorem col_eq {a b c : Lex (ι → Bool)} (hab : a < b) (hbc : b < c) :
    col π ⟨{a, b, c}, card_three hab hbc⟩ = natColour (code π (ofLex a) (ofLex b) (ofLex c)) := by
  have hmono : StrictMono (![a, b, c] : Fin 3 → Lex (ι → Bool)) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact hab
    · exact hbc
  have hmem : ∀ x, (![a, b, c] : Fin 3 → Lex (ι → Bool)) x ∈ ({a, b, c} : Finset _) := by
    intro x
    fin_cases x <;> simp
  have hu := Finset.orderEmbOfFin_unique (card_three hab hbc) hmem hmono
  unfold col
  simp only [← hu]
  rfl

theorem lexLt_of_lt {a b : Lex (ι → Bool)} (h : a < b) : LexLt (ofLex a) (ofLex b) := by
  obtain ⟨i, hi, hlt⟩ := h
  have hlt' : ofLex a i < ofLex b i := hlt
  refine ⟨i, hi, ?_, ?_⟩ <;> revert hlt' <;> cases ofLex a i <;> cases ofLex b i <;> decide

/-- **Stepping-up with small fibres.** If every fibre `F` of `π : ι → (ℕ → Bool)` has
`2 ^ #F < κ₀`, then `2 ^ #ι ↛ (κ₀, 4, 4, …)³`. -/
theorem not_rel_of_fibres {κ₀ : Cardinal.{0}} (hκ₀ : ℵ₀ ≤ κ₀)
    (hfib : ∀ b, (2 : Cardinal.{0}) ^ #(π ⁻¹' {b}) < κ₀) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ #ι) 3 ω (targets κ₀ 4) := by
  intro hrel
  have hA : #(Lex (ι → Bool)) = (2 : Cardinal.{0}) ^ #ι := by
    rw [show #(Lex (ι → Bool)) = #(ι → Bool) from Cardinal.mk_congr toLex.symm]
    simp
  obtain ⟨i, H, hH, hhom⟩ := hrel _ hA (col π)
  -- the code of every increasing triple in `H` equals `typein i`
  have hti : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i < ω := by
    simpa using typein_lt_type (α := (ω : Ordinal.{0}).ToType) (· < ·) i
  obtain ⟨m, hm⟩ := lt_omega0.1 hti
  have hcode : ∀ a b c, a ∈ H → b ∈ H → c ∈ H → (hab : a < b) → (hbc : b < c) →
      code π (ofLex a) (ofLex b) (ofLex c) = m := by
    intro a b c ha hb hc hab hbc
    have h := hhom _ (card_three hab hbc) (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    rw [col_eq π hab hbc] at h
    have := typein_natColour (code π (ofLex a) (ofLex b) (ofLex c))
    rw [h, hm] at this
    exact_mod_cast this.symm
  by_cases hm0 : m = 0
  · -- colour `0`: all splitting coordinates of `H` lie in one fibre of `π`
    subst hm0
    have hHk : #H = κ₀ := by
      rw [hH]
      simp [targets, hm]
    set P : Lex (ι → Bool) → Lex (ι → Bool) → ℕ → Bool :=
      fun x y => π (dl (ofLex x) (ofLex y)) with hP
    have P_comm : ∀ x y, P x y = P y x := fun x y => by simp only [hP, dl_comm]
    have E : ∀ a b c, a ∈ H → b ∈ H → c ∈ H → a < b → b < c →
        P a b = P b c ∧ P a b = P a c := by
      intro a b c ha hb hc hab hbc
      have h0 := hcode a b c ha hb hc hab hbc
      unfold code at h0
      split_ifs at h0 with h1
      · obtain ⟨-, hmin⟩ := delta_trans isDelta_dl (lexLt_of_lt hab) (lexLt_of_lt hbc)
        refine ⟨h1, ?_⟩
        simp only [hP, hmin]
        rcases le_total (dl (ofLex a) (ofLex b)) (dl (ofLex b) (ofLex c)) with hl | hl
        · rw [min_eq_left hl]
        · rw [min_eq_right hl, h1]
    have key : ∀ u v w, u ∈ H → v ∈ H → w ∈ H → u ≠ v → u ≠ w → v ≠ w → P u v = P u w := by
      intro u v w hu hv hw huv huw hvw
      rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
        rcases lt_or_gt_of_ne hvw with h3 | h3
      · exact (E u v w hu hv hw h1 h3).2
      · exact (E u w v hu hw hv h2 h3).2.symm
      · exact absurd (h3.trans h2) (lt_asymm h1)
      · obtain ⟨e1, -⟩ := E w u v hw hu hv h2 h1
        rw [P_comm u w, e1]
      · obtain ⟨e1, -⟩ := E v u w hv hu hw h1 h2
        rw [P_comm u v, e1]
      · exact absurd (h1.trans h2) (lt_asymm h3)
      · obtain ⟨e1, e2⟩ := E v w u hv hw hu h3 h2
        rw [P_comm u v, P_comm u w, ← e2, e1]
      · obtain ⟨e1, e2⟩ := E w v u hw hv hu h3 h1
        rw [P_comm u v, P_comm u w, ← e1, e2]
    have h2H : 1 < #H := by
      rw [hHk]
      exact lt_of_lt_of_le (by exact_mod_cast one_lt_aleph0) hκ₀
    obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hxy₀⟩ := (one_lt_iff_nontrivial.1 h2H).exists_pair_ne
    have hxy₀' : x₀ ≠ y₀ := fun e => hxy₀ (Subtype.ext e)
    set b := P x₀ y₀ with hb
    have const : ∀ x y, x ∈ H → y ∈ H → x ≠ y → P x y = b := by
      intro x y hx hy hxy
      by_cases hxx : x = x₀
      · subst hxx
        by_cases hyy : y = y₀
        · rw [hyy]
        · exact key x y y₀ hx hy hy₀ hxy hxy₀' hyy
      · have s1 : P x y = P x x₀ := by
          by_cases hyx : y = x₀
          · rw [hyx]
          · exact key x y x₀ hx hy hx₀ hxy hxx hyx
        have s2 : P x₀ x = P x₀ y₀ := by
          by_cases hxy' : x = y₀
          · rw [hxy']
          · exact key x₀ x y₀ hx₀ hx hy₀ (Ne.symm hxx) hxy₀' hxy'
        rw [s1, P_comm, s2]
    -- `H` injects into `π ⁻¹' {b} → Bool`
    let F : H → (π ⁻¹' {b} → Bool) := fun h j => ofLex h.1 j.1
    have hF : Function.Injective F := by
      intro h h' e
      by_contra hne
      have hne' : h.1 ≠ h'.1 := fun e' => hne (Subtype.ext e')
      have hne'' : ofLex h.1 ≠ ofLex h'.1 := fun e' => hne' (by simpa using congrArg toLex e')
      have hmem : dl (ofLex h.1) (ofLex h'.1) ∈ π ⁻¹' {b} :=
        const h.1 h'.1 h.2 h'.2 hne'
      exact (isSplit_dl hne'').2 (congrFun e ⟨_, hmem⟩)
    have hle : #H ≤ (2 : Cardinal.{0}) ^ #(π ⁻¹' {b}) := by
      have := Cardinal.mk_le_of_injective hF
      simpa using this
    exact absurd (hHk ▸ hle) (not_le.2 (hfib b))
  · -- a positive colour: the target is `4`, and stepping-up forbids homogeneous 4-sets
    have hH4 : #H = (4 : ℕ) := by
      rw [hH]
      simp [targets, hm, hm0]
    obtain ⟨t, ht, htc⟩ := mk_set_eq_nat_iff_finset.1 hH4
    set e := t.orderEmbOfFin htc
    have he : ∀ j, e j ∈ H := fun j => ht ▸ Finset.mem_coe.2 (t.orderEmbOfFin_mem htc j)
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have D : ∀ a b c, a ∈ H → b ∈ H → c ∈ H → (hab : a < b) → (hbc : b < c) →
        pc π (dl (ofLex a) (ofLex b)) (dl (ofLex b) (ofLex c)) = (m - 1) / 2 + 1 ∧
        (dl (ofLex a) (ofLex b) < dl (ofLex b) (ofLex c) ↔ (m - 1) % 2 = 1) :=
      fun a b c ha hb hc hab hbc => decode π (hcode a b c ha hb hc hab hbc) hm0
    exact no_four_of_no_triangle isDelta_dl (pc π) (pc_comm π) ((m - 1) / 2 + 1)
      (fun x y z _ _ hxy hyz hxz => pc_no_triangle π _ x y z hxy hyz hxz)
      (lexLt_of_lt h01) (lexLt_of_lt h12) (lexLt_of_lt h23) ((m - 1) % 2 = 1)
      (D _ _ _ (he 0) (he 1) (he 2) h01 h12)
      (D _ _ _ (he 0) (he 1) (he 3) h01 (h12.trans h23))
      (D _ _ _ (he 0) (he 2) (he 3) (h01.trans h12) h23)
      (D _ _ _ (he 1) (he 2) (he 3) h12 h23)

end Colouring

/-- **ZFC.** If `κ` is a strong limit with `cf κ ≤ 2 ^ ℵ₀`, then `2 ^ κ ↛ (κ, 4, 4, …)³`. -/
theorem not_rel_of_isStrongLimit_of_cof_le {κ : Cardinal.{0}} (hκ : κ.IsStrongLimit)
    (hcf : κ.ord.cof ≤ 2 ^ ℵ₀) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ κ) 3 ω (targets κ 4) := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hκ.aleph0_le
  have : Nonempty κ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact hκ.ne_zero
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hSc
  let p : κ.ord.ToType → S := fun x => ⟨(hS x).choose, (hS x).choose_spec.1⟩
  have hp (x : κ.ord.ToType) : x ≤ (p x).val := (hS x).choose_spec.2
  have hSle : #S ≤ #(ℕ → Bool) := by
    rw [hSc]
    simpa using hcf
  obtain ⟨j⟩ := (le_def _ _).1 hSle
  let π : κ.ord.ToType → ℕ → Bool := fun x => j (p x)
  have hfib : ∀ b, (2 : Cardinal.{0}) ^ #(π ⁻¹' {b}) < κ := by
    intro b
    refine hκ.isStrongPrelimit ?_
    by_cases hb : ∃ x, π x = b
    · obtain ⟨x₀, hx₀⟩ := hb
      have hsub : π ⁻¹' {b} ⊆ Iic (p x₀).val := by
        intro x hx
        have hx' : j (p x) = j (p x₀) := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
          exact hx.trans hx₀.symm
        rw [Set.mem_Iic, ← j.injective hx']
        exact hp x
      refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
      have h := Cardinal.mk_Iic_lt (p x₀).val
        (by rw [Cardinal.mk_ord_toType, type_toType])
        (by rwa [Cardinal.mk_ord_toType])
      simpa only [Cardinal.mk_ord_toType] using h
    · push Not at hb
      have : π ⁻¹' {b} = ∅ := by
        ext x
        simp [hb x]
      rw [this, Cardinal.mk_eq_zero]
      exact lt_of_lt_of_le aleph0_pos hκ0
  have h := not_rel_of_fibres π hκ0 hfib
  rwa [Cardinal.mk_ord_toType] at h

/-- Under GCH, `ℶ_o = ℵ_o` for every ordinal `o`. -/
theorem beth_eq_aleph_of_GCH (hGCH : Cardinal.GCH) (o : Ordinal.{0}) : ℶ_ o = ℵ_ o := by
  induction o using Ordinal.limitRecOn with
  | zero => rw [beth_zero, aleph_zero]
  | add_one o ih => rw [beth_add_one, ih, hGCH o, Order.succ_eq_add_one]
  | limit o ho ih =>
    rw [beth_limit ho, aleph_limit ho]
    exact iSup_congr fun a => ih a.1 a.2

/-- **Under GCH**, `ℵ_{o+1} ↛ (ℵ_o, 4, 4, …)³` for every limit `o` with `cf ℵ_o ≤ ℵ₁`.
The open Erdős 1218 is the case `o = ω_{ω+1}`, where `cf ℵ_o = ℵ_{ω+1} > ℵ₁`. -/
theorem gch_not_rel_succ_of_cof_le_aleph_one (hGCH : Cardinal.GCH) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) (hcf : (ℵ_ o).ord.cof ≤ ℵ₁) :
    ¬ cardinalPartitionRel (ℵ_ (o + 1)) 3 ω (targets (ℵ_ o) 4) := by
  have hsl : (ℵ_ o).IsStrongLimit := by
    rw [← beth_eq_aleph_of_GCH hGCH o]
    exact isStrongLimit_beth.2 ho.isSuccPrelimit
  have h1 : (ℵ₁ : Cardinal.{0}) = 2 ^ ℵ₀ := by
    have := hGCH 0
    rw [aleph_zero, Order.succ_eq_add_one, zero_add] at this
    exact this.symm
  have h := not_rel_of_isStrongLimit_of_cof_le hsl (hcf.trans h1.le)
  rwa [two_pow_aleph_of_GCH hGCH] at h

/-- **Under GCH**, `ℵ_{ω+1} ↛ (ℵ_ω, 4, 4, …)³`: the cofinality-`ω` analogue of Erdős 1218. -/
theorem gch_not_rel_aleph_omega_succ (hGCH : Cardinal.GCH) :
    ¬ cardinalPartitionRel (ℵ_ (ω + 1)) 3 ω (targets (ℵ_ ω) 4) := by
  refine gch_not_rel_succ_of_cof_le_aleph_one hGCH Ordinal.isSuccLimit_omega0 ?_
  rw [ord_aleph, cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  exact aleph0_le_aleph 1

/-- **Under GCH**, `hStep` is equivalent to the corrected Erdős 1218 relation. -/
theorem restricted_step_iff_corrected_1218 (hGCH : Cardinal.GCH) :
    (cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
      cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
        (targets (ℵ_ (ω_ (ω + 1))) 3)) ↔
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  refine ⟨corrected_1218_of_GCH_of_restricted_step hGCH, fun h hprem => ?_⟩
  exfalso
  apply h
  have htargets : (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) =
      targets (ℵ_ (ω_ (ω + 1))) 4 := by
    funext i
    unfold targets
    split_ifs
    · exact Cardinal.add_one_of_aleph0_le (aleph0_le_aleph _)
    · norm_num
  rwa [two_pow_aleph_of_GCH hGCH, htargets] at hprem

end Erdos1218.Small
