module

public import Erdos1218GCH.GCHGlue
public import Erdos1218GCH.EHR1168

/-!
# Erdős 1218 pair relation under GCH

Combines the cofinality lift (`Erdos1218.GCHGlue`) with our own proof of Erdős 1168 under
GCH (`Erdos1218.EHR1168`, after Erdős–Hajnal–Rado 1965, with credit to Ian Qvist for the
idea of formalising it; see that file's header).

The pair relation `ℵ_{ω_{ω+1}} ↛ (ℵ_{ω_{ω+1}}, 3, 3, …)²` is proved outright under GCH.
The corrected triple relation still needs the restricted stepping-down instance of 1167,
which is open and appears here only as the hypothesis `hStep`.
-/

open Cardinal Ordinal Combinatorics

@[expose] public section

namespace Erdos1218.Research

/-- **Under GCH**, `ℵ_β ↛ (ℵ_β, 3, 3, …)²` with `β = ω_{ω+1}`, for `Sym2` colourings. -/
theorem negative_pairs_1218_of_GCH (hGCH : Cardinal.GCH) :
    ¬ PairRamseyOn (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.ToType (ℵ_ (ω_ (ω + 1))) :=
  negative_pairs_1218_of_1168 (EHR.not_cardinalCountableColorRamsey_of_GCH hGCH)

/-- **Under GCH**, the same relation in the `Finset` form used by `cardinalPartitionRel`. -/
theorem negative_finset_pairs_1218_of_GCH (hGCH : Cardinal.GCH) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets (ℵ_ (ω_ (ω + 1))) 3) :=
  negative_finset_pairs_1218_of_1168 (EHR.not_cardinalCountableColorRamsey_of_GCH hGCH)

/-- **Under GCH**, the corrected 1218 relation `ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` follows from the
restricted stepping-down instance of 1167, which remains open. -/
theorem corrected_1218_of_GCH_of_restricted_step (hGCH : Cardinal.GCH)
    (hStep : cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
      cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
        (targets (ℵ_ (ω_ (ω + 1))) 3)) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (targets (ℵ_ (ω_ (ω + 1))) 4) :=
  corrected_1218_of_1168_of_restricted_step hGCH
    (EHR.not_cardinalCountableColorRamsey_of_GCH hGCH) hStep

end Erdos1218.Research
