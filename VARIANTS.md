# Erdős 1218 — all question varietals, inventoried 2026-12-13

Formal Conjectures `1218.lean` has exactly two research declarations.
Everything else below is our lane decomposition. Labels are exact:
**proved** = Lean, zero sorry, standard axioms; **conditional** = proved
from the named hypothesis; **open** = no proof known to us.

| # | Lane / variant | Statement | Status | Where |
|---|---|---|---|---|
| 1 | FC main `erdos_1218` | GCH → ℵ_{β+1} ↛ (ℵ_β,4,4,…)³, β=ω_{ω+1} | **open** | FC; `AllVariants.MainStatement` |
| 2 | FC `variants.same_first_target` (Komjáth) | ℵ_{β+1} ↛ (ℵ_{β+1},4,4,…)³ in ZFC | **proved, registered** PALOMAR-2026-12-05-000069 | erdos-1218-palomar `erdos_1218_komjath_variant` |
| 3 | Non-strong-limit corrected | ℵ_β not strong limit → ℵ_{β+1} ↛ (ℵ_β,4,…)³ | **proved** (in registered package scope) | erdos-1218-palomar `erdos_1218_of_not_isStrongLimit` |
| 4 | General lex colouring | λ≤2^μ, μ<κ₀ → λ ↛ (κ₀,4,…)³ | **proved** | erdos-1218-palomar `not_cardinalPartitionRel_of_le_two_pow` |
| 5 | Successor of singular | cf κ≤μ<κ, κ≤2^μ → κ⁺ ↛ (κ,4,…)³ | **proved** | erdos-1218-palomar `not_cardinalPartitionRel_succ_of_cof_le` |
| 6 | Pairs under GCH | GCH → ℵ_β ↛ (ℵ_β,3,3,…)² | **proved** (this repo, unsubmitted) | `variants.pairs_under_GCH` |
| 7 | Small cofinality triples | GCH, o limit, cf ℵ_o≤ℵ₁ → ℵ_{o+1} ↛ (ℵ_o,4,…)³ | **proved** (this repo, unsubmitted) | `variants.small_cofinality_under_GCH` |
| 8 | Instances o=ω, o=ω₁ | as above | **proved** | `variants.aleph_omega[_one]_under_GCH` |
| 9 | Restricted 1167 step | step ⇒ main; main ⇒ step (under GCH) | **conditional equivalence proved** | `AllVariants.mainStatement_iff_restrictedStep` |
| 10 | Monotone weakenings | raise first target in lanes 6–7 | **proved** | `AllVariants.*_mono` |
| 11 | Block/shift lift e→c, prefix_card_le, hzeros transcript | 1168 colouring lift at strong limit; transcript tree ≤2^ρ; zero-clique from hzeros hypothesis | **proved / conditional on hzeros** | erdos-1218-palomar main: prefix_card_le landed PR #13 (b703f04), block/shift PR #15; hzeros characterized in Hzeros.lean |
| 12 | Strong-limit / GCH core, o=ω_{ω+1} | cf ℵ_β=ℵ_{ω+1}>ℵ₁ escapes lane 7 | **open — the residual** | equivalent to lane 9 step |

## Residual, exactly

One implication: the restricted stepping-down instance of Erdős 1167 at
β=ω_{ω+1} (`AllVariants.RestrictedStep`), equivalent under GCH to the FC
main statement. Every other FC declaration and every lane we have split
off is Lean-proved. No Palomar submission or upstream PR is made by this
inventory; the GCH package in this repo remains Sven's click.
