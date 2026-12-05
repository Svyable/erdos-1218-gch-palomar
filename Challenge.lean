module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Erdős Problem 1218 under GCH: what is proved below the open case

This is the surface a reader should audit. It imports only Mathlib.

[erdosproblems.com/1218](https://www.erdosproblems.com/1218) asks, assuming GCH and writing
`β = ω_{ω+1}`, whether
$$\aleph_{\beta+1} \not\to (\aleph_\beta, 4, 4, \ldots)^3$$
with countably many colours. That question is **not** settled here. This file states four
results under GCH:

1. `erdos_1218.variants.pairs_under_GCH`: the pair relation
   $\aleph_\beta \not\to (\aleph_\beta, 3, 3, \ldots)^2$. It follows from the Erdős–Hajnal–Rado
   theorem $\aleph_{\omega+1} \not\to (\aleph_{\omega+1}, 3, 3, \ldots)^2$ under GCH [EHR65]
   (Erdős Problem 1168) by pulling a colouring back along a cofinal map, since
   $\operatorname{cf}\aleph_\beta = \aleph_{\omega+1}$.
2. `erdos_1218.variants.small_cofinality_under_GCH`: the triple relation
   $\aleph_{o+1} \not\to (\aleph_o, 4, 4, \ldots)^3$ for every limit cardinal $\aleph_o$ with
   $\operatorname{cf}\aleph_o \le \aleph_1$, by Erdős–Hajnal–Rado lexicographic stepping-up.
3. `erdos_1218.variants.aleph_omega_under_GCH` and
4. `erdos_1218.variants.aleph_omega_one_under_GCH`: the instances $o = \omega$ and
   $o = \omega_1$.

Problem 1218 is the case $o = \omega_{\omega+1}$, where
$\operatorname{cf}\aleph_o = \aleph_{\omega+1} > \aleph_1$; it is not covered.

The definitions are copied with their names and bodies unchanged from Google DeepMind's Formal
Conjectures project (Apache-2.0), commit bb735cdbe3209188c92cd643f99e6af43b7b5bfd:
`Combinatorics.cardinalPartitionRel`
(`FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean`),
`Erdos1218.targets` (`FormalConjectures/ErdosProblems/1218.lean`) and `Cardinal.GCH`
(`FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean`). The statements are
written in the style of that file's `erdos_1218`.

[EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*,
Acta Math. Acad. Sci. Hungar. 16 (1965), 93–196.
-/

@[expose] public section

open Cardinal Ordinal

namespace Combinatorics

universe u

/--
`cardinalPartitionRel μ r γ ν` asserts the multicolor $r$-uniform partition relation
$$\mu \to (\nu_\alpha)_{\alpha < \gamma}^r.$$

For every type `A` with `#A = μ` and every coloring `col` of the $r$-element finite subsets of
`A` by `γ.ToType`, there are a color `i` and a homogeneous set `H : Set A` with `#H = ν i` such
that every $r$-element subset of `H` receives color `i`.
-/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

end Combinatorics

namespace Cardinal

/-- The **Generalized Continuum Hypothesis**: for every ordinal `o`,
$2^{\aleph_o} = \aleph_{o+1}$. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

open Combinatorics

namespace Erdos1218

/-- Targets for a partition relation with $\aleph_0$ colours: colour $0$ has target $\kappa_0$,
and every other colour has target $\kappa$. This is the notation $(\kappa_0,\kappa,\kappa,\ldots)$
with countably many copies of $\kappa$. -/
noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

/-- Under GCH, with $\beta = \omega_{\omega+1}$:
$\aleph_\beta \not\to (\aleph_\beta, 3, 3, \ldots)^2$. -/
theorem erdos_1218.variants.pairs_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω (targets (ℵ_ (ω_ (ω + 1))) 3) := by
  sorry

/-- Under GCH, if $\aleph_o$ is a limit cardinal with $\operatorname{cf}\aleph_o \le \aleph_1$,
then $\aleph_{o+1} \not\to (\aleph_o, 4, 4, \ldots)^3$. -/
theorem erdos_1218.variants.small_cofinality_under_GCH :
    GCH → ∀ o : Ordinal.{0}, Order.IsSuccLimit o → (ℵ_ o).ord.cof ≤ ℵ₁ →
      ¬ cardinalPartitionRel (ℵ_ (o + 1)) 3 ω (targets (ℵ_ o) 4) := by
  sorry

/-- Under GCH: $\aleph_{\omega+1} \not\to (\aleph_\omega, 4, 4, \ldots)^3$. -/
theorem erdos_1218.variants.aleph_omega_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω + 1)) 3 ω (targets (ℵ_ ω) 4) := by
  sorry

/-- Under GCH: $\aleph_{\omega_1+1} \not\to (\aleph_{\omega_1}, 4, 4, \ldots)^3$. -/
theorem erdos_1218.variants.aleph_omega_one_under_GCH :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ 1 + 1)) 3 ω (targets (ℵ_ (ω_ 1)) 4) := by
  sorry

end Erdos1218
