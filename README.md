# Erdős Problem 1218 under GCH: what is proved below the open case

A Lean 4 formalization, prepared for the
[Palomar](https://palomar-registry.org/) registry, of negative partition
relations under GCH around [Erdős Problem 1218](https://www.erdosproblems.com/1218),
with $\beta = \omega_{\omega+1}$.

Proved under GCH, with no `sorry` and only the standard axioms:

- $\aleph_\beta \not\to (\aleph_\beta, 3, 3, \ldots)^2$: the Erdős–Hajnal–Rado
  theorem $\aleph_{\omega+1} \not\to (\aleph_{\omega+1}, 3, 3, \ldots)^2$
  (Erdős Problem 1168 under GCH) pulled back along a cofinal map, since
  $\operatorname{cf}\aleph_\beta = \aleph_{\omega+1}$.
- $\aleph_{o+1} \not\to (\aleph_o, 4, 4, \ldots)^3$ for every limit cardinal
  $\aleph_o$ with $\operatorname{cf}\aleph_o \le \aleph_1$, by lexicographic
  stepping-up; in particular $o = \omega$ and $o = \omega_1$.

**Not resolved:** Problem 1218 itself, the case $o = \beta$, where
$\operatorname{cf}\aleph_\beta = \aleph_{\omega+1}$. The methods are classical;
no novelty is claimed. A consequence worth recording: under GCH the stepping-down
instance of Problem 1167 that would give 1218 has a conclusion refuted by the
first item, so it is equivalent to 1218 itself.

The statements use the definitions of Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
project, copied unchanged, and follow the style of its `erdos_1218`.

## Credits

- P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*,
  Acta Math. Acad. Sci. Hungar. 16 (1965), 93–196.
- Ian Qvist, Lean proof of 1168 under GCH,
  [lefttosolve2/open-math-agents#3357](https://github.com/lefttosolve2/open-math-agents/pull/3357),
  for the proof idea in `Erdos1218GCH/EHR1168.lean`. No code is copied.
- The erdosproblems.com wiki, for the 1218–1167–1168 reduction.

## Repository map

- `Challenge.lean`: the statements to audit. It imports only Mathlib.
- `Solution.lean`: the same declarations, proved.
- `Erdos1218GCH/Defs.lean`, `Erdos1218GCH/FCDefs.lean`: the copied definitions.
- `Erdos1218GCH/EHR1168.lean`: Erdős 1168 under GCH.
- `Erdos1218GCH/CofinalityLift.lean`, `GCHGlue.lean`, `GCH1218.lean`: the pair relation.
- `Erdos1218GCH/SteppingUp.lean`, `SmallCofinality.lean`, `Instances.lean`: stepping-up.
- `comparator.json`: the declarations Comparator checks.
- `formalization.yaml`: provenance, automation, fidelity and review metadata.

## Checks

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
(cd docbuild && lake build Erdos1218GCH:docs)
```

`lake comparator` needs Lean `v4.35.0-rc2` or later and `bwrap`.

## Submission

Read the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
then [open the submission form](https://submit.palomar-registry.org/) with the
full 40-character commit SHA.

## Licence

Apache-2.0. Built from the
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) starter.
The proofs were developed with AI assistance from Claude.
