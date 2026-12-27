# R. M. Solovay, the splitting of stationary sets

**Sources.**

- R. M. Solovay, *Real-valued measurable cardinals*, in: Axiomatic Set Theory, Proc. Sympos. Pure Math. 13, Part I (1971), 397–428, for the theorem.
- S. Ulam, *Zur Masstheorie in der allgemeinen Mengenlehre*, [Fund. Math. 16](https://eudml.org/doc/212487) (1930), 140–150, for the method.
- T. Jech, *Set Theory*, third millennium edition (2003), Theorem 8.10 for the theorem and Lemmas 10.12 to 10.14 for the method.

None of these works was consulted; the argument is the usual one.

**What the paper uses.** The proof of Theorem 3.2 uses a "classical fact due to Solovay", without a reference: if an uncountable regular cardinal `κ` is a successor cardinal in `HOD_{Y}`, then `HOD_{Y}` has a
partition of `κ ∩ cof(ω)` into `κ` many stationary sets.

**Status: proved**, in the package [lean4-set-model](https://github.com/vltanh/lean4-set-model). [`SetModel.solovay_splitting`](https://github.com/vltanh/lean4-set-model/blob/4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30/SetModel/Embeddings/Splitting.lean#L188).

## The Lean statement and the sources

| | Solovay's theorem | The paper and the Lean statement |
| --- | --- | --- |
| The cardinal | `κ` is regular and uncountable | `κ` is also a successor cardinal in `HOD_{Y}` |
| The set | every stationary subset of `κ` | `κ ∩ cof(ω)`, in the sense of `V` |
| The partition | in `V` | a sequence that belongs to `HOD_{Y}`, of sets that are stationary in `V` |

## The proof

The argument is the one with an Ulam matrix, which proves the theorem for successor cardinals. Let `κ = μ⁺` in `HOD_{Y}`.

1. The class `HOD_{Y}` contains a sequence of injections `e_β : β → μ`, for `β < κ`. For `η < κ` and `ξ < μ`, let `S_{η,ξ}` be the set of the `β ∈ κ ∩ cof(ω)` with `η < β` and `e_β(η) = ξ`.
2. By Fodor's lemma in `V`, for every `η` there is `ξ` such that `S_{η,ξ}` is stationary. Since `κ` is regular, one `ξ` works for unboundedly many `η`.
3. For this `ξ`, the sets `S_{η,ξ}` are disjoint, since every `e_β` is injective. The sequence of those that are stationary is definable from `Y` and ordinals, and has length `κ`.
4. The rest of `κ ∩ cof(ω)` is added to the first set.
