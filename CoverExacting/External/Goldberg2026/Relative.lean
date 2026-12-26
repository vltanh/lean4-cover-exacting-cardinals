module

public import CoverExacting.Witnesses
public import CoverExacting.Basic.ElementaryMaps

/-!
# Cover exacting cardinals and exactness relative to a set

A cardinal `l` is `γ`-cover exacting if and only if every set is an element of a set of size at most
`γ` relative to which `l` is exacting: Goldberg's Proposition 3.4, (1) and (2).

* From (1) to (2), the argument is Goldberg's: if an embedding at a large ordinal `Θ` is elementary
  for the predicate `Y ∈ V_Θ`, then the least `ζ` at which there is no embedding for `Y` would be
  fixed, and the restriction to `V_ζ` would be such an embedding. Goldberg takes `Θ` in a proper
  class of ordinals of cofinality greater than `γ` and finds one `Y` for all of them by Fodor's
  lemma. Here `V_Θ` reflects all formulas and is closed under subsets of size `γ` (`transfer`), so
  that one `Θ` is enough.
* From (2) to (1), which Goldberg leaves to the reader, the set at `ζ` is `Y ∩ V_ζ`, by the same
  argument with the least `ζ`.

## References

* G. Goldberg, *Consistency beyond the Kunen inconsistency*, notes of joint work with D. Blue,
  1 July 2026, Definitions 3.1 and 3.2, Proposition 3.4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- There is a regular cardinal above every ordinal. -/
theorem exists_isReg_mem (γ : V) (hγ : IsOrd γ) : ∃ δ : V, IsReg δ ∧ γ ∈ δ := by
  obtain ⟨δ, hδ, h⟩ := exists_succCard (A := γ ∪ omega)
    (leC_of_subset fun z hz => mem_union.2 (.inr hz))
  exact ⟨δ, hδ.1, (h γ).2 ⟨hγ, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩⟩

/-- If `l` is `γ`-cover exacting, then every set is an element of a set `Y` of size at most `γ`
relative to which `l` is exacting (`goldberg:prop3.4-forward`). -/
theorem IsCoverExacting.exists_isExactingRel {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l)
    (x : V) : ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l := by
  obtain ⟨δ, hδ, hγδ⟩ := exists_isReg_mem γ hγ.1
  refine transfer (n := 3) (P := fun _ δ c => c 0 ∈ δ → IsCoverExacting (c 0) (c 1) →
    ∃ Y, c 2 ∈ Y ∧ Y ≼ᶜ c 0 ∧ IsExactingRel Y (c 1)) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc => ?_) hδ ![γ, l, x] hγδ h
  clear h hγ hγδ hδ
  have hc1 := hc 1
  have hc2 := hc 2
  revert hc1 hc2
  generalize c 0 = γ, c 1 = l, c 2 = x
  intro hlV hxV hγδ h
  have hΘO := hΘ.isLim.1
  have hlΘ := (ord_mem_Vs_iff hΘO h.1.1).1 hlV
  -- a witness at `Θ`, relative to a set `Y` that belongs to `V_Θ`
  obtain ⟨Y, hYV, hYγ, hxY, X, j, hw⟩ := h.2 Θ hΘO hlΘ x hxV
  have hYΘ := hΘ.closed Y hYV ⟨γ, hγδ, hYγ⟩
  refine ⟨Y, hxY, hYγ, h.1, ?_⟩
  obtain ⟨hYX, hjY⟩ := hw.mem hΘO hYΘ
  have H := hw.isWitness.elemMap hΘ.reflects
  by_contra hcon
  obtain ⟨ζ, hζ, hB⟩ : ∃ ζ, IsOrd ζ ∧ l ∈ ζ ∧ rk Y ⊆ ζ ∧ ¬ ∃ X j, IsWitnessP l ζ Y X j := by
    by_contra h'
    exact hcon fun ζ hζ h1 h2 => by_contra fun h3 => h' ⟨ζ, hζ, h1, h2, h3⟩
  -- the least `ζ` without a witness is fixed
  obtain ⟨hζ₀, hB₀, -⟩ := lst_spec (P := fun ζ => l ∈ ζ ∧ rk Y ⊆ ζ ∧
    ¬ ∃ X j, IsWitnessP l ζ Y X j) hζ hB
  obtain ⟨hζm, hjζ⟩ := H.map₂ (F := fun _ l Y => lst fun ζ => l ∈ ζ ∧ rk Y ⊆ ζ ∧
    ¬ ∃ X j, IsWitnessP l ζ Y X j) (by prove_up) hw.2.2.1 hYX
  rw [hw.2.2.2.2.2, hjY] at hjζ
  exact hB₀.2.2 ⟨_, _, H.isWitnessP h.1.1 hw.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 hζ₀ hB₀.1
    hζm hjζ hYX hjY⟩

/-- If `l` is exacting relative to `Y`, then it is exacting relative to `Y ∩ V_ζ` at every
`ζ > l`. -/
theorem IsExactingRel.exists_witness_inter {Y l ζ : V} (h : IsExactingRel Y l) (hζ : IsOrd ζ)
    (hl : l ∈ ζ) : ∃ X j, IsWitnessP l ζ (Y ∩ Vs ζ) X j := by
  refine transfer (n := 3) (P := fun _ _ c => IsExactingRel (c 0) (c 1) → IsOrd (c 2) →
    c 1 ∈ c 2 → ∃ X j, IsWitnessP (c 1) (c 2) (c 0 ∩ Vs (c 2)) X j) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc => ?_) isReg_omega ![Y, l, ζ] h hζ hl
  clear h hζ hl
  have hc0 := hc 0
  have hc1 := hc 1
  revert hc0 hc1
  generalize c 0 = Y, c 1 = l, c 2 = ζ
  intro hYΘ hlV h hζ hl
  have hΘO := hΘ.isLim.1
  have hlΘ := (ord_mem_Vs_iff hΘO h.1.1).1 hlV
  obtain ⟨X, j, hw⟩ := h.2 Θ hΘO hlΘ (hΘO.1 _ ((mem_Vs hΘO).1 hYΘ))
  obtain ⟨hYX, hjY⟩ := hw.mem hΘO hYΘ
  have H := hw.isWitness.elemMap hΘ.reflects
  by_contra hcon
  obtain ⟨hζ₀, hB₀, -⟩ := lst_spec (P := fun ζ => l ∈ ζ ∧
    ¬ ∃ X j, IsWitnessP l ζ (Y ∩ Vs ζ) X j) hζ ⟨hl, hcon⟩
  obtain ⟨hζm, hjζ⟩ := H.map₂ (F := fun _ l Y => lst fun ζ => l ∈ ζ ∧
    ¬ ∃ X j, IsWitnessP l ζ (Y ∩ Vs ζ) X j) (by prove_up) hw.2.2.1 hYX
  rw [hw.2.2.2.2.2, hjY] at hjζ
  obtain ⟨hYm, hjY'⟩ := H.map₂ (F := fun _ Y ζ => Y ∩ Vs ζ) (by prove_up) hYX hζm
  rw [hjY, hjζ] at hjY'
  exact hB₀.2 ⟨_, _, H.isWitnessP h.1.1 hw.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 hζ₀ hB₀.1
    hζm hjζ hYm hjY'⟩

/-- A cardinal that is exacting relative to some set is exacting. -/
theorem IsExactingRel.isExacting {Y l : V} (h : IsExactingRel Y l) : IsExacting l :=
  ⟨h.1, fun _ hζ hl => let ⟨X, j, hw⟩ := h.exists_witness_inter hζ hl; ⟨X, j, hw.isWitness⟩⟩

/-- If every set is an element of a set of size at most `γ` relative to which the cardinal `l` is
exacting, then `l` is `γ`-cover exacting (`goldberg:prop3.4-backward`). -/
theorem isCoverExacting_of_isExactingRel {γ l : V} (hl : IsCard l)
    (h : ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l) : IsCoverExacting γ l := by
  refine ⟨hl, fun ζ hζ hlζ y hy => ?_⟩
  obtain ⟨Y, hyY, hYγ, hY⟩ := h y
  exact ⟨Y ∩ Vs ζ, fun z hz => (mem_inter.1 hz).2,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYγ, mem_inter.2 ⟨hyY, hy⟩,
    hY.exists_witness_inter hζ hlζ⟩

end CoverExacting
