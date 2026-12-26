module

public import CoverExacting.Basic.Cofinality
public import SetModel.SetTheory.Club

/-!
# Stationary subsets of regular cardinals

For an uncountable regular cardinal `μ`, a set is stationary in `μ` if and only if it contains a
closure point of every function from `μ` to `μ` (`isStationary_iff`). The set of the limit ordinals
below `μ` of cofinality `ω` is stationary (`isStationary_cofOmega`), and a regressive or bounded
function on a stationary set is constant on a stationary subset (`IsStationary.fodor`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {μ S T : V}

/-- The nonzero closure points of a function from `μ` to `μ` form a closed unbounded set. -/
theorem isClub_closurePoints (hμ : SmallCard μ) {f : V} (hf : IsFunc f μ μ) :
    IsClub (sep μ fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α) μ := by
  have hO := hμ.isOrd
  have hmem : ∀ α, α ∈ sep μ (fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α) ↔
      α ∈ μ ∧ ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α := fun α => mem_sep
  refine ⟨fun α hα => ((hmem α).1 hα).1, fun α hα => ?_, fun α hα h0 h => ?_⟩
  · obtain ⟨β, hβ, hβμ, h0, h1⟩ := (statO_cof hμ).tail hμ hα f hf
    have h2 := ((mem_sep (P := fun β => α ∈ β)).1 hβ).2
    exact ⟨β, (hmem β).2 ⟨hβμ, isOrd_empty.mem_of_subset_of_mem (hO.mem hβμ)
      (fun z hz => (notMem_empty z hz).elim) h2, h1⟩, h2⟩
  · refine (hmem α).2 ⟨hα, h0, fun β hβ => ?_⟩
    obtain ⟨η, hη, hηα, hβη⟩ := h β hβ
    exact (hO.mem hα).trans (((hmem η).1 hη).2.2 β hβη) hηα

/-- Stationarity in terms of closure points of functions. -/
theorem isStationary_iff (hμ : SmallCard μ) : IsStationary S μ ↔ StatO μ S := by
  have hO := hμ.isOrd
  constructor
  · intro h f hf
    obtain ⟨α, hα, hαC⟩ := h _ (isClub_closurePoints hμ hf)
    obtain ⟨h1, h0, h2⟩ := (mem_sep (P := fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α)).1 hαC
    exact ⟨α, hα, h1, ⟨∅, h0⟩, h2⟩
  · intro h C hC
    obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun α β => β ∈ C ∧ α ∈ β) μ hC.2.1
    obtain ⟨α, hα, hαμ, ⟨β, hβ⟩, h1⟩ := h f (hf.isFunc fun α hα => hC.1 _ (hf' α hα).1)
    have hαO := hO.mem hαμ
    refine ⟨α, hα, hC.2.2 α hαμ (isOrd_empty.mem_of_subset_of_mem hαO
      (fun z hz => (notMem_empty z hz).elim) hβ) fun β hβ => ?_⟩
    obtain ⟨h2, h3⟩ := hf' β (hO.trans hβ hαμ)
    exact ⟨_, h2, h1 β hβ, h3⟩

theorem IsStationary.mono (h : IsStationary S μ) (hST : S ⊆ T) : IsStationary T μ := fun C hC =>
  let ⟨α, h1, h2⟩ := h C hC; ⟨α, hST α h1, h2⟩

/-- The part of a stationary set above an ordinal is stationary. -/
theorem IsStationary.tail (hμ : SmallCard μ) (h : IsStationary S μ) {β : V} (hβ : β ∈ μ) :
    IsStationary (sep S fun α => β ∈ α) μ :=
  (isStationary_iff hμ).2 (((isStationary_iff hμ).1 h).tail hμ hβ)

/-- **Fodor's lemma**, for functions that are regressive or bounded. -/
theorem IsStationary.fodor (hμ : SmallCard μ) (hS : IsStationary S μ) {l : V} (hl : l ∈ μ)
    {h : V → V} (hr : ∀ α, α ∈ S → h α ∈ α ∨ h α ∈ l)
    (hh : DT fun c : Fin 1 → V => h (c 0) := by prove_def) :
    ∃ γ, γ ∈ μ ∧ IsStationary (sep S fun α => h α = γ) μ := by
  obtain ⟨γ, hγ, h1⟩ := ((isStationary_iff hμ).1 hS).fodor hμ hl hh hr
  exact ⟨γ, hγ, (isStationary_iff hμ).2 h1⟩

/-- The set of the limit ordinals below `μ` of cofinality `ω` is stationary. -/
theorem isStationary_cofOmega (hμ : SmallCard μ) : IsStationary (cofOmega μ) μ := by
  refine (isStationary_iff hμ).2 fun f hf => ?_
  obtain ⟨α, hα, hαμ, ⟨β, hβ⟩, h1⟩ := statO_cof hμ f hf
  exact ⟨α, mem_cofOmega.2 ⟨hαμ, isOrd_empty.mem_of_subset_of_mem (hμ.isOrd.mem hαμ)
    (fun z hz => (notMem_empty z hz).elim) hβ, (mem_cofw.1 hα).2⟩, hαμ, ⟨β, hβ⟩, h1⟩

/-- A regular cardinal is stationary in itself. -/
theorem isStationary_self (hμ : SmallCard μ) : IsStationary μ μ :=
  (isStationary_cofOmega hμ).mono fun _ h => (mem_cofOmega.1 h).1

/-- A stationary set is unbounded. -/
theorem IsStationary.exists_mem (hμ : SmallCard μ) (h : IsStationary S μ) {β : V} (hβ : β ∈ μ) :
    ∃ α, α ∈ S ∧ α ∈ μ ∧ β ∈ α := by
  obtain ⟨α, h1, h2, -⟩ := (isStationary_iff hμ).1 (h.tail hμ hβ) (lam μ fun β => β)
    ((isFn_lam _).isFunc fun β hβ => by rwa [app_lam hβ])
  obtain ⟨h3, h4⟩ := (mem_sep (P := fun α => β ∈ α)).1 h1
  exact ⟨α, h3, h2, h4⟩

end CoverExacting
