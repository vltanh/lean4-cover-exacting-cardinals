module

public import CoverExacting.Witnesses

/-!
# Exacting cardinals have cofinality `ω`

Let `l` be an exacting cardinal and let `j : X → V_Θ` be a witness, where `V_Θ` reflects all
formulas.

* The critical sequence of `j` is cofinal in `l`: otherwise its supremum `μ < l` is fixed by `j`,
  and the restriction of `j` to `V_{μ+2}` contradicts the Kunen inconsistency.
* For every `μ < l`, some witness fixes all ordinals below `μ`, so that its critical point is at
  least `μ`. The least `μ < l` for which this fails, at some `ζ > l`, is definable from `l`, so `j`
  fixes it. By the Kunen inconsistency, `j` then fixes all ordinals below `μ`. So does its
  restriction to `V_ζ`, for the least such `ζ`, and this restriction is a witness at `ζ`.

## References

* J. P. Aguilera, J. Bagaria, P. Lücke, *Large cardinals, structural reflection, and the HOD
  Conjecture*, arXiv:2411.11568, Lemma 2.3 and the remark after Definition 2.4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

section Reflecting

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The critical sequence of an elementary map that fixes the cardinal `l` and moves some ordinal
below `l` is cofinal in `l`. -/
theorem _root_.SetModel.ElemMap.exists_cofinal {m j l : V} (H : ElemMap m j) (hl : IsCard l)
    (hsub : Vs l ⊆ m) (hlm : l ∈ m) (hjl : app j l = l) (hne : ∃ α, α ∈ l ∧ app j α ≠ α) :
    ∃ a, a ⊆ l ∧ a ≼ᶜ SetModel.omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := by
  obtain ⟨hlim, hωl⟩ := H.isLim_of_moved hl hne
  have hm : ∀ {α}, α ∈ l → α ∈ m := fun hα => hsub _ (ord_mem_Vs hlim hα)
  obtain ⟨κ, hκ, hc⟩ := H.exists_crit hl.1 hsub hne
  let a : V → V := fun n => natRec κ (fun _ y => app j y) n
  have had : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) := fun hf => by prove_def
  have ha0 : a ∅ = κ := natRec_empty (by prove_def)
  have has : ∀ {n}, n ∈ (SetModel.omega : V) → a (succ n) = app j (a n) :=
    fun hn => natRec_succ (by prove_def) hn
  have hal : ∀ n, n ∈ (SetModel.omega : V) → a n ∈ l := fun n hn =>
    omega_induction (P := fun n => a n ∈ l) (by prove_def) (by rwa [ha0])
      (fun n hn ih => by rw [has hn]; exact H.app_mem_of_mem hlm hjl (hm ih) ih) hn
  have hinc : ∀ n, n ∈ (SetModel.omega : V) → a n ∈ a (succ n) := fun n hn =>
    omega_induction (P := fun n => a n ∈ a (succ n)) (by prove_def)
      (by rw [has empty_mem_omega, ha0]; exact hc.2)
      (fun n hn ih => by
        have := (H.mem_iff_mem (hm (hal n hn)) (hm (hal _ (succ_mem_omega hn)))).2 ih
        rwa [← has hn, ← has (succ_mem_omega hn)] at this) hn
  have hmem : ∀ z, z ∈ repl SetModel.omega a ↔ ∃ n, n ∈ (SetModel.omega : V) ∧ z = a n :=
    fun z => mem_repl
  refine ⟨repl SetModel.omega a, fun z hz => ?_, repl_leC _, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (hmem z).1 hz; exact hal n hn
  -- the critical sequence is not bounded
  by_contra hcon
  obtain ⟨α, hα, hb⟩ : ∃ α, α ∈ l ∧ ∀ n, n ∈ (SetModel.omega : V) → α ∉ a n := by
    by_contra h
    refine hcon fun α hα => ?_
    by_contra h'
    exact h ⟨α, hα, fun n hn h1 => h' ⟨a n, (hmem _).2 ⟨n, hn, rfl⟩, h1⟩⟩
  have hαO := hl.1.mem hα
  have haα : ∀ n, n ∈ (SetModel.omega : V) → a n ⊆ α := fun n hn =>
    (hαO.not_mem_iff (hl.1.mem (hal n hn))).1 (hb n hn)
  obtain ⟨s, hs, hsv⟩ : ∃ s, IsFn s (SetModel.omega : V) ∧
      ∀ n, n ∈ (SetModel.omega : V) → app s n = a n :=
    ⟨lam SetModel.omega a, isFn_lam _, fun n hn => app_lam hn⟩
  have hsV : s ∈ Vs l := isTrans_mem_Vs hlim (hs.isFunc (y := succ α) fun n hn => by
      rw [hsv n hn]; exact ((hl.1.mem (hal n hn)).mem_succ_iff hαO).2 (haα n hn)).1
    (prod_mem_Vs hlim (ord_mem_Vs hlim hωl) (ord_mem_Vs hlim (hlim.2.2 α hα)))
  have hsm := hsub _ hsV
  have hjs : IsFn (app j s) SetModel.omega := by
    have := (H.iff₂ (P := fun _ s w => IsFn s w) (by unfold IsFn IsFunc; prove_up) hsm
      H.omega.1).2 hs
    rwa [H.omega.2] at this
  have hjsv : ∀ n, n ∈ (SetModel.omega : V) → app (app j s) n = a (succ n) := fun n hn => by
    have h1 := (H.map₂ (F := fun _ s n => app s n) (by prove_up) hsm (H.nat hn).1).2
    rw [(H.nat hn).2, hsv n hn] at h1
    rw [← h1, has hn]
  have hU : ∀ {t : V} {b : V → V}, IsFn t SetModel.omega →
      (∀ n, n ∈ (SetModel.omega : V) → app t n = b n) →
      ∀ z, z ∈ sUnion (ran t) ↔ ∃ n, n ∈ (SetModel.omega : V) ∧ z ∈ b n := fun {t _} hs hb z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨n, hn⟩ := mem_ran.1 hy
      have hnω := (opair_mem_prod.1 (hs.1 _ hn)).1
      rw [(hs.opair_mem_iff hnω).1 hn, hb n hnω] at hz
      exact ⟨n, hnω, hz⟩
    · rintro ⟨n, hn, hz⟩
      exact ⟨app t n, mem_ran.2 ⟨n, hs.opair_app_mem hn⟩, by rwa [hb n hn]⟩
  -- its supremum is fixed
  have hμ := H.map₁ (F := fun _ s => sUnion (ran s)) (by prove_up) hsm
  have hfix : sUnion (ran (app j s)) = sUnion (ran s) := ext fun z => by
    rw [hU hs hsv, hU (b := fun n => a (succ n)) hjs hjsv]
    refine ⟨fun ⟨n, hn, hz⟩ => ⟨_, succ_mem_omega hn, hz⟩, fun ⟨n, hn, hz⟩ => ⟨n, hn, ?_⟩⟩
    exact (hl.1.mem (hal _ (succ_mem_omega hn))).1 _ (hinc n hn) _ hz
  have hμO : IsOrd (sUnion (ran s)) := isOrd_sUnion fun y hy => by
    obtain ⟨n, hn⟩ := mem_ran.1 hy
    have hnω := (opair_mem_prod.1 (hs.1 _ hn)).1
    rw [(hs.opair_mem_iff hnω).1 hn, hsv n hnω]
    exact hl.1.mem (hal n hnω)
  have hμl : sUnion (ran s) ∈ l := hμO.mem_of_subset_of_mem hl.1 (fun z hz => by
    obtain ⟨n, hn, hz⟩ := (hU hs hsv z).1 hz
    exact haα n hn z hz) hα
  have hκμ : κ ∈ sUnion (ran s) := (hU hs hsv κ).2 ⟨succ ∅, succ_mem_omega empty_mem_omega, by
    have := hinc ∅ empty_mem_omega; rwa [ha0] at this⟩
  have := H.app_ord_eq hlim hsub hμl (hμ.2.trans hfix) hκμ
  exact mem_irrefl κ (by have h2 := hc.2; rwa [this] at h2)

end Reflecting

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- An exacting cardinal is uncountable. -/
theorem IsExacting.omega_mem {l : V} (h : IsExacting l) : omega ∈ l :=
  transfer (n := 1) (P := fun _ _ c => IsExacting (c 0) → omega ∈ c 0) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc h => by
      obtain ⟨X, j, hw⟩ := h.2 Θ hΘ.isLim.1 ((ord_mem_Vs_iff hΘ.isLim.1 h.1.1).1 (hc 0))
      exact ((hw.elemMap hΘ.reflects).isLim_of_moved h.1 hw.2.2.2.2.1).2) isReg_omega ![l] h

/-- An exacting cardinal is singular of cofinality `ω` (`abl:cofinality`). -/
theorem IsExacting.isSing {l : V} (h : IsExacting l) :
    IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := by
  have hω := h.omega_mem
  obtain ⟨a, ha, haω, hcof⟩ := transfer (n := 1) (P := fun _ _ c => IsExacting (c 0) →
      ∃ a, a ⊆ c 0 ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ c 0 → ∃ β, β ∈ a ∧ α ∈ β) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc h => by
      obtain ⟨X, j, hw⟩ := h.2 Θ hΘ.isLim.1 ((ord_mem_Vs_iff hΘ.isLim.1 h.1.1).1 (hc 0))
      exact (hw.elemMap hΘ.reflects).exists_cofinal h.1 hw.2.1 hw.2.2.1 hw.2.2.2.2.2
        hw.2.2.2.2.1) isReg_omega ![l] h
  exact ⟨⟨h.1, h.1.1.1 _ hω, fun hreg => hreg.not_cofinal hω ha ⟨_, hω, haω⟩ hcof⟩, a, ha, haω,
    hcof⟩

/-- In the definition of an exacting cardinal `l`, the critical point of the embedding can be chosen
arbitrarily large below `l`: for every `μ < l` there is an embedding that fixes all ordinals below
`μ` (`abl:critical-point`). -/
theorem IsExacting.exists_witness_above {l ζ μ : V} (h : IsExacting l) (hζ : IsOrd ζ) (hl : l ∈ ζ)
    (hμ : μ ∈ l) : ∃ X j, IsWitness l ζ X j ∧ ∀ α, α ∈ μ → app j α = α := by
  refine transfer (n := 3) (P := fun _ _ c => IsExacting (c 0) → IsOrd (c 1) → c 0 ∈ c 1 →
      c 2 ∈ c 0 → ∃ X j, IsWitness (c 0) (c 1) X j ∧ ∀ α, α ∈ c 2 → app j α = α) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc => ?_) isReg_omega ![l, ζ, μ] h hζ hl hμ
  clear h hζ hl hμ
  have hc0 := hc 0
  revert hc0
  generalize c 0 = l, c 1 = ζ, c 2 = μ
  intro hc0 h hζ hl hμ
  by_contra hcon
  have hlO := h.1.1
  have hlΘ := (ord_mem_Vs_iff hΘ.isLim.1 hlO).1 hc0
  obtain ⟨X, j, hw⟩ := h.2 Θ hΘ.isLim.1 hlΘ
  have H := hw.elemMap hΘ.reflects
  have hlm := hw.2.2.1
  have hjl := hw.2.2.2.2.2
  obtain ⟨hlim, -⟩ := H.isLim_of_moved h.1 hw.2.2.2.2.1
  -- the least `μ` and `ζ` for which there is no witness
  let B : W → W → W → Prop := fun l μ ζ => l ∈ ζ ∧ μ ∈ l ∧
    ¬ ∃ X j, IsWitness l ζ X j ∧ ∀ α, α ∈ μ → app j α = α
  let μ₀ : W := lst fun μ => ∃ ζ, IsOrd ζ ∧ B l μ ζ
  obtain ⟨hμ₀, ⟨ζ₁, hζ₁, hB₁⟩, -⟩ : IsOrd μ₀ ∧ (∃ ζ, IsOrd ζ ∧ B l μ₀ ζ) ∧ _ :=
    lst_spec (hlO.mem hμ) ⟨ζ, hζ, hl, hμ, hcon⟩
  let ζ₀ : W := lst fun ζ => B l μ₀ ζ
  obtain ⟨hζ₀, hB, -⟩ : IsOrd ζ₀ ∧ B l μ₀ ζ₀ ∧ _ := lst_spec hζ₁ hB₁
  obtain ⟨hμm, hjμ⟩ := H.map₁ (F := fun _ l => lst fun μ => ∃ ζ, IsOrd ζ ∧ (l ∈ ζ ∧ μ ∈ l ∧
    ¬ ∃ X j, IsWitness l ζ X j ∧ ∀ α, α ∈ μ → app j α = α)) (by prove_up) hlm
  rw [hjl] at hjμ
  obtain ⟨hζm, hjζ⟩ := H.map₂ (F := fun _ l μ => lst fun ζ => (l ∈ ζ ∧ μ ∈ l ∧
    ¬ ∃ X j, IsWitness l ζ X j ∧ ∀ α, α ∈ μ → app j α = α)) (by prove_up) hlm hμm
  rw [hjl, hjμ] at hjζ
  -- the restriction of `j` is a witness
  have h0 := H.nat empty_mem_omega
  refine hB.2.2 ⟨_, _, (H.isWitnessP hlO hw.2.1 hlm hw.2.2.2.2.1 hjl hζ₀ hB.1 hζm hjζ h0.1
    h0.2).isWitness, fun α hα => ?_⟩
  have hαl := hlO.trans hα hB.2.1
  rw [app_lam (mem_inter.2 ⟨hw.2.1 _ (ord_mem_Vs hlim hαl),
    (ord_mem_Vs_iff hζ₀ (hlO.mem hαl)).2 (hζ₀.trans hαl hB.1)⟩)]
  exact H.app_ord_eq hlim hw.2.1 hB.2.1 hjμ hα

end CoverExacting
