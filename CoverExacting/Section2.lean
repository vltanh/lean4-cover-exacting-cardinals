module

public import CoverExacting.Basic.Relativization
public import CoverExacting.External.AguileraBagariaLuecke.Exacting
public import CoverExacting.External.BagariaMagidor.Embeddings
public import CoverExacting.External.Goldberg2026.Relative
public import SetModel.StationaryTower.HullPair

/-!
# Section 2: Preliminaries
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A `γ`-cover exacting cardinal is exacting (`claim:strengthening`). -/
theorem IsCoverExacting.isExacting {γ l : V} (h : IsCoverExacting γ l) : IsExacting l := by
  refine ⟨h.1, fun ζ hζ hl => ?_⟩
  obtain ⟨Y, -, -, -, X, j, hw⟩ := h.2 ζ hζ hl ∅ ((ord_mem_Vs_iff hζ isOrd_empty).2
    (isOrd_empty.mem_of_subset_of_mem hζ (fun z hz => (notMem_empty z hz).elim) hl))
  exact ⟨X, j, hw.isWitness⟩

/-- An exacting cardinal is exacting relative to the empty set. -/
theorem IsExacting.isExactingRel_empty {l : V} (h : IsExacting l) : IsExactingRel ∅ l := by
  refine ⟨h.1, fun ζ hζ hl _ => ?_⟩
  obtain ⟨X, j, h1, h2, h3, h4, h5⟩ := h.2 ζ hζ hl
  refine ⟨X, j, h1.isElemSubP_empty, h2, h3, ?_, h5⟩
  rw [show X ∩ ∅ = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).2]
  exact h4.isElemEmbP_empty

/-- The step from (2) to (3) in the proof of Lemma 2.4. The least `η` for which some `w ∈ Y` has no
submodel and embedding is definable from `l` and `Y`, so the embeddings that witness exactness
relative to `Y` at a sufficiently elementary `V_ρ` fix it. -/
theorem IsExactingRel.exists_witness_mem {Y l ζ x : V} (h : IsExactingRel Y l) (hζ : IsOrd ζ)
    (hl : l ∈ ζ) (hY : rk Y ∈ ζ) (hx : x ∈ Y) :
    ∃ X j, IsWitness l ζ X j ∧ x ∈ X ∧ Y ∈ X ∧ app j Y = Y := by
  refine transfer (n := 4) (P := fun _ _ c => IsExactingRel (c 0) (c 1) → IsOrd (c 2) →
    c 1 ∈ c 2 → rk (c 0) ∈ c 2 → c 3 ∈ c 0 → ∃ X j, IsWitness (c 1) (c 2) X j ∧ c 3 ∈ X ∧
      c 0 ∈ X ∧ app j (c 0) = c 0) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc => ?_) isReg_omega ![Y, l, ζ, x] h hζ hl hY hx
  clear h hζ hl hY hx
  have hc0 := hc 0
  have hc1 := hc 1
  revert hc0 hc1
  generalize c 0 = Y, c 1 = l, c 2 = ζ, c 3 = x
  intro hYΘ hlV h hζ hl hY hx
  have hΘO := hΘ.isLim.1
  have hlΘ := (ord_mem_Vs_iff hΘO h.1.1).1 hlV
  obtain ⟨X, j, hw⟩ := h.2 Θ hΘO hlΘ (hΘO.1 _ ((mem_Vs hΘO).1 hYΘ))
  obtain ⟨hYX, hjY⟩ := hw.mem hΘO hYΘ
  have H := hw.isWitness.elemMap hΘ.reflects
  by_contra hcon
  -- the least `η` for which some `w ∈ Y` fails
  obtain ⟨hη, ⟨hlη, hYη, hB⟩, -⟩ := lst_spec (P := fun η => l ∈ η ∧ rk Y ∈ η ∧ ∃ w, w ∈ Y ∧
    ¬ ∃ X j, IsWitness l η X j ∧ w ∈ X ∧ Y ∈ X ∧ app j Y = Y) hζ ⟨hl, hY, x, hx, hcon⟩
  obtain ⟨hηm, hjη⟩ := H.map₂ (F := fun _ l Y => lst fun η => l ∈ η ∧ rk Y ∈ η ∧ ∃ w, w ∈ Y ∧
    ¬ ∃ X j, IsWitness l η X j ∧ w ∈ X ∧ Y ∈ X ∧ app j Y = Y) (by prove_up) hw.2.2.1 hYX
  rw [hw.2.2.2.2.2, hjY] at hjη
  revert hη hlη hYη hB hηm hjη
  generalize (lst fun η => l ∈ η ∧ rk Y ∈ η ∧ ∃ w, w ∈ Y ∧
    ¬ ∃ X j, IsWitness l η X j ∧ w ∈ X ∧ Y ∈ X ∧ app j Y = Y) = η
  intro hη hlη hYη hB hηm hjη
  -- a set `w` for which `η` fails, in the submodel
  obtain ⟨w, hwX, hwY, hB⟩ := H.exists_mem (n := 3) (P := fun _ c w => w ∈ c 1 ∧
    ¬ ∃ X j, IsWitness (c 0) (c 2) X j ∧ w ∈ X ∧ c 1 ∈ X ∧ app j (c 1) = c 1) (by prove_up)
    ![l, Y, η] (fun i => by fin_cases i <;> [exact hw.2.2.1; exact hYX; exact hηm]) hB
  have hYη' : Y ∈ Vs η := (mem_Vs hη).2 hYη
  have hwη : w ∈ Vs η := isTrans_Vs hη _ hYη' w hwY
  refine hB ⟨_, _, (H.isWitnessP h.1.1 hw.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 hη hlη hηm hjη
    hYX hjY).isWitness, mem_inter.2 ⟨hwX, hwη⟩, mem_inter.2 ⟨hYX, hYη'⟩, ?_⟩
  exact (app_lam (mem_inter.2 ⟨hYX, hYη'⟩)).trans hjY

/-- An elementary embedding `j : X → V_ζ` that fixes the element `y` of `V_ζ` witnesses the exactness
of `l` relative to `y` at `ζ`. -/
theorem IsWitness.isWitnessP {l ζ y X j : V} (h : IsWitness l ζ X j) (hζ : IsOrd ζ)
    (h0 : ∅ ∈ X) (hy : y ∈ X) (hjy : app j y = y) : IsWitnessP l ζ y X j :=
  have hyζ : y ⊆ Vs ζ := isTrans_Vs hζ _ (h.1.1 _ hy)
  ⟨h.1.isElemSubP h0 hy hyζ, h.2.1, h.2.2.1, h.2.2.2.1.isElemEmbP h0 (h.1.1 _ h0) hy hjy hyζ,
    h.2.2.2.2⟩

/-- If `j : (X, X ∩ y) → (V_{α+1}, y)` witnesses the exactness of `l` relative to `y ⊆ V_α` at
`α + 1`, where `l < α`, then its restriction to `X ∩ V_α` witnesses it at `α`. -/
theorem IsWitnessP.restrict {l α y X j : V} (hl : IsOrd l) (hα : IsOrd α) (hlα : l ∈ α)
    (h0 : ∅ ∈ X) (h : IsWitnessP l (succ α) y X j) (hy : y ⊆ Vs α) :
    IsWitnessP l α y (X ∩ Vs α) (lam (X ∩ Vs α) (app j)) := by
  have hVX := (h.isWitness.1.Vs_mem hα).1
  have hjV := h.isWitness.2.2.2.1.app_Vs hα h.isWitness.1
  have hVV : Vs α ⊆ Vs (succ α) := isTrans_Vs hα.succ _ (Vs_mem_Vs_succ hα)
  have h0α : ∅ ∈ Vs α := (ord_mem_Vs_iff hα isOrd_empty).2 (isOrd_empty.mem_of_subset_of_mem hα
    (fun z hz => (notMem_empty z hz).elim) hlα)
  have hlV : l ∈ X ∩ Vs α := mem_inter.2 ⟨h.2.2.1, (ord_mem_Vs_iff hα hl).2 hlα⟩
  have hsub : Vs l ⊆ X ∩ Vs α := fun x hx =>
    mem_inter.2 ⟨h.2.1 x hx, Vs_mono hl hα (hα.1 _ hlα) x hx⟩
  obtain ⟨β, hβ, hβj⟩ := h.2.2.2.2.1
  refine ⟨h.1.inter h0 h0α hVX hVV hy, hsub, hlV,
    h.2.2.2.1.restrict h0 h0α hVX hVV hy hjV fun x hx hxα => ?_, ⟨β, hβ, ?_⟩, ?_⟩
  · have := h.isWitness.2.2.2.1.app_mem_app hx hVX hxα
    rwa [hjV] at this
  · rwa [app_lam (hsub _ ((ord_mem_Vs_iff hl (hl.mem hβ)).2 hβ))]
  · rw [app_lam hlV]; exact h.2.2.2.2.2

/-- The step from (3) to (2) in the proof of Lemma 2.4. -/
theorem isExactingRel_of_witnesses {y l : V} (hl : IsCard l)
    (h : ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ → ∃ X j, IsWitness l ζ X j ∧ y ∈ X ∧ app j y = y) :
    IsExactingRel y l := by
  -- above the rank of `y`, the embeddings are elementary for the predicate `y`
  have key : ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ → ∃ X j, ∅ ∈ X ∧ IsWitnessP l ζ y X j :=
      fun ζ hζ hlζ hyζ => by
    obtain ⟨X, j, hw, hy, hjy⟩ := h ζ hζ hlζ hyζ
    obtain ⟨α, hα, -⟩ := hw.2.2.2.2.1
    have h0 : ∅ ∈ X := hw.2.1 _ ((ord_mem_Vs_iff hl.1 isOrd_empty).2
      (isOrd_empty.mem_of_subset_of_mem hl.1 (fun z hz => (notMem_empty z hz).elim) hα))
    exact ⟨X, j, h0, hw.isWitnessP hζ h0 hy hjy⟩
  refine ⟨hl, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ζ, hζ, hlζ, hyζ, hno⟩ := hcon
  -- so the embeddings are missing at `rank(y) > l`
  obtain rfl : ζ = rk y := by
    rcases hζ.trichotomy (isOrd_rk y) with h1 | h1 | h1
    · exact (mem_irrefl _ (hyζ _ h1)).elim
    · exact h1
    · obtain ⟨X, j, -, hw⟩ := key ζ hζ hlζ h1
      exact (hno X j hw).elim
  -- the restriction of an embedding at `rank(y) + 1`
  obtain ⟨X, j, h0, hw⟩ := key _ hζ.succ (mem_succ.2 (.inl hlζ)) (mem_succ.2 (.inr rfl))
  exact hno _ _ (hw.restrict hl.1 hζ hlζ h0 fun x hx => (mem_Vs hζ).2 (rk_mem hx))

/-- **Lemma 2.4** (`lemma:CharCoverExacting`). For all cardinals `γ` and `l` the following are
equivalent: (1) `l` is `γ`-cover exacting; (2) every set is an element of a set `Y` of size at most
`γ` such that `l` is exacting relative to `Y`; (3) for every set `x` there is a set `y` of size at
most `γ` with `x ∈ y` such that for all `ζ > max(l, rank y)` there are an elementary submodel `X` of
`V_ζ` with `V_l ∪ {l, x, y} ⊆ X` and an elementary embedding `j : X → V_ζ` with `j ↾ l ≠ id`,
`j(l) = l` and `j(y) = y`. -/
theorem lemma2_4 {γ l : V} (hγ : IsCard γ) (hl : IsCard l) : List.TFAE [
    IsCoverExacting γ l,
    ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l,
    ∀ x, ∃ y, x ∈ y ∧ y ≼ᶜ γ ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ →
      ∃ X j, IsWitness l ζ X j ∧ x ∈ X ∧ y ∈ X ∧ app j y = y] := by
  tfae_have 1 → 2 := fun h x => h.exists_isExactingRel hγ x
  tfae_have 2 → 1 := fun h => isCoverExacting_of_isExactingRel hl h
  tfae_have 2 → 3 := fun h x => by
    obtain ⟨Y, hx, hY, h⟩ := h x
    exact ⟨Y, hx, hY, fun ζ hζ hl hYζ => h.exists_witness_mem hζ hl hYζ hx⟩
  tfae_have 3 → 2 := fun h x => by
    obtain ⟨y, hx, hy, h⟩ := h x
    exact ⟨y, hx, hy, isExactingRel_of_witnesses hl fun ζ hζ hl hyζ =>
      let ⟨X, j, h1, _, h2⟩ := h ζ hζ hl hyζ; ⟨X, j, h1, h2⟩⟩
  tfae_finish

/-- The order type of a set of ordinals of size less than the cardinal `l` is less than `l`. -/
theorem otp_mem {c l : V} (hl : IsCard l) (hc : ∀ α, α ∈ c → IsOrd α) (h : SizeLt c l) :
    col c c ∈ l := by
  refine ((isOrd_otp hc).mem_or_subset hl.1).resolve_right fun h1 => ?_
  obtain ⟨α, hα, h2⟩ := h
  refine hl.2 α hα ((leC_of_subset h1).trans (.trans ?_ h2))
  rw [col_eq]
  exact (repl_leC _).trans (leC_of_subset fun z hz => (mem_inter.1 hz).1)

/-- The application of the Kunen inconsistency in the proof of Proposition 2.5: an elementary map
that fixes `l` and moves some ordinal below `l` does not fix a cofinal subset of `l` of order type
less than `l`. Otherwise it fixes the order type of the subset, hence all ordinals below the order
type and all elements of the subset, and then all ordinals below `l`. -/
theorem ElemMap.otp_notMem {m j l c : V} (H : ElemMap m j) (hl : IsCard l) (hsub : Vs l ⊆ m)
    (hne : ∃ α, α ∈ l ∧ app j α ≠ α) (hcm : c ∈ m) (hjc : app j c = c) (hcl : c ⊆ l)
    (hcof : ∀ α, α ∈ l → ∃ β, β ∈ c ∧ α ∈ β) : col c c ∉ l := fun ho => by
  obtain ⟨hlim, -⟩ := H.isLim_of_moved hl hne
  obtain ⟨κ, hκ, hc⟩ := H.exists_crit hl.1 hsub hne
  have hm : ∀ {α}, α ∈ l → α ∈ m := fun hα => hsub _ (ord_mem_Vs hlim hα)
  have hO := (H.map₁ (F := fun _ c => col c c) (by prove_up) hcm).2
  rw [hjc] at hO
  -- the elements of `c` are fixed
  have hfix : ∀ β, β ∈ c → app j β = β := fun β hβ => by
    have h1 := H.app_ord_eq hlim hsub ho hO (col_mem_col hβ hβ)
    rw [(H.map₂ (F := fun _ c β => col c β) (by prove_up) hcm (hm (hcl β hβ))).2, hjc] at h1
    exact (isExt_of_isOrd fun α hα => hl.1.mem (hcl α hα)).col_inj
      (H.app_mem_of_mem hcm hjc (hm (hcl β hβ)) hβ) hβ h1
  obtain ⟨β, hβ, hκβ⟩ := hcof κ hκ
  have h1 := H.app_ord_eq hlim hsub (hcl β hβ) (hfix β hβ) hκβ
  exact mem_irrefl κ (by have h2 := hc.2; rwa [h1] at h2)

/-- If the embeddings that witness that `l` is exacting can be chosen to fix the set `y`, then no
cofinal subset of `l` of order type less than `l` is definable from `l` and `y`. -/
theorem otp_notMem_of_witnesses {F : ∀ A : ZModel.{u}, A → A → A}
    (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {y l : V} (hl : IsCard l)
    (h : ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ → ∃ X j, IsWitness l ζ X j ∧ y ∈ X ∧ app j y = y)
    (hcl : F ⟨V⟩ l y ⊆ l) (hcof : ∀ α, α ∈ l → ∃ β, β ∈ F ⟨V⟩ l y ∧ α ∈ β) :
    col (F ⟨V⟩ l y) (F ⟨V⟩ l y) ∉ l := by
  have hF' : ∀ {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → UT g →
      UT fun A c => F A (f A c) (g A c) := fun {m f g} hf hg =>
    hF.subst (t := fun i A c => ![f A c, g A c] i) fun i => by
      fin_cases i <;> [exact hf; exact hg]
  refine transfer (n := 2) (P := fun A _ c => IsCard (c 0) → (∀ ζ, IsOrd ζ → c 0 ∈ ζ →
    rk (c 1) ∈ ζ → ∃ X j, IsWitness (c 0) ζ X j ∧ c 1 ∈ X ∧ app j (c 1) = c 1) →
      F A (c 0) (c 1) ⊆ c 0 → (∀ α, α ∈ c 0 → ∃ β, β ∈ F A (c 0) (c 1) ∧ α ∈ β) →
      col (F A (c 0) (c 1)) (F A (c 0) (c 1)) ∉ c 0) (by prove_up)
    (fun W _ _ δ c Θ _ hΘ _ hc => ?_) isReg_omega ![l, y] hl h hcl hcof
  clear h hl hcl hcof
  have hc0 := hc 0
  have hc1 := hc 1
  revert hc0 hc1
  generalize c 0 = l, c 1 = y
  intro hlV hyΘ hl h hcl hcof
  have hΘO := hΘ.isLim.1
  obtain ⟨X, j, hw, hyX, hjy⟩ := h Θ hΘO ((ord_mem_Vs_iff hΘO hl.1).1 hlV) ((mem_Vs hΘO).1 hyΘ)
  have H := hw.elemMap hΘ.reflects
  obtain ⟨hcm, hjc⟩ := H.map₂ hF hw.2.2.1 hyX
  rw [hw.2.2.2.2.2, hjy] at hjc
  exact H.otp_notMem hl hw.2.1 hw.2.2.2.2.1 hcm hjc hcl hcof

/-- **Proposition 2.5(1)** (`lemma:regularity-1`). If the cardinal `l` is `γ`-cover exacting for a
cardinal `γ`, then `γ ≥ l`, and `l` is singular of countable cofinality. -/
theorem proposition2_5_1 {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l) :
    l ⊆ γ ∧ IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := by
  have hl := h.1
  obtain ⟨hsing, a, hal, haω, hcof⟩ := h.isExacting.isSing
  refine ⟨(hγ.1.mem_or_subset hl.1).resolve_left fun hγl => ?_, hsing, a, hal, haω, hcof⟩
  have hωl : omega ∈ l := isOrd_omega.mem_of_subset hl.1 hsing.2.1 fun h => by
    exact hsing.2.2 (h ▸ isReg_omega)
  have h3 : ∀ x, ∃ y, x ∈ y ∧ y ≼ᶜ γ ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk y ∈ ζ →
      ∃ X j, IsWitness l ζ X j ∧ x ∈ X ∧ y ∈ X ∧ app j y = y := ((lemma2_4 hγ hl).out 1 3).1 h
  obtain ⟨y, hay, hyγ, hy⟩ := h3 a
  -- the union of the countable subsets of `l` in `y`
  have hmem : ∀ z, z ∈ sUnion (sep y fun b => b ⊆ l ∧ b ≼ᶜ omega) ↔
      ∃ b, (b ∈ y ∧ b ⊆ l ∧ b ≼ᶜ omega) ∧ z ∈ b := fun z => by
    rw [mem_sUnion]; exact exists_congr fun b => and_congr_left fun _ => mem_sep
  have hcl : sUnion (sep y fun b => b ⊆ l ∧ b ≼ᶜ omega) ⊆ l := fun z hz => by
    obtain ⟨b, ⟨-, hb, -⟩, hz⟩ := (hmem z).1 hz; exact hb z hz
  refine otp_notMem_of_witnesses (F := fun _ l y => sUnion (sep y fun b => b ⊆ l ∧ b ≼ᶜ omega))
    (by prove_up) (y := y) hl (fun ζ hζ hl hyζ =>
      let ⟨X, j, h1, _, h2⟩ := hy ζ hζ hl hyζ; ⟨X, j, h1, h2⟩) hcl (fun α hα => ?_)
    (otp_mem hl (fun α hα => hl.1.mem (hcl α hα)) ?_)
  · obtain ⟨β, hβ, hαβ⟩ := hcof α hα
    exact ⟨β, (hmem β).2 ⟨a, ⟨hay, hal, haω⟩, hβ⟩, hαβ⟩
  · -- its size is at most `max(γ, ω)`
    obtain ⟨μ, hμ, h1, h2⟩ : ∃ μ, μ ∈ l ∧ γ ⊆ μ ∧ omega ⊆ μ := by
      rcases hγ.1.mem_or_subset isOrd_omega with h | h
      · exact ⟨_, hωl, isOrd_omega.1 _ h, Subset.refl _⟩
      · exact ⟨γ, hγl, Subset.refl _, h⟩
    refine ⟨μ, hμ, .trans (leC_of_subset (y := bigU (sep y fun b => b ⊆ l ∧ b ≼ᶜ omega)
      fun b => b) fun z hz => ?_) (.trans (bigU_leC (l := μ) (by prove_def) fun b hb => ?_)
        (.trans (prod_leC (.trans (leC_of_subset fun z hz => ?_)
          (hyγ.trans (leC_of_subset h1))) (.refl μ)) (square_leC (leC_of_subset h2))))⟩
    · obtain ⟨b, hb, hz⟩ := mem_sUnion.1 hz
      exact (mem_bigU).2 ⟨b, hb, hz⟩
    · exact ((mem_sep (P := fun b => b ⊆ l ∧ b ≼ᶜ omega)).1 hb).2.2.trans (leC_of_subset h2)
    · exact ((mem_sep (P := fun b => b ⊆ l ∧ b ≼ᶜ omega)).1 hz).1

/-- **Proposition 2.5(2)** (`lemma:regularity-2`). If the cardinal `l` is exacting relative to the set
`Y`, then `l` is regular in `HOD_{Y}`. -/
theorem proposition2_5_2 {Y l : V} (h : IsExactingRel Y l) : IsRegIn (HD Y) l := by
  have hl := h.1
  have hw : ∀ ζ, IsOrd ζ → l ∈ ζ → rk Y ∈ ζ →
      ∃ X j, IsWitness l ζ X j ∧ Y ∈ X ∧ app j Y = Y := fun ζ hζ hlζ hY => by
    obtain ⟨X, j, hw⟩ := h.2 ζ hζ hlζ (hζ.1 _ hY)
    exact ⟨X, j, hw.isWitness, hw.mem hζ ((mem_Vs hζ).2 hY)⟩
  have hlim := hl.isLim (hl.1.1 _ h.isExacting.omega_mem)
  refine ⟨hlim, fun α hα f hf hfl => ?_⟩
  by_contra hcon
  -- the range of `f` is a short cofinal subset of `l` that is definable from `Y` and an ordinal
  let 𝒜 : V → Prop := fun c => c ⊆ l ∧ (∀ α, α ∈ l → ∃ β, β ∈ c ∧ α ∈ β) ∧ col c c ∈ l
  have hex : ∃ c, IsOD Y c ∧ 𝒜 c := by
    have hr : ∀ z, z ∈ ran f ↔ ∃ ξ, ξ ∈ α ∧ z = app f ξ := fun z => by
      rw [mem_ran]
      constructor
      · rintro ⟨ξ, hξ⟩
        have h1 := (opair_mem_prod.1 (hfl.1 _ hξ)).1
        exact ⟨ξ, h1, (hfl.opair_mem_iff h1).1 hξ⟩
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hfl.opair_app_mem hξ⟩
    have hrl : ran f ⊆ l := fun z hz => by
      obtain ⟨ξ, hξ, rfl⟩ := (hr z).1 hz; exact hfl.app_mem hξ
    refine ⟨ran f, hf.isOD.op₁ (F := fun _ f => ran f) (by prove_up), hrl, fun β hβ => ?_,
      otp_mem hl (fun β hβ => hl.1.mem (hrl β hβ)) ⟨α, hα, ?_⟩⟩
    · by_contra h1
      refine hcon ⟨succ β, hlim.2.2 β hβ, fun ξ hξ => ?_⟩
      refine ((hl.1.mem (hfl.app_mem hξ)).mem_succ_iff (hl.1.mem hβ)).2 ?_
      exact ((hl.1.mem hβ).not_mem_iff (hl.1.mem (hfl.app_mem hξ))).1 fun h2 =>
        h1 ⟨_, (hr _).2 ⟨ξ, hξ, rfl⟩, h2⟩
    · exact leC_of_surj (F := fun ξ => app f ξ) fun z hz => by
        obtain ⟨ξ, hξ, rfl⟩ := (hr z).1 hz; exact ⟨ξ, hξ, rfl⟩
  -- the least such subset in the canonical order
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := pick_spec hex
  exact otp_notMem_of_witnesses (F := fun _ l Y => pick Y fun c => c ⊆ l ∧
    (∀ α, α ∈ l → ∃ β, β ∈ c ∧ α ∈ β) ∧ col c c ∈ l) (by prove_up) hl hw h1 h2 h3

/-- An exacting cardinal is regular in `HOD` and singular in the universe
(`claim:regularInHOD`). -/
theorem IsExacting.isRegIn_HOD {l : V} (h : IsExacting l) : IsRegIn (HD ∅) l ∧ IsSing l :=
  ⟨proposition2_5_2 h.isExactingRel_empty, h.isSing.1⟩

/-- If there is an exacting cardinal, then `V ≠ HOD` (`claim:VneHOD`). -/
theorem IsExacting.exists_not_HOD {l : V} (h : IsExacting l) : ∃ x : V, ¬ HD ∅ x := by
  by_contra hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.isRegIn_HOD
  exact h3.2.2 ⟨h1, fun α hα f hf => h2 α hα f (by_contra fun h4 => hcon ⟨f, h4⟩) hf⟩

/-- The cardinal `κ` is `ω₁`-strongly compact if and only if for every cardinal `l ≥ κ` there are a
nontrivial elementary embedding `j : V → M` and `s ∈ M` such that `j[l] ⊆ s` and `|s|^M < j(κ)`
(`claim:embeddings`). -/
theorem isOmega1StronglyCompact_iff {κ : V} (hκ : IsCard κ) : IsOmega1StronglyCompact κ ↔
    ∀ l, IsCard l → κ ⊆ l → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ (∃ x, j x ≠ x) ∧
      ∃ s, M s ∧ (∀ α, α ∈ l → j α ∈ s) ∧ SizeLtIn M s (j κ) := by
  refine ⟨fun h l hl hκl => ?_, fun h => ⟨hκ, fun l hl hκl => ?_⟩⟩
  · obtain ⟨U, hU⟩ := h.2 l hl hκl
    obtain ⟨j, M, hj, s, hs, hsl, hsκ⟩ := hU.exists_isEmbedding
    refine ⟨j, M, hj, ?_, s, hs, hsl, hsκ⟩
    -- the identity would give a cover of `l` of size less than `κ`
    by_contra hid
    push Not at hid
    obtain ⟨α, hα, f, -, hf⟩ := hsκ
    rw [hid] at hα
    exact hl.2 α (hκl α hα) ((leC_of_subset fun α hα => hid α ▸ hsl α hα).trans ⟨f, hf⟩)
  · obtain ⟨j, M, hj, -, s, hs, hsl, hsκ⟩ := h l hl hκl
    exact hj.exists_isFineUltrafilter hs hsl hsκ

/-- A strongly compact cardinal is `ω₁`-strongly compact (`claim:stronglyCompact`). -/
theorem IsStronglyCompact.isOmega1StronglyCompact {κ : V} (h : IsStronglyCompact κ) :
    IsOmega1StronglyCompact κ :=
  ⟨h.1, fun l hl hκl => let ⟨U, hU, _⟩ := h.2.2 l hl hκl; ⟨U, hU⟩⟩

end CoverExacting
