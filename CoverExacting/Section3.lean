module

public import SetModel.Embeddings.SingularCardinals
public import CoverExacting.Section2
public import CoverExacting.External.BagariaMagidor.Embeddings
public import SetModel.Embeddings.Splitting

/-!
# Section 3: The main result
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Covering -/

section Covering

variable {j : V → V} {M : V → Prop}

/-- The set `T` of the proof of Proposition 3.1: the indices `ξ < j(l)` such that `T_ξ ∩ δ_*` is
stationary in `δ_*` in the sense of `M`, where `⟨T_ξ⟩ = j(⟨S_ξ⟩)`. -/
noncomputable def coverT (j : V → V) (M : V → Prop) (S l δ' : V) : V :=
  sep (j l) fun ξ => IsStationaryIn M (app (j S) ξ ∩ δ') δ'

theorem mem_coverT (hj : IsEmbedding j M) {S l δ' ξ : V} : ξ ∈ coverT j M S l δ' ↔
    ξ ∈ j l ∧ IsStationaryIn M (app (j S) ξ ∩ δ') δ' := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => M (f c) := hj.dp
  exact mem_sep (by unfold IsStationaryIn; prove_def)

/-- The supremum `δ_*` of `j[δ]`. -/
theorem mem_sup_map (hj : IsEmbedding j M) {δ γ : V} :
    γ ∈ bigU δ j ↔ ∃ α, α ∈ δ ∧ γ ∈ j α := mem_bigU hj.def_j

theorem isOrd_sup_map (hj : IsEmbedding j M) {δ : V} (hδ : IsOrd δ) : IsOrd (bigU δ j) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨α, hα, h⟩ := (mem_sup_map hj).1 hy
    exact (mem_sup_map hj).2 ⟨α, hα, (hj.isOrd_iff.2 (hδ.mem hα)).trans hz h⟩
  · obtain ⟨α, hα, h⟩ := (mem_sup_map hj).1 hy
    exact ((hj.isOrd_iff.2 (hδ.mem hα)).mem h).1

theorem map_mem_sup (hj : IsEmbedding j M) {δ α : V} (hδ : IsLim δ) (hα : α ∈ δ) :
    j α ∈ bigU δ j :=
  (mem_sup_map hj).2 ⟨succ α, hδ.2.2 α hα, hj.mem_iff.2 (mem_succ.2 (.inr rfl))⟩

/-- The embedding is continuous at the ordinals of cofinality `ω`. -/
theorem exists_mem_map_of_cofOmega (hj : IsEmbedding j M) {δ α γ : V} (hα : α ∈ cofOmega δ)
    (hγ : γ ∈ j α) : ∃ β, β ∈ α ∧ γ ∈ j β := by
  have := hj.isZFC
  obtain ⟨-, -, a, ha, haα, hcof⟩ := mem_cofOmega.1 hα
  have h1 := (hj.up_iff (P := fun A c => ∀ β : A, β ∈ c 0 → ∃ η, η ∈ c 1 ∧ β ∈ η) (by prove_up)
    ![α, a]).2 hcof
  obtain ⟨η, h2, h3⟩ := h1 ⟨γ, hj.trans _ _ (hj.mem α) hγ⟩ (coe_mem_coe.1 hγ)
  obtain ⟨β, hβ, h4⟩ := (hj.mem_map_of_countable ha).1 (coe_mem_coe.2 h2)
  exact ⟨β, haα β hβ, h4 ▸ coe_mem_coe.2 h3⟩

/-- The ordinal `δ_*` has uncountable cofinality: its cofinality is `δ`. -/
theorem uncountableCof_sup_map (hj : IsEmbedding j M) {δ : V} (hδ : IsReg δ) (hω : omega ∈ δ) :
    UncountableCof (bigU δ j) := by
  refine ⟨isOrd_sup_map hj hδ.1.1, ?_, fun a ha haω => ?_⟩
  · have := map_mem_sup hj hδ.1 (hδ.1.1.trans empty_mem_omega hω)
    rwa [hj.map_empty] at this
  · have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun η α => α ∈ δ ∧ η ∈ j α) a fun η hη =>
      (mem_sup_map hj).1 (ha η hη)
    obtain ⟨β, hβ, h1⟩ := (hδ.smallCard hω).bounded ⟨omega, hω, haω⟩ (F := fun η => app g η)
      (by prove_def) fun η hη => (hg η hη).1
    exact ⟨j β, map_mem_sup hj hδ.1 hβ, fun η hη =>
      (hj.isOrd_iff.2 (hδ.1.1.mem hβ)).trans (hg η hη).2 (hj.mem_iff.2 (h1 η hη))⟩

/-- The ordinal `δ_*` has uncountable cofinality in `M`. -/
theorem uncountableCof_sup_map_in (hj : IsEmbedding j M) {δ : V} (hδ : IsReg δ) (hω : omega ∈ δ) :
    have := hj.isZFC
    UncountableCof (⟨bigU δ j, hj.ord_mem (isOrd_sup_map hj hδ.1.1)⟩ : classSub M) := by
  have := hj.isZFC
  let e := classEmb hj.trans
  obtain ⟨h1, h2, h3⟩ := uncountableCof_sup_map hj hδ hω
  refine ⟨(e.isOrd_iff (x := ⟨bigU δ j, _⟩)).1 h1, ?_, fun a ha ⟨f, hf⟩ => ?_⟩
  · refine e.mem_iff.1 ?_
    rw [e.map_empty]; exact h2
  · obtain ⟨β, hβ, h4⟩ := h3 (e a) (e.subset_iff.2 ha)
      ⟨e f, by have := e.isInj_iff.2 hf; rwa [e.map_omega] at this⟩
    exact ⟨⟨β, hj.trans _ _ (hj.ord_mem h1) hβ⟩, coe_mem_coe.1 hβ, fun η hη =>
      coe_mem_coe.1 (h4 η (coe_mem_coe.2 hη))⟩

/-- `cof^M(δ_*) < j(κ)`, in the proof of Proposition 3.1 (`claim:cofinality`): if `s ∈ M` contains
`j[δ]` and `|s|^M < j(κ)`, then `s ∩ δ_*` is a cofinal subset of `δ_*` in `M` of size less than
`j(κ)`. -/
theorem proposition3_1_cofinality (hj : IsEmbedding j M) {δ κ s : V} (hδ : IsReg δ) (hs : M s)
    (hsδ : ∀ α, α ∈ δ → j α ∈ s) (hsκ : SizeLtIn M s (j κ)) :
    ∃ a, M a ∧ a ⊆ bigU δ j ∧ (∀ α, α ∈ bigU δ j → ∃ β, β ∈ a ∧ α ∈ β) ∧ SizeLtIn M a (j κ) := by
  have := hj.isZFC
  let e := classEmb hj.trans
  let D : classSub M := ⟨bigU δ j, hj.ord_mem (isOrd_sup_map hj hδ.1.1)⟩
  let a : classSub M := ⟨s, hs⟩ ∩ D
  have ha : (a : V) = s ∩ bigU δ j := e.map_inter _ _
  refine ⟨a, a.property, fun z hz => (mem_inter.1 (ha ▸ hz)).2, fun α hα => ?_, ?_⟩
  · obtain ⟨α₀, hα₀, h1⟩ := (mem_sup_map hj).1 hα
    exact ⟨j α₀, ha ▸ mem_inter.2 ⟨hsδ α₀ hα₀, map_mem_sup hj hδ.1 hα₀⟩, h1⟩
  · obtain ⟨α, hα, h1⟩ := (sizeLtIn_iff hj.trans ⟨s, hs⟩ (hj.toFun κ)).1 hsκ
    exact (sizeLtIn_iff hj.trans a (hj.toFun κ)).2
      ⟨α, hα, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h1⟩

/-- `δ_* < j(δ)`, and `j` is nontrivial, in the proof of Proposition 3.1 (`claim:deltaStar`): `j(δ)`
is regular in `M` and `cof^M(δ_*) < j(κ) ≤ j(δ)`. -/
theorem proposition3_1_deltaStar (hj : IsEmbedding j M) {δ κ s : V} (hδ : IsReg δ)
    (hω : omega ∈ δ) (hκδ : κ ⊆ δ) (hs : M s) (hsδ : ∀ α, α ∈ δ → j α ∈ s)
    (hsκ : SizeLtIn M s (j κ)) : bigU δ j ∈ j δ ∧ ∃ x, j x ≠ x := by
  have := hj.isZFC
  let e := classEmb hj.trans
  have hO := hδ.1.1
  have hsup := isOrd_sup_map hj hO
  have hle : bigU δ j ⊆ j δ := fun γ hγ => by
    obtain ⟨α, hα, h1⟩ := (mem_sup_map hj).1 hγ
    exact (hj.isOrd_iff.2 hO).trans h1 (hj.mem_iff.2 hα)
  have hne : bigU δ j ≠ j δ := fun h => by
    obtain ⟨a, ha, haδ, hcof, hsm⟩ := proposition3_1_cofinality hj hδ hs hsδ hsκ
    obtain ⟨h1, h2, h3⟩ := (hj.up_iff (P := fun _ c => IsReg (c 0) ∧ omega ∈ c 0 ∧ c 1 ⊆ c 0)
      (by prove_up) ![δ, κ]).2 ⟨hδ, hω, hκδ⟩
    obtain ⟨α, hα, h4⟩ := (sizeLtIn_iff hj.trans ⟨a, ha⟩ (hj.toFun κ)).1 hsm
    let a' : classSub M := ⟨a, ha⟩
    have h5 : a' ⊆ hj.toFun δ := fun z hz => coe_mem_coe.1 (hle _ (haδ _ (coe_mem_coe.2 hz)))
    refine IsReg.not_cofinal h1 h2 h5 ⟨α, h3 α hα, h4⟩ fun β hβ => ?_
    obtain ⟨η, h5, h6⟩ := hcof β (h ▸ coe_mem_coe.2 hβ)
    exact ⟨⟨η, hj.trans _ _ ha h5⟩, coe_mem_coe.1 h5, coe_mem_coe.1 h6⟩
  have h1 : bigU δ j ∈ j δ := ((hsup.subset_iff (hj.isOrd_iff.2 hO)).1 hle).resolve_right hne
  refine ⟨h1, ?_⟩
  by_contra hid
  push Not at hid
  rw [hid δ] at h1
  have h2 := map_mem_sup hj hδ.1 h1
  rw [hid] at h2
  exact mem_irrefl _ h2

/-- **The first claim in the proof of Proposition 3.1** (`claim:T`): `T` belongs to `HOD_{j(Y)}` of
`M`, and its size there is less than `j(κ)`. -/
theorem proposition3_1_claim1 [IsZF (classSub M)] (hj : IsEmbedding j M) {Y δ l κ S s : V}
    (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hS : HD Y S)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hs : M s) (hsδ : ∀ α, α ∈ δ → j α ∈ s)
    (hsκ : SizeLtIn M s (j κ)) :
    HODIn M (j Y) (coverT j M S l (bigU δ j)) ∧
      SizeLtIn (HODIn M (j Y)) (coverT j M S l (bigU δ j)) (j κ) := by
  have := hj.isZFC
  have hdM : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => M (f c) := hj.dp
  let e := classEmb hj.trans
  have hDo := isOrd_sup_map hj hδ.1.1
  let D : classSub M := ⟨bigU δ j, hj.ord_mem hDo⟩
  have hD : IsOrd D := (e.isOrd_iff (x := D)).1 hDo
  let S' := hj.toFun S
  -- the set `T`, defined in `M`
  let T : classSub M := sep (hj.toFun l) fun ξ => IsStationary (app S' ξ ∩ D) D
  have hTeq : (T : V) = coverT j M S l (bigU δ j) := by
    refine e.map_sep (fun ξ _ => ?_) (by prove_def) (by unfold IsStationaryIn; prove_def)
    have h1 : ((app S' ξ ∩ D : classSub M) : V) = app (j S) ξ ∩ bigU δ j :=
      (e.map_inter _ _).trans (congrArg (· ∩ bigU δ j) (e.map_app _ _))
    change IsStationaryIn M (app (j S) ξ ∩ bigU δ j) (bigU δ j) ↔ _
    rw [← h1]
    exact isStationaryIn_iff hj.trans _ D
  have hSM : HD (hj.toFun Y) S' :=
    (hj.up_iff (P := fun _ c => HD (c 0) (c 1)) (by prove_up) ![Y, S]).2 hS
  have hlM : IsOrd (hj.toFun l) := (e.isOrd_iff (x := hj.toFun l)).1 (hj.isOrd_iff.2 hl)
  have hTo : ∀ ξ, ξ ∈ T → IsOrd ξ := fun ξ hξ => hlM.mem ((mem_sep).1 hξ).1
  have hTHD : HD (hj.toFun Y) T := by
    refine HD.of_subset ?_ fun ξ hξ => .ord (hTo ξ hξ)
    exact hSM.isOD.op₃ (F := fun A S l D => sep l fun ξ : A => IsStationary (app S ξ ∩ D) D)
      (by prove_up) (.ord hlM) (.ord hD)
  have hκM : IsCard (hj.toFun κ) :=
    (hj.up_iff (P := fun _ c => IsCard (c 0)) (by prove_up) ![κ]).2 hκ
  have hdis := (hj.up_iff (P := fun A c => ∀ ξ : A, ξ ∈ c 0 → ∀ η : A, η ∈ c 0 → ∀ α : A,
    α ∈ app (c 1) ξ → α ∈ app (c 1) η → ξ = η) (by prove_up) ![l, S]).2 hSd
  -- in `M` there are fewer than `j(κ)` disjoint stationary subsets of `δ_*`, by `cof^M(δ_*) < j(κ)`
  have hTκ : SizeLt T (hj.toFun κ) := by
    obtain ⟨a, ha, haD, hcof, hsm⟩ := proposition3_1_cofinality hj hδ hs hsδ hsκ
    obtain ⟨α, hα, h1⟩ := (sizeLtIn_iff hj.trans ⟨a, ha⟩ (hj.toFun κ)).1 hsm
    let a' : classSub M := ⟨a, ha⟩
    have haD' : a' ⊆ D := fun z hz => coe_mem_coe.1 (haD _ (coe_mem_coe.2 hz))
    have hcof' : ∀ β, β ∈ D → ∃ η, η ∈ a' ∧ β ∈ η := fun β hβ => by
      obtain ⟨η, h5, h6⟩ := hcof β (coe_mem_coe.2 hβ)
      exact ⟨⟨η, hj.trans _ _ ha h5⟩, coe_mem_coe.1 h5, coe_mem_coe.1 h6⟩
    have hu : UncountableCof D := uncountableCof_sup_map_in hj hδ hω
    have h2 : T ≼ᶜ a' := hu.leC_of_stationary (S := fun ξ => app S' ξ ∩ D) haD' hcof'
      (fun ξ hξ => ((mem_sep).1 hξ).2) fun ξ hξ η hη α h2 h3 =>
        hdis ξ ((mem_sep).1 hξ).1 η ((mem_sep).1 hη).1 α (mem_inter.1 h2).1 (mem_inter.1 h3).1
    exact ⟨α, hα, h2.trans h1⟩
  rw [← hTeq]
  refine ⟨⟨hj.mem Y, T.property, hTHD⟩, ?_⟩
  obtain ⟨α, hα, f, hf, hfi⟩ := hTHD.sizeLtIn hTo hκM hTκ
  exact ⟨α, coe_mem_coe.2 hα, f, ⟨hj.mem Y, f.property, hf⟩, e.isInj_iff.2 hfi⟩

/-- The set `D` in the proof of the second claim (`claim:omegaClub`): if `C` is a closed unbounded
subset of `δ_*`, then `D = {α < δ : j(α) ∈ C}` is an `ω`-club in `δ`. -/
theorem proposition3_1_omegaClub (hj : IsEmbedding j M) {δ C : V} (hδ : IsReg δ) (hω : omega ∈ δ)
    (hC : IsClubIn C (bigU δ j)) : IsOmegaClub (sep δ fun α => j α ∈ C) δ := by
  have hO := hδ.1.1
  have hD := isOrd_sup_map hj hO
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hm : ∀ α, α ∈ sep δ (fun α => j α ∈ C) ↔ α ∈ δ ∧ j α ∈ C := fun α => mem_sep
  -- `j` is continuous at the ordinals of cofinality `ω`
  have hcl : ∀ η, η ∈ cofOmega δ → (∀ β, β ∈ η → ∃ γ, γ ∈ C ∧ γ ∈ j η ∧ j β ∈ γ) → j η ∈ C :=
    fun η hη h => by
      obtain ⟨hηδ, h0, -⟩ := mem_cofOmega.1 hη
      have hjη := map_mem_sup hj hδ.1 hηδ
      refine hC.2.2 (j η) hjη (by have := hj.mem_iff.2 h0; rwa [hj.map_empty] at this)
        fun β hβ => ?_
      obtain ⟨β₀, h1, h2⟩ := exists_mem_map_of_cofOmega hj hη hβ
      obtain ⟨γ, hγ, h3, h4⟩ := h β₀ h1
      exact ⟨γ, hγ, h3, (hD.mem (hC.1 γ hγ)).trans h2 h4⟩
  refine ⟨fun α hα => ((hm α).1 hα).1, fun α hα => ?_, fun η hη h => ?_⟩
  · obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun α β => β ∈ δ ∧ ∃ γ, γ ∈ C ∧ j α ∈ γ ∧ γ ∈ j β) δ
      fun α hα => by
        obtain ⟨γ, hγ, h1⟩ := hC.2.1 _ (map_mem_sup hj hδ.1 hα)
        obtain ⟨β, hβ, h2⟩ := (mem_sup_map hj).1 (hC.1 γ hγ)
        exact ⟨β, hβ, γ, hγ, h1, h2⟩
    have hsm := hδ.smallCard hω
    obtain ⟨η, h1, h2⟩ := ((isStationary_cofOmega hsm).tail hsm hα) _
      (isClubIn_closurePoints hsm (hf.isFunc fun α hα => (hf' α hα).1))
    obtain ⟨hη, hαη⟩ := (mem_sep (P := fun η => α ∈ η)).1 h1
    obtain ⟨hηδ, -, h3⟩ := (mem_sep (P := fun η => ∅ ∈ η ∧ ∀ β, β ∈ η → app f β ∈ η)).1 h2
    refine ⟨η, (hm η).2 ⟨hηδ, hcl η hη fun β hβ => ?_⟩, hαη⟩
    obtain ⟨-, γ, hγ, h4, h5⟩ := hf' β (hO.trans hβ hηδ)
    exact ⟨γ, hγ, (hj.isOrd_iff.2 (hO.mem hηδ)).trans h5 (hj.mem_iff.2 (h3 β hβ)), h4⟩
  · refine (hm η).2 ⟨(mem_cofOmega.1 hη).1, hcl η hη fun β hβ => ?_⟩
    obtain ⟨ζ, h1, h2, h3⟩ := h β hβ
    exact ⟨j ζ, ((hm ζ).1 h1).2, hj.mem_iff.2 h2, hj.mem_iff.2 h3⟩

/-- **The second claim in the proof of Proposition 3.1** (`claim:jT`): `j[l] ⊆ T`. -/
theorem proposition3_1_claim2 (hj : IsEmbedding j M) {δ l S : V} (hδ : IsReg δ) (hω : omega ∈ δ)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ) :
    ∀ ξ, ξ ∈ l → j ξ ∈ coverT j M S l (bigU δ j) := by
  intro ξ hξ
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  refine (mem_coverT hj).2 ⟨hj.mem_iff.2 hξ, fun C _ hC => ?_⟩
  obtain ⟨hξc, hξs⟩ := hSs ξ hξ
  obtain ⟨η, hη, hηξ⟩ := (proposition3_1_omegaClub hj hδ hω hC).exists_mem
    (hδ.smallCard hω).uncountableCof hξs hξc
  obtain ⟨hηδ, hηC⟩ := (mem_sep (P := fun α => j α ∈ C)).1 hη
  refine ⟨j η, mem_inter.2 ⟨?_, map_mem_sup hj hδ.1 hηδ⟩, hηC⟩
  rw [← hj.map_app]; exact hj.mem_iff.2 hηξ

end Covering

/-- **Proposition 3.1** (`fact:covering`). Let `δ` be an uncountable regular cardinal, let `l ≤ δ`
be an ordinal, and let `⟨S_ξ : ξ < l⟩ ∈ HOD_{Y}` be a sequence of disjoint stationary subsets of `δ
∩ cof(ω)`. If `κ ≤ δ` is a cardinal and there is a fine `ω₁`-complete ultrafilter on `P_κ(δ)`, then
`(HOD_{Y}, V)` has the `(ω₁, κ)`-cover property at `l`. -/
theorem proposition3_1 {Y δ l κ S : V} (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l)
    (hS : HD Y S)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hU : ∃ U, IsFineUltrafilter U κ δ) :
    HasCoverProperty (HD Y) κ l := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨j, M, hj, s, hs, hsδ, hsκ⟩ := hU.exists_isEmbedding
  have := hj.isZFC
  obtain ⟨⟨hY, hT, h1⟩, α, hα, f, ⟨hY', hf, h2⟩, h3⟩ :=
    proposition3_1_claim1 hj hδ hω hl hS hSd hκ hs hsδ hsκ
  have h4 := proposition3_1_claim2 hj hδ hω hSs
  intro σ hσl hσ
  -- the statement in `M` about `j(σ)`, witnessed by `T`
  refine (hj.up_iff (P := fun _ c => ∃ τ, HD (c 0) τ ∧ τ ⊆ c 1 ∧ c 2 ⊆ τ ∧
    ∃ α, α ∈ c 3 ∧ ∃ f, HD (c 0) f ∧ IsInj f τ α) (by prove_up) ![Y, l, σ, κ]).1
    ⟨⟨_, hT⟩, h1, fun ξ hξ => ?_, fun ξ hξ => ?_, ⟨α, hj.trans _ _ (hj.mem κ) hα⟩,
      coe_mem_coe.1 hα, ⟨f, hf⟩, h2, ((classEmb hj.trans).isInj_iff).1 h3⟩
  · exact coe_mem_coe.1 ((mem_coverT hj).1 (coe_mem_coe.2 hξ)).1
  · obtain ⟨ξ₀, h5, h6⟩ := (hj.mem_map_of_countable hσ).1 (coe_mem_coe.2 hξ)
    refine coe_mem_coe.1 ?_
    rw [h6]
    exact h4 ξ₀ (hσl ξ₀ h5)

/-! ### The main theorem -/

/-- **The first claim in the proof of Theorem 3.2** (`claim:cover`): if `Y` contains a well-order of
`V_α`, then every set of ordinals `σ ∈ V_α` is covered by some `τ ∈ HOD_{Y}` of size at most
`max(|σ|, |Y|)`. -/
theorem theorem3_2_claim1 {Y R α σ : V} (hα : IsOrd α) (hR : IsWellOn R (Vs α)) (hRY : R ∈ Y)
    (hσ : σ ∈ Vs α) (hσo : ∀ β, β ∈ σ → IsOrd β) :
    ∃ τ, HD Y τ ∧ σ ⊆ τ ∧ (τ ≼ᶜ σ ∨ τ ≼ᶜ Y) := by
  rcases mem_fins_or_omega_leC σ with hfin | hω
  · exact ⟨σ, .of_fins hfin hσo, Subset.refl σ, .inl (.refl σ)⟩
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card σ
  -- the sets of ordinals of size at most `|σ|` that have the rank of `σ` in the well-order `R'`
  let C : V → V := fun R' => sep (Vs α) fun t => IsWellOn R' (Vs α) ∧
    app (wrk R' (Vs α)) t = app (wrk R (Vs α)) σ ∧ t ≼ᶜ μ ∧ ∀ β, β ∈ t → IsOrd β
  have hC : ∀ R' t, t ∈ C R' ↔ t ∈ Vs α ∧ IsWellOn R' (Vs α) ∧
    app (wrk R' (Vs α)) t = app (wrk R (Vs α)) σ ∧ t ≼ᶜ μ ∧ ∀ β, β ∈ t → IsOrd β :=
    fun R' t => mem_sep
  have hCd : DT fun c : Fin 1 → V => sUnion (C (c 0)) := by
    change DT fun c : Fin 1 → V => sUnion (sep _ _); prove_def
  have hτ : ∀ z, z ∈ bigU Y (fun R' => sUnion (C R')) ↔ ∃ R', R' ∈ Y ∧ ∃ t, t ∈ C R' ∧ z ∈ t :=
    fun z => by
      rw [mem_bigU hCd]
      exact exists_congr fun R' => and_congr_right fun _ => mem_sUnion
  refine ⟨bigU Y fun R' => sUnion (C R'), ?_, fun β hβ => ?_, ?_⟩
  · refine HD.of_subset ?_ fun z hz => ?_
    · exact IsOD.of_UT (P := Y) (f := fun A c => bigU (c 0) fun R' : A => sUnion (sep (Vs (c 1))
        fun t : A => IsWellOn R' (Vs (c 1)) ∧ app (wrk R' (Vs (c 1))) t = c 2 ∧ t ≼ᶜ c 3 ∧
          ∀ β : A, β ∈ t → IsOrd β)) (by prove_up) (c := ![Y, α, app (wrk R (Vs α)) σ, μ])
        fun i => by
          fin_cases i
          · exact IsOD.self Y
          · exact .ord hα
          · exact .ord (hR.isOrd_wrk hσ)
          · exact .ord hμ.1
    · obtain ⟨R', -, t, ht, hz⟩ := (hτ z).1 hz
      exact .ord (((hC R' t).1 ht).2.2.2.2 z hz)
  · exact (hτ β).2 ⟨R, hRY, σ, (hC R σ).2 ⟨hσ, hR, rfl, h1, hσo⟩, hβ⟩
  · have h3 : bigU Y (fun R' => sUnion (C R')) ≼ᶜ prod Y μ := bigU_leC hCd fun R' _ => by
      by_cases h : ∃ t, t ∈ C R'
      · obtain ⟨t, ht⟩ := h
        obtain ⟨ht1, hR', ht2, ht3, -⟩ := (hC R' t).1 ht
        refine (leC_of_subset fun z hz => ?_).trans ht3
        obtain ⟨t', ht', hz⟩ := mem_sUnion.1 hz
        obtain ⟨h4, -, h5, -⟩ := (hC R' t').1 ht'
        exact hR'.wrk_inj h4 ht1 (h5.trans ht2.symm) ▸ hz
      · exact leC_of_subset fun z hz => by
          obtain ⟨t, ht, -⟩ := mem_sUnion.1 hz; exact absurd ⟨t, ht⟩ h
    have hωμ : omega ≼ᶜ μ := hω.trans h1
    rcases leC_total Y μ with h4 | h4
    · exact .inl (h3.trans ((prod_leC h4 (.refl μ)).trans ((square_leC hωμ).trans h2)))
    · exact .inr (h3.trans ((prod_leC (.refl Y) h4).trans (square_leC (hωμ.trans h4))))

/-- **The second claim in the proof of Theorem 3.2** (`fact:computing`): if `θ` is a singular
cardinal greater than `|Y|`, and `Y` contains a well-order of `V_{θ⁺ + 1}`, then `θ⁺` is computed
correctly in `HOD_{Y}`. -/
theorem theorem3_2_claim2 {Y R γ θ : V} (hθ : IsSing θ) (hγ : γ ∈ θ) (hY : Y ≼ᶜ γ)
    (hR : IsWellOn R (Vs (succ (cardSucc θ)))) (hRY : R ∈ Y) :
    cardSuccIn (HD Y) θ = cardSucc θ := by
  have hθω : omega ≼ᶜ θ := leC_of_subset hθ.2.1
  have hθO := hθ.1.1
  obtain ⟨hκs, hκ⟩ := cardSucc_spec hθω
  have hnot : ¬ ∃ f, HD Y f ∧ IsInj f (cardSucc θ) θ := fun ⟨f, _, hf⟩ =>
    mem_irrefl _ ((hκ _).2 ⟨hκs.isOrd, f, hf⟩)
  obtain ⟨hεO, h1, h2⟩ := lst_spec (P := fun μ => ¬ ∃ f, HD Y f ∧ IsInj f μ θ) hκs.isOrd hnot
  change IsOrd (cardSuccIn (HD Y) θ) at hεO
  change ¬ ∃ f, HD Y f ∧ IsInj f (cardSuccIn (HD Y) θ) θ at h1
  change ∀ γ, γ ∈ cardSuccIn (HD Y) θ → ¬ ¬ ∃ f, HD Y f ∧ IsInj f γ θ at h2
  generalize cardSuccIn (HD Y) θ = ε at hεO h1 h2
  rcases hεO.trichotomy hκs.isOrd with h3 | h3 | h3
  · exfalso
    -- a cofinal subset `σ` of `ε` of size less than `θ`, and a cover `τ` of `σ` in `HOD_{Y}`
    obtain ⟨σ, hσε, hσθ, hσ⟩ := exists_small_cofinal hθ hεO ((hκ ε).1 h3).2
    have hαO := hκs.isOrd.succ
    have hσV : σ ∈ Vs (succ (cardSucc θ)) := by
      refine (mem_Vs hαO).2 (((isOrd_rk σ).mem_succ_iff hκs.isOrd).2
        (rk_subset hκs.isOrd fun β hβ => ?_))
      rw [rk_ord (hεO.mem (hσε β hβ))]
      exact hκs.isOrd.trans (hσε β hβ) h3
    obtain ⟨τ, hτ, hστ, hτs⟩ :=
      theorem3_2_claim1 hαO hR hRY hσV fun β hβ => hεO.mem (hσε β hβ)
    have hτθ : SizeLt (τ ∩ ε) θ := by
      have h4 : SizeLt τ θ := by
        rcases hτs with h4 | h4
        · obtain ⟨α, hα, h5⟩ := hσθ; exact ⟨α, hα, h4.trans h5⟩
        · exact ⟨γ, hγ, h4.trans hY⟩
      obtain ⟨α, hα, h5⟩ := h4
      exact ⟨α, hα, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h5⟩
    let e := HM.emb Y
    obtain ⟨ε', hε'⟩ := HM.exists_ord Y hεO
    obtain ⟨θ', hθ'⟩ := HM.exists_ord Y hθO
    have hωθ' : omega ⊆ θ' := e.subset_iff.1 (by rw [e.map_omega, hθ']; exact hθ.2.1)
    have hε'O : IsOrd ε' := e.isOrd_iff.1 (hε' ▸ hεO)
    -- `ε` is a successor cardinal in `HOD_{Y}`, hence regular there
    have hsucc : cardSucc θ' = ε' := by
      obtain ⟨-, h5⟩ := cardSucc_spec (leC_of_subset hωθ')
      have h6 : ¬ ε' ≼ᶜ θ' := fun ⟨f, hf⟩ => h1 ⟨e f, f.property, by
        rw [← hε', ← hθ']; exact e.isInj_iff.2 hf⟩
      refine ext fun β => (h5 β).trans ⟨fun ⟨hβ, h7⟩ => ?_, fun hβ => ⟨hε'O.mem hβ, ?_⟩⟩
      · exact (hβ.mem_or_subset hε'O).resolve_right fun h8 => h6 ((leC_of_subset h8).trans h7)
      · obtain ⟨f, hf, hfi⟩ := not_not.1 (h2 _ (hε' ▸ e.mem_iff.2 hβ))
        exact ⟨⟨f, hf⟩, e.isInj_iff.1 (by rw [hθ']; exact hfi)⟩
    have hreg : SmallCard ε' := hsucc ▸ (cardSucc_spec (leC_of_subset hωθ')).1
    -- `τ ∩ ε` witnesses that `ε` is singular in `HOD_{Y}`
    let τ' : HM Y := ⟨τ, hτ⟩ ∩ ε'
    have hτ' : e τ' = τ ∩ ε := by rw [e.map_inter, hε']; rfl
    refine hreg.1.not_cofinal hreg.2.1 (a := τ') (fun z hz => (mem_inter.1 hz).2) ?_ fun β hβ => ?_
    · have h6 : HD Y (τ ∩ ε) := hτ' ▸ τ'.property
      obtain ⟨α, hα, f, hf, hfi⟩ :=
        h6.sizeLtIn (fun α hα => hεO.mem (mem_inter.1 hα).2) hθ.1 hτθ
      obtain ⟨α', h7, rfl⟩ := e.mem_map.1 (hθ' ▸ hα)
      have h8 : θ' ∈ ε' := hsucc ▸ mem_cardSucc_self (e.isOrd_iff.1 (hθ' ▸ hθO)) hωθ'
      exact ⟨α', hε'O.trans h7 h8, ⟨f, hf⟩, e.isInj_iff.1 (by rw [hτ']; exact hfi)⟩
    · have h7 : e (succ β) ∈ ε := hε' ▸ e.mem_iff.2 (hreg.succ_mem hβ)
      obtain ⟨η, h9, h10⟩ := hσ _ h7
      obtain ⟨η, h12, rfl⟩ := e.mem_map.1 (hτ' ▸ mem_inter.2 ⟨hστ η h9, hσε η h9⟩)
      exact ⟨η, h12, e.subset_iff.1 h10 β (mem_succ.2 (.inr rfl))⟩
  · exact h3
  · exact absurd hnot (h2 _ h3)

/-- **Theorem 3.2** (`thm:main`), first part. Let `l` be a cardinal that is `γ`-cover exacting for a
cardinal `γ ≥ l`. Then for no singular cardinal `θ > γ` there is a fine `ω₁`-complete ultrafilter on
`P_l(θ⁺)`. -/
theorem theorem3_2 {γ l θ : V} (hγ : IsCard γ) (hlγ : l ⊆ γ) (h : IsCoverExacting γ l)
    (hθ : IsSing θ) (hγθ : γ ∈ θ) : ¬ ∃ U, IsFineUltrafilter U l (cardSucc θ) := by
  intro hU
  have hl := h.1
  have hθω : omega ≼ᶜ θ := leC_of_subset hθ.2.1
  obtain ⟨hδs, hδ⟩ := cardSucc_spec hθω
  have hlδ : l ⊆ cardSucc θ := fun z hz =>
    hδs.isOrd.trans (hθ.1.1.trans (hlγ z hz) hγθ) (mem_cardSucc_self hθ.1.1 hθ.2.1)
  -- a set `Y` that contains a well-order of `V_α`, such that `l` is exacting relative to `Y`
  obtain ⟨R, hR⟩ := exists_isWellOn_univ (Vs (succ (cardSucc θ)))
  have h12 : IsCoverExacting γ l ↔ ∀ x, ∃ Y, x ∈ Y ∧ Y ≼ᶜ γ ∧ IsExactingRel Y l :=
    (lemma2_4 hγ hl).out 1 2
  obtain ⟨Y, hRY, hY, hrel⟩ := h12.1 h R
  -- a sequence of disjoint stationary subsets of `θ⁺ ∩ cof(ω)` in `HOD_{Y}`
  have hs : IsSuccCardIn (HD Y) (cardSucc θ) :=
    ⟨θ, ⟨hθ.1.1, fun α hα ⟨f, _, hf⟩ => hθ.1.2 α hα ⟨f, hf⟩⟩,
      (theorem3_2_claim2 hθ hγθ hY hR hRY).symm⟩
  obtain ⟨S, hS, hSf, hSs, hSd, -⟩ := solovay_splitting hδs.1 hδs.2.1 hs
  have hS' : HD Y (lam l fun ξ => app S ξ) := by
    refine HD.of_subset (IsOD.op₂ (F := fun _ S l => lam l fun ξ => app S ξ) (by prove_up)
      hS.isOD (.ord hl.1)) fun u hu => ?_
    obtain ⟨ξ, hξ, rfl⟩ := (mem_lam).1 hu
    exact hS.mem (hSf.opair_app_mem (hlδ ξ hξ))
  have hcov := proposition3_1 hδs.1 hδs.2.1 hl.1 hS'
    (fun ξ hξ => by rw [app_lam hξ]; exact hSs ξ (hlδ ξ hξ))
    (fun ξ hξ η hη => by rw [app_lam hξ, app_lam hη]; exact hSd ξ (hlδ ξ hξ) η (hlδ η hη))
    hl hU
  -- a countable cofinal subset of `l` is covered in `HOD_{Y}` by a set of size less than `l`
  obtain ⟨-, -, a, hal, haω, hcof⟩ := proposition2_5_1 hγ h
  obtain ⟨τ, hτ, hτl, haτ, α, hα, g, hg, hgi⟩ := hcov a hal haω
  -- hence `l` is singular in `HOD_{Y}`
  have hreg := proposition2_5_2 hrel
  let F : V → V := fun i => lst fun ξ => ξ ∈ τ ∧ app g ξ = i
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by change DT fun c => lst _; prove_def
  have hfn : IsFunc (lam α F) α l := (isFn_lam _ hFd).isFunc fun i hi => by
    rw [app_lam hi hFd]
    rcases lst_eq_iff.1 (rfl : F i = F i) with ⟨-, h1, -⟩ | ⟨-, h1⟩
    · exact hτl _ h1.1
    · rw [h1]; exact hreg.1.2.1.elim fun z hz => isOrd_empty.mem_of_subset_of_mem hl.1
        (fun w hw => absurd hw (notMem_empty w)) hz
  have hfY : HD Y (lam α F) := by
    refine HD.of_subset_prod (hl.1.mem hα) hl.1 hfn.1 ?_
    exact IsOD.op₃ (F := fun _ α τ g => lam α fun i => lst fun ξ => ξ ∈ τ ∧ app g ξ = i)
      (by prove_up) (.ord (hl.1.mem hα)) hτ.isOD hg.isOD
  obtain ⟨β, hβ, hb⟩ := hreg.2 α hα _ hfY hfn
  obtain ⟨η, hη, hβη⟩ := hcof β hβ
  have hητ := haτ η hη
  have h1 := hb _ (hgi.1.app_mem hητ)
  rw [app_lam (hgi.1.app_mem hητ) hFd] at h1
  have h2 : F (app g η) = η := by
    obtain ⟨-, h3, -⟩ := lst_spec (P := fun ξ => ξ ∈ τ ∧ app g ξ = app g η)
      (hl.1.mem (hal η hη)) ⟨hητ, rfl⟩
    exact hgi.2 _ _ h3.1 hητ h3.2
  rw [h2] at h1
  exact mem_asymm h1 hβη

/-- **The lift in the proof of Theorem 3.2** (`claim:lift`): if `U` is a fine `ω₁`-complete
ultrafilter on `P_κ(X)` and `κ ≤ l`, then the sets `A ⊆ P_l(X)` with `A ∩ P_κ(X) ∈ U` form a fine
`ω₁`-complete ultrafilter on `P_l(X)`. -/
theorem _root_.SetModel.IsFineUltrafilter.lift {U κ l X : V} (hU : IsFineUltrafilter U κ X)
    (hκl : κ ⊆ l) :
    IsFineUltrafilter (sep (power (Pk l X)) fun A => A ∩ Pk κ X ∈ U) l X := by
  have hP : Pk κ X ⊆ Pk l X := fun s hs => by
    obtain ⟨h1, α, hα, h2⟩ := mem_Pk.1 hs
    exact mem_Pk.2 ⟨h1, α, hκl α hα, h2⟩
  have hW : ∀ A, A ∈ sep (power (Pk l X)) (fun A => A ∩ Pk κ X ∈ U) ↔
      A ⊆ Pk l X ∧ A ∩ Pk κ X ∈ U := fun A => by rw [mem_sep, mem_power]
  have hr : ∀ A : V, A ∩ Pk κ X ⊆ Pk κ X := fun A z hz => (mem_inter.1 hz).2
  refine ⟨fun A hA => ((hW A).1 hA).1, fun h => ?_, fun A B hA hAB hB => (hW B).2 ⟨hB, ?_⟩,
    fun A hA => ?_, fun f hf => (hW _).2 ⟨fun s hs => ((mem_sep).1 hs).1, ?_⟩,
    fun x hx => (hW _).2 ⟨fun s hs => ((mem_sep).1 hs).1, ?_⟩⟩
  · have h1 := ((hW ∅).1 h).2
    rw [show (∅ : V) ∩ Pk κ X = ∅ from
      eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1] at h1
    exact hU.empty_notMem h1
  · exact hU.mono _ _ ((hW A).1 hA).2
      (fun z hz => mem_inter.2 ⟨hAB z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩) (hr B)
  · rcases hU.ultra _ (hr A) with h | h
    · exact .inl ((hW A).2 ⟨hA, h⟩)
    · refine .inr ((hW _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, hU.mono _ _ h (fun z hz => ?_) (hr _)⟩)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      exact mem_inter.2 ⟨mem_sdiff.2 ⟨hP z h1, fun h3 => h2 (mem_inter.2 ⟨h3, h1⟩)⟩, h1⟩
  · have hg : IsFunc (lam omega fun k => app f k ∩ Pk κ X) omega U :=
      (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact ((hW _).1 (hf.app_mem hk)).2
    refine hU.mono _ _ (hU.complete _ hg) (fun s hs => ?_) (hr _)
    obtain ⟨h1, h2⟩ := (mem_sep).1 hs
    refine mem_inter.2 ⟨(mem_sep).2 ⟨hP s h1, fun k hk => ?_⟩, h1⟩
    have h3 := h2 k hk
    rw [app_lam hk] at h3
    exact (mem_inter.1 h3).1
  · refine hU.mono _ _ (hU.fine x hx) (fun s hs => ?_) (hr _)
    obtain ⟨h1, h2⟩ := (mem_sep).1 hs
    exact mem_inter.2 ⟨(mem_sep).2 ⟨hP s h1, h2⟩, h1⟩

/-- **Theorem 3.2** (`thm:main-second`), second part. If `κ` is an `ω₁`-strongly compact cardinal,
then no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem theorem3_2_second {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l)
    (hγ : IsCard γ) : ¬ IsCoverExacting γ l := by
  intro h
  have hlγ := (proposition2_5_1 hγ h).1
  have hωγ : omega ⊆ γ := fun z hz => hlγ z (h.1.1.trans hz h.isExacting.omega_mem)
  have hθ := isSing_cardSuccOmega hγ hωγ
  have hγθ := self_mem_cardSuccOmega hγ hωγ
  have hδ := isCard_cardSucc (leC_of_subset hθ.2.1)
  obtain ⟨U, hU⟩ := hκ.2 _ hδ fun z hz =>
    hδ.1.trans (hθ.1.1.trans (hγ.1.trans hz (hlγ κ hl)) hγθ) (mem_cardSucc_self hθ.1.1 hθ.2.1)
  exact theorem3_2 hγ hlγ h hθ hγθ ⟨_, hU.lift (h.1.1.1 κ hl)⟩

/-- **Corollary 3.3** (`cor:successor`). If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete
ultrafilter on `P_κ(γ^{+ω+1})`, then no cardinal greater than `κ` is `γ`-cover exacting. -/
theorem corollary3_3 {κ γ : V} (hγ : IsCard γ)
    (hU : ∃ U, IsFineUltrafilter U κ (cardSucc (cardSuccOmega γ))) :
    ∀ l, κ ∈ l → ¬ IsCoverExacting γ l := by
  intro l hl h
  obtain ⟨U, hU⟩ := hU
  have hlγ := (proposition2_5_1 hγ h).1
  have hωγ : omega ⊆ γ := fun z hz => hlγ z (h.1.1.trans hz h.isExacting.omega_mem)
  exact theorem3_2 hγ hlγ h (isSing_cardSuccOmega hγ hωγ) (self_mem_cardSuccOmega hγ hωγ)
    ⟨_, hU.lift (h.1.1.1 κ hl)⟩

end CoverExacting
