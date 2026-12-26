module

public import CoverExacting.Section2
public import CoverExacting.External.BagariaMagidor.Embeddings
public import CoverExacting.External.Solovay1971.Splitting

/-!
# Section 3: The main result
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Covering -/

section Counting

/-- Disjoint sets that all meet a set `E` of limit points of `s` are at most as many as the elements
of `s`: the least element of `E` in the set `S_ξ` determines `ξ`, and the least element of `s` above
a limit point determines the limit point. -/
theorem leC_of_meets {T S E s : V} (hEo : ∀ p, p ∈ E → IsOrd p) (hso : ∀ b, b ∈ s → IsOrd b)
    (hE : ∀ p, p ∈ E → ∀ β, β ∈ p → ∃ η, η ∈ s ∧ η ∈ p ∧ β ∈ η)
    (hEs : ∀ p, p ∈ E → ∃ b, b ∈ s ∧ p ⊆ b) (hT : ∀ ξ, ξ ∈ T → ∃ p, p ∈ app S ξ ∧ p ∈ E)
    (hd : ∀ ξ, ξ ∈ T → ∀ η, η ∈ T → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η) : T ≼ᶜ s := by
  let p : V → V := fun ξ => lst fun p => p ∈ app S ξ ∧ p ∈ E
  let b : V → V := fun q => lst fun b => b ∈ s ∧ q ⊆ b
  have hp : ∀ ξ, ξ ∈ T → p ξ ∈ app S ξ ∧ p ξ ∈ E := fun ξ hξ => by
    obtain ⟨q, h1, h2⟩ := hT ξ hξ
    exact (lst_spec (P := fun p => p ∈ app S ξ ∧ p ∈ E) (hEo q h2) ⟨h1, h2⟩).2.1
  have hb : ∀ q, q ∈ E → (b q ∈ s ∧ q ⊆ b q) ∧ ∀ c, c ∈ b q → ¬ (c ∈ s ∧ q ⊆ c) := fun q hq => by
    obtain ⟨c, h1, h2⟩ := hEs q hq
    exact (lst_spec (P := fun b => b ∈ s ∧ q ⊆ b) (hso c h1) ⟨h1, h2⟩).2
  have hlt : ∀ q r, q ∈ E → r ∈ E → q ∈ r → b q ≠ b r := fun q r hq hr hqr h => by
    obtain ⟨η, h1, h2, h3⟩ := hE r hr q hqr
    have h4 : η ∈ b q := h ▸ (hb r hr).1.2 _ h2
    exact (hb q hq).2 η h4 ⟨h1, (hso η h1).1 q h3⟩
  refine leC_of (F := fun ξ => b (p ξ)) (fun ξ hξ => (hb _ (hp ξ hξ).2).1.1)
    (fun ξ η hξ hη h => ?_) (by change DT fun c => lst _; prove_def)
  have h1 := hp ξ hξ
  have h2 := hp η hη
  rcases (hEo _ h1.2).trichotomy (hEo _ h2.2) with h3 | h3 | h3
  · exact absurd h (hlt _ _ h1.2 h2.2 h3)
  · exact hd ξ hξ η hη _ h1.1 (h3 ▸ h2.1)
  · exact absurd h.symm (hlt _ _ h2.2 h1.2 h3)

/-- A set of ordinals in `HOD_{Y}` of size less than the cardinal `κ` has size less than `κ` in
`HOD_{Y}`: it is isomorphic to its order type, and the isomorphism belongs to `HOD_{Y}`. -/
theorem _root_.SetModel.HD.sizeLtIn {Y T κ : V} (hT : HD Y T) (hTo : ∀ α, α ∈ T → IsOrd α)
    (hκ : IsCard κ) (h : SizeLt T κ) : SizeLtIn (HD Y) T κ := by
  have h1 := otp_mem hκ hTo h
  have hfn : IsFunc (lam T fun ξ => col T ξ) T (col T T) :=
    (isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact col_mem_col hξ hξ
  refine ⟨col T T, h1, lam T fun ξ => col T ξ, ?_, hfn, fun ξ η hξ hη h2 => ?_⟩
  · refine HD.of_subset_prod (isOrd_rk T) (hκ.1.mem h1) (fun z hz => ?_)
      (hT.isOD.op₁ (F := fun _ T => lam T fun ξ => col T ξ) (by prove_up))
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_prod.1 (hfn.1 z hz)
    exact opair_mem_prod.2 ⟨by simpa [rk_ord (hTo ξ hξ)] using rk_mem hξ, hη⟩
  · rw [app_lam hξ, app_lam hη] at h2
    exact (isExt_of_isOrd hTo).col_inj hξ hη h2

end Counting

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

/-- The limit points below `δ_*` of a set that contains `j[δ]` form a closed unbounded subset
of `δ_*`. -/
theorem isClub_limitPoints (hj : IsEmbedding j M) {δ s : V} (hδ : IsReg δ) (hω : omega ∈ δ)
    (hs : ∀ α, α ∈ δ → j α ∈ s) :
    IsClub (sep (bigU δ j) fun p => ∅ ∈ p ∧ ∀ β, β ∈ p → ∃ η, η ∈ s ∧ η ∈ p ∧ β ∈ η)
      (bigU δ j) := by
  have hO := hδ.1.1
  have hD := isOrd_sup_map hj hO
  refine ⟨fun p hp => ((mem_sep).1 hp).1, fun α hα => ?_, fun α hα h0 h => ?_⟩
  · obtain ⟨α₀, hα₀, h1⟩ := (mem_sup_map hj).1 hα
    obtain ⟨η, hη, hηδ, h2⟩ := (isStationary_cofOmega (hδ.smallCard hω)).exists_mem
      (hδ.smallCard hω) hα₀
    refine ⟨j η, (mem_sep).2 ⟨map_mem_sup hj hδ.1 hηδ, ?_, fun β hβ => ?_⟩,
      (hj.isOrd_iff.2 (hO.mem hηδ)).trans h1 (hj.mem_iff.2 h2)⟩
    · have := hj.mem_iff.2 (mem_cofOmega.1 hη).2.1
      rwa [hj.map_empty] at this
    · obtain ⟨β₀, h3, h4⟩ := exists_mem_map_of_cofOmega hj hη hβ
      exact ⟨j β₀, hs β₀ (hO.trans h3 hηδ), hj.mem_iff.2 h3, h4⟩
  · refine (mem_sep).2 ⟨hα, h0, fun β hβ => ?_⟩
    obtain ⟨p, hp, hpα, hβp⟩ := h β hβ
    obtain ⟨η, h1, h2, h3⟩ := ((mem_sep).1 hp).2.2 β hβp
    exact ⟨η, h1, (hD.mem hα).trans h2 hpα, h3⟩

/-- **The first claim in the proof of Proposition 3.1** (`claim:T`): `T` belongs to `HOD_{j(Y)}` of
`M`, and its size there is less than `j(κ)`. -/
theorem proposition3_1_claim1 [IsZF (classSub M)] (hj : IsEmbedding j M) {Y δ l κ S s : V}
    (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ) (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hs : M s) (hsδ : ∀ α, α ∈ δ → j α ∈ s)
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
  -- there are at most `|s|` disjoint stationary subsets of `δ_*`
  let s' : classSub M := ⟨s, hs⟩ ∩ D
  have hs' : (s' : V) = s ∩ bigU δ j := e.map_inter _ _
  let E : classSub M := sep D fun p => ∅ ∈ p ∧ ∀ β, β ∈ p → ∃ η, η ∈ s' ∧ η ∈ p ∧ β ∈ η
  have hE : IsClub E D := by
    refine (isClub_iff hj.trans E D).1 ?_
    have h1 : (E : V) = sep (bigU δ j) fun p => ∅ ∈ p ∧ ∀ β, β ∈ p →
        ∃ η, η ∈ s ∩ bigU δ j ∧ η ∈ p ∧ β ∈ η := by
      refine e.map_sep (fun p _ => ?_)
      rw [← hs', ← e.map_empty, e.mem_iff, e.forall_mem]
      refine and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
      exact (e.exists_mem (x := s') (P := fun η => η ∈ e p ∧ e β ∈ η)).trans
        (exists_congr fun η => by rw [e.mem_iff, e.mem_iff])
    rw [h1]
    exact isClub_limitPoints hj hδ hω fun α hα =>
      mem_inter.2 ⟨hsδ α hα, map_mem_sup hj hδ.1 hα⟩
  have hTs : T ≼ᶜ s' := by
    refine leC_of_meets (S := S') (E := E) (fun p hp => hD.mem (hE.1 p hp))
      (fun b hb => hD.mem (mem_inter.1 hb).2) (fun p hp => ((mem_sep).1 hp).2.2)
      (fun p hp => ?_) (fun ξ hξ => ?_) fun ξ hξ η hη =>
        hdis ξ ((mem_sep).1 hξ).1 η ((mem_sep).1 hη).1
    · obtain ⟨q, hq, hpq⟩ := hE.2.1 p (hE.1 p hp)
      obtain ⟨η, h1, h2, h3⟩ := ((mem_sep).1 hq).2.2 p hpq
      exact ⟨η, h1, (hD.mem (mem_inter.1 h1).2).1 p h3⟩
    · obtain ⟨p, h1, h2⟩ := ((mem_sep).1 hξ).2 E hE
      exact ⟨p, (mem_inter.1 h1).1, h2⟩
  have hTκ : SizeLt T (hj.toFun κ) := by
    obtain ⟨α, hα, h1⟩ := (sizeLtIn_iff hj.trans ⟨s, hs⟩ (hj.toFun κ)).1 hsκ
    exact ⟨α, hα, hTs.trans (.trans (leC_of_subset fun z hz => (mem_inter.1 hz).1) h1)⟩
  rw [← hTeq]
  refine ⟨⟨hj.mem Y, T.property, hTHD⟩, ?_⟩
  obtain ⟨α, hα, f, hf, hfi⟩ := hTHD.sizeLtIn hTo hκM hTκ
  exact ⟨α, coe_mem_coe.2 hα, f, ⟨hj.mem Y, f.property, hf⟩, e.isInj_iff.2 hfi⟩

/-- **The second claim in the proof of Proposition 3.1** (`claim:jT`): `j[l] ⊆ T`. -/
theorem proposition3_1_claim2 (hj : IsEmbedding j M) {δ l S : V} (hδ : IsReg δ) (hω : omega ∈ δ)
    (hl : IsOrd l) (hlδ : l ⊆ δ) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ) :
    ∀ ξ, ξ ∈ l → j ξ ∈ coverT j M S l (bigU δ j) := by
  intro ξ hξ
  have hO := hδ.1.1
  have hD := isOrd_sup_map hj hO
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  refine (mem_coverT hj).2 ⟨hj.mem_iff.2 hξ, fun C _ hC => ?_⟩
  -- the ordinals `η < δ` such that `j(η)` is a limit of elements of `C` form an `ω`-club
  obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun α β => β ∈ δ ∧ ∃ γ, γ ∈ C ∧ j α ∈ γ ∧ γ ∈ j β) δ
    fun α hα => by
      obtain ⟨γ, hγ, h1⟩ := hC.2.1 _ (map_mem_sup hj hδ.1 hα)
      obtain ⟨β, hβ, h2⟩ := (mem_sup_map hj).1 (hC.1 γ hγ)
      exact ⟨β, hβ, γ, hγ, h1, h2⟩
  obtain ⟨hξc, hξs⟩ := hSs ξ hξ
  obtain ⟨η, hη, hηC⟩ := hξs _ (isClub_closurePoints (hδ.smallCard hω)
    (hf.isFunc fun α hα => (hf' α hα).1))
  obtain ⟨hηδ, h0, hcl⟩ := (mem_sep (P := fun η => ∅ ∈ η ∧ ∀ β, β ∈ η → app f β ∈ η)).1 hηC
  have hjη := map_mem_sup hj hδ.1 hηδ
  refine ⟨j η, mem_inter.2 ⟨?_, hjη⟩, hC.2.2 (j η) hjη ?_ fun β hβ => ?_⟩
  · rw [← hj.map_app]; exact hj.mem_iff.2 hη
  · have := hj.mem_iff.2 h0
    rwa [hj.map_empty] at this
  · obtain ⟨β₀, h1, h2⟩ := exists_mem_map_of_cofOmega hj (hξc η hη) hβ
    obtain ⟨-, γ, hγ, h3, h4⟩ := hf' β₀ (hO.trans h1 hηδ)
    have hjo := hD.mem hjη
    exact ⟨γ, hγ, hjo.trans h4 (hj.mem_iff.2 (hcl β₀ h1)), (hD.mem (hC.1 γ hγ)).trans h2 h3⟩

end Covering

/-- **Proposition 3.1** (`fact:covering`). Let `δ` be an uncountable regular cardinal, let `l ≤ δ` be
an ordinal, and let `⟨S_ξ : ξ < l⟩ ∈ HOD_{Y}` be a sequence of disjoint stationary subsets of
`δ ∩ cof(ω)`. If `κ ≤ δ` is a cardinal and there is a fine `ω₁`-complete ultrafilter on `P_κ(δ)`,
then `(HOD_{Y}, V)` has the `(ω₁, κ)`-cover property at `l`. -/
theorem proposition3_1 {Y δ l κ S : V} (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ)
    (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hU : ∃ U, IsFineUltrafilter U κ δ) :
    HasCoverProperty (HD Y) κ l := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨j, M, hj, s, hs, hsδ, hsκ⟩ := hU.exists_isEmbedding
  have := hj.isZFC
  obtain ⟨⟨hY, hT, h1⟩, α, hα, f, ⟨hY', hf, h2⟩, h3⟩ :=
    proposition3_1_claim1 hj hδ hω hl hlδ hS hSf hSs hSd hκ hκδ hs hsδ hsκ
  have h4 := proposition3_1_claim2 hj hδ hω hl hlδ hSf hSs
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
    ∃ τ, HD Y τ ∧ σ ⊆ τ ∧ (τ ≼ᶜ σ ∨ τ ≼ᶜ Y) := sorry

/-- **The second claim in the proof of Theorem 3.2** (`fact:computing`): if `θ` is a singular cardinal
greater than `|Y|`, and `Y` contains a well-order of `V_{θ⁺ + 1}`, then `θ⁺` is computed correctly
in `HOD_{Y}`. -/
theorem theorem3_2_claim2 {Y R γ θ : V} (hθ : IsSing θ) (hγ : γ ∈ θ) (hY : Y ≼ᶜ γ)
    (hR : IsWellOn R (Vs (succ (cardSucc θ)))) (hRY : R ∈ Y) :
    cardSuccIn (HD Y) θ = cardSucc θ := sorry

/-- **Theorem 3.2** (`thm:main`), first part. Let `l` be a cardinal that is `γ`-cover exacting for a
cardinal `γ ≥ l`. Then for no singular cardinal `θ > γ` there is a fine `ω₁`-complete ultrafilter on
`P_l(θ⁺)`. -/
theorem theorem3_2 {γ l θ : V} (hγ : IsCard γ) (hlγ : l ⊆ γ) (h : IsCoverExacting γ l)
    (hθ : IsSing θ) (hγθ : γ ∈ θ) : ¬ ∃ U, IsFineUltrafilter U l (cardSucc θ) := sorry

/-- **The lift in the proof of Theorem 3.2** (`claim:lift`): if `U` is a fine `ω₁`-complete
ultrafilter on `P_κ(X)` and `κ ≤ l`, then the sets `A ⊆ P_l(X)` with `A ∩ P_κ(X) ∈ U` form a fine
`ω₁`-complete ultrafilter on `P_l(X)`. -/
theorem IsFineUltrafilter.lift {U κ l X : V} (hU : IsFineUltrafilter U κ X) (hl : IsOrd l)
    (hκl : κ ⊆ l) :
    IsFineUltrafilter (sep (power (Pk l X)) fun A => A ∩ Pk κ X ∈ U) l X := sorry

/-- **Theorem 3.2** (`thm:main-second`), second part. If `κ` is an `ω₁`-strongly compact cardinal, then no
cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem theorem3_2_second {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l)
    (hγ : IsCard γ) : ¬ IsCoverExacting γ l := sorry

/-- **Corollary 3.3** (`cor:successor`). If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete
ultrafilter on `P_κ(γ^{+ω+1})`, then no cardinal greater than `κ` is `γ`-cover exacting. -/
theorem corollary3_3 {κ γ : V} (hκ : IsCard κ) (hγ : IsCard γ) (hκγ : κ ⊆ γ)
    (hU : ∃ U, IsFineUltrafilter U κ (cardSucc (cardSuccOmega γ))) :
    ∀ l, κ ∈ l → ¬ IsCoverExacting γ l := sorry

end CoverExacting
