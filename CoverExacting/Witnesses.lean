module

public import CoverExacting.Defs
public import SetModel.Embeddings.Transfer
public import SetModel.Embeddings.KunenInconsistency

/-!
# The embeddings that witness exactness

Let `X` be an elementary submodel of a rank-initial segment that reflects all formulas, with
`V_l ⊆ X`, and let `j : X → V_Θ` be an elementary embedding with `j(l) = l` and `j ↾ l ≠ id`.

* `IsWitnessP.mem`: if `Y ∈ V_Θ` and `j` is elementary for the predicate `Y`, then `Y ∈ X` and
  `j(Y) = Y`.
* `ElemMap.isWitnessP`: if `j` fixes `ζ` and `Y`, then its restriction to `X ∩ V_ζ` witnesses the
  exactness of `l` relative to `Y` at `ζ`.
* `ElemMap.app_eq_of_mem`: by the Kunen inconsistency, `j` is the identity on `V_{μ+2}` if it fixes
  `μ < l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace CoverExacting

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {l ζ Y X j Θ : V}

theorem IsWitnessP.isWitness (h : IsWitnessP l ζ Y X j) : IsWitness l ζ X j :=
  ⟨h.1.isElemSub, h.2.1, h.2.2.1, h.2.2.2.1.isElemEmb, h.2.2.2.2⟩

/-- An embedding that is elementary for the predicate `Y ∈ V_ζ` fixes the set `Y`. -/
theorem IsWitnessP.mem (h : IsWitnessP l ζ Y X j) (hζ : IsOrd ζ) (hY : Y ∈ Vs ζ) :
    Y ∈ X ∧ app j Y = Y := by
  have hT := isTrans_Vs hζ
  have hYX := h.1.pred_mem hT hY
  exact ⟨hYX, h.2.2.2.1.app_pred hT hYX (hT _ hY)⟩

/-- The elementary map given by a witness at a rank-initial segment that reflects all formulas. -/
noncomputable def IsWitness.elemMap (h : IsWitness l Θ X j)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) : ElemMap X j :=
  .of_isElem h.1 h.2.2.2.1 hr

variable {m : V}

/-- The restriction of `j` to `X ∩ V_ζ` witnesses the exactness of `l` relative to `Y` at `ζ`, if
`j` fixes `ζ` and `Y`. -/
theorem _root_.SetModel.ElemMap.isWitnessP (H : ElemMap m j) (hl : IsOrd l) (hsub : Vs l ⊆ m)
    (hlm : l ∈ m) (hne : ∃ α, α ∈ l ∧ app j α ≠ α) (hjl : app j l = l) (hζ : IsOrd ζ) (hlζ : l ∈ ζ)
    (hζm : ζ ∈ m) (hjζ : app j ζ = ζ) (hY : Y ∈ m) (hjY : app j Y = Y) :
    IsWitnessP l ζ Y (m ∩ Vs ζ) (lam (m ∩ Vs ζ) (app j)) := by
  have h0 : ∅ ∈ ζ := isOrd_empty.mem_of_subset_of_mem hζ
    (fun z hz => (notMem_empty z hz).elim) hlζ
  have hlV : l ∈ Vs ζ := (ord_mem_Vs_iff hζ hl).2 hlζ
  have hsub' : Vs l ⊆ m ∩ Vs ζ := fun x hx =>
    mem_inter.2 ⟨hsub x hx, Vs_mono hl hζ (hζ.1 _ hlζ) x hx⟩
  obtain ⟨α, hα, hαj⟩ := hne
  refine ⟨H.isElemSubP_inter hζm hY h0, hsub', mem_inter.2 ⟨hlm, hlV⟩,
    H.isElemEmbP_restrict hζm hY h0 hjζ hjY, ⟨α, hα, ?_⟩, ?_⟩
  · rwa [app_lam (hsub' _ ((ord_mem_Vs_iff hl (hl.mem hα)).2 hα))]
  · rwa [app_lam (mem_inter.2 ⟨hlm, hlV⟩)]

/-- The ordinals below a fixed ordinal are mapped below it. -/
theorem _root_.SetModel.ElemMap.app_mem_of_mem (H : ElemMap m j) (hl : l ∈ m) (hjl : app j l = l)
    {α : V} (hα : α ∈ m) (h : α ∈ l) : app j α ∈ l := by
  have := (H.mem_iff_mem hα hl).2 h
  rwa [hjl] at this

theorem _root_.SetModel.ElemMap.isOrd (H : ElemMap m j) {α : V} (hα : α ∈ m) (h : IsOrd α) :
    IsOrd (app j α) :=
  (H.iff₁ (P := fun _ x => IsOrd x) (by prove_up) hα).2 h

/-- The least ordinal below `l` that `j` moves. -/
theorem _root_.SetModel.ElemMap.exists_crit (H : ElemMap m j) (hl : IsOrd l) (hsub : Vs l ⊆ m)
    (hne : ∃ α, α ∈ l ∧ app j α ≠ α) : ∃ κ, κ ∈ l ∧ IsCrit j κ := by
  have hm : ∀ {α}, α ∈ l → α ∈ m := fun hα => hsub _ ((ord_mem_Vs_iff hl (hl.mem hα)).2 hα)
  obtain ⟨κ, hκ, hκj, hmin⟩ := exists_minimal (x := l) (P := fun α => app j α ≠ α) hne
  have h2 : ∀ β, β ∈ κ → app j β = β := fun β hβ => by
    by_contra h2; exact hmin β hβ (hl.trans hβ hκ) h2
  refine ⟨κ, hκ, h2, ?_⟩
  rcases (hl.mem hκ).trichotomy (H.isOrd (hm hκ) (hl.mem hκ)) with h3 | h3 | h3
  · exact h3
  · exact (hκj h3.symm).elim
  · have h4 := h2 _ h3
    exact (hκj ((H.eq_iff_eq (hm (hl.trans h3 hκ)) (hm hκ)).1 h4)).elim

end ZF

section ZFC

variable [IsZFC V] {l m j : V}

/-- A cardinal below which an elementary map moves some ordinal is an uncountable limit ordinal. -/
theorem _root_.SetModel.ElemMap.isLim_of_moved (H : ElemMap m j) (hl : IsCard l)
    (hne : ∃ α, α ∈ l ∧ app j α ≠ α) : IsLim l ∧ SetModel.omega ∈ l := by
  obtain ⟨α, hα, hαj⟩ := hne
  have h1 : SetModel.omega ⊆ α := ((hl.1.mem hα).mem_or_subset isOrd_omega).resolve_left fun h =>
    hαj (H.nat h).2
  have h2 := isOrd_omega.mem_of_subset_of_mem hl.1 h1 hα
  exact ⟨hl.isLim (hl.1.1 _ h2), h2⟩

/-- By the Kunen inconsistency, an elementary map that fixes `μ < l` is the identity
on `V_{μ+2}`. -/
theorem _root_.SetModel.ElemMap.app_eq_of_mem (H : ElemMap m j) (hl : IsLim l) (hsub : Vs l ⊆ m)
    {μ : V} (hμ : μ ∈ l) (hjμ : app j μ = μ) {x : V} (hx : x ∈ Vs (succ (succ μ))) :
    app j x = x := by
  have h1 := hl.2.2 _ (hl.2.2 _ hμ)
  have hm : ∀ {α}, α ∈ l → α ∈ m := fun hα => hsub _ (ord_mem_Vs hl hα)
  have h2 : app j (succ (succ μ)) = succ (succ μ) := by
    rw [(H.map₁ (F := fun _ x => succ x) (by prove_up) (hm (hl.2.2 _ hμ))).2,
      (H.map₁ (F := fun _ x => succ x) (by prove_up) (hm hμ)).2, hjμ]
  have h3 : Vs (succ (succ μ)) ⊆ m := Subset.trans (Vs_mono (hl.1.mem h1) hl.1 (hl.1.1 _ h1)) hsub
  have h4 := H.isElemEmb_restrict (hm h1) h3
  rw [h2] at h4
  have h5 := kunen_inconsistency (hl.1.mem hμ) h4 x hx
  rwa [app_lam hx] at h5

/-- An elementary map that fixes `μ < l` fixes the elements of `μ`. -/
theorem _root_.SetModel.ElemMap.app_ord_eq (H : ElemMap m j) (hl : IsLim l) (hsub : Vs l ⊆ m)
    {μ : V} (hμ : μ ∈ l) (hjμ : app j μ = μ) {α : V} (hα : α ∈ μ) : app j α = α := by
  have hμO := hl.1.mem hμ
  exact H.app_eq_of_mem hl hsub hμ hjμ ((ord_mem_Vs_iff hμO.succ.succ (hμO.mem hα)).2
    (mem_succ.2 (.inl (mem_succ.2 (.inl hα)))))

end ZFC

end CoverExacting
