module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# On cover exacting cardinals: statements

P. Lücke, A. Poveda, *On cover exacting cardinals*, arXiv:2611.20299v1.

**Setting.** `V` is an arbitrary model of ZFC: a structure for the language `L` with one binary
relation symbol `∈` that satisfies `IsZFC`, which lists the axioms of ZFC as statements about `V`.
Separation and replacement range over the predicates that first-order formulas with parameters in
`V` define (`DP`). A theorem about all models of ZFC is a theorem of ZFC, by the completeness
theorem.

Every notion of set theory is defined inside `V`: `opair x y`, `power x`, `omega`, `Vs α` and so on
are the pair, the power set, the set of natural numbers and the rank-initial segment `V_α` of `V`,
not of Lean. In particular, elementary submodels and elementary embeddings are elements of `V`, and
their elementarity is expressed through the satisfaction relation of `V`.

**Conventions.**

* `x ≼ᶜ y`: there is an injection of `x` into `y`. `SizeLt x κ`: `x` injects into some `α ∈ κ`.
  `IsCard κ`, `IsReg κ`, `IsSing κ`: `κ` is a cardinal, an infinite regular cardinal, an infinite
  singular cardinal. For ordinals `α ∈ β` is `α < β`, and `α ⊆ β` is `α ≤ β`.
* `cardSucc κ` is `κ⁺` and `cardSuccOmega κ` is `κ^{+ω}`, for an infinite cardinal `κ`.
* `SatP M P c` is the set of the finite sequences of elements of `M` that satisfy the formula coded
  by `c ∈ V_ω` in the structure `(M, ∈, P)`, and `Sat M c` the same for `(M, ∈)`. A finite sequence
  `s` is a function with domain `n ∈ omega` and gives the values of the variables `v₀, …, v_{n-1}`.
* `IsElemSubP X M P`: `(X, X ∩ P)` is an elementary submodel of `(M, P)`. `IsElemEmbP j M P N Q`:
  `j` is an elementary embedding of `(M, P)` in `(N, Q)`. `IsElemSub` and `IsElemEmb` are the same
  without predicates.
* `IsCoverExacting γ l`: the cardinal `l` is `γ`-cover exacting. `IsExactingRel Y l`: the cardinal
  `l` is exacting relative to `Y`. The paper prints `X ≺ V_ζ` in these definitions. The intended
  condition, which is that of the source of the definitions (G. Goldberg, *Consistency beyond the
  Kunen inconsistency*, Definitions 2.6, 3.1 and 3.2) and which the proofs use, is that
  `(X, X ∩ Y)` is an elementary submodel of `(V_ζ, Y)`. It implies the printed condition.
* `HD Y x`: the set `x` belongs to `HOD_{Y}`, that is, each element of the transitive closure of
  `{x}` is definable from `Y` and ordinals in some `V_α`.
* `IsRegIn N κ`, `SizeLtIn N x κ`, `IsSuccCardIn N κ`: `κ` is regular, `x` has size less than `κ`,
  and `κ` is a successor cardinal, in the sense of the inner model `N`.
* `IsFineUltrafilter U κ X`: `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`.
* `IsEmbedding j M`: `j` is an elementary embedding of the universe in the transitive class `M`; both
  are definable with parameters.

**Theorems.**

* `main_theorem`: the theorem of the introduction. There is no `γ`-cover exacting cardinal above an
  `ω₁`-strongly compact cardinal.
* `answer_to_question`: the answer to Goldberg's question, for strongly compact cardinals.
* `lemma2_4`, `proposition2_5_1`, `proposition2_5_2`: the paper's Lemma 2.4 and Proposition 2.5.
* `isOmega1StronglyCompact_iff`: the characterization of `ω₁`-strongly compact cardinals by
  elementary embeddings of the universe.
* `proposition3_1`: the paper's Proposition 3.1 (Covering).
* `solovay_splitting`: the classical fact of Solovay that the paper uses.
* `theorem3_2`: the first part of the paper's Theorem 3.2; the second part is `main_theorem`.
* `corollary3_3`: the paper's Corollary 3.3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The graph of `f` is definable over `V`, with parameters. -/
def DT {n : ℕ} (f : (Fin n → V) → V) : Prop :=
  (Set.univ : Set V).DefinableFun L f

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The rank of a set: the least ordinal above the ranks of its elements. -/
noncomputable def rk (x : V) : V := recV (fun x g => bigU x fun y => succ (app g y)) x

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

/-- `κ` is a cardinal: an ordinal that injects into none of its elements. -/
def IsCard (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ → ¬ κ ≼ᶜ α

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The name given to a term by the names of its variables. -/
def tv {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (v : Fin n → V) : V := t.realize (Sum.elim Empty.elim v)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {W : Type v} [L.Structure W]

/-- The truth of an atomic formula. -/
def ARel : ∀ {l : ℕ}, Rel l → (Fin l → V) → Prop
  | _, .mem, w => w 0 ∈ w 1

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {W : Type v} [L.Structure W]
variable [IsZF V]

open Classical in
/-- The least ordinal with the property `P`, or `∅` if there is none. -/
noncomputable def lst (P : V → Prop) : V :=
  if h : ∃ β, IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

end

section

variable {V : Type u} [L.Structure V] [IsZ V] {n : ℕ}

/-- The set of subsets of `X` of size less than `δ`. -/
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the
parts of the formula. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

/-- The finite sequence with the values `c 0, …, c (n - 1)`. -/
noncomputable def sq : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, c => snoc (sq fun i : Fin n => c i.castSucc) (c (Fin.last n))

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- Recursion on the natural numbers. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

end

end SetModel

namespace CoverExacting

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The least ordinal that does not inject into `x`. For an infinite cardinal `κ` this is the
successor cardinal `κ⁺`. -/
noncomputable def cardSucc (x : V) : V := lst fun μ => ¬ μ ≼ᶜ x

/-- The cardinal `κ^{+ω}`: the supremum of `κ`, `κ⁺`, `κ⁺⁺`, …. -/
noncomputable def cardSuccOmega (x : V) : V := bigU omega (natRec x fun _ y => cardSucc y)

/-- `θ` is a singular cardinal. -/
def IsSing (θ : V) : Prop := IsCard θ ∧ omega ⊆ θ ∧ ¬ IsReg θ

/-- `C` is a closed unbounded subset of the ordinal `δ`: it contains every nonzero `α < δ` in which
it is unbounded. -/
def IsClub (C δ : V) : Prop :=
  C ⊆ δ ∧ (∀ α, α ∈ δ → ∃ β, β ∈ C ∧ α ∈ β) ∧
    ∀ α, α ∈ δ → ∅ ∈ α → (∀ β, β ∈ α → ∃ η, η ∈ C ∧ η ∈ α ∧ β ∈ η) → α ∈ C

/-- `S` is stationary in `δ`: it meets every closed unbounded subset of `δ`. -/
def IsStationary (S δ : V) : Prop := ∀ C, IsClub C δ → ∃ α, α ∈ S ∧ α ∈ C

/-- The set of the limit ordinals below `δ` that have a countable cofinal subset. -/
noncomputable def cofOmega (δ : V) : V :=
  sep δ fun α => ∅ ∈ α ∧ ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η

end

end CoverExacting

namespace SetModel

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The number `2^m (2n + 1)`, a code of the pair of `m` and `n`. -/
noncomputable def pr (m n : V) : V := natRec (succ (dbl n)) (fun _ r => dbl r) m

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The truth of `φ` with all quantifiers restricted to the class `N`. -/
def RC (N : V → Prop) : ∀ {n : ℕ}, L.BoundedFormula Empty n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, c => tv s c = tv t c
  | _, .rel r ts, c => ARel r fun i => tv (ts i) c
  | _, .imp φ ψ, c => RC N φ c → RC N ψ c
  | _, .all φ, c => ∀ x, N x → RC N φ (Fin.snoc c x)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The hereditarily finite set with the number `n`: `hfe 0 = ∅` and
`hfe (pr m k) = {hfe m} ∪ hfe k`. -/
noncomputable def hfe (n : V) : V := recV (fun n g => sep (ran g ∪ sUnion (ran g)) fun x =>
  ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ (x = app g m ∨ x ∈ app g k)) n

/-- `z` is the only element of `V_α` for which the formula with the number `n` holds in `(V_α, ∈)`
at `P`, `β` and `z`. -/
def IsDefAt (α β n P z : V) : Prop :=
  P ∈ Vs α ∧ z ∈ Vs α ∧ β ∈ Vs α ∧ ∀ y, y ∈ Vs α → (y = z ↔ sq ![P, β, y] ∈ Sat (Vs α) (hfe n))

/-- The set `z` is ordinal definable from `P`. -/
def IsOD (P z : V) : Prop := ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The set `z` is hereditarily ordinal definable from `P`. -/
def HD (P z : V) : Prop := ∀ u, u ∈ tc (upair z z) → IsOD P u

end

end SetModel

namespace CoverExacting

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `κ` is an infinite regular cardinal in the class `N`. -/
def IsRegIn (N : V → Prop) (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, N f → IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is a cardinal in the class `N`. -/
def IsCardIn (N : V → Prop) (κ : V) : Prop :=
  IsOrd κ ∧ ∀ α, α ∈ κ → ¬ ∃ f, N f ∧ IsInj f κ α

/-- The set `x` has size less than `κ` in the class `N`. -/
def SizeLtIn (N : V → Prop) (x κ : V) : Prop := ∃ α, α ∈ κ ∧ ∃ f, N f ∧ IsInj f x α

/-- The least ordinal that does not inject into `x` by an element of the class `N`. For an infinite
cardinal `κ` of `N` this is `κ⁺` in the sense of `N`. -/
noncomputable def cardSuccIn (N : V → Prop) (x : V) : V := lst fun μ => ¬ ∃ f, N f ∧ IsInj f μ x

/-- `κ` is a successor cardinal in the class `N`. -/
def IsSuccCardIn (N : V → Prop) (κ : V) : Prop := ∃ μ, IsCardIn N μ ∧ κ = cardSuccIn N μ

/-- The pair `(N, V)` has the **`(ω₁, κ)`-cover property at `α`**: every countable subset of `α` is
covered by a subset of `α` that belongs to `N` and has size less than `κ` in `N`. -/
def HasCoverProperty (N : V → Prop) (κ α : V) : Prop :=
  ∀ σ, σ ⊆ α → σ ≼ᶜ omega → ∃ τ, N τ ∧ τ ⊆ α ∧ σ ⊆ τ ∧ SizeLtIn N τ κ

/-- The function `j` is an elementary embedding of the universe in the transitive class `M`. The
function and the class are definable with parameters, and the elementarity is that of each formula
of the language of set theory. -/
structure IsEmbedding (j : V → V) (M : V → Prop) : Prop where
  def_j : DT fun c : Fin 1 → V => j (c 0)
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  mem : ∀ x, M (j x)
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
    RC M φ (fun i => j (c i)) ↔ φ.Realize Empty.elim c

/-- `s` satisfies the formula coded by `c` in `(M, ∈, P)`; `g` gives the assignments that satisfy
the parts of the formula. The code `⟨4, i⟩` stands for `P(vᵢ)`. -/
def SatStepP (M P c g s : V) : Prop :=
  SatStep M c g s ∨ ∃ i, c = opair (succ (succ (succ (succ ∅)))) i ∧ app s i ∈ P

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈, P)`. -/
noncomputable def SatP (M P c : V) : V := recT (fun c g => sep (FinSeq M) (SatStepP M P c g)) c

/-- `X` is an elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

/-- `(X, ∈, X ∩ P)` is an elementary submodel of `(M, ∈, P)`. -/
def IsElemSubP (X M P : V) : Prop :=
  X ⊆ M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ SatP X (X ∩ P) c ↔ s ∈ SatP M P c)

/-- `j` is an elementary embedding of `(M, ∈, P)` in `(N, ∈, Q)`. -/
def IsElemEmbP (j M P N Q : V) : Prop :=
  IsFunc j M N ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ SatP M P c ↔ cmp j s ∈ SatP N Q c)

/-- `X` is an elementary submodel of `V_ζ` with `V_l ∪ {l} ⊆ X`, and `j : X → V_ζ` is an elementary
embedding with `j ↾ l ≠ id` and `j(l) = l`. -/
def IsWitness (l ζ X j : V) : Prop :=
  IsElemSub X (Vs ζ) ∧ Vs l ⊆ X ∧ l ∈ X ∧ IsElemEmb j X (Vs ζ) ∧ (∃ α, α ∈ l ∧ app j α ≠ α) ∧
    app j l = l

/-- `(X, X ∩ Y)` is an elementary submodel of `(V_ζ, Y)` with `V_l ∪ {l} ⊆ X`, and
`j : (X, X ∩ Y) → (V_ζ, Y)` is an elementary embedding with `j ↾ l ≠ id` and `j(l) = l`. -/
def IsWitnessP (l ζ Y X j : V) : Prop :=
  IsElemSubP X (Vs ζ) Y ∧ Vs l ⊆ X ∧ l ∈ X ∧ IsElemEmbP j X (X ∩ Y) (Vs ζ) Y ∧
    (∃ α, α ∈ l ∧ app j α ≠ α) ∧ app j l = l

/-- **Definition 2.2.** The cardinal `l` is **`γ`-cover exacting**: for all `ζ > l` and `y ∈ V_ζ`
there are `Y ⊆ V_ζ` of size at most `γ` with `y ∈ Y`, an elementary submodel `(X, X ∩ Y)` of
`(V_ζ, Y)` with `V_l ∪ {l} ⊆ X`, and an elementary embedding `j : (X, X ∩ Y) → (V_ζ, Y)` with
`j ↾ l ≠ id` and `j(l) = l`. -/
def IsCoverExacting (γ l : V) : Prop :=
  IsCard l ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → ∀ y, y ∈ Vs ζ →
    ∃ Y, Y ⊆ Vs ζ ∧ Y ≼ᶜ γ ∧ y ∈ Y ∧ ∃ X j, IsWitnessP l ζ Y X j

/-- **Definition 2.3.** The cardinal `l` is **exacting relative to `Y`**: for every
`ζ ≥ max(l + 1, rank Y)` there are an elementary submodel `(X, X ∩ Y)` of `(V_ζ, Y)` with
`V_l ∪ {l} ⊆ X` and an elementary embedding `j : (X, X ∩ Y) → (V_ζ, Y)` with `j ↾ l ≠ id` and
`j(l) = l`. -/
def IsExactingRel (Y l : V) : Prop :=
  IsCard l ∧ ∀ ζ, IsOrd ζ → l ∈ ζ → rk Y ⊆ ζ → ∃ X j, IsWitnessP l ζ Y X j

/-- `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`, the set of the subsets of `X` of size less
than `κ`. -/
structure IsFineUltrafilter (U κ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk κ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk κ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk κ X → A ∈ U ∨ Pk κ X \ A ∈ U
  complete : ∀ f, IsFunc f omega U → sep (Pk κ X) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk κ X) (fun s => x ∈ s) ∈ U

/-- **Definition 2.6** (Bagaria and Magidor). The cardinal `κ` is **`ω₁`-strongly compact**: for
every cardinal `l ≥ κ` there is a fine `ω₁`-complete ultrafilter on `P_κ(l)`. -/
def IsOmega1StronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l

/-- The cardinal `κ` is **strongly compact**: it is uncountable, and for every cardinal `l ≥ κ`
there is a fine `κ`-complete ultrafilter on `P_κ(l)`. -/
def IsStronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l ∧
    ∀ α f, α ∈ κ → IsFunc f α U → sep (Pk κ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U

end
end CoverExacting

/-! ### Theorems -/

namespace CoverExactingChallenge

open SetModel CoverExacting

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The main theorem**. If `κ` is an `ω₁`-strongly compact cardinal, then
no cardinal `l > κ` is `γ`-cover exacting for some cardinal `γ`. -/
theorem main_theorem {κ l γ : V} (hκ : IsOmega1StronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := by
  sorry

/-- **The answer to Goldberg's question**. There is no `γ`-cover exacting
cardinal above a strongly compact cardinal. -/
theorem answer_to_question {κ l γ : V} (hκ : IsStronglyCompact κ) (hl : κ ∈ l) (hγ : IsCard γ) :
    ¬ IsCoverExacting γ l := by
  sorry

/-- **Lemma 2.4**. For all cardinals `γ` and `l` the following are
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
  sorry

/-- **Proposition 2.5(1)**. If the cardinal `l` is `γ`-cover exacting for a
cardinal `γ`, then `γ ≥ l`, and `l` is singular of countable cofinality. -/
theorem proposition2_5_1 {γ l : V} (hγ : IsCard γ) (h : IsCoverExacting γ l) :
    l ⊆ γ ∧ IsSing l ∧ ∃ a, a ⊆ l ∧ a ≼ᶜ omega ∧ ∀ α, α ∈ l → ∃ β, β ∈ a ∧ α ∈ β := by
  sorry

/-- **Proposition 2.5(2)**. If the cardinal `l` is exacting relative to the set
`Y`, then `l` is regular in `HOD_{Y}`. -/
theorem proposition2_5_2 {Y l : V} (h : IsExactingRel Y l) : IsRegIn (HD Y) l := by
  sorry

/-- The cardinal `κ` is `ω₁`-strongly compact if and only if for every cardinal `l ≥ κ` there are a
nontrivial elementary embedding `j : V → M` and `s ∈ M` such that `j[l] ⊆ s` and `|s|^M < j(κ)`
(`claim:embeddings`). -/
theorem isOmega1StronglyCompact_iff {κ : V} (hκ : IsCard κ) : IsOmega1StronglyCompact κ ↔
    ∀ l, IsCard l → κ ⊆ l → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ (∃ x, j x ≠ x) ∧
      ∃ s, M s ∧ (∀ α, α ∈ l → j α ∈ s) ∧ SizeLtIn M s (j κ) := by
  sorry

/-- **Proposition 3.1**. Let `δ` be an uncountable regular cardinal, let `l ≤ δ` be
an ordinal, and let `⟨S_ξ : ξ < l⟩ ∈ HOD_{Y}` be a sequence of disjoint stationary subsets of
`δ ∩ cof(ω)`. If `κ ≤ δ` is a cardinal and there is a fine `ω₁`-complete ultrafilter on `P_κ(δ)`,
then `(HOD_{Y}, V)` has the `(ω₁, κ)`-cover property at `l`. -/
theorem proposition3_1 {Y δ l κ S : V} (hδ : IsReg δ) (hω : omega ∈ δ) (hl : IsOrd l) (hlδ : l ⊆ δ)
    (hS : HD Y S) (hSf : IsFn S l)
    (hSs : ∀ ξ, ξ ∈ l → app S ξ ⊆ cofOmega δ ∧ IsStationary (app S ξ) δ)
    (hSd : ∀ ξ, ξ ∈ l → ∀ η, η ∈ l → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η)
    (hκ : IsCard κ) (hκδ : κ ⊆ δ) (hU : ∃ U, IsFineUltrafilter U κ δ) :
    HasCoverProperty (HD Y) κ l := by
  sorry

/-- **Solovay's fact**: if the uncountable regular cardinal `κ` is a successor
cardinal in `HOD_{Y}`, then there is a partition of `κ ∩ cof(ω)` into `κ` many stationary subsets
that is an element of `HOD_{Y}`. -/
theorem solovay_splitting {Y κ : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (hs : IsSuccCardIn (HD Y) κ) :
    ∃ S, HD Y S ∧ IsFn S κ ∧ (∀ ξ, ξ ∈ κ → app S ξ ⊆ cofOmega κ ∧ IsStationary (app S ξ) κ) ∧
      (∀ ξ, ξ ∈ κ → ∀ η, η ∈ κ → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η) ∧
      ∀ α, α ∈ cofOmega κ → ∃ ξ, ξ ∈ κ ∧ α ∈ app S ξ := by
  sorry

/-- **Theorem 3.2**, first part. Let `l` be a cardinal that is `γ`-cover exacting for a
cardinal `γ ≥ l`. Then for no singular cardinal `θ > γ` there is a fine `ω₁`-complete ultrafilter on
`P_l(θ⁺)`. -/
theorem theorem3_2 {γ l θ : V} (hγ : IsCard γ) (hlγ : l ⊆ γ) (h : IsCoverExacting γ l)
    (hθ : IsSing θ) (hγθ : γ ∈ θ) : ¬ ∃ U, IsFineUltrafilter U l (cardSucc θ) := by
  sorry

/-- **Corollary 3.3**. If `κ ≤ γ` are cardinals and there is a fine `ω₁`-complete
ultrafilter on `P_κ(γ^{+ω+1})`, then no cardinal greater than `κ` is `γ`-cover exacting. -/
theorem corollary3_3 {κ γ : V} (hκ : IsCard κ) (hγ : IsCard γ) (hκγ : κ ⊆ γ)
    (hU : ∃ U, IsFineUltrafilter U κ (cardSucc (cardSuccOmega γ))) :
    ∀ l, κ ∈ l → ¬ IsCoverExacting γ l := by
  sorry

end CoverExactingChallenge
