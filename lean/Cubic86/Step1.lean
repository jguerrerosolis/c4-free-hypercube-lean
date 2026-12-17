import Cubic86.LinearPass
import Cubic86.LowRank

/-! Step 1 of the cubic theorem, together with the subset choices at the start of Step 2: a large set of
directions whose edge rules have a common `(s, t, a, b)` form contains two directions `i < j` that form a
`HomogPair`, with the rank threshold computed from the final parameters.

Invariant of the procedure: `g i` is determined by `(W, Q, l i, p i)` (`QSys.Explains`). The common rule
and all additive constants are chosen once, at the end, by the pigeonhole principle. -/

open Finset
namespace Cubic86

universe u v

/-! ### Degree of combinations -/

section Degree
variable {V : Type*} [AddCommGroup V] {κ : Type*} [Fintype κ]

theorem D_comb (h : V) (ψ : κ → ZMod 2) (F : κ → V → ZMod 2) : D h (comb ψ F) = comb ψ fun k => D h (F k) := by
  funext x
  simp only [D, comb, ← Finset.sum_add_distrib, mul_add]

theorem degLE_comb (ψ : κ → ZMod 2) {F : κ → V → ZMod 2} (hF : ∀ k, DegLE 2 (F k)) : DegLE 2 (comb ψ F) := by
  intro h k m
  rw [D_comb, D_comb, D_comb]
  have : (fun i => D m (D k (D h (F i)))) = fun _ => 0 := funext fun i => hF i h k m
  rw [this]
  funext x
  simp [comb]

theorem degLE_zero : DegLE 2 (0 : V → ZMod 2) := fun h k m => by rw [D_zero, D_zero, D_zero]

end Degree

/-! ### Systems of forms -/

/-- Shared data `W, Q` and private data `l i, p i` for directions `i : ι`. -/
structure QSys (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (ι : Type*) (s t a b : ℕ) where
  W : V →ₗ[ZMod 2] F2 s
  Q : Fin t → V → ZMod 2
  l : ι → V →ₗ[ZMod 2] F2 a
  p : ι → Fin b → V → ZMod 2
  Q_deg : ∀ k, DegLE 2 (Q k)
  p_deg : ∀ i k, DegLE 2 (p i k)

section Forms
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Juxtaposition of two vectors of linear forms. -/
def appendForm {a c : ℕ} (f : V →ₗ[ZMod 2] F2 a) (g : V →ₗ[ZMod 2] F2 c) : V →ₗ[ZMod 2] F2 (a + c) :=
  LinearMap.pi (Fin.addCases (fun k => LinearMap.proj k ∘ₗ f) fun k => LinearMap.proj k ∘ₗ g)

theorem appendForm_eq {a c : ℕ} {f : V →ₗ[ZMod 2] F2 a} {g : V →ₗ[ZMod 2] F2 c} {x y : V}
    (h : appendForm f g x = appendForm f g y) : f x = f y ∧ g x = g y := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · simpa [appendForm] using congrFun h (Fin.castAdd c k)
  · simpa [appendForm] using congrFun h (Fin.natAdd a k)

theorem exists_factor {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup Y] [Module (ZMod 2) Y]
    (f : V →ₗ[ZMod 2] X) (g : V →ₗ[ZMod 2] Y) (hf : Function.Surjective f) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ E : X →ₗ[ZMod 2] Y, ∀ x, g x = E (f x) := by
  obtain ⟨r, hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨g ∘ₗ r, fun x => ?_⟩
  have h1 : f (r (f x)) = f x := LinearMap.congr_fun hr (f x)
  have h2 := h (x - r (f x)) (by rw [map_sub, h1, sub_self])
  rw [map_sub, sub_eq_zero] at h2
  exact h2

end Forms

namespace QSys
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ι : Type*} {s t a b : ℕ}

/-- `x` and `y` have the same data for direction `i`. -/
def Agree (S : QSys V ι s t a b) (i : ι) (x y : V) : Prop :=
  S.W x = S.W y ∧ (∀ k, S.Q k x = S.Q k y) ∧ S.l i x = S.l i y ∧ ∀ k, S.p i k x = S.p i k y

/-- For `i ∈ M`, the rule `g i` is a function of the data. -/
def Explains (S : QSys V ι s t a b) (g : ι → V → Prop) (M : Finset ι) : Prop :=
  ∀ i ∈ M, ∀ x y, S.Agree i x y → (g i x ↔ g i y)

theorem Explains.of_agree {S : QSys V ι s t a b} {g : ι → V → Prop} {M M' : Finset ι} (h : S.Explains g M)
    (hM : M' ⊆ M) {s' t' a' b' : ℕ} {S' : QSys V ι s' t' a' b'}
    (h' : ∀ i ∈ M', ∀ x y, S'.Agree i x y → S.Agree i x y) : S'.Explains g M' :=
  fun i hi x y hxy => h i (hM hi) x y (h' i hi x y hxy)

end QSys

/-! ### Removing one quadratic -/

section Peel
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- If `q₀ + ∑ φ_k r_k` has rank less than `R` and `φ ≠ 0`, then one of the `r_k` is determined by the others,
`q₀` and `R` linear forms. The index `k₀` depends only on `φ`. -/
theorem peel_agree {b R : ℕ} (q₀ : V → ZMod 2) (r : Fin (b + 1) → V → ZMod 2) (φ : Fin (b + 1) → ZMod 2)
    {k₀ : Fin (b + 1)} (h₀ : φ k₀ ≠ 0) {f : V → ZMod 2} (hq : DegLE 2 f) (hR : qrank f hq < R)
    (hf : ∀ x, f x = q₀ x + comb φ r x) :
    ∃ L : V →ₗ[ZMod 2] F2 R, ∀ x y, L x = L y → q₀ x = q₀ y →
      (∀ k, r (k₀.succAbove k) x = r (k₀.succAbove k) y) → ∀ k, r k x = r k y := by
  let F : Option (Fin (b + 1)) → V → ZMod 2 := fun o => o.elim q₀ r
  let ψ : Option (Fin (b + 1)) → ZMod 2 := fun o => o.elim 1 φ
  obtain rfl : f = fun x => ∑ o, ψ o * F o x := funext fun x => by
    simp [hf, comb, Fintype.sum_option, F, ψ]
  obtain ⟨m, hm, L, Φ, hx⟩ := low_rank_peel_factor F ψ (k₀ := some k₀) h₀ hq hR
  refine ⟨LinearMap.pi fun j => if h : j.1 < m then L ⟨j, h⟩ else 0, fun x y hL h0 hr => ?_⟩
  have key : r k₀ x = r k₀ y := by
    refine (hx x).trans (Eq.trans ?_ (hx y).symm)
    congr 1
    · refine Finset.sum_congr rfl fun o ho => ?_
      congr 1
      rcases o with _ | k
      · exact h0
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := k₀) fun h => ne_of_mem_erase ho (by rw [h])
        exact hr k'
    · congr 1
      funext j
      have := congrFun hL ⟨j, by omega⟩
      simpa using this
  intro k
  rcases eq_or_ne k k₀ with rfl | hk
  · exact key
  · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    exact hr k'

variable {ι : Type*} {s t a b : ℕ}

/-- A low-rank combination of the shared quadratics: `t` drops by 1, `s` grows by `R`. -/
theorem QSys.drop_shared (S : QSys V ι s (t + 1) a b) {R : ℕ} {φ : Fin (t + 1) → ZMod 2} (hφ : φ ≠ 0)
    {f : V → ZMod 2} (hq : DegLE 2 f) (hR : qrank f hq < R) (hf : ∀ x, f x = comb φ S.Q x) :
    ∃ S' : QSys V ι (s + R) t a b, ∀ i x y, S'.Agree i x y → S.Agree i x y := by
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.mp hφ
  obtain ⟨L, hL⟩ := peel_agree 0 S.Q φ h₀ hq hR (by simpa using hf)
  refine ⟨⟨appendForm S.W L, fun k => S.Q (k₀.succAbove k), S.l, S.p, fun k => S.Q_deg _, S.p_deg⟩, ?_⟩
  rintro i x y ⟨h1, h2, h3, h4⟩
  obtain ⟨hW, hL'⟩ := appendForm_eq h1
  exact ⟨hW, hL x y hL' rfl h2, h3, h4⟩

/-- Low-rank combinations involving the private quadratics of every `j ∈ M`, with the same coefficients and
the same extra quadratic `r₀`: `r₀` becomes shared, `b` drops by 1, `a` grows by `R`. -/
theorem QSys.drop_private (S : QSys V ι s t a (b + 1)) {R : ℕ} {M : Finset ι} (χ : Fin t → ZMod 2)
    {r₀ : V → ZMod 2} (hr₀ : DegLE 2 r₀) {φ : Fin (b + 1) → ZMod 2} (hφ : φ ≠ 0)
    (hlow : ∀ j ∈ M, ∃ (f : V → ZMod 2) (hq : DegLE 2 f), qrank f hq < R ∧
      ∀ x, f x = (comb χ S.Q x + r₀ x) + comb φ (S.p j) x) :
    ∃ S' : QSys V ι s (t + 1) (a + R) b, ∀ j ∈ M, ∀ x y, S'.Agree j x y → S.Agree j x y := by
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.mp hφ
  have : ∀ j, ∃ L : V →ₗ[ZMod 2] F2 R, j ∈ M → ∀ x y, L x = L y →
      comb χ S.Q x + r₀ x = comb χ S.Q y + r₀ y →
      (∀ k, S.p j (k₀.succAbove k) x = S.p j (k₀.succAbove k) y) → ∀ k, S.p j k x = S.p j k y := by
    intro j
    by_cases hj : j ∈ M
    · obtain ⟨f, hq, hR, hf⟩ := hlow j hj
      obtain ⟨L, hL⟩ := peel_agree (fun x => comb χ S.Q x + r₀ x) (S.p j) φ h₀ hq hR hf
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose L hL using this
  refine ⟨⟨S.W, Fin.cons r₀ S.Q, fun j => appendForm (S.l j) (L j), fun j k => S.p j (k₀.succAbove k),
    Fin.cases hr₀ S.Q_deg, fun j k => S.p_deg _ _⟩, ?_⟩
  rintro j hj x y ⟨h1, h2, h3, h4⟩
  obtain ⟨hl, hL'⟩ := appendForm_eq h3
  have hQ : ∀ k, S.Q k x = S.Q k y := fun k => h2 k.succ
  have h0 : r₀ x = r₀ y := h2 0
  refine ⟨h1, hQ, hl, hL j hj x y hL' ?_ h4⟩
  simp only [comb, hQ, h0]

end Peel

/-! ### The output -/

/-- Rank threshold of property 3, as in `HomogPair.density_le`. -/
def rankBound (e s t a b : ℕ) : ℕ := 2 * (s + 2 * a + 2 * b) + 2 * (t + 2 * b) + 2 * e + 2

/-- Two directions `i < j` of `M` whose rules are those of a `HomogPair` with a common `Γ`. -/
def HasHomogPair (e : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {ι : Type*} [LinearOrder ι] (dir : ι → V) (g : ι → V → Prop) (M : Finset ι) : Prop :=
  ∃ (s t a b : ℕ) (H : HomogPair s t a b (rankBound e s t a b) V) (Γ : F2 s → F2 t → F2 a → F2 b → Prop),
    ∃ i ∈ M, ∃ j ∈ M, i < j ∧ H.ei = dir i ∧ H.ej = dir j ∧ (∀ x, H.gi Γ x ↔ g i x) ∧ ∀ x, H.gj Γ x ↔ g j x

theorem HasHomogPair.mono {e : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {ι : Type*} [LinearOrder ι] {dir : ι → V} {g : ι → V → Prop} {M M' : Finset ι}
    (h : HasHomogPair e dir g M') (hM : M' ⊆ M) : HasHomogPair e dir g M := by
  obtain ⟨s, t, a, b, H, Γ, i, hi, j, hj, h⟩ := h
  exact ⟨s, t, a, b, H, Γ, i, hM hi, j, hM hj, h⟩

/-- Properties 1-3 on a set of directions. Property 2 is stated for the linear part of `D_{e_i} Q`. -/
structure QSys.Good {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ι : Type*} [LinearOrder ι] {s t a b : ℕ}
    (S : QSys V ι s t a b) (R : ℕ) (dir : ι → V) (M : Finset ι) : Prop where
  indep : ∀ i ∈ M, ∀ j ∈ M, i < j → Indep3 S.W (S.l i) (S.l j)
  dQ : ∀ i ∈ M, ∀ x, S.W x = 0 → S.l i x = 0 → ∀ k, polar (S.Q k) (dir i) x = 0
  rank : ∀ i ∈ M, ∀ j ∈ M, i < j → HighRank R (Sum.elim S.Q (Sum.elim (S.p i) (S.p j)))

/-- `N` directions with properties 1-3 are enough for the homogeneous choice. -/
def HomogBound (e s t a b N : ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (ι : Type v) [LinearOrder ι]
    (dir : ι → V) (g : ι → V → Prop) (M : Finset ι) (S : QSys V ι s t a b), S.Explains g M →
    S.Good (rankBound e s t a b) dir M → N ≤ #M → HasHomogPair e dir g M

/-- **Homogeneous choice** (start of Step 2). -/
theorem exists_homogBound (e s t a b : ℕ) : ∃ N, HomogBound.{u, v} e s t a b N := by
  classical
  have : Finite (F2 s × F2 a →ₗ[ZMod 2] F2 t) := DFunLike.finite _
  let C₁ := F2 t × (F2 s × F2 a →ₗ[ZMod 2] F2 t) × F2 s × (F2 s → F2 t → F2 a → F2 b → Prop)
  have : Finite (F2 b → Prop) := Pi.finite
  have : Finite (F2 a → F2 b → Prop) := Pi.finite
  have : Finite (F2 t → F2 a → F2 b → Prop) := Pi.finite
  have : Finite (F2 s → F2 t → F2 a → F2 b → Prop) := Pi.finite
  have : Finite C₁ := Finite.instProd
  let _ : Fintype C₁ := Fintype.ofFinite _
  let C₂ := F2 a × F2 a × F2 t
  let C₃ := F2 b × F2 b
  refine ⟨Fintype.card C₁ * (ramsey2 (ramsey3 5 (Fintype.card C₃)) (Fintype.card C₂) + 2), ?_⟩
  intro V _ _ _ _ ι _ dir g M S hg hS hM
  have hE : ∀ i, ∃ E : F2 s × F2 a →ₗ[ZMod 2] F2 t, i ∈ M → (∃ j ∈ M, i ≠ j) →
      ∀ x k, polar (S.Q k) (dir i) x = E (S.W x, S.l i x) k := by
    intro i
    by_cases hi : i ∈ M ∧ ∃ j ∈ M, i ≠ j
    · obtain ⟨hi, j, hj, hij⟩ := hi
      have hsurj : Function.Surjective (S.W.prod (S.l i)) := by
        rintro ⟨w, y⟩
        rcases lt_or_gt_of_ne hij with h | h
        · obtain ⟨x, hx⟩ := hS.indep i hi j hj h (w, y, 0)
          simp only [Prod.mk.injEq] at hx
          exact ⟨x, Prod.ext hx.1 hx.2.1⟩
        · obtain ⟨x, hx⟩ := hS.indep j hj i hi h (w, 0, y)
          simp only [Prod.mk.injEq] at hx
          exact ⟨x, Prod.ext hx.1 hx.2.2⟩
      obtain ⟨E, hE⟩ := exists_factor (S.W.prod (S.l i))
        (LinearMap.pi fun k => polarBilin (S.Q k) (S.Q_deg k) (dir i)) hsurj fun x hx =>
          funext fun k => hS.dQ i hi x (congrArg Prod.fst hx) (congrArg Prod.snd hx) k
      exact ⟨E, fun _ _ x k => congrFun (hE x) k⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose E hE using hE
  let Γ : ι → F2 s → F2 t → F2 a → F2 b → Prop := fun i w q y r =>
    ∃ x, S.W x = w ∧ (fun k => S.Q k x) = q ∧ S.l i x = y ∧ (fun k => S.p i k x) = r ∧ g i x
  have hΓ : ∀ i ∈ M, ∀ x, Γ i (S.W x) (fun k => S.Q k x) (S.l i x) (fun k => S.p i k x) ↔ g i x := by
    intro i hi x
    constructor
    · rintro ⟨y, h1, h2, h3, h4, h5⟩
      exact (hg i hi y x ⟨h1, congrFun h2, h3, congrFun h4⟩).mp h5
    · exact fun h => ⟨x, rfl, rfl, rfl, rfl, h⟩
  -- single directions
  let c₁ : ι → C₁ := fun i => (fun k => S.Q k (dir i) + S.Q k 0, E i, S.W (dir i), Γ i)
  have : Nonempty C₁ := ⟨(0, 0, 0, fun _ _ _ _ => True)⟩
  obtain ⟨T₁, hT₁, hc₁, ⟨E₀, E', δ, Γ'⟩, h₁⟩ := exists_subset_const hM c₁
  -- pairs
  let c₂ : ι → ι → C₂ := fun x y => (S.l x (dir y), S.l y (dir x), fun k => polar (S.Q k) (dir x) (dir y))
  obtain ⟨T₂, hT₂, hc₂, ⟨ηp, ηm, βQ⟩, h₂⟩ := exists_monochromatic_pair (ramsey3 5 (Fintype.card C₃)) T₁ c₂ (by omega)
  -- triples
  let c₃ : ι → ι → ι → C₃ := fun x y z =>
    (fun k => polar (S.p x k) (dir y) (dir z), fun k => polar (S.p z k) (dir x) (dir y))
  obtain ⟨T, hT, hc, ⟨βi, βj⟩, h₃⟩ := exists_monochromatic_triple 5 T₂ c₃ hc₂.ge
  let o := T.orderEmbOfFin hc
  have ho : ∀ r, o r ∈ T := T.orderEmbOfFin_mem hc
  have hoM : ∀ r, o r ∈ M := fun r => hT₁ (hT₂ (hT (ho r)))
  have hlt : ∀ r r', r < r' → o r < o r' := fun r r' h => o.strictMono h
  have k₁ : ∀ r, c₁ (o r) = (E₀, E', δ, Γ') := fun r => h₁ _ (hT₂ (hT (ho r)))
  have k₂ : ∀ r r', r < r' → c₂ (o r) (o r') = (ηp, ηm, βQ) := fun r r' h =>
    h₂ _ (hT (ho r)) _ (hT (ho r')) (hlt r r' h)
  have k₃ : ∀ r r' r'', r < r' → r' < r'' → c₃ (o r) (o r') (o r'') = (βi, βj) := fun r r' r'' h h' =>
    h₃ _ (ho r) _ (ho r') _ (ho r'') (hlt r r' h) (hlt r' r'' h')
  have hW : ∀ r, S.W (dir (o r)) = δ := fun r => congrArg (fun c => c.2.2.1) (k₁ r)
  have hΓ' : ∀ r, Γ (o r) = Γ' := fun r => congrArg (fun c => c.2.2.2) (k₁ r)
  have hlp : ∀ r r', r < r' → S.l (o r) (dir (o r')) = ηp := fun r r' h => congrArg (fun c => c.1) (k₂ r r' h)
  have hlm : ∀ r r', r < r' → S.l (o r') (dir (o r)) = ηm := fun r r' h => congrArg (fun c => c.2.1) (k₂ r r' h)
  have hQ : ∀ r r', r < r' → ∀ k, polar (S.Q k) (dir (o r)) (dir (o r')) = βQ k := fun r r' h =>
    congrFun (congrArg (fun c => c.2.2) (k₂ r r' h))
  have hpi : ∀ r r' r'', r < r' → r' < r'' → ∀ k, polar (S.p (o r) k) (dir (o r')) (dir (o r'')) = βi k :=
    fun r r' r'' h h' => congrFun (congrArg (fun c => c.1) (k₃ r r' r'' h h'))
  have hpj : ∀ r r' r'', r < r' → r' < r'' → ∀ k, polar (S.p (o r'') k) (dir (o r)) (dir (o r')) = βj k :=
    fun r r' r'' h h' => congrFun (congrArg (fun c => c.2) (k₃ r r' r'' h h'))
  have hdQ : ∀ r x k, D (dir (o r)) (S.Q k) x =
      (E₀ + E' (S.W x + 0, 0) + E' (0, S.l (o r) x + 0)) k := by
    intro r x k
    have e0 : S.Q k (dir (o r)) + S.Q k 0 = E₀ k := congrFun (congrArg (fun c => c.1) (k₁ r)) k
    have e1 : E (o r) = E' := congrArg (fun c => c.2.1) (k₁ r)
    have hne : ∃ j ∈ M, o r ≠ j := by
      rcases eq_or_ne r 0 with rfl | h
      · exact ⟨o 1, hoM 1, (hlt 0 1 (by decide)).ne⟩
      · exact ⟨o 0, hoM 0, fun h' => h (o.injective h')⟩
    rw [D_eq_polar, e0, hE (o r) (hoM r) hne, e1, add_zero, add_zero, add_assoc, ← map_add, Prod.mk_add_mk,
      add_zero, zero_add, Pi.add_apply, add_comm]
  let H : HomogPair s t a b (rankBound e s t a b) V :=
    { W := S.W, w0 := 0, li := S.l (o 1), lj := S.l (o 3), ci := 0, cj := 0
      Q := S.Q, pi := S.p (o 1), pj := S.p (o 3)
      ea := dir (o 0), ei := dir (o 1), eb := dir (o 2), ej := dir (o 3), ed := dir (o 4)
      indep := hS.indep _ (hoM 1) _ (hoM 3) (hlt 1 3 (by decide))
      pi_deg := S.p_deg _, pj_deg := S.p_deg _
      E0 := E₀, E1 := E' ∘ₗ LinearMap.inl _ _ _, E2 := E' ∘ₗ LinearMap.inr _ _ _
      dQi := hdQ 1, dQj := hdQ 3
      rank := hS.rank _ (hoM 1) _ (hoM 3) (hlt 1 3 (by decide))
      δ := δ, ηp := ηp, ηm := ηm
      W_a := hW 0, W_i := hW 1, W_b := hW 2, W_j := hW 3, W_d := hW 4
      li_a := hlm 0 1 (by decide), li_b := hlp 1 2 (by decide), li_j := hlp 1 3 (by decide), li_d := hlp 1 4 (by decide)
      lj_a := hlm 0 3 (by decide), lj_i := hlm 1 3 (by decide), lj_b := hlm 2 3 (by decide), lj_d := hlp 3 4 (by decide)
      polQ := fun k => by rw [polar_comm, hQ 0 1 (by decide), hQ 1 2 (by decide)]
      polpj := fun k => by rw [polar_comm, hpj 0 1 3 (by decide) (by decide), hpj 1 2 3 (by decide) (by decide)]
      polpi := fun k => by rw [polar_comm, hpi 1 2 3 (by decide) (by decide), hpi 1 3 4 (by decide) (by decide)] }
  refine ⟨s, t, a, b, H, Γ', o 1, hoM 1, o 3, hoM 3, hlt 1 3 (by decide), rfl, rfl, fun x => ?_, fun x => ?_⟩
  · rw [← hΓ _ (hoM 1), hΓ' 1]
    simp only [HomogPair.gi, H, add_zero]
  · rw [← hΓ _ (hoM 3), hΓ' 3]
    simp only [HomogPair.gj, H, add_zero]

/-! ### The quadratic pass (Q), and the induction on `(b, t)` -/

/-- `N` directions are enough when the rules are explained by an `(s, t, a, b)` system. -/
def StepBound (e s t a b N : ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (ι : Type v) [LinearOrder ι]
    (dir : ι → V) (g : ι → V → Prop) (M : Finset ι) (S : QSys V ι s t a b), S.Explains g M →
    N ≤ #M → HasHomogPair e dir g M

/-- One round: the linear pass, then either property 3 holds or one quadratic is removed. -/
theorem quad_step (e s t a b : ℕ) (h₁ : ∀ b₀, b = b₀ + 1 → ∀ s a, ∃ N, StepBound.{u, v} e s (t + 1) a b₀ N)
    (h₂ : ∀ t₀, t = t₀ + 1 → ∀ s a, ∃ N, StepBound.{u, v} e s t₀ a b N) : ∃ N, StepBound.{u, v} e s t a b N := by
  classical
  have h₁' : ∀ s a, ∃ N, ∀ b₀, b = b₀ + 1 → StepBound.{u, v} e s (t + 1) a b₀ N := by
    intro s a
    obtain _ | b := b
    · exact ⟨0, fun _ h => by omega⟩
    · obtain ⟨N, hN⟩ := h₁ b rfl s a
      exact ⟨N, fun b₀ h => by obtain rfl : b = b₀ := by omega
                               exact hN⟩
  have h₂' : ∀ s a, ∃ N, ∀ t₀, t = t₀ + 1 → StepBound.{u, v} e s t₀ a b N := by
    intro s a
    obtain _ | t := t
    · exact ⟨0, fun _ h => by omega⟩
    · obtain ⟨N, hN⟩ := h₂ t rfl s a
      exact ⟨N, fun t₀ h => by obtain rfl : t = t₀ := by omega
                               exact hN⟩
  choose N₁ h₁ using h₁'
  choose N₂ h₂ using h₂'
  choose N₃ h₃ using fun s a => exists_homogBound.{u, v} e s t a b
  let Col := Fin t ⊕ (Fin b ⊕ Fin b) → ZMod 2
  obtain ⟨N, hN⟩ := linear_pass.{u, v} (fun s' a' => ramsey2 (N₁ s' (a' + rankBound e s' t a' b) +
    N₂ (s' + rankBound e s' t a' b) a' + N₃ s' a' + 2) (Fintype.card Col)) (a + t) s
  refine ⟨N, ?_⟩
  intro V _ _ _ _ ι _ dir g M S hg hM
  -- linear pass, with the linear parts of `D_{e_i} Q` appended to `l i`
  obtain ⟨s', a', W', l', M', hM', hcard, hker, hind⟩ := hN V ι M S.W
    (fun i => appendForm (S.l i) (LinearMap.pi fun k => polarBilin (S.Q k) (S.Q_deg k) (dir i))) hM
  have hker' : ∀ i ∈ M', ∀ x y, W' x = W' y → l' i x = l' i y → S.W x = S.W y ∧ S.l i x = S.l i y := by
    intro i hi x y h h'
    obtain ⟨e1, e2⟩ := hker i hi (x - y) (by rw [map_sub, h, sub_self]) (by rw [map_sub, h', sub_self])
    have e3 := (appendForm_eq (e2.trans (map_zero _).symm)).1
    rw [map_sub, sub_eq_zero] at e1
    rw [map_zero, map_sub, sub_eq_zero] at e3
    exact ⟨e1, e3⟩
  let S' : QSys V ι s' t a' b := ⟨W', S.Q, l', S.p, S.Q_deg, S.p_deg⟩
  have hg' : S'.Explains g M' := hg.of_agree hM' fun i hi x y ⟨e1, e2, e3, e4⟩ =>
    ⟨(hker' i hi x y e1 e3).1, e2, (hker' i hi x y e1 e3).2, e4⟩
  have hdQ : ∀ i ∈ M', ∀ x, W' x = 0 → l' i x = 0 → ∀ k, polar (S.Q k) (dir i) x = 0 := by
    intro i hi x h h' k
    have e2 := (appendForm_eq ((hker i hi x h h').2.trans (map_zero _).symm)).2
    rw [map_zero] at e2
    exact congrFun e2 k
  -- colour pairs by a combination of rank below the threshold, or by 0 if there is none
  set R := rankBound e s' t a' b with hR
  have hcol : ∀ i j, ∃ ψ : Col, (ψ = 0 → HighRank R (Sum.elim S.Q (Sum.elim (S.p i) (S.p j)))) ∧
      (ψ ≠ 0 → ∃ (f : V → ZMod 2) (hq : DegLE 2 f), qrank f hq < R ∧ ∀ x, f x =
        comb (fun k => ψ (Sum.inl k)) S.Q x + (comb (fun k => ψ (Sum.inr (Sum.inl k))) (S.p i) x +
          comb (fun k => ψ (Sum.inr (Sum.inr k))) (S.p j) x)) := by
    intro i j
    by_cases h : HighRank R (Sum.elim S.Q (Sum.elim (S.p i) (S.p j)))
    · exact ⟨0, fun _ => h, fun h0 => absurd rfl h0⟩
    · unfold HighRank at h
      push Not at h
      obtain ⟨ψ, hψ, hlow⟩ := h
      have hq : DegLE 2 (comb ψ (Sum.elim S.Q (Sum.elim (S.p i) (S.p j)))) :=
        degLE_comb ψ (Sum.rec S.Q_deg (Sum.rec (S.p_deg i) (S.p_deg j)))
      refine ⟨ψ, fun h0 => absurd h0 hψ, fun _ => ⟨_, hq, hlow hq, fun x => ?_⟩⟩
      simp [comb, Fintype.sum_sum_type]
  choose col hcol₀ hcol₁ using hcol
  obtain ⟨T, hT, hTc, ψ, hψ⟩ := exists_monochromatic_pair _ M' col hcard
  rw [← hR] at hTc
  have hgT : S'.Explains g T := fun i hi => hg' i (hT hi)
  have hTne : T.Nonempty := card_pos.mp (by omega)
  by_cases h0 : ψ = 0
  · -- property 3 holds
    refine (h₃ s' a' V ι dir g T S' hgT ⟨fun i hi j hj => hind i (hT hi) j (hT hj), fun i hi => hdQ i (hT hi),
      fun i hi j hj hij => hcol₀ i j ((hψ i hi j hj hij).trans h0)⟩ (by omega)).mono (hT.trans hM')
  have hlow : ∀ i ∈ T, ∀ j ∈ T, i < j → ∃ (f : V → ZMod 2) (hq : DegLE 2 f), qrank f hq < R ∧ ∀ x, f x =
      comb (fun k => ψ (Sum.inl k)) S.Q x + (comb (fun k => ψ (Sum.inr (Sum.inl k))) (S.p i) x +
        comb (fun k => ψ (Sum.inr (Sum.inr k))) (S.p j) x) := by
    intro i hi j hj hij
    have := hcol₁ i j (by rw [hψ i hi j hj hij]; exact h0)
    rwa [hψ i hi j hj hij] at this
  by_cases hj0 : (fun k => ψ (Sum.inr (Sum.inr k))) = 0
  · by_cases hi0 : (fun k => ψ (Sum.inr (Sum.inl k))) = 0
    · -- a combination of the shared quadratics
      have hQ0 : (fun k => ψ (Sum.inl k)) ≠ 0 := by
        intro hQ0
        refine h0 (funext fun k => ?_)
        rcases k with k | k | k
        exacts [congrFun hQ0 k, congrFun hi0 k, congrFun hj0 k]
      obtain _ | t₀ := t
      · exact absurd (Subsingleton.elim _ _) hQ0
      obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ T, ∃ j ∈ T, i < j := by
        obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < #T by omega)
        rcases lt_or_gt_of_ne hij with h | h
        exacts [⟨i, hi, j, hj, h⟩, ⟨j, hj, i, hi, h⟩]
      obtain ⟨f, hq, hfR, hf⟩ := hlow i hi j hj hij
      obtain ⟨S₁, hS₁⟩ := S'.drop_shared hQ0 hq hfR fun x => by
        rw [hf, hi0, hj0]; simp [comb, S']
      exact (h₂ _ _ t₀ rfl V ι dir g T S₁ (hgT.of_agree subset_rfl fun i _ => hS₁ i) (by omega)).mono (hT.trans hM')
    · -- `p i` against the shared quadratics, for every `i` except the largest
      obtain _ | b₀ := b
      · exact absurd (Subsingleton.elim _ _) hi0
      have hj := T.max'_mem hTne
      have hc := card_erase_of_mem hj
      obtain ⟨S₁, hS₁⟩ := S'.drop_private (M := T.erase (T.max' hTne)) (fun k => ψ (Sum.inl k)) degLE_zero hi0
        fun i hi => by
          obtain ⟨f, hq, hfR, hf⟩ := hlow i (mem_of_mem_erase hi) _ hj (T.lt_max'_of_mem_erase_max' hTne hi)
          refine ⟨f, hq, hfR, fun x => ?_⟩
          rw [hf, hj0]; simp [comb, S']
      exact (h₁ _ _ b₀ rfl V ι dir g _ S₁ (hgT.of_agree (erase_subset _ _) hS₁) (by omega)).mono
        ((erase_subset _ _).trans (hT.trans hM'))
  · -- a combination involving `p j`: the part of the least direction becomes shared
    obtain _ | b₀ := b
    · exact absurd (Subsingleton.elim _ _) hj0
    have hi := T.min'_mem hTne
    have hc := card_erase_of_mem hi
    obtain ⟨S₁, hS₁⟩ := S'.drop_private (M := T.erase (T.min' hTne)) (fun k => ψ (Sum.inl k))
      (degLE_comb (fun k => ψ (Sum.inr (Sum.inl k))) (S.p_deg (T.min' hTne))) hj0 fun j hj => by
        obtain ⟨f, hq, hfR, hf⟩ := hlow _ hi j (mem_of_mem_erase hj) (T.min'_lt_of_mem_erase_min' hTne hj)
        exact ⟨f, hq, hfR, fun x => by rw [hf, add_assoc]⟩
    exact (h₁ _ _ b₀ rfl V ι dir g _ S₁ (hgT.of_agree (erase_subset _ _) hS₁) (by omega)).mono
      ((erase_subset _ _).trans (hT.trans hM'))

theorem exists_stepBound (e b : ℕ) : ∀ t s a, ∃ N, StepBound.{u, v} e s t a b N := by
  induction b with
  | zero =>
    intro t
    induction t with
    | zero => exact fun s a => quad_step e s 0 a 0 (fun _ h => by omega) (fun _ h => by omega)
    | succ t ih =>
      exact fun s a => quad_step e s _ a 0 (fun _ h => by omega) fun t₀ h => by
        obtain rfl : t = t₀ := by omega
        exact ih
  | succ b ihb =>
    have hb : ∀ t b₀, b + 1 = b₀ + 1 → ∀ s a, ∃ N, StepBound.{u, v} e s (t + 1) a b₀ N := fun t b₀ h => by
      obtain rfl : b = b₀ := by omega
      exact ihb (t + 1)
    intro t
    induction t with
    | zero => exact fun s a => quad_step e s 0 a _ (hb 0) (fun _ h => by omega)
    | succ t ih =>
      exact fun s a => quad_step e s _ a _ (hb _) fun t₀ h => by
        obtain rfl : t = t₀ := by omega
        exact ih

/-- **Step 1.** Let `N` be large in terms of `e, s, t, a, b` only. If at least `N` directions `dir i`, `i ∈ M`,
have rules `Γ₀ (W x + w0) (Q x) (l i x + c i) (p i x)` with the same `Γ₀`, affine `W, l i` and quadratic `Q, p i`,
then two of them, `i < j`, form a `HomogPair` with rank threshold `rankBound e s' t' a' b'`, and both rules
are those of the pair for one common `Γ`. -/
theorem step1 (e s t a b : ℕ) : ∃ N : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] (ι : Type v) [LinearOrder ι] (dir : ι → V) (M : Finset ι)
    (Γ₀ : F2 s → F2 t → F2 a → F2 b → Prop) (W : V →ₗ[ZMod 2] F2 s) (w0 : F2 s) (Q : Fin t → V → ZMod 2)
    (l : ι → V →ₗ[ZMod 2] F2 a) (c : ι → F2 a) (p : ι → Fin b → V → ZMod 2),
    (∀ k, DegLE 2 (Q k)) → (∀ i k, DegLE 2 (p i k)) → N ≤ #M →
    ∃ (s' t' a' b' : ℕ) (H : HomogPair s' t' a' b' (rankBound e s' t' a' b') V)
      (Γ : F2 s' → F2 t' → F2 a' → F2 b' → Prop), ∃ i ∈ M, ∃ j ∈ M, i < j ∧ H.ei = dir i ∧ H.ej = dir j ∧
        (∀ x, H.gi Γ x ↔ Γ₀ (W x + w0) (fun k => Q k x) (l i x + c i) (fun k => p i k x)) ∧
        (∀ x, H.gj Γ x ↔ Γ₀ (W x + w0) (fun k => Q k x) (l j x + c j) (fun k => p j k x)) := by
  obtain ⟨N, hN⟩ := exists_stepBound.{u, v} e b t s a
  refine ⟨N, ?_⟩
  intro V _ _ _ _ ι _ dir M Γ₀ W w0 Q l c p hQ hp hM
  refine hN V ι dir (fun i x => Γ₀ (W x + w0) (fun k => Q k x) (l i x + c i) (fun k => p i k x)) M
    ⟨W, Q, l, p, hQ, hp⟩ ?_ hM
  rintro i _ x y ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  simp only [h1, h2, h3, h4]

/-- If no square of the original rules is complete, the pair given by `step1` is square-free. -/
theorem HomogPair.squareFree_of_rules {s t a b R : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] (H : HomogPair s t a b R V) {Γ : F2 s → F2 t → F2 a → F2 b → Prop} {gi gj : V → Prop}
    (hi : ∀ x, H.gi Γ x ↔ gi x) (hj : ∀ x, H.gj Γ x ↔ gj x)
    (h : ∀ x, ¬ (gi x ∧ gj x ∧ gi (x + H.ej) ∧ gj (x + H.ei))) : H.SquareFree Γ := by
  intro x
  rw [hi, hj, hi, hj]
  exact h x

end Cubic86

#check @Cubic86.linear_pass
#check @Cubic86.step1
#check @Cubic86.HomogPair.squareFree_of_rules
#print axioms Cubic86.linear_pass
#print axioms Cubic86.step1
#print axioms Cubic86.HomogPair.squareFree_of_rules
