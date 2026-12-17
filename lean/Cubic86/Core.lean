import Cubic86.FullSupport

/-! Module 3: the homogeneous system for two directions `i < j`, with three auxiliary directions
`a < i < b < j < d`. Lemma 1, the state map `T`, Lemma 2, and the bound `μ ≤ 1/2 + ε/2`. -/

open Finset
namespace Cubic86

abbrev F2 (s : ℕ) := Fin s → ZMod 2

theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- What Steps 1 and 2 supply for one pair of directions `i < j`. The edge rules are
`Γ (W x + w0) (Q x) (li x + ci) (pi x)` and `Γ (W x + w0) (Q x) (lj x + cj) (pj x)` with the same `Γ`. -/
structure HomogPair (s t a b R : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] where
  W : V →ₗ[ZMod 2] F2 s
  w0 : F2 s
  li : V →ₗ[ZMod 2] F2 a
  lj : V →ₗ[ZMod 2] F2 a
  ci : F2 a
  cj : F2 a
  Q : Fin t → V → ZMod 2
  pi : Fin b → V → ZMod 2
  pj : Fin b → V → ZMod 2
  (ea ei eb ej ed : V)
  /-- property 1 -/
  indep : Function.Surjective fun x => (W x, li x, lj x)
  pi_deg : ∀ k, DegLE 2 (pi k)
  pj_deg : ∀ k, DegLE 2 (pj k)
  E0 : F2 t
  E1 : F2 s →ₗ[ZMod 2] F2 t
  E2 : F2 a →ₗ[ZMod 2] F2 t
  /-- property 2 -/
  dQi : ∀ x k, D ei (Q k) x = (E0 + E1 (W x + w0) + E2 (li x + ci)) k
  dQj : ∀ x k, D ej (Q k) x = (E0 + E1 (W x + w0) + E2 (lj x + cj)) k
  /-- property 3 -/
  rank : HighRank R (Sum.elim Q (Sum.elim pi pj))
  δ : F2 s
  ηp : F2 a
  ηm : F2 a
  W_a : W ea = δ
  W_i : W ei = δ
  W_b : W eb = δ
  W_j : W ej = δ
  W_d : W ed = δ
  li_a : li ea = ηm
  li_b : li eb = ηp
  li_j : li ej = ηp
  li_d : li ed = ηp
  lj_a : lj ea = ηm
  lj_i : lj ei = ηm
  lj_b : lj eb = ηm
  lj_d : lj ed = ηp
  polQ : ∀ k, polar (Q k) ei ea = polar (Q k) ei eb
  polpj : ∀ k, polar (pj k) ei ea = polar (pj k) ei eb
  polpi : ∀ k, polar (pi k) ej eb = polar (pi k) ej ed

namespace HomogPair
variable {s t a b R : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable (H : HomogPair s t a b R V)

/-- linear part of `D_{e_j} p_i` -/
def Pi' : V →ₗ[ZMod 2] F2 b := LinearMap.pi fun k => polarBilin (H.pi k) (H.pi_deg k) H.ej
/-- linear part of `D_{e_i} p_j` -/
def Pj' : V →ₗ[ZMod 2] F2 b := LinearMap.pi fun k => polarBilin (H.pj k) (H.pj_deg k) H.ei

/-- The fibre directions: changes of `l_i` (and of `l_j`) that the shared state and the other
direction do not see. -/
def Z : Submodule (ZMod 2) (F2 a) :=
  LinearMap.ker H.E2 ⊓ (LinearMap.ker H.W ⊓ LinearMap.ker H.lj ⊓ LinearMap.ker H.Pj').map H.li ⊓
    (LinearMap.ker H.W ⊓ LinearMap.ker H.li ⊓ LinearMap.ker H.Pi').map H.lj

theorem lemma1_E2 : H.E2 (H.ηp + H.ηm) = 0 := by
  funext k
  have h1 := H.dQi H.ea k
  have h2 := H.dQi H.eb k
  rw [D_eq_polar] at h1 h2
  rw [H.polQ k, h2, H.W_a, H.W_b, H.li_a, H.li_b] at h1
  simp only [map_add, Pi.add_apply, Pi.zero_apply] at h1 ⊢
  revert h1
  generalize H.E2 H.ηp k = u; generalize H.E2 H.ηm k = v; generalize H.E2 H.ci k = w
  generalize H.E0 k = x; generalize H.E1 H.δ k = y; generalize H.E1 H.w0 k = z
  decide +revert

/-- **Lemma 1 (symmetry).** -/
theorem lemma1 : H.ηp + H.ηm ∈ H.Z := by
  refine ⟨⟨H.lemma1_E2, H.ea + H.eb, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, H.eb + H.ed, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [LinearMap.mem_ker, H.W_a, H.W_b, add_self_zmod2]
  · simp [LinearMap.mem_ker, H.lj_a, H.lj_b, add_self_zmod2]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext k
    change polar (H.pj k) H.ei (H.ea + H.eb) = 0
    rw [(H.pj_deg k).polar_add_right, H.polpj, add_self_zmod2]
  · rw [map_add, H.li_a, H.li_b, add_comm]
  · simp [LinearMap.mem_ker, H.W_b, H.W_d, add_self_zmod2]
  · simp [LinearMap.mem_ker, H.li_b, H.li_d, add_self_zmod2]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext k
    change polar (H.pi k) H.ej (H.eb + H.ed) = 0
    rw [(H.pi_deg k).polar_add_right, H.polpi, add_self_zmod2]
  · rw [map_add, H.lj_b, H.lj_d, add_comm]

abbrev St (s t a : ℕ) := F2 s × F2 t × F2 a

/-- The state map. By `T_respects_Z` it acts on states modulo `Z`. -/
def T (x : St s t a) : St s t a := (x.1 + H.δ, x.2.1 + H.E0 + H.E1 x.1 + H.E2 x.2.2, x.2.2 + H.ηp)

theorem T_bijective : Function.Bijective H.T := by
  refine Finite.injective_iff_bijective.mp ?_
  rintro ⟨w, q, l⟩ ⟨w', q', l'⟩ h
  simp only [T, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl, h2, rfl⟩ := h
  simpa using h2

theorem T_respects_Z (w : F2 s) (q : F2 t) (l u : F2 a) (hu : u ∈ H.Z) :
    H.T (w, q, l + u) = ((H.T (w, q, l)).1, (H.T (w, q, l)).2.1, (H.T (w, q, l)).2.2 + u) := by
  have : H.E2 u = 0 := hu.1.1
  simp only [T, map_add, this, add_zero, add_right_comm]

variable (Γ : F2 s → F2 t → F2 a → F2 b → Prop)

def gi (x : V) : Prop := Γ (H.W x + H.w0) (fun k => H.Q k x) (H.li x + H.ci) (fun k => H.pi k x)
def gj (x : V) : Prop := Γ (H.W x + H.w0) (fun k => H.Q k x) (H.lj x + H.cj) (fun k => H.pj k x)

/-- The square `x, x+e_i, x+e_j, x+e_i+e_j` is never complete. -/
def SquareFree : Prop := ∀ x, ¬ (H.gi Γ x ∧ H.gj Γ x ∧ H.gi Γ (x + H.ej) ∧ H.gj Γ (x + H.ei))

open Classical in
/-- Number of private data over the class of a state for which the rule is 1. -/
noncomputable def A (x : St s t a) : ℕ := #{y : H.Z × F2 b | Γ x.1 x.2.1 (x.2.2 + y.1) y.2}

/-- All linear conditions imposed in Lemma 2. Their number is `s + 2a + 2b`, dependent or not. -/
def allLin : V →ₗ[ZMod 2] ((Fin s ⊕ (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b)) → ZMod 2) :=
  LinearMap.pi (Sum.elim (fun k => LinearMap.proj k ∘ₗ H.W)
    (Sum.elim (Sum.elim (fun k => LinearMap.proj k ∘ₗ H.li) (fun k => LinearMap.proj k ∘ₗ H.lj))
      (Sum.elim (fun k => LinearMap.proj k ∘ₗ H.Pi') (fun k => LinearMap.proj k ∘ₗ H.Pj'))))

end HomogPair

open Classical in
theorem card_add_card_le {Y : Type*} [Fintype Y] (P P' : Y → Prop) (σ : Y → Y) (hσ : Function.Injective σ)
    (h : ∀ y, ¬ (P y ∧ P' (σ y))) : #{y | P y} + #{y | P' y} ≤ Fintype.card Y := by
  have hb : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
  have e : #{y | P' y} = #{y | P' (σ y)} :=
    (Finset.card_bijective σ hb fun y => by simp).symm
  rw [e, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_filter]; exact fun y _ h1 h2 => h y ⟨h1, h2⟩

open Classical in
theorem dichotomy {Y : Type*} [Fintype Y] (P P' : Y → Prop) (σ σ' : Y → Y) (hσ : Function.Injective σ)
    (hσ' : Function.Injective σ') (h : ∀ y y', ¬ (P y ∧ P y' ∧ P' (σ y) ∧ P' (σ' y'))) :
    #{y | P y} + #{y | P' y} ≤ Fintype.card Y := by
  by_cases hy : ∃ y, P y ∧ P' (σ y)
  · obtain ⟨y, h1, h2⟩ := hy
    exact card_add_card_le P P' σ' hσ' fun y' h' => h y y' ⟨h1, h'.1, h2, h'.2⟩
  · push Not at hy
    exact card_add_card_le P P' σ hσ fun y h' => hy y h'.1 h'.2

namespace HomogPair
variable {s t a b R : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable (H : HomogPair s t a b R V) (Γ : F2 s → F2 t → F2 a → F2 b → Prop)

open Classical in
/-- **Lemma 2.** `A(x) + A(T x) ≤ |Z| 2^b` for every state `x`. Exact: no error term. -/
theorem lemma2 (hR : 2 * (s + 2 * a + 2 * b) + 2 * (t + 2 * b) ≤ R) (hfree : H.SquareFree Γ) (x : St s t a) :
    H.A Γ x + H.A Γ (H.T x) ≤ Fintype.card (H.Z × F2 b) := by
  obtain ⟨w, q, l⟩ := x
  obtain ⟨z0, hz0⟩ := H.indep (w + H.w0, l + H.ci, l + H.cj)
  simp only [Prod.mk.injEq] at hz0
  obtain ⟨hz1, hz2, hz3⟩ := hz0
  have hi : ∀ u : H.Z, ∃ h, H.W h = 0 ∧ H.lj h = 0 ∧ H.Pj' h = 0 ∧ H.li h = u := by
    rintro ⟨u, ⟨_, h, ⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩; exact ⟨h, h1, h2, h3, h4⟩
  have hj : ∀ u : H.Z, ∃ h, H.W h = 0 ∧ H.li h = 0 ∧ H.Pi' h = 0 ∧ H.lj h = u := by
    rintro ⟨u, _, h, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h, h1, h2, h3, h4⟩
  choose hu hu1 hu2 hu3 hu4 using hi
  choose hv hv1 hv2 hv3 hv4 using hj
  let m : H.Z → F2 b := fun u k => D H.ej (H.pi k) (z0 + hu u)
  let m' : H.Z → F2 b := fun u k => D H.ei (H.pj k) (z0 + hv u)
  let d : H.Z := ⟨H.ηp + H.ηm, H.lemma1⟩
  refine dichotomy (Y := H.Z × F2 b) (fun y => Γ w q (l + y.1) y.2)
    (fun y => Γ (w + H.δ) (q + H.E0 + H.E1 w + H.E2 l) (l + H.ηp + y.1) y.2)
    (fun y => (y.1, y.2 + m y.1)) (fun y => (y.1 + d, y.2 + m' y.1)) ?_ ?_ ?_
  · rintro ⟨u, p⟩ ⟨u', p'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simpa using h
  · rintro ⟨u, p⟩ ⟨u', p'⟩ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, h⟩ := h
    simpa using h
  rintro ⟨u, p⟩ ⟨u', p'⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  obtain ⟨z, hz, hF⟩ := full_support H.rank H.allLin
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (z0 + hu u + hv u') (Sum.elim q (Sum.elim p p'))
  have zW : H.W z = w + H.w0 := by
    have : H.W z = H.W (z0 + hu u + hv u') := funext fun k => congrFun hz (Sum.inl k)
    rw [this, map_add, map_add, hz1, hu1, hv1, add_zero, add_zero]
  have zi : H.li z = l + H.ci + u := by
    have : H.li z = H.li (z0 + hu u + hv u') := funext fun k => congrFun hz (Sum.inr (Sum.inl (Sum.inl k)))
    rw [this, map_add, map_add, hz2, hu4, hv2, add_zero]
  have zj : H.lj z = l + H.cj + u' := by
    have : H.lj z = H.lj (z0 + hu u + hv u') := funext fun k => congrFun hz (Sum.inr (Sum.inl (Sum.inr k)))
    rw [this, map_add, map_add, hz3, hu2, hv4, add_zero]
  have zPi : H.Pi' z = H.Pi' (z0 + hu u) := by
    have : H.Pi' z = H.Pi' (z0 + hu u + hv u') := funext fun k => congrFun hz (Sum.inr (Sum.inr (Sum.inl k)))
    rw [this, map_add _ (z0 + hu u), hv3, add_zero]
  have zPj : H.Pj' z = H.Pj' (z0 + hv u') := by
    have : H.Pj' z = H.Pj' (z0 + hu u + hv u') := funext fun k => congrFun hz (Sum.inr (Sum.inr (Sum.inr k)))
    rw [this, add_right_comm, map_add _ (z0 + hv u'), hu3, add_zero]
  have zQ : (fun k => H.Q k z) = q := funext fun k => hF (Sum.inl k)
  have zp : (fun k => H.pi k z) = p := funext fun k => hF (Sum.inr (Sum.inl k))
  have zp' : (fun k => H.pj k z) = p' := funext fun k => hF (Sum.inr (Sum.inr k))
  have shift : ∀ (f : V → ZMod 2) (e : V), f (z + e) = f z + D e f z := by
    intro f e; simp only [D]
    generalize f (z + e) = x1; generalize f z = x2
    decide +revert
  have cancel : ∀ (c r v : F2 a), r + c + v + c = r + v := by
    intro c r v; rw [add_right_comm r c v, add_assoc, add_self_zmod2, add_zero]
  have cancelW : w + H.w0 + H.w0 = w := by rw [add_assoc, add_self_zmod2, add_zero]
  have E2u : ∀ v : H.Z, H.E2 (v : F2 a) = 0 := fun v => v.2.1.1
  refine hfree z ⟨?_, ?_, ?_, ?_⟩
  · unfold gi; rw [zW, zQ, zi, zp, cancelW, cancel]; exact h1
  · unfold gj; rw [zW, zQ, zj, zp', cancelW, cancel]; exact h2
  · unfold gi
    have e1 : H.W (z + H.ej) + H.w0 = w + H.δ := by rw [map_add, zW, H.W_j, add_right_comm, cancelW]
    have e2 : (fun k => H.Q k (z + H.ej)) = q + H.E0 + H.E1 w + H.E2 l := by
      funext k
      rw [shift (H.Q k) H.ej, H.dQj, zW, zj, cancelW, cancel, map_add, E2u, add_zero, ← zQ]
      simp only [Pi.add_apply, add_assoc]
    have e3 : H.li (z + H.ej) + H.ci = l + H.ηp + u := by
      rw [map_add, zi, H.li_j, add_right_comm, cancel, add_right_comm]
    have e4 : (fun k => H.pi k (z + H.ej)) = p + m u := by
      funext k
      have : polar (H.pi k) H.ej z = polar (H.pi k) H.ej (z0 + hu u) := congrFun zPi k
      rw [shift (H.pi k) H.ej, D_eq_polar, this, ← D_eq_polar, ← zp]; rfl
    rw [e1, e2, e3, e4]; exact h3
  · unfold gj
    have e1 : H.W (z + H.ei) + H.w0 = w + H.δ := by rw [map_add, zW, H.W_i, add_right_comm, cancelW]
    have e2 : (fun k => H.Q k (z + H.ei)) = q + H.E0 + H.E1 w + H.E2 l := by
      funext k
      rw [shift (H.Q k) H.ei, H.dQi, zW, zi, cancelW, cancel, map_add, E2u, add_zero, ← zQ]
      simp only [Pi.add_apply, add_assoc]
    have e3 : H.lj (z + H.ei) + H.cj = l + H.ηp + ((u' + d : H.Z) : F2 a) := by
      have : ((u' + d : H.Z) : F2 a) = u' + (H.ηp + H.ηm) := rfl
      rw [map_add, zj, H.lj_i, add_right_comm, cancel, this]
      have h0 := add_self_zmod2 H.ηp
      calc l + (u' : F2 a) + H.ηm = l + u' + H.ηm + (H.ηp + H.ηp) := by rw [h0, add_zero]
        _ = _ := by abel
    have e4 : (fun k => H.pj k (z + H.ei)) = p' + m' u' := by
      funext k
      have : polar (H.pj k) H.ei z = polar (H.pj k) H.ei (z0 + hv u') := congrFun zPj k
      rw [shift (H.pj k) H.ei, D_eq_polar, this, ← D_eq_polar, ← zp']; rfl
    rw [e1, e2, e3, e4]; exact h4

open Classical in
/-- Averaging Lemma 2 over all states: at most half of all values of `(W, Q, l, p)` satisfy `Γ`. -/
theorem two_mul_card_le (hR : 2 * (s + 2 * a + 2 * b) + 2 * (t + 2 * b) ≤ R) (hfree : H.SquareFree Γ) :
    2 * #{y : St s t a × F2 b | Γ y.1.1 y.1.2.1 y.1.2.2 y.2} ≤ 2 ^ (s + a + (t + b)) := by
  set G := #{y : St s t a × F2 b | Γ y.1.1 y.1.2.1 y.1.2.2 y.2}
  have hsum : ∑ x : St s t a, H.A Γ x = Fintype.card H.Z * G := by
    have e : ∀ u : H.Z, #{y : St s t a × F2 b | Γ y.1.1 y.1.2.1 (y.1.2.2 + u) y.2} = G := by
      intro u
      refine Finset.card_bijective (fun y => ((y.1.1, y.1.2.1, y.1.2.2 + u), y.2)) ?_ (by intro y; simp)
      refine Finite.injective_iff_bijective.mp ?_
      rintro ⟨⟨w, q, l⟩, p⟩ ⟨⟨w', q', l'⟩, p'⟩ h
      simpa using h
    calc ∑ x : St s t a, H.A Γ x
        = ∑ x : St s t a, ∑ u : H.Z, ∑ p : F2 b, if Γ x.1 x.2.1 (x.2.2 + u) p then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [A, Finset.card_filter, Fintype.sum_prod_type]
      _ = ∑ u : H.Z, #{y : St s t a × F2 b | Γ y.1.1 y.1.2.1 (y.1.2.2 + u) y.2} := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter, Fintype.sum_prod_type (f := fun y : St s t a × F2 b => if Γ y.1.1 y.1.2.1 (y.1.2.2 + u) y.2 then 1 else 0)]
      _ = _ := by rw [Finset.sum_congr rfl fun u _ => e u]; simp
  have hT : ∑ x : St s t a, H.A Γ (H.T x) = ∑ x : St s t a, H.A Γ x :=
    H.T_bijective.sum_comp (fun x => H.A Γ x)
  have h := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (St s t a))) => H.lemma2 Γ hR hfree x
  rw [Finset.sum_add_distrib, hT, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod] at h
  have hc : Fintype.card (St s t a) * Fintype.card (F2 b) = 2 ^ (s + a + (t + b)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  have hZ : 0 < Fintype.card H.Z := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hZ
  calc Fintype.card H.Z * (2 * G) = Fintype.card H.Z * G + Fintype.card H.Z * G := by ring
    _ ≤ _ := h
    _ = Fintype.card H.Z * (Fintype.card (St s t a) * Fintype.card (F2 b)) := by
        simp only [Fintype.card_prod]; ring
    _ = _ := by rw [hc]

theorem highRank_left : HighRank R (Sum.elim H.Q H.pi) := by
  intro ψ hψ
  have e : comb (Sum.elim (ψ ∘ Sum.inl) (Sum.elim (ψ ∘ Sum.inr) 0)) (Sum.elim H.Q (Sum.elim H.pi H.pj)) =
      comb ψ (Sum.elim H.Q H.pi) := by
    funext x; simp [comb, Fintype.sum_sum_type]
  have hne : Sum.elim (ψ ∘ Sum.inl) (Sum.elim (ψ ∘ Sum.inr) (0 : Fin b → ZMod 2)) ≠ 0 := by
    intro h0
    apply hψ
    funext k
    rcases k with k | k
    · exact congrFun h0 (Sum.inl k)
    · exact congrFun h0 (Sum.inr (Sum.inl k))
  have := H.rank _ hne
  rwa [e] at this

open Classical in
/-- **Density bound.** With the rank threshold `R ≥ 2(s+2a+2b) + 2(t+2b) + 2e + 2`, where `2^-e ≤ ε`,
a square-free homogeneous pair has `μ_i ≤ 1/2 + ε/2`. -/
theorem density_le (e : ℕ) (ε : ℝ) (he : ((2 : ℝ) ^ e)⁻¹ ≤ ε)
    (hR : 2 * (s + 2 * a + 2 * b) + 2 * (t + 2 * b) + 2 * e + 2 ≤ R) (hfree : H.SquareFree Γ) :
    (#{x | H.gi Γ x} : ℝ) / Fintype.card V ≤ 1 / 2 + ε / 2 := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let L : V →ₗ[ZMod 2] ((Fin s ⊕ Fin a) → ZMod 2) :=
    LinearMap.pi (Sum.elim (fun k => LinearMap.proj k ∘ₗ H.W) (fun k => LinearMap.proj k ∘ₗ H.li))
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := H.indep (fun k => y (Sum.inl k), fun k => y (Sum.inr k), 0)
    simp only [Prod.mk.injEq] at hx
    refine ⟨x, funext fun k => ?_⟩
    rcases k with k | k
    · exact congrFun hx.1 k
    · exact congrFun hx.2.1 k
  set c : ℝ := (2 : ℝ) ^ (-(R : ℝ) / 2) with hc
  let S : Finset (St s t a × F2 b) := {y | Γ y.1.1 y.1.2.1 y.1.2.2 y.2}
  let val : V → St s t a × F2 b := fun x => ((H.W x + H.w0, fun k => H.Q k x, H.li x + H.ci), fun k => H.pi k x)
  have hfib : ∀ y ∈ S, (#{x ∈ ({x | H.gi Γ x} : Finset V) | val x = y} : ℝ) ≤
      Fintype.card V * (((2 : ℝ) ^ (s + a + (t + b)))⁻¹ + c) := by
    rintro ⟨⟨w, q, l⟩, p⟩ _
    have h := equidistribution H.highRank_left L hL (Sum.elim (w + H.w0) (l + H.ci)) (Sum.elim q p)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    have h' := (abs_le.mp h).2
    rw [sub_le_iff_le_add, div_le_iff₀ hV, mul_comm, add_comm (2 ^ (-(R : ℝ) / 2) : ℝ)] at h'
    refine le_trans ?_ h'
    norm_cast
    refine Finset.card_le_card fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and, val, Prod.mk.injEq] at hx ⊢
    obtain ⟨_, ⟨h1, h2, h3⟩, h4⟩ := hx
    have c1 : H.W x = w + H.w0 := by rw [← h1, add_assoc, add_self_zmod2, add_zero]
    have c2 : H.li x = l + H.ci := by rw [← h3, add_assoc, add_self_zmod2, add_zero]
    refine ⟨funext fun k => ?_, fun k => ?_⟩
    · rcases k with k | k
      · exact congrFun c1 k
      · exact congrFun c2 k
    · rcases k with k | k
      · exact congrFun h2 k
      · exact congrFun h4 k
  have hcount : (#{x | H.gi Γ x} : ℝ) ≤ #S * (Fintype.card V * (((2 : ℝ) ^ (s + a + (t + b)))⁻¹ + c)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := val) (t := S) (fun x hx => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [S, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact hx)]
    push_cast
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hhalf : 2 * (#S : ℝ) ≤ 2 ^ (s + a + (t + b)) := by
    exact_mod_cast H.two_mul_card_le Γ (by omega) hfree
  have hcle : (2 : ℝ) ^ (s + a + (t + b)) * c ≤ ε := by
    have e1 : c ≤ ((2 : ℝ) ^ (s + a + (t + b)))⁻¹ * ((2 : ℝ) ^ e)⁻¹ := by
      rw [hc, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h0 : (2 * (s + 2 * a + 2 * b) + 2 * (t + 2 * b) + 2 * e + 2 : ℝ) ≤ R := by exact_mod_cast hR
      have h1 := Nat.cast_nonneg (α := ℝ) a
      have h2 := Nat.cast_nonneg (α := ℝ) b
      push_cast
      linarith
    calc (2 : ℝ) ^ (s + a + (t + b)) * c ≤ 2 ^ (s + a + (t + b)) * (((2 : ℝ) ^ (s + a + (t + b)))⁻¹ * ((2 : ℝ) ^ e)⁻¹) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = ((2 : ℝ) ^ e)⁻¹ := by field_simp
      _ ≤ ε := he
  rw [div_le_iff₀ hV]
  refine hcount.trans ?_
  have hc0 : 0 ≤ c := by positivity
  set N : ℝ := (2 : ℝ) ^ (s + a + (t + b))
  have hN : 0 < N := by positivity
  have h1 : (#S : ℝ) * N⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hN]; linarith
  have h2 : (#S : ℝ) * c ≤ ε / 2 := by nlinarith
  calc (#S : ℝ) * (Fintype.card V * (N⁻¹ + c)) = (#S * N⁻¹ + #S * c) * Fintype.card V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hV.le

end HomogPair
end Cubic86
