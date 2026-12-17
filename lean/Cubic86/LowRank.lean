import Cubic86.Quad

/-! Normal form of a function of degree at most 2 over `ZMod 2`: if its polar form has rank `r`, it is
an affine function plus `r / 2` products of linear forms. Consequences used to peel low-rank
combinations of quadratics. -/

open Finset
namespace Cubic86

section RankDrop
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- If `B a b = 1`, subtracting the hyperbolic plane of `a, b` lowers the rank by exactly 2. -/
theorem finrank_range_drop (B B' : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (a b : V)
    (haa : B a a = 0) (hbb : B b b = 0) (hab : B a b = 1) (hba : B b a = 1)
    (h : ∀ x y, B' x y = B x y + (B x b * B a y + B y b * B a x)) (hsymm : ∀ x y, B x y = B y x) :
    Module.finrank (ZMod 2) (LinearMap.range B) = Module.finrank (ZMod 2) (LinearMap.range B') + 2 := by
  let Ψ : V →ₗ[ZMod 2] ZMod 2 × ZMod 2 := (B b).prod (B a)
  have hle : LinearMap.ker B ≤ LinearMap.ker B' := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext y
    rw [h, hsymm a x, hx]; simp
  have ha : a ∈ LinearMap.ker B' := by
    rw [LinearMap.mem_ker]; ext y
    rw [h, hab, haa, one_mul, mul_zero, add_zero, LinearMap.zero_apply]
    generalize B a y = c; decide +revert
  have hb : b ∈ LinearMap.ker B' := by
    rw [LinearMap.mem_ker]; ext y
    rw [h, hbb, hab, zero_mul, mul_one, zero_add, hsymm y b, LinearMap.zero_apply]
    generalize B b y = c; decide +revert
  have hker : LinearMap.ker (Ψ.domRestrict (LinearMap.ker B')) =
      (LinearMap.ker B).comap (LinearMap.ker B').subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap, Submodule.subtype_apply, Ψ,
      LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      ext y
      have h3 : B' x y = 0 := by rw [LinearMap.mem_ker.mp hx]; rfl
      rw [h, hsymm x b, h1, h2] at h3
      simpa using h3
    · intro h1
      rw [hsymm b x, hsymm a x, h1]; simp
  have hrange : LinearMap.range (Ψ.domRestrict (LinearMap.ker B')) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨c, d⟩
    refine ⟨c • ⟨a, ha⟩ + d • ⟨b, hb⟩, ?_⟩
    simp [Ψ, LinearMap.domRestrict_apply, haa, hbb, hab, hba]
  have e1 := LinearMap.finrank_range_add_finrank_ker (Ψ.domRestrict (LinearMap.ker B'))
  rw [hrange, finrank_top, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, Module.finrank_prod,
    Module.finrank_self] at e1
  have e2 := LinearMap.finrank_range_add_finrank_ker B
  have e3 := LinearMap.finrank_range_add_finrank_ker B'
  omega

end RankDrop

section NormalForm
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem DegLE.add_mul_linear {q : V → ZMod 2} (hq : DegLE 2 q) (u v : V →ₗ[ZMod 2] ZMod 2) :
    DegLE 2 (fun x => q x + u x * v x) := by
  intro h k m
  funext x
  have e1 : D m (D k (D h fun x => q x + u x * v x)) x =
      D m (D k (D h q)) x + D m (D k (D h fun x => u x * v x)) x := by
    simp only [D]; ring
  have e2 : D m (D k (D h fun x => u x * v x)) x = 0 := by
    simp only [D, map_add]
    generalize u x = a1; generalize u h = a2; generalize u k = a3; generalize u m = a4
    generalize v x = b1; generalize v h = b2; generalize v k = b3; generalize v m = b4
    decide +revert
  have e3 : D m (D k (D h q)) = 0 := hq h k m
  rw [e1, e2, e3]; rfl

theorem polar_add_mul (q : V → ZMod 2) (u v : V →ₗ[ZMod 2] ZMod 2) (x y : V) :
    polar (fun x => q x + u x * v x) x y = polar q x y + (u x * v y + u y * v x) := by
  simp only [polar, map_add, map_zero]
  generalize q (x + y) = a1; generalize q x = a2; generalize q y = a3; generalize q 0 = a4
  generalize u x = b1; generalize u y = b2; generalize v x = b3; generalize v y = b4
  decide +revert

/-- A function whose polar form vanishes is affine. -/
theorem exists_affine_of_polar_eq_zero {q : V → ZMod 2} (h : ∀ x y, polar q x y = 0) :
    ∃ l₀ : V →ₗ[ZMod 2] ZMod 2, ∀ x, q x = q 0 + l₀ x := by
  refine ⟨{ toFun := fun x => q x + q 0, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, fun x => ?_⟩
  · have := h x y
    simp only [polar] at this
    revert this
    generalize q (x + y) = a; generalize q x = b; generalize q y = c; generalize q 0 = d
    decide +revert
  · rcases smul_cases c with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]; generalize q 0 = d; decide +revert
    · simp
  · change q x = q 0 + (q x + q 0)
    generalize q x = a; generalize q 0 = b; decide +revert

theorem move_product {q p c l s : ZMod 2} (h : q + p = c + l + s) : q = c + l + (p + s) := by
  decide +revert

variable [Finite V]

/-- **Normal form.** A function of degree at most 2 and rank `r` is affine plus `r / 2` products of linear forms. -/
theorem quad_normal_form (q : V → ZMod 2) (hq : DegLE 2 q) :
    ∃ (k : ℕ) (u v : Fin k → V →ₗ[ZMod 2] ZMod 2) (l₀ : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      2 * k = qrank q hq ∧ ∀ x, q x = c + l₀ x + ∑ t, u t x * v t x := by
  induction hr : qrank q hq using Nat.strong_induction_on generalizing q with
  | _ r ih =>
    by_cases h0 : ∀ x y, polar q x y = 0
    · obtain ⟨l₀, hl⟩ := exists_affine_of_polar_eq_zero h0
      have hB : polarBilin q hq = 0 := LinearMap.ext fun x => LinearMap.ext fun y => h0 x y
      refine ⟨0, Fin.elim0, Fin.elim0, l₀, q 0, ?_, fun x => by simpa using hl x⟩
      rw [← hr, qrank, hB, LinearMap.range_zero, finrank_bot]
    · push Not at h0
      obtain ⟨a, b, hne⟩ := h0
      have hab : polar q a b = 1 := (smul_cases _).resolve_left hne
      let u₀ : V →ₗ[ZMod 2] ZMod 2 := polarBilin q hq b
      let v₀ : V →ₗ[ZMod 2] ZMod 2 := polarBilin q hq a
      have hq' := hq.add_mul_linear u₀ v₀
      have hdrop : qrank q hq = qrank _ hq' + 2 := by
        refine finrank_range_drop _ _ a b (polar_self q a) (polar_self q b) hab
          ((polar_comm q b a).trans hab) (fun x y => ?_) (fun x y => polar_comm q x y)
        change polar (fun x => q x + u₀ x * v₀ x) x y =
          polar q x y + (polar q x b * polar q a y + polar q y b * polar q a x)
        rw [polar_add_mul, polar_comm q x b, polar_comm q y b]; rfl
      obtain ⟨k, u, v, l₀, c, hk, hx⟩ := ih (qrank _ hq') (by omega) _ hq' rfl
      refine ⟨k + 1, Fin.cons u₀ u, Fin.cons v₀ v, l₀, c, by omega, fun x => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact move_product (hx x)

/-- A function of degree at most 2 and rank less than `R` is a function of at most `R` linear forms. -/
theorem low_rank_factor (q : V → ZMod 2) (hq : DegLE 2 q) {R : ℕ} (hR : qrank q hq < R) :
    ∃ m ≤ R, ∃ (L : Fin m → V →ₗ[ZMod 2] ZMod 2) (φ : (Fin m → ZMod 2) → ZMod 2),
      ∀ x, q x = φ fun j => L j x := by
  obtain ⟨k, u, v, l₀, c, hk, hx⟩ := quad_normal_form q hq
  let e := Fintype.equivFin (Fin k ⊕ Fin k ⊕ Unit)
  refine ⟨_, ?_, fun j => Sum.elim u (Sum.elim v fun _ => l₀) (e.symm j),
    fun w => c + w (e (Sum.inr (Sum.inr ()))) + ∑ t, w (e (Sum.inl t)) * w (e (Sum.inr (Sum.inl t))), fun x => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  · simpa using hx x

section Peel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [AddCommGroup V] [Module (ZMod 2) V] [Finite V] in
theorem eq_sum_erase_add (F : ι → V → ZMod 2) (ψ : ι → ZMod 2) {k₀ : ι} (h₀ : ψ k₀ ≠ 0) (x : V) :
    F k₀ x = ∑ k ∈ univ.erase k₀, ψ k * F k x + ∑ k, ψ k * F k x := by
  rw [← Finset.add_sum_erase univ (fun k => ψ k * F k x) (mem_univ k₀), (smul_cases (ψ k₀)).resolve_left h₀]
  generalize ∑ k ∈ univ.erase k₀, ψ k * F k x = s; generalize F k₀ x = f
  decide +revert

/-- **Peeling, explicit form.** If a combination involving `F k₀` has rank `2k < R`, then `F k₀` is the
rest of the combination plus an affine function and `k` products: `2k + 1 ≤ R` linear forms.
The combination is written out; it is `comb ψ F` of `FullSupport.lean` by definition. -/
theorem low_rank_peel (F : ι → V → ZMod 2) (ψ : ι → ZMod 2) {k₀ : ι} (h₀ : ψ k₀ ≠ 0)
    (hq : DegLE 2 fun x => ∑ k, ψ k * F k x) {R : ℕ} (hR : qrank _ hq < R) :
    ∃ (k : ℕ) (u v : Fin k → V →ₗ[ZMod 2] ZMod 2) (l₀ : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      2 * k = qrank _ hq ∧ 2 * k + 1 ≤ R ∧
        ∀ x, F k₀ x = ∑ k ∈ univ.erase k₀, ψ k * F k x + (c + l₀ x + ∑ t, u t x * v t x) := by
  obtain ⟨k, u, v, l₀, c, hk, hx⟩ := quad_normal_form _ hq
  exact ⟨k, u, v, l₀, c, hk, by omega, fun x => by rw [← hx x]; exact eq_sum_erase_add F ψ h₀ x⟩

/-- **Peeling, factored form.** -/
theorem low_rank_peel_factor (F : ι → V → ZMod 2) (ψ : ι → ZMod 2) {k₀ : ι} (h₀ : ψ k₀ ≠ 0)
    (hq : DegLE 2 fun x => ∑ k, ψ k * F k x) {R : ℕ} (hR : qrank _ hq < R) :
    ∃ m ≤ R, ∃ (L : Fin m → V →ₗ[ZMod 2] ZMod 2) (φ : (Fin m → ZMod 2) → ZMod 2),
      ∀ x, F k₀ x = ∑ k ∈ univ.erase k₀, ψ k * F k x + φ fun j => L j x := by
  obtain ⟨m, hm, L, φ, hx⟩ := low_rank_factor _ hq hR
  exact ⟨m, hm, L, φ, fun x => by rw [← hx x]; exact eq_sum_erase_add F ψ h₀ x⟩

end Peel
end NormalForm
end Cubic86

#check @Cubic86.quad_normal_form
#check @Cubic86.low_rank_factor
#check @Cubic86.low_rank_peel
#check @Cubic86.low_rank_peel_factor
#print axioms Cubic86.quad_normal_form
#print axioms Cubic86.low_rank_factor
#print axioms Cubic86.low_rank_peel
#print axioms Cubic86.low_rank_peel_factor
