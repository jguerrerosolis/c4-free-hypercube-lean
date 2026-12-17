import Mathlib

/-! Module 1: derivatives over `ZMod 2`, the polar form of a function of degree at most 2, its rank,
and the bound `|E (-1)^q| ≤ 2^(-rank/2)`. No Dickson normal form is needed. -/

open Finset
namespace Cubic86

section Deriv
variable {V : Type*} [AddCommGroup V]

/-- Discrete derivative. -/
def D (h : V) (f : V → ZMod 2) : V → ZMod 2 := fun x => f (x + h) + f x

/-- Functional degree at most `d`: every `(d+1)`-fold derivative vanishes. -/
def DegLE : ℕ → (V → ZMod 2) → Prop
  | 0, f => ∀ h, D h f = 0
  | d + 1, f => ∀ h, DegLE d (D h f)

theorem D_comm (h k : V) (f : V → ZMod 2) : D h (D k f) = D k (D h f) := by
  funext x
  simp only [D, add_right_comm x h k]
  ring

/-- The polar form of `q`. -/
def polar (q : V → ZMod 2) (x y : V) : ZMod 2 := q (x + y) + q x + q y + q 0

theorem polar_comm (q : V → ZMod 2) (x y : V) : polar q x y = polar q y x := by
  simp only [polar, add_comm x y]; ring

theorem D_eq_polar (q : V → ZMod 2) (h x : V) : D h q x = polar q h x + (q h + q 0) := by
  simp only [D, polar, add_comm x h]
  generalize q (h + x) = a; generalize q h = b; generalize q x = c; generalize q 0 = d
  decide +revert

theorem DegLE.polar_add_left {q : V → ZMod 2} (hq : DegLE 2 q) (x y z : V) :
    polar q (x + y) z = polar q x z + polar q y z := by
  have h := congrFun (hq x y z) 0
  simp only [D, Pi.zero_apply, zero_add] at h
  have e1 : z + y + x = x + y + z := by abel
  have e2 : z + x = x + z := by abel
  have e3 : y + x = x + y := by abel
  have e4 : z + y = y + z := by abel
  rw [e1, e2, e3, e4] at h
  simp only [polar]
  revert h
  generalize q (x + y + z) = a1; generalize q (y + z) = a2; generalize q (x + z) = a3
  generalize q (x + y) = a4; generalize q x = a5; generalize q y = a6; generalize q z = a7; generalize q 0 = a8
  decide +revert

theorem DegLE.polar_add_right {q : V → ZMod 2} (hq : DegLE 2 q) (x y z : V) :
    polar q x (y + z) = polar q x y + polar q x z := by
  rw [polar_comm, hq.polar_add_left, polar_comm q y, polar_comm q z]

theorem polar_zero_left (q : V → ZMod 2) (x : V) : polar q 0 x = 0 := by
  simp only [polar, zero_add]
  generalize q x = a; generalize q 0 = b
  decide +revert

theorem polar_self [Module (ZMod 2) V] (q : V → ZMod 2) (x : V) : polar q x x = 0 := by
  have : x + x = 0 := by rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  simp only [polar, this]
  generalize q x = a; generalize q 0 = b
  decide +revert

end Deriv

section Bias
variable {V : Type*} [AddCommGroup V]

/-- The sign `(-1)^a`. -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi_zero : chi 0 = 1 := rfl
theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by decide +revert
theorem chi_le_one (a : ZMod 2) : chi a ≤ 1 := by decide +revert
theorem abs_chi (a : ZMod 2) : |chi a| = 1 := by decide +revert

variable [Fintype V]

/-- `∑ x, (-1)^(f x)`. -/
def expSum (f : V → ZMod 2) : ℤ := ∑ x, chi (f x)

theorem expSum_eq_zero_of_shift {f : V → ZMod 2} (x₀ : V) (h : ∀ x, f (x + x₀) = f x + 1) : expSum f = 0 := by
  have e : expSum f = -expSum f := by
    unfold expSum
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.addRight x₀)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, h, chi_add, show chi 1 = -1 from rfl]; ring
  omega

open Classical in
/-- Number of vectors in the radical of the polar form. -/
noncomputable def radCard (q : V → ZMod 2) : ℕ := #{h : V | ∀ x, polar q h x = 0}

/-- Weyl squaring: `(∑ (-1)^q)^2 ≤ |V| * |rad q|`. -/
theorem expSum_sq_le {q : V → ZMod 2} (hq : DegLE 2 q) :
    expSum q ^ 2 ≤ (Fintype.card V : ℤ) * radCard q := by
  classical
  have h1 : expSum q ^ 2 = ∑ h : V, ∑ x : V, chi (polar q h x + (q h + q 0)) := by
    rw [sq, expSum, Finset.sum_mul_sum, Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [Finset.sum_comm]
    have : ∀ x : V, ∑ y : V, chi (q x) * chi (q y) = ∑ h : V, chi (polar q h x + (q h + q 0)) := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Equiv.coe_addLeft, ← chi_add, ← D_eq_polar, D, add_comm]
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_comm]
  have h2 : ∀ h : V, ∑ x : V, chi (polar q h x + (q h + q 0)) ≤
      if (∀ x, polar q h x = 0) then (Fintype.card V : ℤ) else 0 := by
    intro h
    split_ifs with hr
    · calc ∑ x : V, chi (polar q h x + (q h + q 0)) ≤ ∑ _x : V, (1 : ℤ) :=
            Finset.sum_le_sum fun x _ => chi_le_one _
        _ = Fintype.card V := by simp
    · push Not at hr
      obtain ⟨x₀, hx₀⟩ := hr
      have hx1 : polar q h x₀ = 1 := by
        revert hx₀; generalize polar q h x₀ = a; decide +revert
      refine (expSum_eq_zero_of_shift (f := fun x => polar q h x + (q h + q 0)) x₀ fun x => ?_).le
      simp only [hq.polar_add_right, hx1]; ring
  rw [h1]
  refine (Finset.sum_le_sum fun h _ => h2 h).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, radCard, mul_comm]

end Bias

section Rank
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem smul_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by decide +revert

/-- The polar form as a bilinear map. It is alternating by `polar_self`. -/
def polarBilin (q : V → ZMod 2) (hq : DegLE 2 q) : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (polar q) hq.polar_add_left
    (by intro c x y; rcases smul_cases c with rfl | rfl <;> simp [polar_zero_left])
    hq.polar_add_right
    (by intro c x y; rcases smul_cases c with rfl | rfl <;> simp [polar_comm q x, polar_zero_left])

/-- Rank of a function of degree at most 2: the rank of its polar form. -/
noncomputable def qrank (q : V → ZMod 2) (hq : DegLE 2 q) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (polarBilin q hq))

variable [Fintype V]

theorem card_eq_two_pow_rank_mul_radCard (q : V → ZMod 2) (hq : DegLE 2 q) :
    Fintype.card V = 2 ^ qrank q hq * radCard q := by
  classical
  have hk : radCard q = Nat.card (LinearMap.ker (polarBilin q hq)) := by
    rw [radCard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    rw [LinearMap.mem_ker, LinearMap.ext_iff]; rfl
  have hr := LinearMap.finrank_range_add_finrank_ker (polarBilin q hq)
  have c1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  have c2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (polarBilin q hq))
  rw [Nat.card_zmod] at c1 c2
  rw [← Nat.card_eq_fintype_card, c1, hk, c2, ← hr, pow_add]; rfl

/-- The bias-to-rank bound `|E (-1)^q| ≤ 2^(-rank/2)`. -/
theorem abs_bias_le (q : V → ZMod 2) (hq : DegLE 2 q) :
    |(expSum q : ℝ) / Fintype.card V| ≤ (2 : ℝ) ^ (-(qrank q hq : ℝ) / 2) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ((expSum q : ℝ)) ^ 2 ≤ Fintype.card V * radCard q := by exact_mod_cast expSum_sq_le hq
  have h2 : (Fintype.card V : ℝ) = 2 ^ qrank q hq * radCard q := by
    exact_mod_cast card_eq_two_pow_rank_mul_radCard q hq
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h3 : ((2 : ℝ) ^ (-(qrank q hq : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ qrank q hq)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1; push_cast; ring
  rw [h3, div_pow, div_le_iff₀ (by positivity)]
  have hp : (0 : ℝ) < 2 ^ qrank q hq := by positivity
  calc (expSum q : ℝ) ^ 2 ≤ Fintype.card V * radCard q := h1
    _ = ((2 : ℝ) ^ qrank q hq)⁻¹ * (Fintype.card V : ℝ) ^ 2 := by
        rw [sq, ← mul_assoc]; nth_rw 3 [h2]; field_simp

end Rank
end Cubic86
