import Cubic86.Quad

/-! Module 2: joint full support and equidistribution of quadratics of high rank on the fibres of a
linear map. The linear map need not be surjective, so its coordinates may be linearly dependent. -/

open Finset
namespace Cubic86

section Degree
variable {V : Type*} [AddCommGroup V]

theorem D_zero (h : V) : D h (0 : V → ZMod 2) = 0 := by funext x; simp [D]

theorem D_add (h : V) (f g : V → ZMod 2) : D h (f + g) = D h f + D h g := by
  funext x; simp only [D, Pi.add_apply]; ring

variable [Module (ZMod 2) V]

theorem DegLE.add_linear {q : V → ZMod 2} (hq : DegLE 2 q) (l : V →ₗ[ZMod 2] ZMod 2) :
    DegLE 2 (q + ⇑l) := by
  intro h k m
  have e : D k (D h (⇑l)) = 0 := by
    funext x
    simp only [D, map_add, Pi.zero_apply]
    generalize l x = a; generalize l h = b; generalize l k = c
    decide +revert
  rw [D_add, D_add, D_add, e, D_zero, add_zero]
  exact hq h k m

theorem polar_add_linear (q : V → ZMod 2) (l : V →ₗ[ZMod 2] ZMod 2) : polar (q + ⇑l) = polar q := by
  funext x y
  simp only [polar, Pi.add_apply, map_add, map_zero]
  generalize q (x + y) = a1; generalize q x = a2; generalize q y = a3; generalize q 0 = a4
  generalize l x = b1; generalize l y = b2
  decide +revert

theorem qrank_add_linear {q : V → ZMod 2} (hq : DegLE 2 q) (l : V →ₗ[ZMod 2] ZMod 2) :
    qrank (q + ⇑l) (hq.add_linear l) = qrank q hq := by
  have : polarBilin (q + ⇑l) (hq.add_linear l) = polarBilin q hq := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact congrFun (congrFun (polar_add_linear q l) x) y
  unfold qrank; rw [this]

end Degree

section Fourier
variable {ι : Type*} [Fintype ι]

/-- The combination `∑ ψ_k f_k`. -/
def comb {V : Type*} (ψ : ι → ZMod 2) (f : ι → V → ZMod 2) : V → ZMod 2 := fun x => ∑ k, ψ k * f k x

theorem sum_chi_dot [DecidableEq ι] (v : ι → ZMod 2) :
    ∑ ψ : ι → ZMod 2, chi (∑ k, ψ k * v k) = if v = 0 then 2 ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h; simp [chi_zero]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hk1 : v k = 1 := (smul_cases (v k)).resolve_left hk
    refine expSum_eq_zero_of_shift (f := fun ψ : ι → ZMod 2 => ∑ k, ψ k * v k) (Pi.single k 1) fun ψ => ?_
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, hk1]

variable {V : Type*}

theorem count_bound [DecidableEq ι] (X : Finset V) (F : ι → V → ZMod 2) (B : ℝ)
    (h : ∀ ψ : ι → ZMod 2, ψ ≠ 0 → |((∑ x ∈ X, chi (comb ψ F x) : ℤ) : ℝ)| ≤ B) (v : ι → ZMod 2) :
    |(2 : ℝ) ^ Fintype.card ι * #{x ∈ X | ∀ k, F k x = v k} - #X| ≤ (2 ^ Fintype.card ι - 1) * B := by
  have e1 : (2 : ℤ) ^ Fintype.card ι * #{x ∈ X | ∀ k, F k x = v k} =
      ∑ ψ : ι → ZMod 2, chi (∑ k, ψ k * v k) * ∑ x ∈ X, chi (comb ψ F x) := by
    calc (2 : ℤ) ^ Fintype.card ι * #{x ∈ X | ∀ k, F k x = v k}
        = ∑ x ∈ X, if (∀ k, F k x = v k) then (2 : ℤ) ^ Fintype.card ι else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x ∈ X, ∑ ψ : ι → ZMod 2, chi (∑ k, ψ k * (v k + F k x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_chi_dot]
          refine if_congr ?_ rfl rfl
          rw [funext_iff]
          refine forall_congr' fun k => ?_
          simp only [Pi.zero_apply]
          generalize F k x = a; generalize v k = b
          decide +revert
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← chi_add]
          simp only [comb, mul_add, Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ι → ZMod 2))] at e1
  have e2 : chi (∑ k, (0 : ι → ZMod 2) k * v k) * ∑ x ∈ X, chi (comb 0 F x) = #X := by
    simp [comb, chi_zero]
  rw [e2] at e1
  have e3 : (2 : ℝ) ^ Fintype.card ι * #{x ∈ X | ∀ k, F k x = v k} - #X =
      ∑ ψ ∈ univ.erase (0 : ι → ZMod 2), ((chi (∑ k, ψ k * v k) : ℤ) : ℝ) * ((∑ x ∈ X, chi (comb ψ F x) : ℤ) : ℝ) := by
    rw [sub_eq_iff_eq_add']; exact_mod_cast e1
  rw [e3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) fun ψ hψ => ?_).trans ?_
  · rw [abs_mul, ← Int.cast_abs, abs_chi, Int.cast_one, one_mul]
    exact h ψ (Finset.ne_of_mem_erase hψ)
  · rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; exact le_rfl

end Fourier

section Fibres
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Every nonzero combination of the `F k` has degree at most 2 and rank at least `R`. -/
def HighRank (R : ℕ) (F : ι → V → ZMod 2) : Prop :=
  ∀ ψ : ι → ZMod 2, ψ ≠ 0 → ∃ hq : DegLE 2 (comb ψ F), R ≤ qrank (comb ψ F) hq

theorem abs_expSum_le {q : V → ZMod 2} (hq : DegLE 2 q) {R : ℕ} (hR : R ≤ qrank q hq)
    (l : V →ₗ[ZMod 2] ZMod 2) : |(expSum (q + ⇑l) : ℝ)| ≤ Fintype.card V * (2 : ℝ) ^ (-(R : ℝ) / 2) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := abs_bias_le _ (hq.add_linear l)
  rw [qrank_add_linear hq l, abs_div, abs_of_pos hV, div_le_iff₀ hV, mul_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hV.le)
  have : (R : ℝ) ≤ qrank q hq := by exact_mod_cast hR
  linarith

/-- The character sum over a fibre of a linear map is no larger than the bound over the whole space. -/
theorem abs_fibre_sum_le {q : V → ZMod 2} (hq : DegLE 2 q) {R : ℕ} (hR : R ≤ qrank q hq)
    (L : V →ₗ[ZMod 2] (κ → ZMod 2)) (y : κ → ZMod 2) :
    |((∑ x with L x = y, chi (q x) : ℤ) : ℝ)| ≤ Fintype.card V * (2 : ℝ) ^ (-(R : ℝ) / 2) := by
  set B := Fintype.card V * (2 : ℝ) ^ (-(R : ℝ) / 2)
  have e1 : (2 : ℤ) ^ Fintype.card κ * ∑ x with L x = y, chi (q x) =
      ∑ l : κ → ZMod 2, chi (∑ k, l k * y k) * expSum (q + ⇑(∑ k, l k • (LinearMap.proj k ∘ₗ L))) := by
    calc (2 : ℤ) ^ Fintype.card κ * ∑ x with L x = y, chi (q x)
        = ∑ x, chi (q x) * ∑ l : κ → ZMod 2, chi (∑ k, l k * (y k + L x k)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_chi_dot]
          have : (L x = y) ↔ ((fun k => y k + L x k) = 0) := by
            rw [funext_iff, funext_iff]
            refine forall_congr' fun k => ?_
            simp only [Pi.zero_apply]
            generalize L x k = a; generalize y k = b
            decide +revert
          by_cases hh : L x = y
          · rw [if_pos hh, if_pos (this.mp hh), mul_comm]
          · rw [if_neg hh, if_neg (fun h => hh (this.mpr h)), mul_zero]
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [expSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← chi_add, ← chi_add]
          congr 1
          simp only [Pi.add_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          ring
  have hp : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  have e1' : (2 : ℝ) ^ Fintype.card κ * ((∑ x with L x = y, chi (q x) : ℤ) : ℝ) =
      ∑ l : κ → ZMod 2, ((chi (∑ k, l k * y k) : ℤ) : ℝ) *
        ((expSum (q + ⇑(∑ k, l k • (LinearMap.proj k ∘ₗ L))) : ℤ) : ℝ) := by exact_mod_cast e1
  have e2 : (2 : ℝ) ^ Fintype.card κ * |((∑ x with L x = y, chi (q x) : ℤ) : ℝ)| ≤ 2 ^ Fintype.card κ * B := by
    calc (2 : ℝ) ^ Fintype.card κ * |((∑ x with L x = y, chi (q x) : ℤ) : ℝ)|
        = |(2 : ℝ) ^ Fintype.card κ * ((∑ x with L x = y, chi (q x) : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos hp]
      _ ≤ ∑ _l : κ → ZMod 2, B := by
          rw [e1']
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, ← Int.cast_abs, abs_chi, Int.cast_one, one_mul]
          exact abs_expSum_le hq hR _
      _ = 2 ^ Fintype.card κ * B := by simp
  exact le_of_mul_le_mul_left e2 hp

theorem card_fibre (L : V →ₗ[ZMod 2] (κ → ZMod 2)) (x₀ : V) :
    Fintype.card V ≤ 2 ^ Fintype.card κ * #{x | L x = L x₀} := by
  have h : ∀ y ∈ (univ : Finset (κ → ZMod 2)), #{x : V | L x = y} ≤ #{x | L x = L x₀} := by
    intro y _
    rcases Finset.eq_empty_or_nonempty ({x : V | L x = y} : Finset V) with he | ⟨x₁, hx₁⟩
    · simp [he]
    · refine Finset.card_le_card_of_injOn (fun x => x - x₁ + x₀) ?_ ?_
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hx hx₁ ⊢
        rw [map_add, map_sub, hx, hx₁, sub_self, zero_add]
      · intro x _ x' _ hxx; simpa using hxx
  have e := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset (κ → ZMod 2)))
    (f := fun x => L x) (fun _ _ => mem_univ _)
  have h2 := Finset.sum_le_sum h
  rw [← e] at h2
  simpa using h2

/-- **Full support.** If `R ≥ 2|κ| + 2|ι|`, the quadratics take every value on every nonempty fibre. -/
theorem full_support {R : ℕ} {F : ι → V → ZMod 2} (hF : HighRank R F) (L : V →ₗ[ZMod 2] (κ → ZMod 2))
    (hR : 2 * Fintype.card κ + 2 * Fintype.card ι ≤ R) (x₀ : V) (v : ι → ZMod 2) :
    ∃ x, L x = L x₀ ∧ ∀ k, F k x = v k := by
  by_contra hcon
  push Not at hcon
  have hb := count_bound ({x | L x = L x₀} : Finset V) F (Fintype.card V * (2 : ℝ) ^ (-(R : ℝ) / 2))
    (fun ψ hψ => by obtain ⟨hq, hr⟩ := hF ψ hψ; exact abs_fibre_sum_le hq hr L (L x₀)) v
  have h0 : #{x ∈ ({x | L x = L x₀} : Finset V) | ∀ k, F k x = v k} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hk
    obtain ⟨k, hk'⟩ := hcon x (by simpa using hx)
    exact hk' (hk k)
  rw [h0, Nat.cast_zero, mul_zero, zero_sub, abs_neg, Nat.abs_cast] at hb
  have hX : (0 : ℝ) < #{x | L x = L x₀} := by
    exact_mod_cast Finset.card_pos.mpr ⟨x₀, by simp⟩
  have hc : (Fintype.card V : ℝ) ≤ 2 ^ Fintype.card κ * #{x | L x = L x₀} := by exact_mod_cast card_fibre L x₀
  have hpow : (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ ((2 : ℝ) ^ Fintype.card κ)⁻¹ * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (2 * Fintype.card κ + 2 * Fintype.card ι : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hi : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  have key : (Fintype.card V : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * #{x | L x = L x₀} := by
    calc (Fintype.card V : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)
        ≤ (2 ^ Fintype.card κ * #{x | L x = L x₀}) * (((2 : ℝ) ^ Fintype.card κ)⁻¹ * ((2 : ℝ) ^ Fintype.card ι)⁻¹) :=
          mul_le_mul hc hpow (by positivity) (by positivity)
      _ = _ := by field_simp
  have h2 := hb.trans (mul_le_mul_of_nonneg_left key (by linarith))
  have h3 : ((2 : ℝ) ^ Fintype.card ι - 1) * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * #{x | L x = L x₀}) =
      #{x | L x = L x₀} - ((2 : ℝ) ^ Fintype.card ι)⁻¹ * #{x | L x = L x₀} := by field_simp
  rw [h3] at h2
  have : (0 : ℝ) < ((2 : ℝ) ^ Fintype.card ι)⁻¹ * #{x | L x = L x₀} := by positivity
  linarith

/-- **Equidistribution.** For surjective `L`, every joint value has density `2^-(|κ|+|ι|)` up to `2^(-R/2)`. -/
theorem equidistribution {R : ℕ} {F : ι → V → ZMod 2} (hF : HighRank R F) (L : V →ₗ[ZMod 2] (κ → ZMod 2))
    (hL : Function.Surjective L) (y : κ → ZMod 2) (v : ι → ZMod 2) :
    |(#{x | L x = y ∧ ∀ k, F k x = v k} : ℝ) / Fintype.card V - ((2 : ℝ) ^ (Fintype.card κ + Fintype.card ι))⁻¹|
      ≤ (2 : ℝ) ^ (-(R : ℝ) / 2) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨x₀, rfl⟩ := hL y
  have hb := count_bound ({x | L x = L x₀} : Finset V) F (Fintype.card V * (2 : ℝ) ^ (-(R : ℝ) / 2))
    (fun ψ hψ => by obtain ⟨hq, hr⟩ := hF ψ hψ; exact abs_fibre_sum_le hq hr L (L x₀)) v
  have hX : (Fintype.card V : ℝ) = 2 ^ Fintype.card κ * #{x | L x = L x₀} := by
    have h : ∀ y ∈ (univ : Finset (κ → ZMod 2)), #{x : V | L x = y} = #{x | L x = L x₀} := by
      intro y _
      obtain ⟨x₁, rfl⟩ := hL y
      refine Finset.card_bij' (fun x _ => x - x₁ + x₀) (fun x _ => x - x₀ + x₁) ?_ ?_ ?_ ?_ <;>
        simp +contextual
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset (κ → ZMod 2)))
      (f := fun x => L x) (fun _ _ => mem_univ _)
    rw [Finset.sum_congr rfl h] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, smul_eq_mul] at this
    exact_mod_cast this
  rw [Finset.filter_filter] at hb
  set N : ℝ := ((#{x | L x = L x₀ ∧ ∀ k, F k x = v k} : ℕ) : ℝ)
  set c : ℝ := (2 : ℝ) ^ (-(R : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hι : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  set XX : ℝ := ((#{x | L x = L x₀} : ℕ) : ℝ)
  have e : N / Fintype.card V - ((2 : ℝ) ^ (Fintype.card κ + Fintype.card ι))⁻¹ =
      (2 ^ Fintype.card ι * N - XX) / (2 ^ Fintype.card ι * Fintype.card V) := by
    have hXX : XX = Fintype.card V / 2 ^ Fintype.card κ := by rw [hX]; field_simp
    rw [hXX, pow_add]; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hι hV), div_le_iff₀ (mul_pos hι hV)]
  refine hb.trans ?_
  nlinarith [mul_nonneg hV.le hc0]

end Fibres
end Cubic86
