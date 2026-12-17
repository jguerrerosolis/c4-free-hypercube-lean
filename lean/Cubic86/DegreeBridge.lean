import Cubic86.Statements

/-! `DegLE d` (all `(d+1)`-fold derivatives vanish) is the usual degree over `F₂`: for functions on `F₂^n` it
is equivalent to being given by a polynomial of total degree at most `d`, and to having an algebraic
normal form whose monomials have at most `d` variables. Valid for every `d`. -/

open Finset
namespace Cubic86

section Closure
variable {V : Type*} [AddCommGroup V]

theorem DegLE.zero_fun : ∀ d, DegLE d (0 : V → ZMod 2)
  | 0 => fun h => by funext x; simp [D]
  | d + 1 => fun h => by
    rw [show D h (0 : V → ZMod 2) = 0 by funext x; simp [D]]
    exact DegLE.zero_fun d

theorem DegLE.succ : ∀ {d : ℕ} {f : V → ZMod 2}, DegLE d f → DegLE (d + 1) f
  | 0, _, hf => fun h => by rw [hf h]; exact DegLE.zero_fun 0
  | _ + 1, _, hf => fun h => DegLE.succ (hf h)

theorem DegLE.mono {d d' : ℕ} {f : V → ZMod 2} (hf : DegLE d f) (h : d ≤ d') : DegLE d' f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem DegLE.deriv {d : ℕ} {f : V → ZMod 2} (hf : DegLE d f) (h : V) : DegLE d (D h f) := by
  cases d with
  | zero => rw [hf h]; exact DegLE.zero_fun 0
  | succ d => exact (hf h).succ

theorem DegLE.add : ∀ {d : ℕ} {f g : V → ZMod 2}, DegLE d f → DegLE d g → DegLE d (f + g) := by
  have e : ∀ (h : V) (f g : V → ZMod 2), D h (f + g) = D h f + D h g := fun h f g => by
    funext x; simp only [D, Pi.add_apply]; ring
  intro d
  induction d with
  | zero => intro f g hf hg h; rw [e, hf h, hg h, add_zero]
  | succ d ih => intro f g hf hg h; rw [e]; exact ih (hf h) (hg h)

theorem DegLE.const (d : ℕ) (c : ZMod 2) : DegLE d (fun _ : V => c) := by
  refine DegLE.mono (d := 0) (fun h => ?_) (Nat.zero_le d)
  funext x; simp only [D, Pi.zero_apply]; decide +revert

theorem DegLE.sum {κ : Type*} (s : Finset κ) {d : ℕ} {f : κ → V → ZMod 2} (hf : ∀ k ∈ s, DegLE d (f k)) :
    DegLE d (∑ k ∈ s, f k) := Finset.sum_induction f (DegLE d) (fun _ _ => DegLE.add) (DegLE.zero_fun d) hf

theorem D_mul (h : V) (f g : V → ZMod 2) : D h (f * g) = D h f * (D h g + g) + f * D h g := by
  funext x
  simp only [D, Pi.mul_apply, Pi.add_apply]
  generalize f (x + h) = a; generalize f x = b; generalize g (x + h) = c; generalize g x = d
  decide +revert

/-- Degrees add under multiplication. -/
theorem DegLE.mul {a b : ℕ} {f g : V → ZMod 2} (hf : DegLE a f) (hg : DegLE b g) : DegLE (a + b) (f * g) := by
  induction hN : a + b generalizing a b f g with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    intro h; rw [D_mul, hf h, hg h, zero_mul, mul_zero, add_zero]
  | succ N ih =>
    intro h
    rw [D_mul]
    refine DegLE.add ?_ ?_
    · cases a with
      | zero => rw [hf h, zero_mul]; exact DegLE.zero_fun N
      | succ a => exact ih (hf h) ((hg.deriv h).add hg) (by omega)
    · cases b with
      | zero => rw [hg h, mul_zero]; exact DegLE.zero_fun N
      | succ b => exact ih hf (hg h) (by omega)

/-- An additive function has degree at most 1. -/
theorem DegLE.of_additive {l : V → ZMod 2} (hl : ∀ x y, l (x + y) = l x + l y) : DegLE 1 l := by
  intro h k
  funext x
  simp only [D, hl, Pi.zero_apply]
  generalize l x = a; generalize l h = b; generalize l k = c
  decide +revert

end Closure

variable {n : ℕ}

/-- Taylor expansion along the coordinates of `T`. -/
theorem exists_poly_restrict (T : Finset (Fin n)) : ∀ {d : ℕ} {f : V n → ZMod 2}, DegLE d f →
    ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ d ∧
      ∀ x, MvPolynomial.eval x P = f fun k => if k ∈ T then x k else 0 := by
  induction T using Finset.induction_on with
  | empty => exact fun {d f} _ => ⟨MvPolynomial.C (f 0), by simp, fun x => by
      rw [MvPolynomial.eval_C]; congr 1⟩
  | insert i T hi ih =>
    intro d f hf
    obtain ⟨P, hP, hPx⟩ := ih hf
    have key : ∀ x : V n, (f fun k => if k ∈ insert i T then x k else 0) =
        (f fun k => if k ∈ T then x k else 0) + x i * D (Pi.single i 1) f fun k => if k ∈ T then x k else 0 := by
      intro x
      rcases smul_cases (x i) with h | h
      · rw [h, zero_mul, add_zero]
        congr 1; funext k
        by_cases hk : k = i
        · subst hk; simp [hi, h]
        · simp [hk]
      · have e : (fun k => if k ∈ insert i T then x k else 0) =
            (fun k => if k ∈ T then x k else 0) + Pi.single i 1 := by
          funext k
          by_cases hk : k = i
          · subst hk; simp [hi, h]
          · simp [hk]
        rw [h, one_mul, e, D]
        generalize f _ = a; generalize f _ = b
        decide +revert
    cases d with
    | zero => exact ⟨P, hP, fun x => by rw [key, hPx, hf]; simp⟩
    | succ d =>
      obtain ⟨P', hP', hPx'⟩ := ih (hf (Pi.single i 1))
      refine ⟨P + MvPolynomial.X i * P', ?_, fun x => by rw [key]; simp [hPx, hPx']⟩
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hP ((MvPolynomial.totalDegree_mul _ _).trans ?_))
      rw [MvPolynomial.totalDegree_X]; omega

/-- A polynomial gives an algebraic normal form with monomials no larger than its degree. -/
theorem exists_anf_of_poly (P : MvPolynomial (Fin n) (ZMod 2)) :
    ∃ c : Finset (Fin n) → ZMod 2, (∀ S, P.totalDegree < #S → c S = 0) ∧
      ∀ x, MvPolynomial.eval x P = ∑ S, c S * ∏ i ∈ S, x i := by
  refine ⟨fun S => ∑ m ∈ P.support with m.support = S, P.coeff m, fun S hS => ?_, fun x => ?_⟩
  · refine Finset.sum_eq_zero fun m hm => absurd hS (not_lt.mpr ?_)
    obtain ⟨hm', rfl⟩ := mem_filter.mp hm
    refine le_trans ?_ (MvPolynomial.le_totalDegree hm')
    rw [Finsupp.sum, card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  · rw [MvPolynomial.eval_eq, ← Finset.sum_fiberwise P.support (fun m => m.support)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨-, rfl⟩ := mem_filter.mp hm
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rcases smul_cases (x i) with h | h
    · rw [h, zero_pow (Finsupp.mem_support_iff.mp hi)]
    · rw [h, one_pow]

theorem degLE_prod_coord (S : Finset (Fin n)) : DegLE #S (∏ i ∈ S, fun x : V n => x i) := by
  induction S using Finset.induction_on with
  | empty => exact DegLE.const 0 1
  | insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_comm]
    exact (DegLE.of_additive fun _ _ => rfl).mul ih

theorem degLE_of_anf {d : ℕ} {f : V n → ZMod 2} (c : Finset (Fin n) → ZMod 2) (hc : ∀ S, d < #S → c S = 0)
    (hf : ∀ x, f x = ∑ S, c S * ∏ i ∈ S, x i) : DegLE d f := by
  have e : f = ∑ S, (fun _ => c S) * ∏ i ∈ S, fun x : V n => x i := by
    funext x; simp [hf, Finset.sum_apply, Finset.prod_apply]
  rw [e]
  refine DegLE.sum _ fun S _ => ?_
  by_cases h : d < #S
  · rw [hc S h]
    convert DegLE.zero_fun d using 1
    funext x; simp
  · have := (DegLE.const 0 (c S)).mul (degLE_prod_coord S)
    exact this.mono (by omega)

/-- **`DegLE d` is algebraic normal form degree at most `d`.** -/
theorem degLE_iff_anf (d : ℕ) (f : V n → ZMod 2) :
    DegLE d f ↔ ∃ c : Finset (Fin n) → ZMod 2, (∀ S, d < #S → c S = 0) ∧ ∀ x, f x = ∑ S, c S * ∏ i ∈ S, x i := by
  refine ⟨fun hf => ?_, fun ⟨c, hc, h⟩ => degLE_of_anf c hc h⟩
  obtain ⟨P, hP, hx⟩ := exists_poly_restrict univ hf
  obtain ⟨c, hc, h⟩ := exists_anf_of_poly P
  exact ⟨c, fun S hS => hc S (by omega), fun x => by rw [← h, hx]; simp⟩

/-- **`DegLE d` is being a polynomial function of total degree at most `d`.** -/
theorem degLE_iff_poly (d : ℕ) (f : V n → ZMod 2) :
    DegLE d f ↔ ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ d ∧ ∀ x, f x = MvPolynomial.eval x P := by
  constructor
  · intro hf
    obtain ⟨P, hP, hx⟩ := exists_poly_restrict univ hf
    exact ⟨P, hP, fun x => by rw [hx]; simp⟩
  · rintro ⟨P, hP, hx⟩
    obtain ⟨c, hc, h⟩ := exists_anf_of_poly P
    exact degLE_of_anf c (fun S hS => hc S (by omega)) fun x => (hx x).trans (h x)

/-- `KaufmanLovett3` in the wording of the paper: a polynomial of degree at most 3 and bias at least `δ` is a
function of `C(δ)` polynomials of degree at most 2. -/
theorem kaufmanLovett3_iff_poly : KaufmanLovett3 ↔
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ (n : ℕ) (p : MvPolynomial (Fin n) (ZMod 2)), p.totalDegree ≤ 3 →
      δ ≤ bias (fun x => MvPolynomial.eval x p) →
      ∃ (q : Fin C → MvPolynomial (Fin n) (ZMod 2)) (F : (Fin C → ZMod 2) → ZMod 2),
        (∀ k, (q k).totalDegree ≤ 2) ∧ ∀ x, MvPolynomial.eval x p = F fun k => MvPolynomial.eval x (q k) := by
  refine forall₂_congr fun δ _ => exists_congr fun C => forall_congr' fun n => ⟨fun H p hp hb => ?_, fun H f hf hb => ?_⟩
  · obtain ⟨q, F, hq, hx⟩ := H _ ((degLE_iff_poly 3 _).mpr ⟨p, hp, fun _ => rfl⟩) hb
    choose q' hq' hx' using fun k => (degLE_iff_poly 2 (q k)).mp (hq k)
    exact ⟨q', F, hq', fun x => by simpa only [hx'] using hx x⟩
  · obtain ⟨p, hp, hx⟩ := (degLE_iff_poly 3 f).mp hf
    obtain rfl : f = fun x => MvPolynomial.eval x p := funext hx
    obtain ⟨q, F, hq, h⟩ := H p hp hb
    exact ⟨fun k x => MvPolynomial.eval x (q k), F, fun k => (degLE_iff_poly 2 _).mpr ⟨q k, hq k, fun _ => rfl⟩, h⟩

end Cubic86

#check @Cubic86.degLE_iff_anf
#check @Cubic86.degLE_iff_poly
#print axioms Cubic86.degLE_iff_anf
#print axioms Cubic86.degLE_iff_poly
#print axioms Cubic86.kaufmanLovett3_iff_poly
