import Cubic86.Core
import Cubic86.Ramsey

/-! The linear pass (L) of Step 1. Shared linear forms `W : V → F₂^s` and private linear forms
`l i : V → F₂^a` are replaced, on a large subset of the directions, by forms `W'`, `l'` that determine
them and for which `W', l' i, l' j` are jointly independent for all `i < j`.

The size `m s' a'` wanted at the end may depend on the final numbers of forms. The induction is on
`(a, s)` in lexicographic order. -/

open Finset
namespace Cubic86

universe u v

/-- A nonzero functional that vanishes at `v` recovers one coordinate of `v` from the others. -/
theorem exists_coord_elim {a : ℕ} (f : F2 (a + 1) →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    ∃ k₀ : Fin (a + 1), ∀ v, (∀ k, v (k₀.succAbove k) = 0) → f v = 0 → v = 0 := by
  obtain ⟨k₀, h₀⟩ : ∃ k₀, f (Pi.single k₀ 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.pi_ext' fun k => LinearMap.ext_ring (by simpa using h k))
  refine ⟨k₀, fun v hv hfv => ?_⟩
  have e : v = Pi.single k₀ (v k₀) := by
    funext k
    rcases eq_or_ne k k₀ with rfl | hk
    · simp
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp [hv, Fin.succAbove_ne]
  rcases smul_cases (v k₀) with h | h
  · rw [e, h, Pi.single_zero]
  · rw [h] at e
    rw [e] at hfv
    exact absurd hfv h₀

section Forms
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Forget coordinate `k₀`. -/
def dropCoord {a : ℕ} (k₀ : Fin (a + 1)) (l : V →ₗ[ZMod 2] F2 (a + 1)) : V →ₗ[ZMod 2] F2 a :=
  LinearMap.pi fun k => LinearMap.proj (k₀.succAbove k) ∘ₗ l

/-- Add one form in front. -/
def consForm {s : ℕ} (f : V →ₗ[ZMod 2] ZMod 2) (W : V →ₗ[ZMod 2] F2 s) : V →ₗ[ZMod 2] F2 (s + 1) :=
  LinearMap.pi (Fin.cons f fun k => LinearMap.proj k ∘ₗ W)

theorem consForm_eq_zero {s : ℕ} {f : V →ₗ[ZMod 2] ZMod 2} {W : V →ₗ[ZMod 2] F2 s} {x : V}
    (h : consForm f W x = 0) : f x = 0 ∧ W x = 0 :=
  ⟨congrFun h 0, funext fun k => congrFun h k.succ⟩

theorem dropCoord_eq_zero {a : ℕ} {k₀ : Fin (a + 1)} {l : V →ₗ[ZMod 2] F2 (a + 1)} {x : V}
    (h : dropCoord k₀ l x = 0) (k : Fin a) : l x (k₀.succAbove k) = 0 := congrFun h k

/-- `W, l, l'` jointly independent. -/
def Indep3 {s a : ℕ} (W : V →ₗ[ZMod 2] F2 s) (l l' : V →ₗ[ZMod 2] F2 a) : Prop :=
  Function.Surjective fun x => (W x, l x, l' x)

theorem exists_relation {s a : ℕ} {W : V →ₗ[ZMod 2] F2 s} {l l' : V →ₗ[ZMod 2] F2 a} (h : ¬ Indep3 W l l') :
    ∃ f : F2 s × F2 a × F2 a →ₗ[ZMod 2] ZMod 2, f ≠ 0 ∧ ∀ x, f (W x, l x, l' x) = 0 := by
  have hr : LinearMap.range (W.prod (l.prod l')) < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top]; exact h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hr
  exact ⟨f, hf, fun x => hle ⟨x, rfl⟩⟩

/-- Conclusion of the linear pass. -/
def LinGoal (m : ℕ → ℕ → ℕ) {ι : Type*} [LinearOrder ι] (M : Finset ι) {s a : ℕ}
    (W : V →ₗ[ZMod 2] F2 s) (l : ι → V →ₗ[ZMod 2] F2 a) : Prop :=
  ∃ (s' a' : ℕ) (W' : V →ₗ[ZMod 2] F2 s') (l' : ι → V →ₗ[ZMod 2] F2 a') (M' : Finset ι),
    M' ⊆ M ∧ m s' a' ≤ #M' ∧ (∀ i ∈ M', ∀ x, W' x = 0 → l' i x = 0 → W x = 0 ∧ l i x = 0) ∧
    ∀ i ∈ M', ∀ j ∈ M', i < j → Indep3 W' (l' i) (l' j)

theorem LinGoal.of_reduced {m : ℕ → ℕ → ℕ} {ι : Type*} [LinearOrder ι] {M M₁ : Finset ι} {s a s₁ a₁ : ℕ}
    {W : V →ₗ[ZMod 2] F2 s} {l : ι → V →ₗ[ZMod 2] F2 a} {W₁ : V →ₗ[ZMod 2] F2 s₁}
    {l₁ : ι → V →ₗ[ZMod 2] F2 a₁} (h : LinGoal m M₁ W₁ l₁) (hM : M₁ ⊆ M)
    (hk : ∀ i ∈ M₁, ∀ x, W₁ x = 0 → l₁ i x = 0 → W x = 0 ∧ l i x = 0) : LinGoal m M W l := by
  obtain ⟨s', a', W', l', M', h1, h2, h3, h4⟩ := h
  refine ⟨s', a', W', l', M', h1.trans hM, h2, fun i hi x hx hy => ?_, h4⟩
  obtain ⟨e1, e2⟩ := h3 i hi x hx hy
  exact hk i (h1 hi) x e1 e2

end Forms

/-- `N` directions are enough for the linear pass with `s` shared and `a` private forms. -/
def LinBound (m : ℕ → ℕ → ℕ) (s a N : ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] (ι : Type v) [LinearOrder ι] (M : Finset ι)
    (W : V →ₗ[ZMod 2] F2 s) (l : ι → V →ₗ[ZMod 2] F2 a), N ≤ #M → LinGoal m M W l

theorem linear_step (m : ℕ → ℕ → ℕ) (s a N₁ N₂ : ℕ)
    (h₁ : ∀ a₀, a = a₀ + 1 → LinBound.{u, v} m (s + 1) a₀ N₁)
    (h₂ : ∀ s₀, s = s₀ + 1 → LinBound.{u, v} m s₀ a N₂) : ∃ N, LinBound.{u, v} m s a N := by
  classical
  have : Finite (F2 s × F2 a × F2 a →ₗ[ZMod 2] ZMod 2) := DFunLike.finite _
  let _ : Fintype (F2 s × F2 a × F2 a →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  refine ⟨ramsey2 (m s a + N₁ + N₂ + 2) (Fintype.card (F2 s × F2 a × F2 a →ₗ[ZMod 2] ZMod 2)), ?_⟩
  intro V _ _ ι _ M W l hM
  have hcol : ∀ i j, ∃ f : F2 s × F2 a × F2 a →ₗ[ZMod 2] ZMod 2,
      (f = 0 → Indep3 W (l i) (l j)) ∧ ∀ x, f (W x, l i x, l j x) = 0 := by
    intro i j
    by_cases h : Indep3 W (l i) (l j)
    · exact ⟨0, fun _ => h, fun _ => rfl⟩
    · obtain ⟨f, hf, hx⟩ := exists_relation h
      exact ⟨f, fun h0 => absurd h0 hf, hx⟩
  choose col hcol₀ hcol using hcol
  obtain ⟨T, hT, hTc, f, hf⟩ := exists_monochromatic_pair _ M col hM
  have hrel : ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ x, f (W x, l i x, l j x) = 0 := by
    intro i hi j hj hij x
    rw [← hf i hi j hj hij]; exact hcol i j x
  have hTne : T.Nonempty := card_pos.mp (by omega)
  let f₁ := f ∘ₗ LinearMap.inl (ZMod 2) (F2 s) (F2 a × F2 a)
  let f₂ := f ∘ₗ LinearMap.inr (ZMod 2) (F2 s) (F2 a × F2 a) ∘ₗ LinearMap.inl (ZMod 2) (F2 a) (F2 a)
  let f₃ := f ∘ₗ LinearMap.inr (ZMod 2) (F2 s) (F2 a × F2 a) ∘ₗ LinearMap.inr (ZMod 2) (F2 a) (F2 a)
  have hsplit : ∀ w y z, f (w, y, z) = f₁ w + f₂ y + f₃ z := by
    intro w y z
    simp only [f₁, f₂, f₃, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add]
    simp
  by_cases hc3 : f₃ = 0
  · by_cases hc2 : f₂ = 0
    · by_cases hc1 : f₁ = 0
      · -- no relation: the pass stops
        have f0 : f = 0 := LinearMap.ext fun ⟨w, y, z⟩ => by rw [hsplit, hc1, hc2, hc3]; simp
        exact ⟨s, a, W, l, T, hT, by omega, fun i _ x h h' => ⟨h, h'⟩, fun i hi j hj hij =>
          hcol₀ i j ((hf i hi j hj hij).trans f0)⟩
      · -- a relation among the shared forms
        obtain _ | s₀ := s
        · exact absurd (LinearMap.ext fun w => by rw [Subsingleton.elim w 0, map_zero, map_zero]) hc1
        obtain ⟨k₀, hk₀⟩ := exists_coord_elim f₁ hc1
        obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < #T by omega)
        have hW : ∀ x, f₁ (W x) = 0 := by
          intro x
          rcases lt_or_gt_of_ne hij with h | h
          · simpa [hsplit, hc2, hc3] using hrel i hi j hj h x
          · simpa [hsplit, hc2, hc3] using hrel j hj i hi h x
        exact (h₂ s₀ rfl V ι T (dropCoord k₀ W) l (by omega)).of_reduced hT
          fun i _ x h h' => ⟨hk₀ _ (dropCoord_eq_zero h) (hW x), h'⟩
    · -- a relation between `l i` and the shared forms, for every `i` except the largest
      obtain _ | a₀ := a
      · exact absurd (LinearMap.ext fun w => by rw [Subsingleton.elim w 0, map_zero, map_zero]) hc2
      obtain ⟨k₀, hk₀⟩ := exists_coord_elim f₂ hc2
      have hj := T.max'_mem hTne
      have hc := card_erase_of_mem hj
      refine (h₁ a₀ rfl V ι (T.erase (T.max' hTne)) (consForm 0 W) (fun i => dropCoord k₀ (l i))
        (by omega)).of_reduced ((erase_subset _ _).trans hT) fun i hi x h h' => ?_
      have hW := (consForm_eq_zero h).2
      refine ⟨hW, hk₀ _ (dropCoord_eq_zero h') ?_⟩
      simpa [hsplit, hc3, hW] using hrel i (mem_of_mem_erase hi) _ hj (T.lt_max'_of_mem_erase_max' hTne hi) x
  · -- a relation involving `l j`: the form `f₂ (l i₀)` of the least direction becomes shared
    obtain _ | a₀ := a
    · exact absurd (LinearMap.ext fun w => by rw [Subsingleton.elim w 0, map_zero, map_zero]) hc3
    obtain ⟨k₀, hk₀⟩ := exists_coord_elim f₃ hc3
    have hi := T.min'_mem hTne
    have hc := card_erase_of_mem hi
    refine (h₁ a₀ rfl V ι (T.erase (T.min' hTne)) (consForm (f₂ ∘ₗ l (T.min' hTne)) W)
      (fun i => dropCoord k₀ (l i)) (by omega)).of_reduced ((erase_subset _ _).trans hT) fun j hj x h h' => ?_
    obtain ⟨hl, hW⟩ := consForm_eq_zero h
    refine ⟨hW, hk₀ _ (dropCoord_eq_zero h') ?_⟩
    have hl' : f₂ (l (T.min' hTne) x) = 0 := hl
    simpa [hsplit, hl', hW] using hrel _ hi j (mem_of_mem_erase hj) (T.min'_lt_of_mem_erase_min' hTne hj) x

/-- **The linear pass (L).** -/
theorem linear_pass (m : ℕ → ℕ → ℕ) (a : ℕ) : ∀ s, ∃ N, LinBound.{u, v} m s a N := by
  induction a with
  | zero =>
    intro s
    induction s with
    | zero => exact linear_step m 0 0 0 0 (fun _ h => by omega) (fun _ h => by omega)
    | succ s ih =>
      obtain ⟨N₂, h₂⟩ := ih
      exact linear_step m _ _ 0 N₂ (fun _ h => by omega) (fun s₀ h => by obtain rfl : s = s₀ := by omega
                                                                         exact h₂)
  | succ a iha =>
    intro s
    obtain ⟨N₁, h₁⟩ := iha (s + 1)
    have h₁' : ∀ a₀, a + 1 = a₀ + 1 → LinBound.{u, v} m (s + 1) a₀ N₁ := fun a₀ h => by
      obtain rfl : a = a₀ := by omega
      exact h₁
    induction s generalizing N₁ with
    | zero => exact linear_step m 0 _ N₁ 0 h₁' (fun _ h => by omega)
    | succ s ih =>
      obtain ⟨N₀, h₀⟩ := iha (s + 1)
      obtain ⟨N₂, h₂⟩ := ih N₀ h₀ fun a₀ h => by
        obtain rfl : a = a₀ := by omega
        exact h₀
      exact linear_step m _ _ N₁ N₂ h₁' (fun s₀ h => by obtain rfl : s = s₀ := by omega
                                                        exact h₂)

end Cubic86
