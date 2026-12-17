import Mathlib

/-! Finite Ramsey theorem for pairs and triples, any finite number of colours, with explicit bounds.

A colouring is a function `f : α → α → C` (or `α → α → α → C`) on a linear order. Only its values on
increasing tuples `a < b` (or `a < b < d`) are used, so values elsewhere may be arbitrary.

Method: repeatedly take the least element and shrink the rest, so that the colour of a tuple depends
only on its least element; then apply the pigeonhole principle to that colour. -/

open Finset
namespace Cubic86

/-- Enough elements to extract `L` of them on which the colour of a pair depends only on its minimum. -/
def preRamsey2 (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => c * preRamsey2 c L + 1

/-- Ramsey bound for pairs: `m` is the size wanted, `c` the number of colours. -/
def ramsey2 (m c : ℕ) : ℕ := preRamsey2 c (c * m) + 1

/-- Enough elements to extract `L` of them on which the colour of a triple depends only on its minimum. -/
def preRamsey3 (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => ramsey2 (preRamsey3 c L) c + 1

/-- Ramsey bound for triples: `m` is the size wanted, `c` the number of colours. -/
def ramsey3 (m c : ℕ) : ℕ := preRamsey3 c (c * m) + 1

variable {α C : Type*} [LinearOrder α] [Fintype C]

omit [LinearOrder α] in
/-- Pigeonhole: some colour is used on exactly `m` chosen elements of `S`. -/
theorem exists_subset_const [Nonempty C] {m : ℕ} {S : Finset α} (hS : Fintype.card C * m ≤ #S) (χ : α → C) :
    ∃ T ⊆ S, #T = m ∧ ∃ k, ∀ a ∈ T, χ a = k := by
  classical
  obtain ⟨k, -, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := S) (t := (univ : Finset C))
    (f := χ) (fun _ _ => mem_univ _) univ_nonempty (by simpa using hS)
  obtain ⟨T, hT, hm⟩ := exists_subset_card_eq hk
  exact ⟨T, hT.trans (filter_subset _ _), hm, k, fun a ha => (mem_filter.mp (hT ha)).2⟩

theorem exists_min_homogeneous_pair (f : α → α → C) (L : ℕ) :
    ∀ S : Finset α, preRamsey2 (Fintype.card C) L ≤ #S →
      ∃ T ⊆ S, #T = L ∧ ∀ a ∈ T, ∃ k, ∀ b ∈ T, a < b → f a b = k := by
  induction L with
  | zero => exact fun S _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | succ L ih =>
    intro S hS
    simp only [preRamsey2] at hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    set a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have : Nonempty C := ⟨f a a⟩
    have hc := card_erase_of_mem ha
    obtain ⟨S₁, hS₁, hm, k, hk⟩ := exists_subset_const (m := preRamsey2 (Fintype.card C) L)
      (S := S.erase a) (by omega) (f a)
    obtain ⟨T, hT, hL, h⟩ := ih S₁ hm.ge
    have haT : ∀ b ∈ T, a < b := fun b hb => S.min'_lt_of_mem_erase_min' hne (hS₁ (hT hb))
    refine ⟨insert a T, ?_, ?_, ?_⟩
    · exact insert_subset ha ((hT.trans hS₁).trans (erase_subset _ _))
    · rw [card_insert_of_notMem fun h' => lt_irrefl a (haT a h'), hL]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine ⟨k, fun b hb hab => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd hab (lt_irrefl _)
        · exact hk b (hT hb)
      · obtain ⟨k', hk'⟩ := h x hx
        refine ⟨k', fun b hb hxb => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd hxb (haT x hx).asymm
        · exact hk' b hb hxb

/-- **Ramsey's theorem for pairs.** -/
theorem exists_monochromatic_pair (m : ℕ) (S : Finset α) (f : α → α → C)
    (hS : ramsey2 m (Fintype.card C) ≤ #S) :
    ∃ T ⊆ S, #T = m ∧ ∃ k : C, ∀ a ∈ T, ∀ b ∈ T, a < b → f a b = k := by
  classical
  unfold ramsey2 at hS
  obtain ⟨x, -⟩ : S.Nonempty := card_pos.mp (by omega)
  have : Nonempty C := ⟨f x x⟩
  obtain ⟨T₁, hT₁, hL, h⟩ := exists_min_homogeneous_pair f _ S (Nat.le_of_succ_le hS)
  choose! χ hχ using h
  obtain ⟨T, hT, hm, k, hk⟩ := exists_subset_const hL.ge χ
  exact ⟨T, hT.trans hT₁, hm, k, fun a ha b hb hab => (hχ a (hT ha) b (hT hb) hab).trans (hk a ha)⟩

theorem exists_min_homogeneous_triple (f : α → α → α → C) (L : ℕ) :
    ∀ S : Finset α, preRamsey3 (Fintype.card C) L ≤ #S →
      ∃ T ⊆ S, #T = L ∧ ∀ a ∈ T, ∃ k, ∀ b ∈ T, ∀ d ∈ T, a < b → b < d → f a b d = k := by
  induction L with
  | zero => exact fun S _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | succ L ih =>
    intro S hS
    simp only [preRamsey3] at hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    set a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hc := card_erase_of_mem ha
    obtain ⟨S₁, hS₁, hm, k, hk⟩ := exists_monochromatic_pair (preRamsey3 (Fintype.card C) L)
      (S.erase a) (f a) (by omega)
    obtain ⟨T, hT, hL, h⟩ := ih S₁ hm.ge
    have haT : ∀ b ∈ T, a < b := fun b hb => S.min'_lt_of_mem_erase_min' hne (hS₁ (hT hb))
    refine ⟨insert a T, ?_, ?_, ?_⟩
    · exact insert_subset ha ((hT.trans hS₁).trans (erase_subset _ _))
    · rw [card_insert_of_notMem fun h' => lt_irrefl a (haT a h'), hL]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine ⟨k, fun b hb d hd hab hbd => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd hab (lt_irrefl _)
        rcases mem_insert.mp hd with rfl | hd
        · exact absurd hbd hab.asymm
        exact hk b (hT hb) d (hT hd) hbd
      · obtain ⟨k', hk'⟩ := h x hx
        refine ⟨k', fun b hb d hd hxb hbd => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd hxb (haT x hx).asymm
        rcases mem_insert.mp hd with rfl | hd
        · exact absurd hbd (haT b hb).asymm
        exact hk' b hb d hd hxb hbd

/-- **Ramsey's theorem for triples.** -/
theorem exists_monochromatic_triple (m : ℕ) (S : Finset α) (f : α → α → α → C)
    (hS : ramsey3 m (Fintype.card C) ≤ #S) :
    ∃ T ⊆ S, #T = m ∧ ∃ k : C, ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, a < b → b < d → f a b d = k := by
  classical
  unfold ramsey3 at hS
  obtain ⟨x, -⟩ : S.Nonempty := card_pos.mp (by omega)
  have : Nonempty C := ⟨f x x x⟩
  obtain ⟨T₁, hT₁, hL, h⟩ := exists_min_homogeneous_triple f _ S (Nat.le_of_succ_le hS)
  choose! χ hχ using h
  obtain ⟨T, hT, hm, k, hk⟩ := exists_subset_const hL.ge χ
  exact ⟨T, hT.trans hT₁, hm, k, fun a ha b hb d hd hab hbd =>
    (hχ a (hT ha) b (hT hb) d (hT hd) hab hbd).trans (hk a ha)⟩

/-- The form used for directions: indices in `Fin n`. -/
example {n : ℕ} (M : Finset (Fin n)) (f : Fin n → Fin n → Fin n → Bool) (h : ramsey3 5 2 ≤ #M) :
    ∃ T ⊆ M, #T = 5 ∧ ∃ k, ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, i < j → j < l → f i j l = k :=
  exists_monochromatic_triple 5 M f (by simpa using h)

end Cubic86

#eval (Cubic86.ramsey2 2 2, Cubic86.ramsey2 3 2, Cubic86.ramsey2 3 3, Cubic86.ramsey3 2 1, Cubic86.ramsey3 1 2)
#check @Cubic86.exists_monochromatic_pair
#check @Cubic86.exists_monochromatic_triple
#print axioms Cubic86.exists_monochromatic_pair
#print axioms Cubic86.exists_monochromatic_triple
