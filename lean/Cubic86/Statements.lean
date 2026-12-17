import Cubic86.Quad

/-! Shared vocabulary of the final statements. `D` and `DegLE` are those of `Quad.lean`; nothing is
redefined here. The theorems themselves are in `CubicTheorem.lean`. -/

open Finset
namespace Cubic86

/-- Vertices of the cube `Q_n`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- `E (-1)^f`, signed. -/
noncomputable def bias {n : ℕ} (f : V n → ZMod 2) : ℝ := (∑ x, (if f x = 0 then (1 : ℝ) else -1)) / 2 ^ n

/-- `f` is a function of `C` functions of degree at most 2. -/
def QuadComplexity {n : ℕ} (C : ℕ) (f : V n → ZMod 2) : Prop :=
  ∃ (q : Fin C → V n → ZMod 2) (F : (Fin C → ZMod 2) → ZMod 2), (∀ k, DegLE 2 (q k)) ∧ ∀ x, f x = F fun k => q k x

/-- Kaufman–Lovett (arXiv:0806.4535, Theorem 2) for `F₂` and degree 3. Not proved here: it is always an
explicit hypothesis, never an `axiom`. `DegreeBridge.lean` restates it with polynomials. -/
def KaufmanLovett3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ (n : ℕ) (p : V n → ZMod 2), DegLE 3 p → δ ≤ bias p → QuadComplexity C p

/-- `g i` is a function on the edges of direction `i`. -/
def EdgeRule {n : ℕ} (g : Fin n → V n → ZMod 2) : Prop := ∀ i x, g i (x + Pi.single i 1) = g i x

/-- No square of the cube has its four edges selected. -/
def SquareFree {n : ℕ} (g : Fin n → V n → ZMod 2) : Prop :=
  ∀ i j, i ≠ j → ∀ z, ¬ (g i z = 1 ∧ g j z = 1 ∧ g i (z + Pi.single j 1) = 1 ∧ g j (z + Pi.single i 1) = 1)

end Cubic86
