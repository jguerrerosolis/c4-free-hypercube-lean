import Cubic86.Core

/-! `HomogPair` is inhabited, and `density_le` is sharp up to `ε`: the parity rule on 5 coordinates
(`s = 1`, `t = a = b = 0`). This is a degenerate instance: it has no quadratics. -/

open Finset
namespace Cubic86

def parityPair : HomogPair 1 0 0 0 4 (Fin 5 → ZMod 2) where
  W := LinearMap.pi fun _ => ∑ k, LinearMap.proj k
  w0 := 0
  li := 0
  lj := 0
  ci := 0
  cj := 0
  Q := Fin.elim0
  pi := Fin.elim0
  pj := Fin.elim0
  ea := Pi.single 0 1
  ei := Pi.single 1 1
  eb := Pi.single 2 1
  ej := Pi.single 3 1
  ed := Pi.single 4 1
  indep := by
    rintro ⟨w, u, v⟩
    refine ⟨Pi.single 0 (w 0), Prod.ext ?_ (Subsingleton.elim _ _)⟩
    funext k
    obtain rfl := Subsingleton.elim k 0
    simp
  pi_deg := fun k => k.elim0
  pj_deg := fun k => k.elim0
  E0 := 0
  E1 := 0
  E2 := 0
  dQi := fun _ k => k.elim0
  dQj := fun _ k => k.elim0
  rank := fun ψ hψ => absurd (Subsingleton.elim ψ 0) hψ
  δ := 1
  ηp := 0
  ηm := 0
  W_a := by funext k; simp
  W_i := by funext k; simp
  W_b := by funext k; simp
  W_j := by funext k; simp
  W_d := by funext k; simp
  li_a := rfl
  li_b := rfl
  li_j := rfl
  li_d := rfl
  lj_a := rfl
  lj_i := rfl
  lj_b := rfl
  lj_d := rfl
  polQ := fun k => k.elim0
  polpj := fun k => k.elim0
  polpi := fun k => k.elim0

def parityRule : F2 1 → F2 0 → F2 0 → F2 0 → Prop := fun w _ _ _ => w 0 = 0

theorem parity_squareFree : parityPair.SquareFree parityRule := by
  rintro x ⟨h1, _, h3, _⟩
  have e : parityPair.W (x + parityPair.ej) = parityPair.W x + 1 := by
    rw [map_add, parityPair.W_j]; rfl
  simp only [HomogPair.gi, parityRule, e, Pi.add_apply, Pi.one_apply] at h1 h3
  rw [add_right_comm, h1] at h3
  exact absurd h3 (by decide)

#print axioms parity_squareFree
end Cubic86
