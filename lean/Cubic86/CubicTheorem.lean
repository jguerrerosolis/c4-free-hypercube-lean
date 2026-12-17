import Cubic86.Step1
import Cubic86.DegreeBridge

/-! Final statements. `TheoremA` is unconditional. `CorollaryB` and `cubic_erdos_86` have
`KaufmanLovett3` as an explicit hypothesis. None of this settles Erdős #86 for general graphs: there the
rules can have degree `n - 1`. -/

open Finset
namespace Cubic86

/-! ### Theorem A -/

/-- Theorem A for a set `M` of directions: only the directions of `M` need quadratic complexity at most `C`. -/
theorem theoremA_on (C : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ (n : ℕ) (g : Fin n → V n → ZMod 2), SquareFree g →
    ∀ M : Finset (Fin n), (∀ i ∈ M, QuadComplexity C (g i) ∧ 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n) →
      #M ≤ K := by
  classical
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have he' : ((2 : ℝ) ^ e)⁻¹ ≤ ε := by rw [← inv_pow, ← one_div]; exact he.le
  obtain ⟨N, hN⟩ := step1.{0, 0} e 0 0 0 C
  refine ⟨2 ^ 2 ^ C * N, fun n g hfree M hM => ?_⟩
  by_contra hK
  have hq : ∀ i, ∃ (q : Fin C → V n → ZMod 2) (F : F2 C → ZMod 2), (∀ k, DegLE 2 (q k)) ∧
      (i ∈ M → ∀ x, g i x = F fun k => q k x) := by
    intro i
    by_cases hi : i ∈ M
    · obtain ⟨q, F, h1, h2⟩ := (hM i hi).1
      exact ⟨q, F, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, 0, fun _ => degLE_zero, fun h => absurd h hi⟩
  choose q F hq hF using hq
  have hc : Fintype.card (F2 C → ZMod 2) = 2 ^ 2 ^ C := by simp [ZMod.card]
  obtain ⟨T, hT, hTc, F₀, hF₀⟩ := exists_subset_const (m := N) (S := M) (by rw [hc]; omega) F
  obtain ⟨s, t, a, b, H, Γ, i, hi, j, hj, hij, ei, ej, h1, h2⟩ := hN (V n) (Fin n) (fun i => Pi.single i 1) T
    (fun _ _ _ r => F₀ r = 1) 0 0 (fun k => k.elim0) (fun _ => 0) (fun _ => 0) q (fun k => k.elim0) hq hTc.ge
  have hg : ∀ i ∈ T, ∀ x, (F₀ fun k => q i k x) = 1 ↔ g i x = 1 := fun i hi x => by
    rw [hF i (hT hi) x, hF₀ i hi]
  have h1' : ∀ x, H.gi Γ x ↔ g i x = 1 := fun x => (h1 x).trans (hg i hi x)
  have h2' : ∀ x, H.gj Γ x ↔ g j x = 1 := fun x => (h2 x).trans (hg j hj x)
  have hd := H.density_le Γ e ε he' le_rfl
    (H.squareFree_of_rules h1' h2' (by rw [ei, ej]; exact hfree i j hij.ne))
  have hV : (Fintype.card (V n) : ℝ) = 2 ^ n := by simp [ZMod.card]
  simp only [h1'] at hd
  rw [hV] at hd
  have := (hM i (hT hi)).2
  have hd' : (#{x | g i x = 1} : ℝ) / 2 ^ n ≤ 1 / 2 + ε / 2 := by convert hd
  linarith

/-- **Theorem A.** In a `C₄`-free edge-rule family of quadratic complexity at most `C`, at most `K(C, ε)`
directions have density at least `1/2 + ε`. `K` does not depend on `n`. -/
theorem TheoremA (C : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ (n : ℕ) (g : Fin n → V n → ZMod 2),
    EdgeRule g → SquareFree g → (∀ i, QuadComplexity C (g i)) →
      #{i | 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} ≤ K := by
  obtain ⟨K, hK⟩ := theoremA_on C ε hε
  exact ⟨K, fun n g _ hfree hq => hK n g hfree _ fun i hi => ⟨hq i, (mem_filter.mp hi).2⟩⟩

/-- Averaging over the directions: at most `K` directions above `1/2 + ε` bound the number of edges. -/
theorem edges_le_of_card_le {n K : ℕ} (hn : 1 ≤ n) (g : Fin n → V n → ZMod 2) {ε : ℝ} (hε : 0 < ε)
    (hK : #{i | 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} ≤ K) :
    (∑ i, (#{x | g i x = 1} : ℝ)) / 2 ≤ (1 / 2 + ε + K / (2 * n)) * n * 2 ^ (n - 1) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ∀ i, (#{x | g i x = 1} : ℝ) ≤ (1 / 2 + ε) * 2 ^ n +
      if 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n then (2 : ℝ) ^ n / 2 else 0 := by
    intro i
    split_ifs with h
    · have : (#{x | g i x = 1} : ℝ) ≤ 2 ^ n := by
        have := Finset.card_le_univ ({x | g i x = 1} : Finset (V n))
        rw [show Fintype.card (V n) = 2 ^ n by simp [ZMod.card]] at this
        exact_mod_cast this
      nlinarith
    · rw [not_le, div_lt_iff₀ hp] at h
      linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at h2
  have hK' : (#{i | 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} : ℝ) ≤ K := by exact_mod_cast hK
  have h3 := mul_le_mul_of_nonneg_right hK' (show (0 : ℝ) ≤ 2 ^ n / 2 by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 / 2 + ε + (K : ℝ) / (2 * (m + 1 : ℕ))) * (m + 1 : ℕ) * 2 ^ (m + 1 - 1) =
      ((m + 1 : ℕ) * ((1 / 2 + ε) * 2 ^ (m + 1)) + K * (2 ^ (m + 1) / 2)) / 2 := by
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [e]
  linarith

/-- **Edge count for Theorem A.** Each edge is counted at both ends by `∑ i, #{x | g i x = 1}`. -/
theorem TheoremA_edges (C : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ (n : ℕ) (g : Fin n → V n → ZMod 2), 1 ≤ n →
    EdgeRule g → SquareFree g → (∀ i, QuadComplexity C (g i)) →
      (∑ i, (#{x | g i x = 1} : ℝ)) / 2 ≤ (1 / 2 + ε + K / (2 * n)) * n * 2 ^ (n - 1) := by
  obtain ⟨K, hK⟩ := TheoremA C ε hε
  exact ⟨K, fun n g hn he hf hq => edges_le_of_card_le hn g hε (hK n g he hf hq)⟩

/-! ### Cubic rules, given Kaufman–Lovett -/

/-- The sign step: density at least `1/2 + ε` is bias at least `2 ε` for `g + 1`. -/
theorem two_mul_le_bias {n : ℕ} (f : V n → ZMod 2) {ε : ℝ} (h : 1 / 2 + ε ≤ (#{x | f x = 1} : ℝ) / 2 ^ n) :
    2 * ε ≤ bias fun x => f x + 1 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have e1 : ∀ x, (if f x + 1 = 0 then (1 : ℝ) else -1) = 2 * (if f x = 1 then 1 else 0) - 1 := by
    intro x
    rcases smul_cases (f x) with h | h <;> rw [h]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
    · rw [ite_eq_left (by decide), ite_eq_left rfl]; norm_num
  have e2 : bias (fun x => f x + 1) = 2 * ((#{x | f x = 1} : ℝ) / 2 ^ n) - 1 := by
    unfold bias
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have : ∑ _x : V n, (1 : ℝ) = 2 ^ n := by simp [ZMod.card]
    rw [this]
    field_simp
  rw [e2]; linarith

/-- **Corollary B**, for edge rules. -/
theorem CorollaryB (hKL : KaufmanLovett3) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ (n : ℕ) (g : Fin n → V n → ZMod 2),
    EdgeRule g → SquareFree g → (∀ i, DegLE 3 (g i)) →
      #{i | 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} ≤ K ∧
      (1 ≤ n → (∑ i, (#{x | g i x = 1} : ℝ)) / 2 ≤ (1 / 2 + ε + K / (2 * n)) * n * 2 ^ (n - 1)) := by
  obtain ⟨C, hC⟩ := hKL (2 * ε) (by linarith)
  obtain ⟨K, hK⟩ := theoremA_on C ε hε
  refine ⟨K, fun n g _ hfree hdeg => ?_⟩
  have h : #{i | 1 / 2 + ε ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} ≤ K := by
    refine hK n g hfree _ fun i hi => ?_
    have hi := (mem_filter.mp hi).2
    obtain ⟨q, F, hq, hF⟩ := hC n (fun x => g i x + 1) ((hdeg i).add (DegLE.const 3 1)) (two_mul_le_bias _ hi)
    refine ⟨⟨q, fun y => F y + 1, hq, fun x => ?_⟩, hi⟩
    have h := hF x
    simp only at h ⊢
    rw [← h]
    generalize g i x = a; decide +revert
  exact ⟨h, fun hn => edges_le_of_card_le hn g hε h⟩

/-! ### Subgraphs of the cube -/

/-- The hypercube graph `Q_n`. -/
def cube (n : ℕ) : SimpleGraph (V n) where
  Adj x y := ∃ i, y = x + Pi.single i 1
  symm := ⟨by rintro x _ ⟨i, rfl⟩; exact ⟨i, by rw [add_assoc, add_self_zmod2, add_zero]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, h⟩
    have := congrFun h i
    simp at this⟩

open Classical in
/-- Indicator of the edges of `H` in direction `i`. -/
noncomputable def dirInd {n : ℕ} (H : SimpleGraph (V n)) (i : Fin n) (x : V n) : ZMod 2 :=
  if H.Adj x (x + Pi.single i 1) then 1 else 0

section Graph
variable {n : ℕ}

theorem dirInd_eq_one {H : SimpleGraph (V n)} {i : Fin n} {x : V n} :
    dirInd H i x = 1 ↔ H.Adj x (x + Pi.single i 1) := by
  unfold dirInd; split_ifs with h <;> simp [h]

theorem edgeRule_dirInd (H : SimpleGraph (V n)) : EdgeRule (dirInd H) := by
  intro i x
  unfold dirInd
  rw [add_assoc, add_self_zmod2, add_zero, H.adj_comm]

theorem single_injective : Function.Injective fun i : Fin n => (Pi.single i 1 : V n) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [Pi.single_eq_of_ne hij] at this

/-- **Bridge for `C₄`.** A subgraph of the cube has no copy of the 4-cycle exactly when its directional
indicators are `SquareFree`. -/
theorem cycleFree_iff_squareFree {H : SimpleGraph (V n)} (hH : H ≤ cube n) :
    (SimpleGraph.cycleGraph 4).Free H ↔ SquareFree (dirInd H) := by
  constructor
  · rintro hfree i j hij z ⟨h1, h2, h3, h4⟩
    rw [dirInd_eq_one] at h1 h2 h3 h4
    rw [add_right_comm] at h3
    let f : Fin 4 → V n := ![z, z + Pi.single i 1, z + Pi.single i 1 + Pi.single j 1, z + Pi.single j 1]
    have hinj : Function.Injective f := by
      refine Function.Injective.of_comp (f := fun v : V n => (v i + z i, v j + z j)) ?_
      have e : (fun v : V n => (v i + z i, v j + z j)) ∘ f = ![(0, 0), (1, 0), (1, 1), (0, 1)] := by
        have c : ∀ u : ZMod 2, u + u = 0 ∧ u + 1 + u = 1 := by decide
        funext k
        fin_cases k <;> simp [f, c, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
      rw [e]; decide
    refine hfree ⟨⟨⟨f, ?_⟩, hinj⟩⟩
    intro u v huv
    rw [SimpleGraph.cycleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm
  · rintro hsq ⟨c⟩
    have adj : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v → H.Adj (c u) (c v) := fun u v h => c.toHom.map_adj h
    have a01 := adj 0 1 (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have a12 := adj 1 2 (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have a23 := adj 2 3 (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have a30 := adj 3 0 (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have n02 : c 2 ≠ c 0 := fun h => absurd (c.injective h) (by decide)
    have n13 : c 3 ≠ c 1 := fun h => absurd (c.injective h) (by decide)
    obtain ⟨i, e1⟩ := hH a01
    obtain ⟨j, e2⟩ := hH a12
    obtain ⟨k, e3⟩ := hH a23
    obtain ⟨m, e4⟩ := hH a30
    have hji : j ≠ i := by
      rintro rfl; exact n02 (by rw [e2, e1, add_assoc, add_self_zmod2, add_zero])
    have hmi : m ≠ i := by
      rintro rfl; exact n13 (by rw [e1, e4, add_assoc, add_self_zmod2, add_zero])
    have hki : k = i := by
      by_contra hki
      have h := congrFun e4 i
      rw [e3, e2, e1] at h
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, Pi.single_eq_of_ne hmi.symm,
        Pi.single_eq_of_ne (Ne.symm hki), add_zero] at h
      revert h
      generalize c 0 i = u; decide +revert
    subst hki
    have e3' : c 3 = c 0 + Pi.single j 1 := by
      rw [e3, e2, e1, add_right_comm (c 0), add_assoc, add_self_zmod2, add_zero]
    refine hsq k j hji.symm (c 0) ⟨?_, ?_, ?_, ?_⟩ <;> rw [dirInd_eq_one]
    · rw [← e1]; exact a01
    · rw [← e3']; exact a30.symm
    · rw [← e3', e3, add_assoc, add_self_zmod2, add_zero, ← e3]; exact a23.symm
    · rw [← e1, ← e2]; exact a12

/-- **Bridge for edges.** The directional counts add up to twice the number of edges. -/
theorem sum_dirInd_eq {H : SimpleGraph (V n)} (hH : H ≤ cube n) :
    ∑ i, #{x | dirInd H i x = 1} = 2 * H.edgeSet.ncard := by
  classical
  have hdeg : ∀ x, H.degree x = #{i | dirInd H i x = 1} := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ ((add_right_injective x).comp single_injective)]
    congr 1
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and, dirInd_eq_one,
      Function.comp_apply]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := hH h
      exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact h
  have he : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he, ← H.sum_degrees_eq_twice_card_edges, Finset.sum_congr rfl fun x _ => hdeg x]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The subgraph of the cube with a given edge rule. -/
def ofRule (g : Fin n → V n → ZMod 2) (hg : EdgeRule g) : SimpleGraph (V n) where
  Adj x y := ∃ i, y = x + Pi.single i 1 ∧ g i x = 1
  symm := ⟨by
    rintro x _ ⟨i, rfl, h⟩
    exact ⟨i, by rw [add_assoc, add_self_zmod2, add_zero], by rw [hg, h]⟩⟩
  loopless := ⟨fun x ⟨i, h, _⟩ => (cube n).loopless.irrefl x ⟨i, h⟩⟩

theorem ofRule_le (g : Fin n → V n → ZMod 2) (hg : EdgeRule g) : ofRule g hg ≤ cube n :=
  fun _ _ ⟨i, h, _⟩ => ⟨i, h⟩

theorem dirInd_ofRule (g : Fin n → V n → ZMod 2) (hg : EdgeRule g) : dirInd (ofRule g hg) = g := by
  funext i x
  have h : dirInd (ofRule g hg) i x = 1 ↔ g i x = 1 := by
    rw [dirInd_eq_one]
    constructor
    · rintro ⟨j, h, hj⟩
      rwa [single_injective (add_left_cancel h)]
    · exact fun h => ⟨i, rfl, h⟩
  revert h
  generalize dirInd (ofRule g hg) i x = a; generalize g i x = b
  decide +revert

end Graph

/-- **Cubic theorem, for graphs.** Assume Kaufman–Lovett for cubics over `F₂`. If `H` is a `C₄`-free subgraph of
`Q_n` whose directional indicators have degree at most 3, then at most `K(ε)` directions have density at
least `1/2 + ε`, and `e(H) ≤ (1/2 + ε + K/(2n)) n 2^(n-1)`. This is not Erdős #86, which has no degree hypothesis. -/
theorem cubic_erdos_86 (hKL : KaufmanLovett3) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ (n : ℕ) (H : SimpleGraph (V n)),
    H ≤ cube n → (SimpleGraph.cycleGraph 4).Free H → (∀ i, DegLE 3 (dirInd H i)) →
      #{i | 1 / 2 + ε ≤ (#{x | dirInd H i x = 1} : ℝ) / 2 ^ n} ≤ K ∧
      (1 ≤ n → (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε + K / (2 * n)) * n * 2 ^ (n - 1)) := by
  obtain ⟨K, hK⟩ := CorollaryB hKL ε hε
  refine ⟨K, fun n H hH hfree hdeg => ?_⟩
  obtain ⟨h1, h2⟩ := hK n (dirInd H) (edgeRule_dirInd H) ((cycleFree_iff_squareFree hH).mp hfree) hdeg
  refine ⟨h1, fun hn => le_of_eq_of_le ?_ (h2 hn)⟩
  have : (∑ i, (#{x | dirInd H i x = 1} : ℝ)) = 2 * H.edgeSet.ncard := by exact_mod_cast sum_dirInd_eq hH
  rw [this]; ring

/-! ### The parity subgraph `H₀` -/

/-- `g_i(x) = ∑_{k ≠ i} x_k`. -/
def H₀rule (n : ℕ) (i : Fin n) (x : V n) : ZMod 2 := ∑ k ∈ univ.erase i, x k

theorem H₀rule_add (n : ℕ) (i : Fin n) (x y : V n) : H₀rule n i (x + y) = H₀rule n i x + H₀rule n i y := by
  simp only [H₀rule, Pi.add_apply, Finset.sum_add_distrib]

theorem H₀rule_single {n : ℕ} (i j : Fin n) : H₀rule n i (Pi.single j 1) = if j = i then 0 else 1 := by
  simp only [H₀rule]
  by_cases h : j = i <;> simp [h]

theorem H₀_edgeRule (n : ℕ) : EdgeRule (H₀rule n) := fun i x => by
  rw [H₀rule_add, H₀rule_single, ite_eq_left rfl, add_zero]

/-- The parity subgraph of `Q_n`. -/
def H₀ (n : ℕ) : SimpleGraph (V n) := ofRule (H₀rule n) (H₀_edgeRule n)

theorem H₀_squareFree (n : ℕ) : SquareFree (H₀rule n) := by
  rintro i j hij z ⟨h1, -, h3, -⟩
  rw [H₀rule_add, h1, H₀rule_single, ite_eq_right hij.symm] at h3
  exact absurd h3 (by decide)

theorem H₀_density {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (#{x | H₀rule n i x = 1} : ℝ) / 2 ^ n = 1 / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 : #{x | H₀rule n i x = 1} = #{x | ¬ H₀rule n i x = 1} := by
    refine Finset.card_bijective (Equiv.addRight (Pi.single j 1 : V n)) (Equiv.bijective _) fun x => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, H₀rule_add, H₀rule_single, ite_eq_right hj]
    generalize H₀rule n i x = a; decide +revert
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V n))) fun x => H₀rule n i x = 1
  rw [← h1, card_univ, show Fintype.card (V n) = 2 ^ n by simp [ZMod.card]] at h2
  have h3 : (#{x | H₀rule n i x = 1} : ℝ) + #{x | H₀rule n i x = 1} = 2 ^ n := by exact_mod_cast h2
  rw [div_eq_iff (by positivity)]; linarith

/-- **Non-vacuity.** For every `n ≥ 2`, `H₀` satisfies the hypotheses of `TheoremA` (with `C = 1`) and of
`cubic_erdos_86` on the graph, and every direction has density exactly `1/2`. -/
theorem H₀_witness {n : ℕ} (hn : 2 ≤ n) :
    (EdgeRule (H₀rule n) ∧ SquareFree (H₀rule n) ∧ ∀ i, QuadComplexity 1 (H₀rule n i)) ∧
    (H₀ n ≤ cube n ∧ (SimpleGraph.cycleGraph 4).Free (H₀ n) ∧ ∀ i, DegLE 3 (dirInd (H₀ n) i)) ∧
    dirInd (H₀ n) = H₀rule n ∧ ∀ i, (#{x | H₀rule n i x = 1} : ℝ) / 2 ^ n = 1 / 2 := by
  have hd : dirInd (H₀ n) = H₀rule n := dirInd_ofRule _ _
  have hdeg : ∀ i, DegLE 1 (H₀rule n i) := fun i => DegLE.of_additive (H₀rule_add n i)
  refine ⟨⟨H₀_edgeRule n, H₀_squareFree n, fun i => ⟨fun _ => H₀rule n i, fun y => y 0, fun _ => (hdeg i).succ,
    fun _ => rfl⟩⟩, ⟨ofRule_le _ _, ?_, fun i => ?_⟩, hd, H₀_density hn⟩
  · refine (cycleFree_iff_squareFree (ofRule_le _ _)).mpr ?_
    change SquareFree (dirInd (H₀ n))
    rw [hd]; exact H₀_squareFree n
  · rw [hd]; exact (hdeg i).mono (by norm_num)

/-- **The threshold is sharp.** With `ε = 0` no bound `K` independent of `n` exists, even for `C = 1`. -/
theorem theoremA_fails_at_half : ¬ ∃ K : ℕ, ∀ (n : ℕ) (g : Fin n → V n → ZMod 2),
    EdgeRule g → SquareFree g → (∀ i, QuadComplexity 1 (g i)) →
      #{i | 1 / 2 ≤ (#{x | g i x = 1} : ℝ) / 2 ^ n} ≤ K := by
  rintro ⟨K, hK⟩
  have hn : 2 ≤ K + 2 := by omega
  obtain ⟨⟨h1, h2, h3⟩, -, -, h4⟩ := H₀_witness hn
  have := hK (K + 2) _ h1 h2 h3
  rw [Finset.filter_true_of_mem fun i _ => (h4 i).ge, card_univ, Fintype.card_fin] at this
  omega

end Cubic86

#check @Cubic86.TheoremA
#check @Cubic86.TheoremA_edges
#check @Cubic86.CorollaryB
#check @Cubic86.cubic_erdos_86
#check @Cubic86.H₀_witness
#print axioms Cubic86.TheoremA
#print axioms Cubic86.TheoremA_edges
#print axioms Cubic86.CorollaryB
#print axioms Cubic86.cubic_erdos_86
#print axioms Cubic86.cycleFree_iff_squareFree
#print axioms Cubic86.sum_dirInd_eq
#print axioms Cubic86.H₀_witness
#print axioms Cubic86.theoremA_fails_at_half
