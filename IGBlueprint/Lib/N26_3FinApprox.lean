import IGBlueprint.Lib.MathlibAll

/-!
# Node 26.3: a function as a combination of translates of one profile

A continuous compactly supported `f` is uniformly close to a finite combination of translates
`p (· - z j)` of one probability profile `p` of small support, with centers in a prescribed dense
sequence, coefficients of total mass at most `∫ |f|` and of sum `∫ f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N26_3Fin

/-- the cell of the first center within distance `s` -/
def cell (z : ℕ → ℂ) (s : ℝ) (j : ℕ) : Set ℂ := ball (z j) s \ ⋃ i ∈ Finset.range j, ball (z i) s

theorem measurableSet_cell (z : ℕ → ℂ) (s : ℝ) (j : ℕ) : MeasurableSet (cell z s j) :=
  measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)

theorem cell_disjoint (z : ℕ → ℂ) (s : ℝ) : Pairwise (Function.onFun Disjoint (cell z s)) := by
  have key : ∀ i j, i < j → Disjoint (cell z s i) (cell z s j) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hx hy => hy.2 ?_
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hij)) hx.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem mem_cells {z : ℕ → ℂ} {s : ℝ} {N : ℕ} {x : ℂ} (h : ∃ j < N, x ∈ ball (z j) s) :
    ∃ j < N, x ∈ cell z s j := by
  classical
  have h' : ∃ j, x ∈ ball (z j) s := h.imp fun _ => And.right
  refine ⟨Nat.find h', ?_, Nat.find_spec h', ?_⟩
  · obtain ⟨j, hj, hx⟩ := h
    exact (Nat.find_min' h' hx).trans_lt hj
  · simp only [mem_iUnion, not_exists, Finset.mem_range]
    exact fun i hi => Nat.find_min h' hi

/-- **Combinations of translates.** -/
theorem exists_combination {f p : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hp : Continuous p) (hpc : HasCompactSupport p) (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∫ w, p w = 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hps : ∀ w, p w ≠ 0 → ‖w‖ ≤ r)
    (hosc : ∀ x y, dist x y ≤ r → |f x - f y| ≤ ε) {z : ℕ → ℂ}
    (hz : tsupport f ⊆ closure (range z)) :
    ∃ (J : Finset ℕ) (c : ℕ → ℝ), ∑ j ∈ J, |c j| ≤ ∫ w, |f w| ∧ ∑ j ∈ J, c j = ∫ w, f w ∧
      (∀ j ∈ J, ∃ x ∈ tsupport f, dist x (z j) < r) ∧
      ∀ y, |f y - ∑ j ∈ J, c j * p (y - z j)| ≤ 2 * ε := by
  classical
  set K := tsupport f with hKdef
  have hK : IsCompact K := hfc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  set A := ∫ w, |f w| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  -- the mesh
  obtain ⟨s₀, hs₀, hpu⟩ := Metric.uniformContinuous_iff.1
    (hpc.uniformContinuous_of_continuous hp) (ε / (A + 1)) (by positivity)
  set s := min s₀ r with hs
  have hs0 : 0 < s := lt_min hs₀ hr
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun j => ball (z j) s) (fun _ => isOpen_ball)
    fun x hx => by
      obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 (hz hx) s hs0
      exact mem_iUnion.2 ⟨j, hj⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ j ∈ t, j < N :=
    ⟨t.sup id + 1, fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  have hcov : ∀ x ∈ K, ∃ j < N, x ∈ cell z s j := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_cells ⟨j, hN j hj, hxj⟩
  -- integrals over the cells
  have hsplit : ∀ g : ℂ → ℝ, Integrable g → (∀ x ∉ K, g x = 0) →
      ∫ x, g x = ∑ j ∈ Finset.range N, ∫ x in cell z s j, g x := fun g hg h0 => by
    rw [← integral_biUnion_finset _ (fun j _ => measurableSet_cell z s j)
      (fun i _ j _ hij => cell_disjoint z s hij) fun j _ => hg.integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hxK => hx ?_).symm
    obtain ⟨j, hj, hxj⟩ := hcov x hxK
    exact mem_biUnion (Finset.mem_range.2 hj) hxj
  set c : ℕ → ℝ := fun j => ∫ x in cell z s j, f x with hc
  set J := (Finset.range N).filter fun j => ∃ x ∈ K, dist x (z j) < r with hJ
  have hcz : ∀ j ∈ Finset.range N, c j ≠ 0 → ∃ x ∈ K, dist x (z j) < r := fun j _ hj => by
    by_contra hno
    refine hj ?_
    rw [hc]
    refine (setIntegral_congr_fun (measurableSet_cell z s j) fun x hx => ?_).trans
      (integral_zero _ _)
    exact hf0 x fun hxK => hno ⟨x, hxK, (mem_ball.1 hx.1).trans_le (min_le_right _ _)⟩
  have hsum : ∀ F : ℕ → ℝ → ℝ, (∀ j, F j 0 = 0) →
      ∑ j ∈ J, F j (c j) = ∑ j ∈ Finset.range N, F j (c j) := fun F hF =>
    Finset.sum_filter_of_ne fun j hj h => hcz j hj fun h0 => h (by rw [h0, hF])
  refine ⟨J, c, ?_, ?_, fun j hj => (Finset.mem_filter.1 hj).2, fun y => ?_⟩
  · rw [hsum (fun _ x => |x|) fun _ => abs_zero, hA, hsplit (fun x => |f x|) hfi.abs fun x hx => by
      rw [hf0 x hx, abs_zero]]
    exact Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
  · rw [hsum (fun _ x => x) fun _ => rfl, hsplit f hfi hf0]
  · rw [hsum (fun j x => x * p (y - z j)) fun _ => zero_mul _]
    have hpy : Continuous fun x => p (y - x) := hp.comp (continuous_const.sub continuous_id)
    have hpyi : Integrable fun x => p (y - x) :=
      (hp.integrable_of_hasCompactSupport hpc).comp_sub_left y
    have hpy1 : ∫ x, p (y - x) = 1 := by rw [integral_sub_left_eq_self (fun w => p w), hp1]
    have hfp : Integrable fun x => f x * p (y - x) :=
      (hf.mul hpy).integrable_of_hasCompactSupport hfc.mul_right
    have e1 : |f y - ∫ x, f x * p (y - x)| ≤ ε := by
      have e : f y - ∫ x, f x * p (y - x) = ∫ x, (f y - f x) * p (y - x) := by
        simp only [sub_mul]
        rw [integral_sub (hpyi.const_mul _) hfp, integral_const_mul, hpy1, mul_one]
      rw [e]
      refine (abs_integral_le_integral_abs).trans ?_
      have hle : ∀ x, |(f y - f x) * p (y - x)| ≤ ε * p (y - x) := fun x => by
        rw [abs_mul, abs_of_nonneg (hp0 _)]
        by_cases h0 : p (y - x) = 0
        · rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hosc y x (by rw [dist_eq_norm]; exact hps _ h0)) (hp0 _)
      have hi : Integrable fun x => |(f y - f x) * p (y - x)| := by
        have := (hpyi.const_mul (f y)).sub hfp
        refine Integrable.abs (this.congr (ae_of_all _ fun x => ?_))
        simp only [Pi.sub_apply]; ring
      refine (integral_mono hi (hpyi.const_mul ε) hle).trans_eq ?_
      rw [integral_const_mul, hpy1, mul_one]
    have e2 : |(∫ x, f x * p (y - x)) - ∑ j ∈ Finset.range N, c j * p (y - z j)| ≤ ε := by
      rw [hsplit _ hfp fun x hx => by rw [hf0 x hx, zero_mul], ← Finset.sum_sub_distrib]
      have hle : ∀ j ∈ Finset.range N, |(∫ x in cell z s j, f x * p (y - x)) - c j * p (y - z j)| ≤
          ε / (A + 1) * ∫ x in cell z s j, |f x| := fun j _ => by
        rw [hc]
        simp only
        rw [← integral_mul_const, ← integral_sub hfp.integrableOn (hfi.integrableOn.mul_const _),
          ← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans ?_
        refine setIntegral_mono_on ((hfp.integrableOn.sub (hfi.integrableOn.mul_const _)).abs)
          (hfi.abs.integrableOn.const_mul _) (measurableSet_cell z s j) fun x hx => ?_
        have hd : dist (y - x) (y - z j) < s₀ := by
          rw [dist_sub_left]
          exact (mem_ball.1 hx.1).trans_le (min_le_left _ _)
        have := (hpu hd).le
        rw [Real.dist_eq] at this
        rw [← mul_sub, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hle).trans ?_)
      rw [← Finset.mul_sum, ← hsplit (fun x => |f x|) hfi.abs fun x hx => by rw [hf0 x hx, abs_zero],
        ← hA, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := (abs_sub_le (f y) (∫ x, f x * p (y - x)) (∑ j ∈ Finset.range N, c j * p (y - z j)))
    linarith

end IGBlueprint.Lib.N26_3Fin
