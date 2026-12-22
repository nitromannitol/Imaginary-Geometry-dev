import IGBlueprint.Lib.N26_3_WeightedJet
import IGBlueprint.Lib.N26_3_RingMesh

/-! 26.3: the jets of a fine ring mesh are close to those of the convolution. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem mesh_jets {U : Window} {z : ℕ → ℂ} {φ : Test U} (hd : denseList U z)
    {K L : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty)
    (hp : tsupport (⇑φ) ⊆ K) (hl : L ⊆ points U)
    {a r d : ℝ} (hd0 : 0 < d) (hb : Metric.cthickening (2*r) K ⊆ L)
    {F : PlaneTest} (hr : RingTest F 0 a r d) (hm : mass F = 1) (hn : ∀ w, 0 ≤ F w)
    (n : ℕ) :
    ∃ M : RingMesh U z φ d, M.F = F ∧ tsupport (⇑M.approx) ⊆ L ∧
      ∀ i ≤ n, ∀ x : ℂ,
        dist (iteratedFDeriv ℝ i (⇑M.approx) x)
          (iteratedFDeriv ℝ i (fun w => ∫ y, φ (w-y) ∂ringMeasure F) x)
          ≤ d * (∫ y, |φ y|) := by
  have huc : ∀ i : ℕ, ∃ δ > 0, ∀ u v : ℂ, dist u v < δ →
      dist (iteratedFDeriv ℝ i (⇑F) u) (iteratedFDeriv ℝ i (⇑F) v) < d := by
    intro i
    have h := (F.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).uniformContinuous_of_continuous
      (F.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    obtain ⟨δ, hδ, h'⟩ := Metric.uniformContinuous_iff.1 h d hd0
    exact ⟨δ, hδ, fun u v huv => h' huv⟩
  have hr0 : 0 < r := hr.1.trans hr.2.1
  have key : ∀ n : ℕ, ∃ δ > 0, δ ≤ r ∧ ∀ i ≤ n, ∀ u v : ℂ, dist u v < δ →
      dist (iteratedFDeriv ℝ i (⇑F) u) (iteratedFDeriv ℝ i (⇑F) v) < d := by
    intro n
    induction n with
    | zero =>
      obtain ⟨δ, hδ, h⟩ := huc 0
      refine ⟨min δ r, lt_min hδ hr0, min_le_right _ _, fun i hi u v huv => ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact h u v (huv.trans_le (min_le_left _ _))
    | succ n ih =>
      obtain ⟨δ1, hδ1, hr1, h1⟩ := ih
      obtain ⟨δ2, hδ2, h2⟩ := huc (n + 1)
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, (min_le_left _ _).trans hr1, fun i hi u v huv => ?_⟩
      rcases Nat.of_le_succ hi with h | rfl
      · exact h1 i h u v (huv.trans_le (min_le_left _ _))
      · exact h2 u v (huv.trans_le (min_le_right _ _))
  obtain ⟨δ, hδ, hδr, hδJ⟩ := key n
  obtain ⟨M, E, hMF, hMs, hdisj, hun, hcells⟩ :=
    mesh_cells hd hc hne hp hl hδ hδr hb hr hm
  refine ⟨M, hMF, hMs, fun i hi x => ?_⟩
  set J := iteratedFDeriv ℝ i (⇑F) with hJ
  have happ : (⇑M.approx) = fun x => ∑ j ∈ M.s, M.w j • F (x - z j) := by
    funext y
    show (∑ j ∈ M.s, M.w j • M.T j : Test U) y = _
    rw [sum_test_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [M.val j hj, hMF, smul_eq_mul]
  have hcd : ∀ j, ContDiff ℝ i (fun x => F (x - z j)) := fun j =>
    (F.contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
  have h1 : iteratedFDeriv ℝ i (⇑M.approx) x = ∑ j ∈ M.s, M.w j • J (x - z j) := by
    rw [happ]
    have h2 : iteratedFDeriv ℝ i (fun x => ∑ j ∈ M.s, M.w j • F (x - z j))
        = ∑ j ∈ M.s, iteratedFDeriv ℝ i (fun x => M.w j • F (x - z j)) :=
      iteratedFDeriv_sum (f := fun j x => M.w j • F (x - z j)) fun j _ => (hcd j).const_smul _
    rw [h2, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := M.w j) (x := x) (hcd j).contDiffAt
    refine h3.trans ?_
    rw [iteratedFDeriv_comp_sub]
  have hφ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hJc : Continuous J := F.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hgI : Integrable (fun y => φ y • J (x - y)) :=
    (φ.continuous.smul (hJc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hzero : ∀ y ∉ K, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hp h)
  have hmeas : ∀ j ∈ M.s, MeasurableSet (E j) := fun j hj => (hcells j hj).1
  have h4 : (∫ y, φ y • J (x - y)) = ∑ j ∈ M.s, ∫ y in E j, φ y • J (x - y) := by
    rw [← integral_biUnion_finset M.s hmeas hdisj (fun _ _ => hgI.integrableOn), hun]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hzero y hy, zero_smul]).symm
  have h5 : ∀ j ∈ M.s, M.w j • J (x - z j) = ∫ y in E j, φ y • J (x - z j) := by
    intro j hj
    rw [(hcells j hj).2.2, integral_smul_const]
  rw [dist_eq_norm, h1, weighted_jet φ F hn i x, ← hJ, h4, Finset.sum_congr rfl h5,
    ← Finset.sum_sub_distrib]
  have h6 : ∀ j ∈ M.s, ‖(∫ y in E j, φ y • J (x - z j)) - ∫ y in E j, φ y • J (x - y)‖
      ≤ d * ∫ y in E j, |φ y| := by
    intro j hj
    rw [← integral_sub (hφ.smul_const _).integrableOn hgI.integrableOn, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφ.abs.const_mul d).integrableOn ?_
    filter_upwards [ae_restrict_mem (hmeas j hj)] with y hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm d]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← dist_eq_norm]
    refine (hδJ i hi _ _ ?_).le
    rw [dist_sub_left, dist_comm]
    exact Metric.mem_ball.1 ((hcells j hj).2.1 hy)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h6).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ← integral_biUnion_finset M.s hmeas hdisj
    (fun _ _ => hφ.abs.integrableOn), hun]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [hzero y hy, abs_zero]

end IGBlueprint.Lib.N26_3
