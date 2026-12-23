import IGBlueprint.Lib.N78_1Small
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Two facts for `thin_trace` (node 78.1): conformal images keep `ThinSet`, and the area of the part of a
compact set near the trace is measurable in the curve. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Small

/-- A conformal map is bi-Lipschitz near a compact set, so it keeps the area bound. -/
theorem thinSet_image (f : ℂ → ℂ) (W : Set ℂ) (hW : IsOpen W) (hf : DifferentiableOn ℂ f W) (hi : InjOn f W)
    (L : Set ℂ) (hL : IsCompact L) (hLW : L ⊆ W) {S : Set ℂ} (hSL : S ⊆ L) (h : ThinSet S) :
    ThinSet (f '' S) := by
  obtain ⟨α, C, hα, hC, hb⟩ := h
  set e := QuantumZipper.CA.univalentOPH hW hf hi with he
  set g : ℂ → ℂ := ⇑e.symm with hg
  have hgf : ∀ z ∈ W, g (f z) = z := fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hW hf hi hz
  have hfg : ∀ w ∈ f '' W, f (g w) = w := fun w hw => QuantumZipper.CA.univalentOPH_apply_symm_apply hW hf hi hw
  have hgd : DifferentiableOn ℂ g (f '' W) := QuantumZipper.CA.differentiableOn_univalentOPH_symm hW hf hi
  have hO : IsOpen (f '' W) := by
    have : f '' W = e.target := by
      rw [← e.image_source_eq_target]
      rfl
    rw [this]
    exact e.open_target
  have hfL : IsCompact (f '' L) := hL.image_of_continuousOn (hf.continuousOn.mono hLW)
  obtain ⟨δ, hδ, hsub⟩ := hfL.exists_cthickening_subset_open hO (image_mono hLW)
  set K2 := cthickening δ (f '' L) with hK2
  have hK2c : IsCompact K2 := hfL.cthickening
  have hgd' : ContinuousOn (deriv g) K2 := ((hgd.analyticOnNhd hO).deriv.continuousOn).mono hsub
  obtain ⟨M0, hM0⟩ := hK2c.exists_bound_of_continuousOn hgd'
  set M := max M0 1 with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM0' : (0 : ℝ) < M := one_pos.trans_le hM1
  set L' := g '' K2 with hL'
  have hL'c : IsCompact L' := hK2c.image_of_continuousOn (hgd.continuousOn.mono hsub)
  have hL'W : L' ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hw
    rwa [hgf z hz]
  have hf' : ContinuousOn (deriv f) L' := ((hf.analyticOnNhd hW).deriv.continuousOn).mono hL'W
  obtain ⟨N0, hN0⟩ := hL'c.exists_bound_of_continuousOn hf'
  set N := max N0 0 with hN
  have hclS : closure S ⊆ L := closure_minimal hSL hL.isClosed
  have hclc : IsCompact (closure S) := hL.of_isClosed_subset isClosed_closure hclS
  have key : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → cthickening ε (f '' S) ⊆ f '' (cthickening (M * ε) S ∩ L') := by
    intro ε hε hεδ z hz
    have hfc : IsCompact (f '' closure S) :=
      hclc.image_of_continuousOn (hf.continuousOn.mono (hclS.trans hLW))
    have hz' : z ∈ cthickening ε (f '' closure S) := cthickening_subset_of_subset ε (image_mono subset_closure) hz
    rw [hfc.cthickening_eq_biUnion_closedBall hε] at hz'
    obtain ⟨_, ⟨s, hs, rfl⟩, hzw⟩ := mem_iUnion₂.1 hz'
    have hsW : s ∈ W := hLW (hclS hs)
    have hball : closedBall (f s) ε ⊆ K2 := fun y hy =>
      mem_cthickening_of_dist_le y (f s) δ _ (mem_image_of_mem f (hclS hs)) ((mem_closedBall.1 hy).trans hεδ)
    have hzK : z ∈ K2 := hball hzw
    have hlip : ‖g z - g (f s)‖ ≤ M * ‖z - f s‖ :=
      (convex_closedBall (f s) ε).norm_image_sub_le_of_norm_deriv_le
        (fun y hy => hgd.differentiableAt (hO.mem_nhds (hsub (hball hy))))
        (fun y hy => (hM0 y (hball hy)).trans (le_max_left _ _)) (mem_closedBall_self hε) hzw
    rw [hgf s hsW, ← dist_eq_norm, ← dist_eq_norm] at hlip
    refine ⟨g z, ⟨?_, mem_image_of_mem g hzK⟩, hfg z (hsub hzK)⟩
    rw [← cthickening_closure]
    exact mem_cthickening_of_dist_le (g z) s _ _ hs
      (hlip.trans (mul_le_mul_of_nonneg_left (mem_closedBall.1 hzw) hM0'.le))
  have area : ∀ A : Set ℂ, MeasurableSet A → A ⊆ L' → volume (f '' A) ≤ ENNReal.ofReal (N ^ 2) * volume A := by
    intro A hA hAL
    set F : ℂ → ℂ →L[ℝ] ℂ := fun x => ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x))).restrictScalars ℝ
    have hF : ∀ x ∈ A, HasFDerivWithinAt f (F x) A x := fun x hx =>
      ((hf.differentiableAt (hW.mem_nhds (hL'W (hAL hx)))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume hA hF).trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hdet : (F x).det = Complex.normSq (deriv f x) := by
      have h1 : (F x).det = Algebra.norm ℝ (LinearMap.det
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)) : ℂ →ₗ[ℂ] ℂ)) :=
        LinearMap.det_restrictScalars
      have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)) : ℂ →ₗ[ℂ] ℂ) =
          deriv f x • LinearMap.id := by
        refine LinearMap.ext_ring ?_
        simp
      rw [h1, h2, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one,
        Algebra.norm_complex_apply]
    rw [hdet, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hN0 x (hAL hx)).trans (le_max_left _ _)) 2
  refine thinSet_of_eventually (hfL.isBounded.subset (image_mono hSL)) (δ := min δ M⁻¹)
    (α := α) (C := N ^ 2 * (C * M ^ α)) (lt_min hδ (inv_pos.2 hM0')) hα
    (mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hM0'.le _))) fun ε hε hε0 => ?_
  have hMε : M * ε ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hM0' hε.1, ?_⟩
    have := mul_le_mul_of_nonneg_left (hε0.trans (min_le_right _ _)) hM0'.le
    rwa [mul_inv_cancel₀ hM0'.ne'] at this
  refine (measure_mono (key ε hε.1.le (hε0.trans (min_le_left _ _)))).trans ?_
  refine (area _ (isClosed_cthickening.measurableSet.inter hL'c.measurableSet) inter_subset_right).trans ?_
  refine (mul_le_mul_right ((measure_mono inter_subset_left).trans (hb _ hMε)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), Real.mul_rpow hM0'.le hε.1.le]
  ring_nf

/-- The points of the sphere on a curve form a closed set of pairs. -/
theorem isClosed_mem_trace : IsClosed {p : Curve × Sph | p.2 ∈ p.1.trace} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨c, s⟩ := p
  have hcl : IsClosed (range c.rep) := (isCompact_range (map_continuous c.rep)).isClosed
  have htr : range c.rep ⊆ c.trace := by
    rintro _ ⟨u, rfl⟩
    exact N17_2Chart.rep_mem_trace c u
  refine htr (hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨⟨b, t⟩, ⟨v, hv, hbt⟩, hd⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (half_pos hε)
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hm : matchCost c.rep b.rep < ε / 2 := by
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    exact hd.1
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hm
  set u : unitInterval := ⟨v, hv⟩
  have hu : b.rep u = t := (N17_2Chart.run_coe b u).symm.trans hbt
  refine ⟨c.rep (e.symm u), mem_range_self _, ?_⟩
  have h1 : dist (c.rep (e.symm u)) (b.rep u) < ε / 2 := by
    have := (CurveBorel.le_mc c.rep b.rep e (e.symm u)).trans_lt he
    rw [e.apply_symm_apply] at this
    exact (CurveBorel.dist_le_sdist _ _).trans_lt this
  calc dist s (c.rep (e.symm u)) ≤ dist s t + dist t (c.rep (e.symm u)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hd.2 (by rw [dist_comm, ← hu]; exact h1)
    _ = ε := add_halves ε

/-- The area of the part of `K` near the trace is measurable in the curve. -/
theorem measurable_volume_near (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) :
    Measurable fun c : Curve => volume {z ∈ K | ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ ε} := by
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  set Y := cthickening ε K with hY
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hK.cthickening
  set F : Set ((Curve × ℂ) × Y) := {x | x.1.2 ∈ K ∧ pt (x.2 : ℂ) ∈ x.1.1.trace ∧ dist x.1.2 (x.2 : ℂ) ≤ ε}
    with hF
  have hy : Continuous fun x : (Curve × ℂ) × Y => (x.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  have hFc : IsClosed F := by
    refine (hK.isClosed.preimage (continuous_snd.comp continuous_fst)).inter ((?_ : IsClosed _).inter
      (isClosed_le ((continuous_snd.comp continuous_fst).dist hy) continuous_const))
    exact isClosed_mem_trace.preimage
      ((continuous_fst.comp continuous_fst).prodMk (OnePoint.continuous_coe.comp hy))
  have hT : IsClosed (Prod.fst '' F) := isClosedMap_fst_of_compactSpace F hFc
  have e : ∀ c : Curve, {z ∈ K | ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ ε} =
      Prod.mk c ⁻¹' (Prod.fst '' F) := by
    intro c
    ext z
    constructor
    · rintro ⟨hz, y, hy, hd⟩
      have hyY : y ∈ Y := mem_cthickening_of_dist_le y z ε K hz (by rwa [dist_comm])
      exact ⟨((c, z), ⟨y, hyY⟩), ⟨hz, hy, hd⟩, rfl⟩
    · rintro ⟨⟨⟨c', z'⟩, y⟩, ⟨hz, hy, hd⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hz, y, hy, hd⟩
  simp only [e]
  exact measurable_measure_prodMk_left hT.measurableSet

end IGBlueprint.Lib.N78_1Small
