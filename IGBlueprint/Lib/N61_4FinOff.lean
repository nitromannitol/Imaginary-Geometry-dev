import IGBlueprint.Lib.N61_4FinDefs
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 61.4: from the local statement to harmonic nullity

`nullOff_of`: if `NullAt` holds at every point of a set on an arm, then the set is null for the arm in the sense of the node.
`nullAt_point`: one point of an arm. `nullOff_sUnion`: countable unions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

variable {A A' E E' : Set ℂ} {z : ℂ}

theorem Polar.mono {D : Set ℂ} (h : Polar D E) (hE : E' ⊆ E) : Polar D E' :=
  ⟨h.1, h.2.imp fun _ hv => ⟨hv.1, hv.2.1, fun e he => hv.2.2 e (hE he)⟩⟩

theorem NullAt.congr (h : NullAt A E z) (hA : ∀ᶠ w in 𝓝 z, w ∈ A → w ∈ A') (hE : ∀ᶠ w in 𝓝 z, w ∈ E' → w ∈ E) :
    NullAt A' E' z := by
  obtain ⟨O, hO, D, h1, h2⟩ := h
  refine ⟨O ∩ ({w | w ∈ A → w ∈ A'} ∩ {w | w ∈ E' → w ∈ E}), inter_mem hO (inter_mem hA hE), D, fun i => (h1 i).mono ?_,
    fun M hM hMc hMA => h2 M (hM.trans inter_subset_left) hMc ?_⟩
  · rintro w ⟨h3, h4, -, h5⟩
    exact ⟨h5 h3, h4⟩
  · exact disjoint_left.2 fun w hw hwA => disjoint_left.1 hMA hw ((hM hw).2.1 hwA)

theorem NullAt.mono (h : NullAt A E z) (hE : E' ⊆ E) : NullAt A E' z :=
  h.congr (Eventually.of_forall fun _ => id) (Eventually.of_forall fun _ hw => hE hw)

/-- **A point is null.** -/
theorem nullAt_point (hz : z ∈ A) : NullAt A {z} z := by
  refine ⟨ball z 1, ball_mem_nhds _ one_pos, fun _ => ball z 1 \ {z}, fun _ => ⟨isOpen_ball.sdiff isClosed_singleton,
    fun w => -Real.log ‖w - z‖, ?_, fun w hw => ?_, ?_⟩, fun M hM _ hMA => ⟨true, fun w hw => ⟨hM hw, ?_⟩⟩⟩
  · intro w hw
    have h1 : AnalyticAt ℂ (fun w : ℂ => w - z) w := analyticAt_id.sub analyticAt_const
    exact (h1.harmonicAt_log_norm (sub_ne_zero.2 hw.2)).neg
  · have h1 : ‖w - z‖ < 1 := by rw [← dist_eq_norm]; exact hw.1
    show 0 ≤ -Real.log ‖w - z‖
    have := Real.log_nonpos (norm_nonneg _) h1.le
    linarith
  · rintro e ⟨rfl, -⟩
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have h1 : Tendsto (fun w : ℂ => ‖w - e‖) (𝓝 e) (𝓝 ‖e - e‖) := ((continuous_id.sub continuous_const).norm).tendsto e
      rw [sub_self, norm_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun w hw => norm_pos_iff.2 (sub_ne_zero.2 hw.2)
  · rintro rfl
    exact disjoint_left.1 hMA hw hz

theorem nullOff_mono {C : Curve} {R S : Region} (h : C.nullOff S) (hRS : R ⊆ S) : C.nullOff R := by
  refine ⟨fun U F h1 h2 => measure_mono_null (fun x hx => hRS hx) (h.1 U F h1 h2), fun U h1 h2 z hz e B C' h3 h4 h5 h6 => ?_⟩
  filter_upwards [h.2 U h1 h2 z hz e B C' h3 h4 h5 h6] with x hx
  intro p t ht h7
  exact hx t ht (hRS h7)

/-- **Countable unions.** -/
theorem nullOff_sUnion {C : Curve} {S : Set Region} (hS : S.Countable) (h : ∀ R ∈ S, C.nullOff R) : C.nullOff (⋃₀ S) := by
  refine ⟨fun U F h1 h2 => ?_, fun U h1 h2 z hz e B C' h3 h4 h5 h6 => ?_⟩
  · have h7 : {x : ℝ | F (realPt x) ∈ ⋃₀ S} = ⋃ R ∈ S, {x : ℝ | F (realPt x) ∈ R} := by
      ext x; simp
    rw [h7, measure_biUnion_null_iff hS]
    exact fun R hR => (h R hR).1 U F h1 h2
  · have h7 := (ae_ball_iff hS).2 fun R hR => (h R hR).2 U h1 h2 z hz e B C' h3 h4 h5 h6
    filter_upwards [h7] with x hx
    intro p t ht
    rintro ⟨R, hR, h8⟩
    exact hx R hR t ht h8

theorem conv_half (x r : ℝ) : Convex ℝ (H ∩ ball (x : ℂ) r) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe a => rfl

theorem closure_real (x : ℝ) : realPt x ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure H := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I, fun n => ?_, ?_⟩
    · show 0 < ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simpa using this
    · have h2 : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
      simpa using h2
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩

theorem closure_half {w : ℂ} (hw : w ∈ Hc) : pt w ∈ closure half := by
  rcases (show (0 : ℝ) ≤ w.im from hw).eq_or_lt with h | h
  · have : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
    rw [this]; exact closure_real _
  · exact subset_closure ⟨w, h, rfl⟩

/-- **The first clause.** -/
theorem chart_null (h4 : AnalyticStep) {C : Curve} (h : ∀ e ∈ E, NullAt C.finiteTrace E e) {U : Region} {F : SphereMap}
    (hF : Extended F half U) (hU : Disjoint U C.trace) : volume {x : ℝ | F (realPt x) ∈ pt '' E} = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨e, he, hFx⟩ := hx
  obtain ⟨O, hO, D, hD, hM⟩ := h e he
  have hO' : pt '' interior O ∈ 𝓝 (F (realPt x)) := by
    rw [← hFx]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior).mem_nhds ⟨e, mem_interior_iff_mem_nhds.2 hO, rfl⟩
  have h1 : ∀ᶠ p in 𝓝[closure half] (realPt x), F p ∈ pt '' interior O := hF.2 _ (closure_real x) hO'
  have h2 : ∀ᶠ w in 𝓝 (x : ℂ), pt w ∈ closure half → F (pt w) ∈ pt '' interior O :=
    (OnePoint.continuous_coe.tendsto (x : ℂ)).eventually (eventually_nhdsWithin_iff.1 h1)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  set q : ℂ → ℂ := fun w => value (F (pt w)) with hq
  have h5 : ∀ w ∈ Hc ∩ ball (x : ℂ) r, F (pt w) = pt (q w) ∧ q w ∈ interior O := fun w hw => by
    obtain ⟨y, hy, hy'⟩ := h3 w hw.2 (closure_half hw.1)
    have h6 : q w = y := by show value (F (pt w)) = y; rw [← hy']; rfl
    rw [h6]; exact ⟨hy'.symm, hy⟩
  have hsub : H ∩ ball (x : ℂ) r ⊆ Hc ∩ ball (x : ℂ) r := inter_subset_inter_left _ fun w (hw : 0 < w.im) => hw.le
  have hc : ContinuousOn q (Hc ∩ ball (x : ℂ) r) := fun w hw => by
    have h6 : ContinuousWithinAt (fun w => F (pt w)) (Hc ∩ ball (x : ℂ) r) w :=
      (hF.2 _ (closure_half hw.1)).comp OnePoint.continuous_coe.continuousWithinAt fun v hv => closure_half hv.1
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff (g := ((↑) : ℂ → Sph))).2 ?_
    exact h6.congr (fun v hv => (h5 v hv).1.symm) (h5 w hw).1.symm
  have hd : DifferentiableOn ℂ q (H ∩ ball (x : ℂ) r) := fun w hw =>
    (hF.1.2.2.2.2 w ⟨w, hw.1, rfl⟩ (by rw [(h5 w (hsub hw)).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  obtain ⟨i, hi⟩ := hM (q '' (H ∩ ball (x : ℂ) r)) (by
      rintro _ ⟨w, hw, rfl⟩; exact interior_subset (h5 w (hsub hw)).2)
    ((conv_half x r).isPreconnected.image _ (hc.mono hsub)) (by
      rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ h6
      have h7 : pt (q w) ∈ C.trace := h6
      rw [← (h5 w (hsub hw)).1] at h7
      exact disjoint_left.1 hU (hF.1.2.2.1.mapsTo ⟨w, hw.1, rfl⟩) h7)
  refine ⟨ball x r ∩ {x : ℝ | F (realPt x) ∈ pt '' E}, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
    self_mem_nhdsWithin, measure_mono_null ?_ (h4 _ _ (hD i) x r q hr hd hc fun w hw => hi (mem_image_of_mem _ hw))⟩
  rintro y ⟨hy, e', he', h6⟩
  have hy' : |y - x| < r := by rwa [← Real.dist_eq]
  have h7 : (y : ℂ) ∈ Hc ∩ ball (x : ℂ) r := ⟨by show (0 : ℝ) ≤ (y : ℂ).im; simp, by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hy'⟩
  have h8 := h5 _ h7
  have h9 : q y = e' := by show value (F (realPt y)) = e'; rw [← h6]; rfl
  exact ⟨hy', by rw [h9]; exact he', interior_subset h8.2⟩

/-- **The second clause.** -/
theorem brown_null (h5 : BrownStep) {C : Curve} (hE : ∀ e ∈ E, pt e ∈ C.trace) (h : ∀ e ∈ E, NullAt C.finiteTrace E e)
    {U : Region} (hU : Disjoint U C.trace) : exitNull U (pt '' E) := by
  intro z hz e B C' hP hB hC hBC
  choose! O hO D hD hM using h
  obtain ⟨T, hTE, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := E) (f := fun e => interior (O e))
    fun e he => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hO e he))
  have h1 : ∀ᵐ x ∂e.law, ∀ e' ∈ T, ∀ (i : Bool) (q : ℚ), ∀ t > (q : ℝ).toNNReal,
      (∀ s ∈ Ico (q : ℝ).toNNReal t, z + ↑(B s x) + ↑(C' s x) * Complex.I ∈ D e' i) →
        z + ↑(B t x) + ↑(C' t x) * Complex.I ∉ E ∩ O e' :=
    (ae_ball_iff hT).2 fun e' he' => ae_all_iff.2 fun i => ae_all_iff.2 fun q =>
      h5 _ _ (hD e' (hTE he') i) z e B C' hP hB hC hBC _
  filter_upwards [h1, hB.cont, hC.cont, hB.eval_zero_ae_eq_zero, hC.eval_zero_ae_eq_zero] with x x1 x2 x3 x4 x5
  intro p t hs ht
  set P : ℝ≥0 → ℂ := fun t => z + ↑(B t x) + ↑(C' t x) * Complex.I with hPd
  have hPc : Continuous P := by fun_prop
  obtain ⟨e₁, he₁, hpt⟩ := ht
  have he₁' : e₁ = P t := OnePoint.coe_injective hpt
  subst he₁'
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    have h6 : P 0 = z := by simp [hPd, x4, x5]
    rw [h6] at he₁
    exact disjoint_left.1 hU hz (hE _ he₁)
  obtain ⟨e', he', hin⟩ := mem_iUnion₂.1 (hcov he₁)
  have h7 : ∀ᶠ s in 𝓝 t, P s ∈ interior (O e') := hPc.continuousAt.eventually (isOpen_interior.mem_nhds hin)
  obtain ⟨l, hl, h8⟩ := exists_Ioc_subset_of_mem_nhds h7 ⟨0, ht0⟩
  obtain ⟨q, -, hq1, hq2⟩ := NNReal.lt_iff_exists_rat_btwn l t |>.1 hl
  obtain ⟨i, hi⟩ := hM e' (hTE he') (P '' Ico (q : ℝ).toNNReal t) (by
      rintro _ ⟨s, hs', rfl⟩
      exact interior_subset (h8 ⟨hq1.trans_le hs'.1, hs'.2.le⟩))
    (isPreconnected_Ico.image _ hPc.continuousOn) (by
      rw [disjoint_left]
      rintro _ ⟨s, hs', rfl⟩ h9
      exact disjoint_left.1 hU (hs s hs'.2) h9)
  exact x1 e' he' i q t hq2 (fun s hs' => hi ⟨s, hs', rfl⟩) ⟨he₁, interior_subset hin⟩

theorem nullOff_of (h4 : AnalyticStep) (h5 : BrownStep) {C : Curve} (hE : ∀ e ∈ E, pt e ∈ C.trace)
    (h : ∀ e ∈ E, NullAt C.finiteTrace E e) : C.nullOff (pt '' E) :=
  ⟨fun _ _ h1 h2 => chart_null h4 h h1 h2, fun _ _ h2 => brown_null h5 hE h h2⟩

end IGBlueprint.Lib.N61_4Fin
