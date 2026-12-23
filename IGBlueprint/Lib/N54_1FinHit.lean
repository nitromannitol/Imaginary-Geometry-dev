import IGBlueprint.Lib.N54_1FinDefs
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N14_1LocalCalibration
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N61_1W
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N3_2FreeLaw

/-!
# Node 54.1: the added chord through a conformal half-disc map

`exists_launch`: a conformal map of a half-disc which keeps the two rays is a launch on a small nest.
`localHit`: step 1, from the comparison of launches of node 4.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3Nest

theorem halfDisk_mono {r r' : ℝ} (h : r ≤ r') : halfDisk r ⊆ halfDisk r' := fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

theorem cdisk_sub {r r' : ℝ} (h0 : 0 < r) (h : r ≤ r') : cdisk r ⊆ closure (halfDisk r') :=
  (cdisk_sub_closure h0).trans (closure_mono (halfDisk_mono h))

theorem real_mem_cdisk {r x : ℝ} : (x : ℂ) ∈ cdisk r ↔ |x| ≤ r := by
  constructor
  · intro h; have := h.2; rwa [Complex.norm_real, Real.norm_eq_abs] at this
  · intro h; exact ⟨by rw [Complex.ofReal_im], by rwa [Complex.norm_real, Real.norm_eq_abs]⟩

theorem points_hCap (r : ℝ) : points (hCap r) = halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq

theorem side_of {x : ℝ} (h : x ≠ 0) : ∃ i : Side, x ∈ i.ray := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
  · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩

theorem left_ray {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by
  show 0 < (-1 : ℝ) * x ↔ _
  constructor <;> intro h <;> linarith

theorem right_ray {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by
  show 0 < (1 : ℝ) * x ↔ _
  constructor <;> intro h <;> linarith

variable {R : ℝ} {ζ : ℂ → ℂ}

/-- **The launch of a half-disc map.** -/
theorem exists_launch {k l r₀ : ℝ} (hl : -2 < l) (hr₀ : -2 < r₀) (hR : 0 < R) (hc : ContinuousOn ζ (closure (halfDisk R)))
    (hi : InjOn ζ (closure (halfDisk R))) (hd : DifferentiableOn ℂ ζ (halfDisk R)) (hm : MapsTo ζ (halfDisk R) H)
    (h0 : ζ 0 = 0) (hs : ∀ i : Side, ∀ x ∈ i.ray, |x| < R → ∃ y ∈ i.ray, ζ x = (y : ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ρ ≤ η ∧ 3 * ρ < R ∧ ∃ a, (⟨.adjacent l r₀, atInfinity ζ, a⟩ : Launch).valid (semiNest ρ) ∧
      (N37_3.idLaunch (.adjacent l r₀)).matchesOn (semiNest ρ) k ⟨.adjacent l r₀, atInfinity ζ, a⟩ := by
  have hreal : ∀ x : ℝ, |x| < R → ζ x = ((ζ x).re : ℂ) := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0, Complex.ofReal_zero, h0]; simp
    · obtain ⟨i, h1⟩ := side_of hx0
      obtain ⟨y, -, h2⟩ := hs i x h1 hx
      rw [h2, Complex.ofReal_re]
  have hsub : QuantumZipper.Hbar ∩ ball (0 : ℂ) R ⊆ closure (halfDisk R) := fun z hz =>
    cdisk_sub hR le_rfl ⟨hz.1, (mem_ball_zero_iff.1 hz.2).le⟩
  obtain ⟨δ, hδ, hδR, a, ha, hat⟩ := N14_1.exists_calibrated_halfDisk hR hd hm (hc.mono hsub) (hi.mono hsub)
    fun z hz hz' => by
      have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [hz', Complex.ofReal_im])
      rw [h1, hreal z.re (by rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h1]; exact mem_ball_zero_iff.1 hz), Complex.ofReal_im]
  refine ⟨min η (δ / 4), lt_min hη (by linarith), min_le_left _ _, by linarith [min_le_right η (δ / 4)], a, ?_⟩
  set ρ := min η (δ / 4) with hρ'
  have hρ : 0 < ρ := lt_min hη (by linarith)
  have h3δ : 3 * ρ < δ := by linarith [min_le_right η (δ / 4)]
  have h3 : 0 < 3 * ρ := by linarith
  have hC : closure (onSphere (semiNest ρ).outer.inside) = pt '' cdisk (3 * ρ) :=
    (congrArg closure (onSphere_hCap _)).trans (closure_semi h3)
  have hU : onSphere (semiNest ρ).outer.inside = pt '' halfDisk (3 * ρ) := onSphere_hCap _
  have hP : points (semiNest ρ).outer.inside = halfDisk (3 * ρ) := points_hCap _
  have hcs : cdisk (3 * ρ) ⊆ closure (halfDisk R) := cdisk_sub h3 (by linarith)
  have hflat : ∀ x ∈ Icc (-(3 * ρ)) (3 * ρ), |x| < R := fun x hx => (abs_le.2 hx).trans_lt (by linarith)
  have hmono : StrictMonoOn (fun x : ℝ => (ζ x).re) (Icc (-(3 * ρ)) (3 * ρ)) := by
    have h1 : ContinuousOn (fun x : ℝ => (ζ x).re) (Icc (-(3 * ρ)) (3 * ρ)) :=
      Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
        fun x hx => hcs (real_mem_cdisk.2 (abs_le.2 hx)))
    have h2 : InjOn (fun x : ℝ => (ζ x).re) (Icc (-(3 * ρ)) (3 * ρ)) := fun x hx y hy he =>
      Complex.ofReal_injective (hi (hcs (real_mem_cdisk.2 (abs_le.2 hx))) (hcs (real_mem_cdisk.2 (abs_le.2 hy)))
        (by rw [hreal x (hflat x hx), hreal y (hflat y hy)]; exact congrArg _ he))
    refine (h1.strictMonoOn_of_injOn_Icc' (by linarith) h2).resolve_right fun hanti => ?_
    have m0 : (0 : ℝ) ∈ Icc (-(3 * ρ)) (3 * ρ) := ⟨by linarith, h3.le⟩
    have m1 : 3 * ρ ∈ Icc (-(3 * ρ)) (3 * ρ) := ⟨by linarith, le_rfl⟩
    have h4 := hanti m0 m1 h3
    obtain ⟨y, hy, h5⟩ := hs .right (3 * ρ) (right_ray.2 h3) (hflat _ m1)
    simp only [h5, Complex.ofReal_zero, h0, Complex.zero_re, Complex.ofReal_re] at h4
    exact absurd (right_ray.1 hy) (not_lt.2 h4.le)
  have hsign : ∀ x ∈ Ioo (-(3 * ρ)) (3 * ρ), (x < 0 ↔ (ζ x).re < 0) ∧ (x = 0 ↔ (ζ x).re = 0) := fun x hx => by
    have m0 : (0 : ℝ) ∈ Icc (-(3 * ρ)) (3 * ρ) := ⟨by linarith, h3.le⟩
    have hx' : x ∈ Icc (-(3 * ρ)) (3 * ρ) := Ioo_subset_Icc_self hx
    have e0 : (ζ ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h0, Complex.zero_re]
    have h1 := hmono.lt_iff_lt hx' m0
    have h2 := hmono.injOn.eq_iff hx' m0
    simp only [e0] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨⟨N15_7Fin.ready_adj hl hr₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmono, fun x hx => ?_⟩,
    matches_adjacent rfl hsign fun x hx => ?_⟩
  · show pt (ζ 0) = pt 0
    rw [h0]
  · rw [hC]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousWithinAt (pt ∘ ζ) (cdisk (3 * ρ)) z :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt ((hc.mono hcs) z hz)
    have h2 : map pt (𝓝[cdisk (3 * ρ)] z) = 𝓝[pt '' cdisk (3 * ρ)] (pt z) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).toIsEmbedding.map_nhdsWithin_eq _ _
    show Tendsto _ _ _
    rw [← h2, tendsto_map'_iff]
    exact h1
  · rw [hC]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact congrArg pt (hi (hcs hz) (hcs hw) (OnePoint.coe_injective he))
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨ζ z, hm (halfDisk_mono (by linarith) hz), rfl⟩
  · rw [hC]
    rintro ⟨_, ⟨z, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · rw [hP]
    exact hd.mono (halfDisk_mono (by linarith))
  · rw [hP]
    exact ⟨ha.1.mono (halfDisk_mono h3δ.le), fun z hz => ha.2 z (halfDisk_mono h3δ.le hz)⟩
  · show pt (ζ x) = pt (((ζ x).re : ℝ) : ℂ)
    exact congrArg pt (hreal x (hflat x hx))
  · have hx' : x ∈ Ioo (-(3 * ρ)) (3 * ρ) := hx
    rw [hP]
    exact (hat x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).mono_left (nhdsWithin_mono _ (halfDisk_mono h3δ.le))


theorem select_gt {u : ℝ} (h0 : 0 < u) (h2 : u < 2) (e : Side) :
    -2 < e.select (-u) (u - 2) ∧ -2 < e.select (u - 2) (-u) := by
  cases e
  · exact ⟨show -2 < -u by linarith, show -2 < u - 2 by linarith⟩
  · exact ⟨show -2 < u - 2 by linarith, show -2 < -u by linarith⟩

theorem lam_pos {k : ℝ} (hk : flowing k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

theorem trace_map_on {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) : (c.map f).trace = f '' c.trace := by
  have hF : ContinuousOn (f ∘ c.run) unitInterval :=
    hf.comp (N1_2.continuousOn_run c) fun t ht => ⟨t, ht, rfl⟩
  rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl, N5_2.trace_ofFun hF, image_comp]
  rfl

/-- **Step 1.** -/
theorem localHit {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hu : b / lam k < 2) : LocalHit k b := by
  intro e R ζ hR hc hi hd hm h0 hs E hE hE0 hD r hr
  obtain ⟨hl, hr₀⟩ := select_gt (div_pos hb (lam_pos hk)) hu e
  unfold Dense0 at hD
  unfold added at hD ⊢
  set l := e.select (-(b / lam k)) (b / lam k - 2)
  set r₀ := e.select (b / lam k - 2) (-(b / lam k))
  have hw : (Word.adjacent l r₀).ready := N15_7Fin.ready_adj hl hr₀
  obtain ⟨ρ, hρ, hρr, h3, a, hB, hM⟩ := exists_launch (k := k) hl hr₀ hR hc hi hd hm h0 hs (half_pos hr.1)
  set N := semiNest ρ
  have hN : N.valid := semiNest_valid hρ
  set A := N37_3.idLaunch (.adjacent l r₀)
  have hA : A.valid N := N37_3.idLaunch_valid hN hw
  set B : Launch := ⟨.adjacent l r₀, atInfinity ζ, a⟩
  obtain ⟨hEq, -⟩ := (N4_1Final.n4_1 k hk.1).1 N A B hN hA hB hM
  have hcR : ∀ {s : ℝ}, 0 < s → s ≤ R → cdisk s ⊆ closure (halfDisk R) := fun h1 h2 => cdisk_sub h1 h2
  have hreal : ∀ x : ℝ, |x| < R → ζ x = ((ζ x).re : ℂ) := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0, Complex.ofReal_zero, h0]; simp
    · obtain ⟨i, h1⟩ := side_of hx0
      obtain ⟨y, -, h2⟩ := hs i x h1 hx
      rw [h2, Complex.ofReal_re]
  have hin : closure (onSphere N.inner.inside) = pt '' cdisk ρ :=
    (congrArg closure (onSphere_hCap _)).trans (closure_semi hρ)
  have hcr : ContinuousOn (fun x : ℝ => ζ x) (Icc (-(ρ / 2)) (ρ / 2)) :=
    hc.comp Complex.continuous_ofReal.continuousOn fun x hx =>
      hcR (half_pos hρ) (by linarith) (real_mem_cdisk.2 (abs_le.2 hx))
  -- the compact sets seen through the map
  set K : ℕ → Set ℝ := fun n => {x | x ∈ Icc (-(ρ / 2)) (ρ / 2) ∧ ζ x ∈ Complex.ofReal '' E n}
  have hK : ∀ n, IsCompact (K n) := fun n => by
    have h1 : IsClosed (Complex.ofReal '' E n) := ((hE n).image Complex.continuous_ofReal).isClosed
    exact isCompact_Icc.of_isClosed_subset (hcr.preimage_isClosed_of_isClosed isClosed_Icc h1) fun x hx => hx.1
  set V : ℕ → Set (Curve × Fld N.middle.inside) := fun n => {p | (p.1.trace ∩ realPt '' K n).Nonempty}
  have hV : ∀ n, MeasurableSet (V n) := fun n =>
    (N43_3Fin.Cho.measurableSet_meets ((hK n).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed).preimage
      measurable_fst
  have hfst : (paired k (.adjacent l r₀)).map Prod.fst = chordal k (.adjacent l r₀) := N15_6.paired_fst hk.1 hw.1
  have hgeo := N37_3.ae_paired_geom hk.1 hw.1
  have mA := N4_1.experiment_aemeasurable hN hA hk.1
  have mB := N4_1.experiment_aemeasurable hN hB hk.1
  -- radii
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, (∀ z ∈ (arc ρ).trace, ∀ w, z = pt w → ε ≤ ‖ζ w‖) ∧
      ∀ y : ℝ, |y| < ε → ∃ x ∈ Icc (-(ρ / 2)) (ρ / 2), ζ x = (y : ℂ) := by
    set S : Set ℂ := {z | z ∈ cdisk ρ ∧ ‖z‖ = ρ}
    have hS : IsCompact S := (isCompact_cdisk ρ).inter_right (isClosed_eq continuous_norm continuous_const)
    have hSn : S.Nonempty := ⟨(ρ : ℂ), real_mem_cdisk.2 (by rw [abs_of_pos hρ]), by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]⟩
    obtain ⟨z₀, hz₀, hz₁⟩ := hS.exists_isMinOn hSn ((hc.mono fun z hz => hcR hρ (by linarith) hz.1).norm)
    have m0 : (0 : ℂ) ∈ closure (halfDisk R) := hcR hR le_rfl ⟨le_rfl, by rw [norm_zero]; exact hR.le⟩
    have p0 : 0 < ‖ζ z₀‖ := norm_pos_iff.2 fun h1 => by
      have h2 := hi (hcR hρ (by linarith) hz₀.1) m0 (h1.trans h0.symm)
      have h3 := hz₀.2
      rw [h2, norm_zero] at h3
      exact hρ.ne h3
    have q1 : |ρ / 2| < R := by rw [abs_of_pos (half_pos hρ)]; linarith
    obtain ⟨y₁, hy₁, e₁⟩ := hs .right (ρ / 2) (right_ray.2 (half_pos hρ)) q1
    obtain ⟨y₂, hy₂, e₂⟩ := hs .left (-(ρ / 2)) (left_ray.2 (by linarith)) (by rwa [abs_neg])
    have hy₁ := right_ray.1 hy₁
    have hy₂ := left_ray.1 hy₂
    refine ⟨min ‖ζ z₀‖ (min y₁ (-y₂)), lt_min p0 (lt_min hy₁ (by linarith)), ?_, fun y hy => ?_⟩
    · rintro _ hz w rfl
      obtain ⟨s, hs', h1⟩ := mem_arc_trace hz
      have h2 : w = arcF ρ s := OnePoint.coe_injective h1
      refine (min_le_left _ _).trans (hz₁ ⟨⟨?_, ?_⟩, ?_⟩)
      · rw [h2]; exact arcF_im_nonneg hρ.le hs'
      · rw [h2, norm_arcF hρ.le]
      · rw [h2, norm_arcF hρ.le]
    · have h4 := abs_lt.1 (lt_of_lt_of_le hy (min_le_right _ _))
      have h5 : ContinuousOn (fun x : ℝ => (ζ x).re) (Icc (-(ρ / 2)) (ρ / 2)) := Complex.continuous_re.comp_continuousOn hcr
      obtain ⟨x, hx, h6⟩ := intermediate_value_Icc (by linarith) h5 (show y ∈ Icc _ _ from by
        rw [e₁, e₂, Complex.ofReal_re, Complex.ofReal_re]
        exact ⟨by linarith [min_le_right y₁ (-y₂)], by linarith [min_le_left y₁ (-y₂)]⟩)
      exact ⟨x, hx, by rw [hreal x ((abs_le.2 hx).trans_lt (by linarith)), show (ζ x).re = y from h6]⟩
  -- the transformed chord hits
  have hBae : ∀ᵐ x ∂paired k (.adjacent l r₀), ∃ n, (B.segment N x.1, B.localField N k x.2) ∈ V n := by
    have hD' : ∀ᵐ x ∂paired k (.adjacent l r₀), ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) 1, (x.1.part 0 t).trace ⊆ pt '' ball 0 ε ∧
        ∃ y ∈ ⋃ n, E n, x.1.run t = realPt y := by
      have h1 := hD
      rw [show adjLaw k l r₀ = chordal k (.adjacent l r₀) from rfl, ← hfst] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    filter_upwards [hD', hgeo] with x h1 h2
    obtain ⟨t, ht, h3', y, hy, h4⟩ := h1 ε hε
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    rw [N15_1.trace_part _ le_rfl ht.1.le ht.2.le] at h3'
    have hyε : |y| < ε := by
      obtain ⟨z, hz, h5⟩ := h3' ⟨t, ⟨ht.1.le, le_rfl⟩, h4⟩
      have h6 : z = (y : ℂ) := OnePoint.coe_injective h5
      rwa [h6, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    obtain ⟨u, hu', h5⟩ := hε2 y hyε
    refine ⟨n, realPt u, ?_, u, ⟨hu', y, hn, h5.symm⟩, rfl⟩
    have hsub := N4_1.segment_trace_subset hN hB h2.1 h2.2
    have hcont := N4_1.continuousOn_inverseOn hN hB
    show realPt u ∈ ((x.1.through (B.embed '' N.inner.edge.trace)).map
      (InverseOn B.embed (closure (onSphere N.outer.inside)))).trace
    rw [trace_map_on (hcont.mono hsub)]
    refine ⟨realPt y, ?_, ?_⟩
    · rw [N6_3Fin.trace_through]
      refine ⟨t, ⟨ht.1.le, N61_1.le_firstTime_of ht.2.le fun v hv hvt h6 => ?_⟩, h4⟩
      obtain ⟨w, hw', h7⟩ := h6
      obtain ⟨z, hz, h8⟩ := h3' ⟨v, ⟨hv.1, hvt.le⟩, rfl⟩
      obtain ⟨s, -, rfl⟩ := mem_arc_trace hw'
      have h9 := hε1 _ hw' _ rfl
      have h10 : z = ζ (arcF ρ s) := OnePoint.coe_injective (h8.trans h7.symm)
      rw [← h10] at h9
      exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 h9)
    · have h6 : B.embed (realPt u) = realPt y := congrArg pt h5
      have h7 : realPt u ∈ closure (onSphere N.outer.inside) := N4_1.closure_inner_subset hN
        (N4_1.realPt_mem_closure hN.1 ⟨by show -ρ ≤ u; linarith [hu'.1], by show u ≤ ρ; linarith [hu'.2]⟩)
      have h8 : ∃ z, z ∈ closure (onSphere N.outer.inside) ∧ B.embed z = realPt y := ⟨_, h7, h6⟩
      have h9 := Classical.epsilon_spec h8
      exact hB.2.2.2.1 h9.1 h7 (h9.2.trans h6.symm)
  -- the comparison
  have hprob : IsProbabilityMeasure (paired k (.adjacent l r₀)) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  obtain ⟨n, hn⟩ : ∃ n, paired k (.adjacent l r₀) {x | (B.segment N x.1, B.localField N k x.2) ∈ V n} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := (measure_iUnion_null_iff.2 hcon)
    have h2 : ∀ᵐ x ∂paired k (.adjacent l r₀), False := by
      filter_upwards [hBae, measure_eq_zero_iff_ae_notMem.1 h1] with x ⟨n, h3⟩ h4
      exact h4 (mem_iUnion.2 ⟨n, h3⟩)
    exact absurd h2 (by simp [NeZero.ne])
  have hnA : paired k (.adjacent l r₀) {x | (A.segment N x.1, A.localField N k x.2) ∈ V n} ≠ 0 := by
    intro h1
    have h2 : A.experiment N k (V n) = 0 := by
      show (Measure.map _ _) _ = 0
      rw [Measure.map_apply_of_aemeasurable mA (hV n)]; exact h1
    have h3 : B.experiment N k (V n) = 0 := hEq.2 h2
    have h4 : (Measure.map (fun x : Curve × HField => (B.segment N x.1, B.localField N k x.2))
      (paired k (.adjacent l r₀))) (V n) = 0 := h3
    rw [Measure.map_apply_of_aemeasurable mB (hV n)] at h4
    exact hn h4
  refine ⟨n, pos_iff_ne_zero.2 fun h1 => hnA ?_⟩
  rw [show adjLaw k l r₀ = chordal k (.adjacent l r₀) from rfl, ← hfst] at h1
  have h2 := nonpos_iff_eq_zero.1 ((Measure.le_map_apply (f := Prod.fst) (μ := paired k (.adjacent l r₀))
    measurable_fst.aemeasurable _).trans h1.le)
  have hgood := N3_2.good_adjacent (k := k) ⟨hk.1, hk.2.le⟩ hl hr₀
  rw [show adjLaw k l r₀ = chordal k (.adjacent l r₀) from rfl, ← hfst] at hgood
  have h3 := ae_of_ae_map measurable_fst.aemeasurable hgood
  rw [measure_eq_zero_iff_ae_notMem] at h2 ⊢
  filter_upwards [h2, h3, hgeo] with x g1 g2 g3 g4
  refine g1 ?_
  obtain ⟨z, hz, u, hu', rfl⟩ := g4
  have hz : realPt u ∈ (A.segment N x.1).trace := hz
  rw [N37_3.segment_id hN _ g3.1 g3.2] at hz
  have hsub := N37_3.through_trace_subset hN.1 g3.1 g3.2
  rw [hin] at hsub
  rw [N6_3Fin.trace_through] at hz hsub
  obtain ⟨t, ht, h4⟩ := hz
  obtain ⟨y, hy, h5⟩ := hu'.2
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, h0] at h5
    have : y = 0 := by exact_mod_cast h5
    exact hE0 n (this ▸ hy)
  have ht1 : t ≤ 1 := ht.2.trans (N2_9.firstTime_le_one _ _)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h6 => ?_, lt_of_le_of_ne ht1 fun h6 => ?_⟩, ?_, u, ?_, h4, y, hy, h5.symm⟩
  · rw [← h6] at h4
    exact hu0 (by exact_mod_cast (OnePoint.coe_injective (h4.symm.trans g3.1) : ((u : ℝ) : ℂ) = 0))
  · rw [h6] at h4
    exact OnePoint.coe_ne_infty _ (h4.symm.trans g2.2.2.1)
  · rw [N15_1.trace_part _ le_rfl ht.1 ht1]
    refine ((image_mono (Icc_subset_Icc_right ht.2)).trans hsub).trans (image_mono fun z hz => ?_)
    exact mem_ball_zero_iff.2 (hz.2.trans_lt (by linarith [hr.1]))
  · exact (abs_le.2 hu'.1).trans (by linarith)

end IGBlueprint.Lib.N54_1Fin
