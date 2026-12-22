import IGBlueprint.Lib.N35_3FinChdLch
import IGBlueprint.Lib.N35_3FinZer
import IGBlueprint.Lib.N35_3FinDetOrd
import IGBlueprint.Lib.N62_5FinAsm

/-!
# Node 35.3: the chordal branch and a radial branch agree at the launch

`field35`: the opening and the word read one local field. `cut_segment35`: almost surely the first piece of the radial
branch, in the chart of the opening, is the segment of the chordal branch. `chordLaunch35` follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

variable {K : ℝ} {w : Word} {v : ℂ} {e R x : ℝ}

theorem disk_chart_out35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) {y : ℂ} (hy : y ∈ H) :
    localCoord (diskToHalf v) ((opn35 K w v e R x).f y) = outChart e y := by
  have h1 := outChart_mem he.ne' hy
  rw [chart_out35 hv he hz hy, localCoord_disk (halfChart_mem hv h1), disk_half hv h1]

/-- **The two local fields are equal.** -/
theorem field35 (hw : w.ordered) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H) (he : 0 < e)
    (ho : (opn35 K w v e R x).valid) (h : HField) :
    (opn35 K w v e R x).localField K 0 (w.diskConstant K v) (diskTargetField K v h) =
      (lch35 w e).localField (N6_3Nest.semiNest R) K h := by
  have hg := geo_of_valid ho
  set o := opn35 K w v e R x with hoe
  have hz : 0 < o.z.im := hg.z_pos
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hin : ∀ z ∈ points dWin, z ∈ D := fun z hz => hD ▸ hz
  have hsub : points (hCap (2 * R)) ⊆ QuantumZipper.H := fun y hy => (mem_hCap.1 hy).1
  have hdiff : ∀ z ∈ D, DifferentiableAt ℂ (localCoord (diskToHalf v)) z := fun z hz =>
    (hasDerivAt_disk hz).differentiableAt.congr_of_eventuallyEq (local_disk hz)
  have harg : ContinuousOn (fun z : ℂ => (1-z).arg) (points dWin) := fun z hz => by
    have h := (N21_3.harmonicAt_arg_one_sub (norm_one (α := ℂ)) (z := z) (hin z hz)).1.continuousAt
    simp only [mul_one] at h
    exact h.continuousWithinAt
  have hc := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dWin) (W := hCap (2 * R))
    (f := localCoord (diskToHalf v)) (g := o.f)
    (a := fun z => -chi K*(π/2 - 2*(1-z).arg))
    (b := fun z => o.correction K 0 z - o.calibration K 0 (w.diskConstant K v))
    (fun z hz => (hdiff z (hin z hz)).differentiableWithinAt)
    (fun a ha b hb h => by
      rw [localCoord_disk (hin a ha), localCoord_disk (hin b hb)] at h
      rw [← half_disk hv (hin a ha), h, half_disk hv (hin b hb)])
    (fun z hz => by rw [localCoord_disk (hin z hz)]; exact diskChart_mem hv (hin z hz))
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul harg)))
    ((fbij hz).1.mono hsub) ((fbij hz).2.injOn.mono hsub)
    (by rw [hD]; exact fun y hy => f_mem_D hz (hsub hy)) (N35_3Zer.corr_cont ho hs _) h
  refine hc.trans (N8_2Arc.pullAdd_congr (fun y hy => ?_) (fun y hy => ?_) h)
  · have hy' : y ∈ H := hsub hy
    show localCoord (diskToHalf v) (o.f y) = localCoord (targetMap e) y
    rw [disk_chart_out35 hv he hz hy']
    show _ = value (targetMap e (pt y))
    rw [targetMap_coe35 (add_ne hy'), ← outChart_eq (add_ne hy')]
    rfl
  · have hy' : y ∈ H := hsub hy
    have hfy : o.f y ∈ D := f_mem_D hz hy'
    have e1 := N35_3Zer.corr_eq ho hs (w.diskConstant K v) hy
    have e2 := mean_disk hw hK hv hfy
    have e3 : diskChart v (o.f y) = outChart e y := by
      rw [← localCoord_disk hfy]; exact disk_chart_out35 hv he hz hy'
    have e4 := mean35 hw hK hs hv he hg hy'
    rw [e3] at e2
    show -chi K*(π/2 - 2*(1-o.f y).arg) + (o.correction K 0 y - o.calibration K 0 (w.diskConstant K v)) =
      -chi K*targetArgument e y
    rw [e1, e4]
    change w.mean K (outChart e y) + _ = o.a.harmonic K (w.diskConstant K v) (o.f y) at e2
    linarith

/-- **The first piece of the radial branch is the segment of the chordal branch.** -/
theorem cut_segment35 (hw : w.legal) (hK4 : 4 < K) (hv : v ∈ H) (hiv : interiorGraph K w v)
    (hR : 0 < R) (he : 3*R < e) (hem : e ∉ w.marks) (ho : (opn35 K w v e R x).valid) :
    ∀ᵐ h ∂w.field K, (opn35 K w v e R x).cut (radialTarget K w v h) =
      (lch35 w e).segment (N6_3Nest.semiNest R) (graphPath K w h) := by
  have hs := hiv.2.2.1
  have hK : 0 < K := by linarith
  have he0 : 0 < e := by linarith
  obtain ⟨G, h1, h2⟩ := common_read35 hw hK hs hv hR he hem ho
  have ht : -2 < (opn35 K w v e R x).a.total := by
    show -2 < (w.circular K v).total
    rw [hiv.2.1]; linarith
  have h3 := N35_3Zer.radial_reads hK ho ht (w.diskConstant K v) h1
  have hlaw := hiv.2.2.2.2.1
  change ∀ᵐ x ∂diskK K 0 (w.diskConstant K v) (w.circular K v), _ at h3
  rw [← hlaw.2] at h3
  have h4 := ae_of_ae_map hlaw.1 h3
  have hG := N5_4.fieldGraph_graphPath hK hw.1
  rw [N62_5Fin.paired_eq hK hw hG] at h2
  have h5 := ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable h2
  filter_upwards [h4, h5] with h h6 h7
  rw [← h6, ← h7]
  exact congrArg G (field35 hw.1 hK hs hv he0 ho h)

theorem halfChart_back35 (hv : v ∈ H) {z : ℂ} (hz : z ≠ star v) :
    diskToHalf v (pt (halfChart v z)) = pt z := by
  have h1 : z - star v ≠ 0 := sub_ne_zero.2 hz
  have h2 := sub_conj_ne hv
  have h3 : halfChart v z ≠ 1 := fun h => by
    unfold halfChart at h
    rw [div_eq_one_iff_eq h1] at h
    exact h2 (by linear_combination -h)
  change (if halfChart v z = 1 then pole else pt ((v-halfChart v z*star v)/(1-halfChart v z))) = _
  rw [if_neg h3]
  congr 1
  rw [div_eq_iff (sub_ne_zero.2 h3.symm)]
  unfold halfChart
  field_simp
  ring

/-- The chart of the opening, followed by the chart of the word, at a point of the closed half-plane. -/
theorem target_inv35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) {y : ℂ} (hy : 0 ≤ y.im)
    (hye : (e:ℂ) + y ≠ 0) :
    diskToHalf v (pt ((opn35 K w v e R x).f y)) = pt (e*y/(e+y)) := by
  rw [chart35 hv he hz hy hye]
  refine halfChart_back35 hv fun h => ?_
  have h0 : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
  have h2 := ofReal_sub_star_ne35 hv e
  have h3 : y = star (pt35 e v) := by
    rw [star_pt35, ← h]
    rw [← h] at h2
    rw [eq_div_iff h2]
    field_simp
    ring
  have h4 : (star (pt35 e v)).im = -(pt35 e v).im := rfl
  rw [h3, h4] at hy
  linarith

/-- The first piece of the radial branch, seen from the chart of the word. -/
theorem cut_target35 (hv : v ∈ H) (he : 3*R < e) (hg : Geo (opn35 K w v e R x)) {r : Radial}
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) (h : Reg (opn35 K w v e R x) r) :
    ((opn35 K w v e R x).cut r).map (targetMap e) = radialCut35 r v ((opn35 K w v e R x).time r) := by
  set o := opn35 K w v e R x with hoe
  have hR : 0 < R := hg.R_pos
  have he0 : 0 < e := by linarith
  have hz : 0 < o.z.im := hg.z_pos
  have hle : ∀ t ∈ unitInterval, ((o.time r : ℝ)*t).toNNReal ≤ o.time r := fun t ht =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (o.time r).coe_nonneg ht.2)
  have ht := h.tips hg.z_big hg.R_pos le_rfl
  have hF : ContinuousOn (fun t : ℝ => pt (o.inv (r.tip ((o.time r : ℝ)*t).toNNReal))) unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn fun t hu => ?_
    have h1 : ContinuousAt (fun s => o.inv (radialTip r.W s)) ((o.time r : ℝ)*t).toNNReal := by
      unfold Opening.inv
      exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
        (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 (ht _ (hle t hu)).1)
    exact (ContinuousAt.comp (f := fun t : ℝ => ((o.time r : ℝ)*t).toNNReal) h1
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  rw [(radialCut_eq35 r hr v hv _).1]
  refine (N35_3Zer.map_ofFun_on hF isCompact_univ (fun _ _ => mem_univ _)
    (continuous_targetMap he0.ne').continuousOn).trans (N5_2.ofFun_congr fun t hu => ?_)
  obtain ⟨h1, h2⟩ := ht _ (hle t hu)
  have h3 := N35_3Zer.inv_im hz (N35_3Zer.norm_tip_le (h.gen _)) h1
  have h4 := f_inv hz h1
  show targetMap e (pt (o.inv (radialTip r.W _))) = diskToHalf v (pt (radialTip r.W _))
  have hye : (e:ℂ) + o.inv (radialTip r.W ((o.time r : ℝ)*t).toNNReal) ≠ 0 := fun h0 => by
    rw [show o.inv (radialTip r.W ((o.time r : ℝ)*t).toNNReal) = -(e:ℂ) by linear_combination h0, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg he0.le] at h2
    have : e ≤ R := h2
    linarith
  rw [targetMap_coe35 hye]
  conv_rhs => rw [← h4]
  exact (target_inv35 hv he0 hz h3 hye).symm

/-- A cut inside the small half disc is before the exit. -/
theorem time_ge35 (hv : v ∈ H) (he : 3*R < e) (hg : Geo (opn35 K w v e R x)) {r : Radial}
    (h : Reg (opn35 K w v e R x) r) {q : ℝ≥0}
    (hq : ∀ s ≤ q, ∃ ζ : ℂ, diskToHalf v (pt (r.tip s)) = pt ζ ∧ ‖ζ‖ ≤ R/2) :
    q ≤ (opn35 K w v e R x).time r := by
  set o := opn35 K w v e R x with hoe
  by_contra hc
  have hR : 0 < R := hg.R_pos
  have he0 : 0 < e := by linarith
  have hz : 0 < o.z.im := hg.z_pos
  obtain ⟨ζ, h1, h2⟩ := hq (o.time r) (le_of_lt (not_le.1 hc))
  obtain ⟨-, -, h3, h4⟩ := h.exit_spec hg.z_big hg.R_pos
  have h5 := h4 _ le_rfl
  have h6 := N35_3Zer.inv_im hz (N35_3Zer.norm_tip_le (h.gen _)) h5
  have h7 := f_inv hz h5
  set y := o.inv (radialTip r.W (o.time r)) with hy
  have h3' : ‖y‖ = R := h3
  have h8 : ‖(e:ℂ) + y‖ ≤ e + R := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg he0.le, h3']
  have hye : (e:ℂ) + y ≠ 0 := fun h0 => by
    rw [show y = -(e:ℂ) by linear_combination h0, norm_neg, Complex.norm_real, Real.norm_of_nonneg he0.le] at h3'
    linarith
  have h9 := target_inv35 (K := K) (w := w) (R := R) (x := x) hv he0 hz h6 hye
  change diskToHalf v (pt (o.f y)) = _ at h9
  rw [h7] at h9
  have h10 : ζ = e*y/(e+y) := OnePoint.coe_injective (h1.symm.trans h9)
  rw [h10, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg he0.le, h3',
    div_le_iff₀ (norm_pos_iff.2 hye)] at h2
  nlinarith [mul_le_mul_of_nonneg_left h8 (half_pos hR).le]

theorem first_mem35 (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hb : ∀ t ∈ insert (1:ℝ) {t ∈ unitInterval | c.run t ∈ A}, t ∈ unitInterval := by
    rintro t (rfl | ht)
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ht.1
  exact ⟨le_csInf ⟨1, mem_insert _ _⟩ fun t ht => (hb t ht).1,
    csInf_le ⟨0, fun t ht => (hb t ht).1⟩ (mem_insert _ _)⟩

/-- **The chordal branch and the branch to `v` agree at the launch.** -/
theorem chordLaunch35 : ChordLaunch35 := by
  intro K w hK hw v hv hiv e R hR he hem hz
  have hK0 : 0 < K := by linarith
  have he0 : 0 < e := by linarith
  have hl : w.legal := hw.1
  obtain ⟨x, hx, hxm⟩ := (Ioo_infinite (show 3*R/2 < 2*R by linarith)).exists_notMem_finite
    (N35_3Zer.finite_marks (opn35 K w v e R 0).word)
  have ho : (opn35 K w v e R x).valid :=
    ⟨hiv.1, hR, hz, marks_ne_pole35 hv he0 hem, by
      show |x| ∈ Ioo (3*R/2) (2*R)
      rwa [abs_of_pos (by linarith [hx.1])], hxm⟩
  have hg := geo_of_valid ho
  have hG := N5_4.fieldGraph_graphPath hK0 hl.1
  have hgeo := N37_3.ae_paired_geom hK0 hl.1
  rw [N62_5Fin.paired_eq hK0 hl hG] at hgeo
  filter_upwards [cut_segment35 hl hK hv hiv hR he hem ho, driver35 K w hK v hv hiv, hiv.2.2.2.2.2,
    ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable hgeo] with h h1 h2 h3 h4 r q hq
  have hreg : Reg (opn35 K w v e R x) r := ⟨h3.2.1, h3.1, h2.1, h2.2⟩
  have h5 := cut_target35 hv he hg h3 hreg
  change (opn35 K w v e R x).cut r = _ at h1
  rw [h1] at h5
  have h6 := (N6_4.launch_restore (N6_3Nest.semiNest_valid hR)
    (launch_valid35 (N5_2.ready_of_legal hl) hR he) h4.1 h4.2).symm.trans h5
  obtain ⟨a, h7⟩ := radialCut_part35 h3 hv (time_ge35 hv he hg hreg hq)
  have hs := first_mem35 (graphPath K w h)
    ((lch35 w e).embed '' (N6_3Nest.semiNest R).inner.edge.trace)
  obtain ⟨s0, hs0, h8⟩ := part_part35 (graphPath K w h) hs a
  refine ⟨s0, ⟨hs0.1, hs0.2.trans hs.2⟩, h8.trans ?_⟩
  exact (congrArg (fun c : Curve => c.part 0 a) h6).trans h7

end IGBlueprint.Lib.N35_3
