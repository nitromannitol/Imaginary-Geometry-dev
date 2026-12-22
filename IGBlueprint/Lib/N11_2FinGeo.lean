import IGBlueprint.Lib.N11_2FinGeoRay
import IGBlueprint.Lib.N59_2FinCurve

/-!
# Node 11.2, the step `Geo`: the geodesic from the tip stays away from the start

`arc_bound`: in the part of the half-disk of radius `L` seen from one bank, the harmonic measure of the other bank is at
most the harmonic measure of the half-circle. `geo`: at a point of the geodesic both banks have measure `1/2`, and the
half-circle has measure less than `1/2` in the disk of radius `L / 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

namespace IGBlueprint.Lib.N11_2FinGeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### The harmonic measure of the half-circle -/

/-- The quotient whose angle is the harmonic measure of the half-circle of radius `L`. -/
def quo (L : ℝ) (z : ℂ) : ℂ := (L + z) / (L - z)

/-- The harmonic measure of the half-circle, times `π / 2`. -/
def cir (L : ℝ) (z : ℂ) : ℝ := (quo L z).arg

variable {L : ℝ}

theorem den_pos {z : ℂ} (hz : 0 < z.im) : 0 < ‖(L : ℂ) - z‖ ^ 2 := by
  refine pow_pos (norm_pos_iff.2 fun e => ?_) 2
  have := congrArg Complex.im e
  simp at this; linarith

theorem quo_re {z : ℂ} : (quo L z).re = (L ^ 2 - ‖z‖ ^ 2) / ‖(L : ℂ) - z‖ ^ 2 := by
  rw [quo, Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, ← add_div]
  congr 1
  simp; ring

theorem quo_im {z : ℂ} : (quo L z).im = 2 * L * z.im / ‖(L : ℂ) - z‖ ^ 2 := by
  rw [quo, Complex.div_im, Complex.sq_norm, Complex.normSq_apply, ← sub_div]
  congr 1
  simp; ring

theorem quo_im_pos (hL : 0 < L) {z : ℂ} (hz : 0 < z.im) : 0 < (quo L z).im := by
  rw [quo_im]; exact div_pos (by positivity) (den_pos hz)

theorem cir_nonneg (hL : 0 < L) {z : ℂ} (hz : 0 < z.im) : 0 ≤ cir L z :=
  Complex.arg_nonneg_iff.2 (quo_im_pos hL hz).le

theorem quo_an {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (quo L) z := by
  unfold quo
  refine AnalyticAt.div (by fun_prop) (by fun_prop) fun e => ?_
  have := congrArg Complex.im e
  simp at this; linarith

theorem cir_cont (hL : 0 < L) {z : ℂ} (hz : 0 < z.im) : ContinuousAt (cir L) z :=
  (Complex.continuousAt_arg (Or.inr (quo_im_pos hL hz).ne')).comp (quo_an hz).continuousAt

theorem cir_rim (hL : 0 < L) {z : ℂ} (hz : 0 < z.im) (h : ‖z‖ = L) : cir L z = Real.pi / 2 := by
  refine Complex.arg_eq_pi_div_two_iff.2 ⟨?_, quo_im_pos hL hz⟩
  rw [quo_re, h, sub_self, zero_div]

theorem cir_small (hL : 0 < L) {z : ℂ} (hz : 0 < z.im) (h : ‖z‖ ≤ L / 4) : cir L z < Real.pi / 4 := by
  have h1 := den_pos (L := L) hz
  have h2 : z.im ≤ L / 4 := (Complex.im_le_norm z).trans h
  have h3 : ‖z‖ ^ 2 ≤ (L / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hlt : (quo L z).im < (quo L z).re := by
    rw [quo_re, quo_im]
    exact div_lt_div_of_pos_right (by nlinarith) h1
  have hre : 0 < (quo L z).re := (quo_im_pos hL hz).trans hlt
  have h4 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have h5 : cir L z = Real.arctan ((quo L z).im / (quo L z).re) := by
    rw [← Complex.tan_arg, Real.arctan_tan h4.1 h4.2]; rfl
  rw [h5, ← Real.arctan_one]
  exact Real.arctan_strictMono ((div_lt_one hre).2 hlt)

/-! ### The comparison -/

variable {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ}

theorem loc_cont (hs : Slit b h r) : ContinuousOn (localCoord h) {w | 0 ≤ w.im} := fun _ hw =>
  (ContinuousAt.comp_continuousWithinAt (g := value) (f := h ∘ pt) (N59_2Fin.continuousAt_value' (ne_pole hs hw))
    ((hs.chart.1.2 _ (mem_shut.2 hw)).comp OnePoint.continuous_coe.continuousWithinAt fun _ hv => mem_shut.2 hv))

theorem loc_up (sb : Stub b) (hs : Slit b h r) {w : ℂ} (hw : 0 < w.im) : 0 < (localCoord h w).im :=
  mem_half.1 (by rw [pt_loc hs hw.le]; exact (hs.fine sb).up (mem_half.2 hw))

/-- The part of the half-plane with values in the disk of radius `L`, which is not joined to `x₀`. -/
def zone (h : SphereMap) (c : Curve) (L x₀ : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ ‖localCoord h w‖ < L ∧ ¬ JoinedIn (off c) w x₀}

theorem off_near {c : Curve} {w : ℂ} (hw : w ∈ off c) : ∃ ε > 0, ball w ε ∩ {v | 0 ≤ v.im} ⊆ off c := by
  have h1 : IsOpen (pt ⁻¹' c.trace)ᶜ := ((Stub.closed c).preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 w hw.2
  exact ⟨ε, hε, fun v hv => ⟨hv.2, h2 hv.1⟩⟩

theorem convex_up : Convex ℝ {v : ℂ | 0 ≤ v.im} := convex_halfSpace_im_ge 0

/-- Near a point of the set `off c` all points are joined to it. -/
theorem join_near {c : Curve} {w : ℂ} (hw : w ∈ off c) :
    ∀ᶠ v in 𝓝 w, 0 ≤ v.im → JoinedIn (off c) v w := by
  obtain ⟨ε, hε, h1⟩ := off_near hw
  filter_upwards [ball_mem_nhds w hε] with v hv hv0
  exact JoinedIn.of_segment_subset
    ((((convex_ball w ε).inter convex_up).segment_subset ⟨hv, hv0⟩ ⟨mem_ball_self hε, hw.1⟩).trans h1)

theorem zone_open (hs : Slit b h r) {c : Curve}
    (hc : ∀ w : ℂ, 0 ≤ w.im → pt w ∈ c.trace → L ≤ ‖localCoord h w‖) {w : ℂ} (hw : 0 < w.im)
    (hwL : ‖localCoord h w‖ < L) :
    ∀ᶠ v in 𝓝 w, 0 < v.im ∧ ‖localCoord h v‖ < L ∧ JoinedIn (off c) v w := by
  have hF : ContinuousAt (localCoord h) w :=
    (loc_cont hs).continuousAt (mem_of_superset (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw))
      fun v (hv : 0 < v.im) => hv.le)
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw),
    hF.norm.eventually (gt_mem_nhds hwL),
    join_near (c := c) ⟨hw.le, fun h' => absurd (hc w hw.le h') (not_le.2 hwL)⟩] with v h1 h2 h3
  exact ⟨h1, h2, h3 h1.le⟩

/-- The part of the half-plane with values in a disk is bounded. -/
theorem zone_bdd (hs : Slit b h r) (L : ℝ) : ∃ R : ℝ, ∀ w : ℂ, 0 ≤ w.im → ‖localCoord h w‖ ≤ L → ‖w‖ ≤ R := by
  set K := closure half ∩ h ⁻¹' (pt '' closedBall (0 : ℂ) L) with hK
  have hKc : IsCompact K := isClosed_closure.isCompact.of_isClosed_subset
    (hs.chart.1.2.preimage_isClosed_of_isClosed isClosed_closure
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed) inter_subset_left
  have hp : pole ∉ K := by
    rintro ⟨-, z, -, e⟩
    rw [hs.chart.2.2] at e
    exact OnePoint.coe_ne_infty z e
  have hv : ContinuousOn value K := fun p hpK =>
    (N59_2Fin.continuousAt_value' fun e => hp (e ▸ hpK)).continuousWithinAt
  obtain ⟨R, hR⟩ := (hKc.image_of_continuousOn hv).isBounded.exists_norm_le
  exact ⟨R, fun w hw h1 => hR _ ⟨pt w, ⟨mem_shut.2 hw, _, mem_closedBall_zero_iff.2 h1, pt_loc hs hw⟩, rfl⟩⟩

/-- **The comparison with the half-circle.** -/
theorem arc_bound (sb : Stub b) (hs : Slit b h r) (hL : 0 < L) (hT : ‖value b.finish‖ = L) {c : Curve}
    (hck : c.trace ⊆ kor) (hc : ∀ w : ℂ, 0 ≤ w.im → pt w ∈ c.trace → L ≤ ‖localCoord h w‖) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {g : ℂ → ℝ} (hg : HarmonicOnNhd g {w | 0 < w.im}) (hg1 : ∀ w : ℂ, 0 < w.im → g w ≤ 1)
    (hg0 : ∀ x : ℝ, x * x₀ < 0 → Tendsto g (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 0)) :
    ∀ w ∈ zone h c L x₀, g w ≤ 2 / Real.pi * cir L (localCoord h w) := by
  have hπ := Real.pi_pos
  have hup : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hF := loc_cont hs
  have hFa : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ (localCoord h) w := fun w hw =>
    ((hs.fine sb).diff.analyticAt (N1_1.isOpen_H.mem_nhds hw))
  -- the real points off the origin are off the path
  have hreal : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ off c := fun x hx => by
    refine ⟨by simp, fun h' => ?_⟩
    rcases hck h' with h1 | h1 | h1
    · exact hx (by exact_mod_cast pt_injective h1)
    · exact OnePoint.coe_ne_infty _ h1
    · have := mem_half.1 h1; simp at this
  have hopen : IsOpen (zone h c L x₀) := isOpen_iff_mem_nhds.2 fun w hw => by
    filter_upwards [zone_open hs hc hw.1 hw.2.1] with v hv
    exact ⟨hv.1, hv.2.1, fun h' => hw.2.2 (hv.2.2.symm.trans h')⟩
  have hpos : ∀ w ∈ zone h c L x₀, 0 ≤ 2 / Real.pi * cir L (localCoord h w) := fun w hw =>
    mul_nonneg (by positivity) (cir_nonneg hL (loc_up sb hs hw.1))
  -- points near the rim
  have hrim : ∀ w : ℂ, 0 ≤ w.im → 0 < (localCoord h w).im → ‖localCoord h w‖ = L → ∀ ε > 0,
      ∀ᶠ y in 𝓝[zone h c L x₀] w, g y - 2 / Real.pi * cir L (localCoord h y) ≤ ε := by
    intro w hw h1 h2 ε hε
    have h3 : Tendsto (fun y => 2 / Real.pi * cir L (localCoord h y)) (𝓝[zone h c L x₀] w) (𝓝 1) := by
      have h4 := ((cir_cont hL h1).tendsto.comp ((hF w hw).mono_left
        (nhdsWithin_mono _ fun v (hv : v ∈ zone h c L x₀) => hv.1.le))).const_mul (2 / Real.pi)
      rw [cir_rim hL h1 h2, show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at h4
      exact h4
    filter_upwards [h3.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)), self_mem_nhdsWithin] with y hy hyU
    linarith [hg1 y hyU.1]
  have key := InteractingSLE.harmonic_le_zero_of_barrier (U := zone h c L x₀)
    (f := fun w => g w - 2 / Real.pi * cir L (localCoord h w)) (b := fun _ => 0) ∅ hopen ?_ ?_ ?_ ?_
    (fun _ _ => le_rfl) ?_
  · exact fun w hw => by linarith [key w hw]
  · intro w hw
    have h1 : AnalyticAt ℂ (fun w => quo L (localCoord h w)) w :=
      (quo_an (loc_up sb hs hw.1)).comp (hFa w hw.1)
    have h2 : HarmonicAt (fun w => cir L (localCoord h w)) w := by
      have := (h1.clog (Or.inr (quo_im_pos hL (loc_up sb hs hw.1)).ne')).harmonicAt_im
      simp only [Complex.log_im] at this
      exact this
    exact (hg w hw.1).sub (h2.const_smul (c := 2 / Real.pi))
  · refine ⟨1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    show g w - _ ≤ 1
    linarith [hg1 w hw.1, hpos w hw]
  · intro w hw _ ε hε
    have hwU : w ∉ zone h c L x₀ := by rw [hopen.frontier_eq] at hw; exact hw.2
    have hwc := frontier_subset_closure hw
    have hw0 : 0 ≤ w.im := closure_minimal (fun v (hv : v ∈ zone h c L x₀) => hv.1.le)
      (isClosed_le continuous_const Complex.continuous_im) hwc
    have : (𝓝[zone h c L x₀] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwc
    rcases hw0.eq_or_lt with h0 | h0
    · have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h0])
      set x := w.re with hx
      rw [hwr]
      rw [hwr] at hwc this
      rcases lt_trichotomy (x * x₀) 0 with h1 | h1 | h1
      · filter_upwards [((hg0 x h1).mono_left (nhdsWithin_mono _
          fun v (hv : v ∈ zone h c L x₀) => hv.1)).eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with y hy hyU
        linarith [hpos y hyU]
      · have hx0 : x = 0 := (mul_eq_zero.1 h1).resolve_right hx₀
        rw [hx0]
        have h2 : localCoord h ((0 : ℝ) : ℂ) = value b.finish := by
          show value (h (pt ((0 : ℝ) : ℂ))) = _
          rw [Complex.ofReal_zero, hs.chart.2.1]
        refine hrim _ (by simp) ?_ (by rw [h2, hT]) ε hε
        rw [h2]
        have h3 : pt (value b.finish) = b.finish := sb.pt_val ⟨zero_le_one, le_rfl⟩
        exact mem_half.1 (h3 ▸ sb.finish_mem)
      · exfalso
        have hx0 : x ≠ 0 := fun e => by rw [e, zero_mul] at h1; exact lt_irrefl _ h1
        have hn : ∀ᶠ v in 𝓝[zone h c L x₀] (x : ℂ), 0 ≤ v.im → JoinedIn (off c) v x :=
          nhdsWithin_le_nhds (join_near (hreal x hx0))
        obtain ⟨y, hy, hyU⟩ := (hn.and self_mem_nhdsWithin).exists
        refine hyU.2.2 ((hy hyU.1.le).trans (JoinedIn.of_segment_subset ?_))
        intro v hv
        obtain ⟨s, t, hs', ht', hst, rfl⟩ := hv
        have e : s • (x : ℂ) + t • (x₀ : ℂ) = ((s * x + t * x₀ : ℝ) : ℂ) := by simp
        rw [e]
        refine hreal _ fun e' => ?_
        have h4 : s * (x * x₀) + t * (x₀ * x₀) = 0 := by linear_combination x₀ * e'
        have h5 : 0 < x₀ * x₀ := mul_self_pos.2 hx₀
        rcases hs'.eq_or_lt with h6 | h6
        · rw [← h6] at hst h4
          nlinarith
        · nlinarith [mul_pos h6 h1, mul_nonneg ht' h5.le]
    · have hle : ‖localCoord h w‖ ≤ L := by
        have h1 := (hF w h0.le).norm.mono_left (nhdsWithin_mono _
          fun v (hv : v ∈ zone h c L x₀) => hv.1.le)
        exact le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun v hv => hv.2.1.le)
      rcases hle.eq_or_lt with h1 | h1
      · exact hrim w h0.le (loc_up sb hs h0) h1 ε hε
      · exfalso
        have hn : ∀ᶠ v in 𝓝[zone h c L x₀] w, 0 < v.im ∧ ‖localCoord h v‖ < L ∧ JoinedIn (off c) v w :=
          nhdsWithin_le_nhds (zone_open hs hc h0 h1)
        obtain ⟨y, hy, hyU⟩ := (hn.and self_mem_nhdsWithin).exists
        exact hwU ⟨h0, h1, fun h' => hyU.2.2 (hy.2.2.trans h')⟩
  · exact fun _ _ => InnerProductSpace.harmonicAt_const _
  · intro M
    obtain ⟨R, hR⟩ := zone_bdd hs L
    exact ⟨R + 1, fun y hy h' => by linarith [hR y hy.1.le hy.2.1.le]⟩

/-- **The step `Geo`.** The geodesic from the tip of a curve that has just reached the circle of radius `L` stays outside
the disk of radius `L / 4`. -/
theorem geo : N11_2FinDefs.Geo := by
  intro b h r L hL sb hT hin hs y hy hmem
  have hπ := Real.pi_pos
  obtain ⟨c, c0, c1, ck, hc⟩ := exists_ray sb hs hL hT hin
  set w : ℂ := y * Complex.I with hw
  have hwi : 0 < w.im := by simpa [hw] using hy
  obtain ⟨z, hz, ez⟩ := hmem
  have hFw : localCoord h w = z := by
    show value (h (north y)) = z
    rw [← ez]; rfl
  have hz4 : ‖localCoord h w‖ ≤ L / 4 := by rw [hFw]; exact mem_closedBall_zero_iff.1 hz
  have hzL : ‖localCoord h w‖ < L := by linarith
  have harg : w.arg = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨by simp [hw], hwi⟩
  have hsm := cir_small hL (loc_up sb hs hwi) hz4
  have hcontra : ¬ 1 / 2 ≤ 2 / Real.pi * cir L (localCoord h w) := by
    rw [not_le]
    calc 2 / Real.pi * cir L (localCoord h w) < 2 / Real.pi * (Real.pi / 4) :=
          mul_lt_mul_of_pos_left hsm (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
  have harm : HarmonicOnNhd Complex.arg {w : ℂ | 0 < w.im} := fun v hv => by
    have hv' : (0 : ℝ) < v.im := hv
    have := ((analyticAt_id (𝕜 := ℂ) (z := v)).clog (Or.inr hv'.ne')).harmonicAt_im
    simp only [Complex.log_im, id] at this
    exact this
  by_cases h1 : JoinedIn (off c) w (1 : ℝ)
  · have h2 : ¬ JoinedIn (off c) w (-1 : ℝ) := fun h' => not_joined c0 c1 ck (by
      have := h1.symm.trans h'; simpa using this)
    have h3 := arc_bound sb hs hL hT ck hc (x₀ := -1) (by norm_num) (g := fun v => Real.pi⁻¹ * v.arg)
      (fun v hv => (harm v hv).const_smul (c := Real.pi⁻¹))
      (fun v _ => by
        have := Complex.arg_le_pi v
        rw [inv_mul_le_iff₀ hπ]; linarith)
      (fun x hx => by
        have hx' : 0 < x := by linarith
        have h4 : Tendsto Complex.arg (𝓝 (x : ℂ)) (𝓝 0) := by
          have := (Complex.continuousAt_arg (x := (x : ℂ)) (Or.inl (by simpa using hx'))).tendsto
          rwa [Complex.arg_ofReal_of_nonneg hx'.le] at this
        simpa using (h4.mono_left nhdsWithin_le_nhds).const_mul Real.pi⁻¹) w ⟨hwi, hzL, h2⟩
    refine hcontra (le_trans (le_of_eq ?_) h3)
    show 1 / 2 = Real.pi⁻¹ * w.arg
    rw [harg]; field_simp
  · have h3 := arc_bound sb hs hL hT ck hc (x₀ := 1) one_ne_zero (g := fun v => 1 - Real.pi⁻¹ * v.arg)
      (fun v hv => (InnerProductSpace.harmonicAt_const 1).sub ((harm v hv).const_smul (c := Real.pi⁻¹)))
      (fun v hv => by
        have := mul_nonneg (inv_nonneg.2 hπ.le) (Complex.arg_nonneg_iff.2 hv.le)
        linarith)
      (fun x hx => by
        have hx' : x < 0 := by linarith
        have h4 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx')
          (by simp)).tendsto.mono_left (nhdsWithin_mono _ fun v (hv : 0 < v.im) => hv.le)
        rw [Complex.arg_ofReal_of_neg hx'] at h4
        have h5 := (h4.const_mul Real.pi⁻¹).const_sub 1
        rwa [inv_mul_cancel₀ hπ.ne', sub_self] at h5) w ⟨hwi, hzL, h1⟩
    refine hcontra (le_trans (le_of_eq ?_) h3)
    show 1 / 2 = 1 - Real.pi⁻¹ * w.arg
    rw [harg]; field_simp; norm_num

end IGBlueprint.Lib.N11_2FinGeo
