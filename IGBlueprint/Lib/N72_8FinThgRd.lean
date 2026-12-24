import IGBlueprint.Lib.N72_6FinGen
import IGBlueprint.Lib.N72_8FinGoiSee
import IGBlueprint.Lib.N72_8FinGorLkD

/-!
# Node 72.8, `HgtStep`: the height of the banks in a chart at a real point

The chart `F` of a ride maps a half disc at `y` into the plane of the banks, and its real points to real points. `germ_real`: read in turns of the cover, `F` is a real germ
`κ = -1/(2π F)` with a positive derivative on the line, and the argument of `F` is that of the germ plus twice the one of `F`, up to full turns (as `N72_6Fin.Gen.germ_at` for the cells).
`land_read`: so the argument of `F` has a multiple of `2π` as its limit, and the field of the banks has in the chart `F` the height of the cover (as `N72_6Fin.Gen.gen_step`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Thg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (half_base half_eq base_ball)
open IGBlueprint.Lib.N66_1Fin (wall_core plate_id)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N72_6Fin.Gen (two_pi_inv valC ev_val cover_eq gam K_pos)
open IGBlueprint.Lib.N72_4Fin (crc crc_diff crc_H zero_ae zero_crc rd_neg pa_mean)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB hb HB_pts HB_le restr)
open IGBlueprint.Lib.N46_1Noise (inAtlas)
open IGBlueprint.Lib.N72_2Fin (markedWord)

/-- A point of the plane of the banks, in turns of the cover. -/
def tr (w : ℂ) : ℂ := ((1 / (2 * π) : ℝ) : ℂ) * -w⁻¹

theorem tr_up {w : ℂ} (hw : w ∈ H) : 0 < (tr w).im := by
  have h : 0 < (-w⁻¹).im := N47_2FinLaw.conf_neginv.maps hw
  unfold tr; rw [Complex.im_ofReal_mul]; exact mul_pos two_pi_inv h

/-- **The data of a chart at a real point.** -/
structure Chart (F : ℂ → ℂ) (α : ℂ → ℝ) (y ρ : ℝ) : Prop where
  rad : 0 < ρ
  cont : ContinuousOn F ({z | 0 ≤ z.im} ∩ ball (y : ℂ) ρ)
  ne : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball (y : ℂ) ρ, F z ≠ 0
  diff : DifferentiableOn ℂ F (H ∩ ball (y : ℂ) ρ)
  inj : InjOn F (H ∩ ball (y : ℂ) ρ)
  up : MapsTo F (H ∩ ball (y : ℂ) ρ) H
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) ρ → (F x).im = 0
  lift : Lift (H ∩ ball (y : ℂ) ρ) F α

variable {F : ℂ → ℂ} {α : ℂ → ℝ} {y ρ : ℝ}

/-- **The germ of a chart at a real point.** -/
theorem germ_real (C : Chart F α y ρ) : ∃ κ R, ∃ n : ℤ, 0 < R ∧ R ≤ ρ ∧ RH κ y R ∧ (∀ z ∈ ball (y : ℂ) R, z.im < 0 → (κ z).im < 0) ∧
    (∀ z ∈ ball (y : ℂ) R, 0 < (deriv κ z).re) ∧ (∀ z ∈ ball (y : ℂ) R, 0 ≤ z.im → κ z = tr (F z)) ∧
      ∀ z ∈ ball (y : ℂ) R, z ∈ H → α z = 2 * (F z).arg + ((deriv κ z).arg + n * (2 * π)) := by
  have hO : IsOpen (H ∩ ball (y : ℂ) ρ) := N59_2Fin.isOpen_uh.inter isOpen_ball
  have hsb : MapsTo (fun z : ℂ => (y : ℂ) + z) (N62_8Fin.base ρ) ({z | 0 ≤ z.im} ∩ ball (y : ℂ) ρ) := fun z hz =>
    ⟨by show 0 ≤ ((y : ℂ) + z).im; simpa using hz.1, by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.2⟩
  have hsH : MapsTo (fun z : ℂ => (y : ℂ) + z) (halfDisk ρ) (H ∩ ball (y : ℂ) ρ) := fun z hz => by
    refine ⟨?_, (hsb (half_base hz)).2⟩
    show (0 : ℝ) < ((y : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  have hFc : ContinuousOn (fun z : ℂ => F (y + z)) (N62_8Fin.base ρ) := C.cont.comp (by fun_prop) hsb
  have hsh : DifferentiableOn ℂ (fun z : ℂ => (y : ℂ) + z) (halfDisk ρ) := by fun_prop
  have hFd : DifferentiableOn ℂ (fun z : ℂ => F (y + z)) (halfDisk ρ) := C.diff.comp hsh hsH
  have hF0 : ∀ z ∈ N62_8Fin.base ρ, F (y + z) ≠ 0 := fun z hz => C.ne _ (hsb hz)
  have hpi : ((1 / (2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_inv.ne'
  obtain ⟨G, δ, n, hδ, hδρ, g1, g2, g3, g4, g5⟩ := wall_core (Ξ := fun z => tr (F (y + z))) (α := fun z => α (y + z) - 2 * (F (y + z)).arg)
    plate_id C.rad (continuousOn_const.mul (hFc.inv₀ hF0).neg) ((hFd.inv fun z hz => hF0 z (half_base hz)).neg.const_mul _)
    (fun z hz w hw e => by
      have e1 := inv_injective (neg_injective (mul_left_cancel₀ hpi e))
      exact add_left_cancel (C.inj (hsH hz) (hsH hw) e1))
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, tr_up (C.up (hsH hz)), rfl⟩)
    (fun r hr => by
      rintro ⟨z, hz, e⟩
      have h3 : 0 < z.im := hz
      have h4 : (F (y + r)).im = 0 := by
        rw [← Complex.ofReal_add]; exact C.real _ (by rw [Complex.ofReal_add]; exact (hsb (N62_8Fin.mem_base hr)).2)
      rw [show z = tr (F (y + r)) from e] at h3
      unfold tr at h3
      rw [Complex.im_ofReal_mul, Complex.neg_im, Complex.inv_im, h4] at h3
      simp at h3)
    (by
      refine ⟨(C.lift.1.comp hsh.continuousOn hsH).sub (continuousOn_const.mul (N57_2Fin.arg_contH.comp hFd.continuousOn fun z hz => C.up (hsH hz))), fun z hz => ?_⟩
      have hzH := hsH hz
      have a0 := hF0 z (half_base hz)
      have a1 : HasDerivAt F (deriv F (y + z)) (y + z) := (C.diff.differentiableAt (hO.mem_nhds hzH)).hasDerivAt
      have a2 : HasDerivAt (fun w : ℂ => F (y + w)) (deriv F (y + z)) z := a1.comp_const_add (y : ℂ) z
      have a3 := ((a2.inv a0).neg.const_mul ((1 / (2 * π) : ℝ) : ℂ))
      have a4 : deriv (fun z => tr (F (y + z))) z = ((1 / (2 * π) : ℝ) : ℂ) * (((F (y + z))⁻¹ * (F (y + z))⁻¹) * deriv F (y + z)) := by
        refine a3.deriv.trans ?_
        field_simp
      rw [a4]
      have b1 : ArgOf (-(F (y + z)).arg) (F (y + z))⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg a0)
      have b2 := N27_4Fin.argOf_pos_mul (N27_3Fin.argOf_mul (N27_3Fin.argOf_mul b1 b1) (C.lift.2 _ hzH)) two_pi_inv
      convert b2 using 1
      ring)
  have hsub : ∀ z ∈ ball (y : ℂ) δ, z - y ∈ ball ((0 : ℝ) : ℂ) δ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢; simpa using hz
  have hdd : ∀ z : ℂ, deriv (fun w => G (w - y)) z = deriv G (z - y) := fun z => deriv_comp_sub_const _ _ _
  refine ⟨fun z => G (z - y), δ, n, hδ, hδρ, ⟨g1.diff.comp (by fun_prop) hsub, fun r hr => ?_⟩, fun z hz hz0 => g2 _ (hsub z hz) (by simpa using hz0),
    fun z hz => by rw [hdd]; exact g3 _ (hsub z hz), fun z hz hz0 => ?_, fun z hz hz0 => ?_⟩
  · have := g1.real (r - y) (by rw [Complex.ofReal_sub]; exact hsub _ hr)
    rwa [Complex.ofReal_sub] at this
  · have h3 : z - y ∈ N62_8Fin.base δ := by rw [base_ball]; exact ⟨hsub z hz, by show 0 ≤ (z - y).im; simpa using hz0⟩
    have h4 := g4 _ h3
    simp only [add_sub_cancel] at h4
    exact h4
  · have h3 : z - y ∈ halfDisk δ := by rw [half_eq]; exact ⟨hsub z hz, by show 0 < (z - y).im; have : 0 < z.im := hz0; simpa using this⟩
    have h4 := g5 _ h3
    simp only [add_sub_cancel] at h4
    rw [hdd]; linarith

/-- The cover map in turns. -/
theorem crc_tr {w : ℂ} : crc 0 (tr w) = Complex.exp (coverTurn w) := by
  unfold crc tr coverTurn fullTurn
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem turn_tr (w : ℂ) : (coverTurn w).im = 2 * π * (tr w).re ∧ (coverTurn w).re = -(2 * π * (tr w).im) := by
  have h1 : coverTurn w = ((2 * π : ℝ) : ℂ) * (tr w * Complex.I) := by
    unfold tr coverTurn
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h1, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_I_im, Complex.mul_I_re]
  exact ⟨rfl, by ring⟩

variable {p : ConeProfile}

/-- The added function of the plane, with the argument of the chart, minus the harmonic part. -/
theorem gam_eq' (hK : 0 < p.K) {κ : ℂ → ℂ} {n : ℝ} {z : ℂ} (hk : κ z = tr (F z)) (ha : α z = 2 * (F z).arg + ((deriv κ z).arg + n)) :
    Goi.corr p (F z) + -chi (dual p.K) * α z - (markedWord p).harmonic p.K p.C (Complex.exp (coverTurn (F z))) = gam p κ n z := by
  unfold gam Goi.corr period
  simp only [(turn_tr (F z)).1, (turn_tr (F z)).2]
  rw [ha, hk, crc_tr, N72_4Fin.chi_neg hK]
  ring

/-- **The height of the banks in a chart at a real point.** -/
theorem land_read {x : DiskPair} (hp : p.good) (hx : ∀ i, boundaryValue (inAtlas i (x.2 - regular dWin ((markedWord p).harmonic p.K p.C))) univ 0)
    {W : Window} (hW : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (C : Chart F α y ρ) (hFW : MapsTo F (H ∩ ball (y : ℂ) ρ) (points W))
    {t a₀ : ℝ} (hFy : F y = t) (hmk : ¬p.realMark t) (hrim : Tendsto α (𝓝[H] (y : ℂ)) (𝓝 a₀)) :
    (∃ n : ℤ, a₀ = n * (2 * π)) ∧ ∃ ε > 0, ε ≤ ρ ∧
      boundaryValue (pullAdd (HB y ε) F (fun z => -chi (dual p.K) * α z) (Goi.plane p x W)) (Ioo (y - ε) (y + ε)) (p.coverHeight t - chi (dual p.K) * a₀) := by
  have hK := K_pos hp
  set m := (markedWord p).harmonic p.K p.C with hm
  have ht0 : t ≠ 0 := fun e => hmk (Or.inl e)
  obtain ⟨κ, R, n, hR, hRρ, k1, k2, k3, k4, k5⟩ := germ_real C
  have hyb : (y : ℂ) ∈ ball (y : ℂ) R := mem_ball_self hR
  -- the point on the circle
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set φ : ℝ := -1 / t with hφd
  have hφ0 : φ ≠ 0 := div_ne_zero (by norm_num) ht0
  have htφ : t = -1 / φ := by rw [hφd]; field_simp
  set j : ℤ := ⌊φ / fullTurn⌋ with hj
  set a : ℝ := φ - 2 * π * j with had
  have hφ : φ = a + fullTurn * j := by rw [had]; unfold fullTurn; ring
  have hlap : coverLap t = φ / fullTurn := by unfold coverLap; rw [hφd]; field_simp
  have ha0 : 0 ≤ a := by
    have := Int.floor_le (φ / fullTurn); rw [← hj, le_div_iff₀ hF] at this
    rw [had]; unfold fullTurn at this; linarith
  have ha2 : a < 2 * π := by
    have := Int.lt_floor_add_one (φ / fullTurn); rw [← hj, div_lt_iff₀ hF] at this
    rw [had]; unfold fullTurn at this; linarith
  have ha : a ∈ Ioo (0 : ℝ) (2 * π) := by
    refine ⟨lt_of_le_of_ne ha0 fun e => hmk (Or.inr ⟨j, 0, Or.inl rfl, ?_⟩), ha2⟩
    rw [hlap, hφ, ← e]; field_simp; ring
  have hma : ¬N72_2Fin.circleMark p a := fun h => hmk ((N72_5Fin.mark_cover hp htφ ha hφ hφ0).2 h)
  have hκy : κ y = ((φ / (2 * π) : ℝ) : ℂ) := by
    rw [k4 _ hyb (by simp), hFy, hφd]
    unfold tr
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    push_cast; field_simp
  -- the argument at the point
  have hdy : a₀ = 2 * (t : ℂ).arg + n * (2 * π) := by
    have hne : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N47_2FinLaw.cl_iff.2 (by simp))
    have hbH : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H ∩ ball (y : ℂ) ρ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self C.rad))] with z h1 h2 using ⟨h1, h2⟩
    have e1 : Tendsto F (𝓝[H] (y : ℂ)) (𝓝[{z | 0 ≤ z.im}] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hbH] with z hz using (show (0 : ℝ) ≤ (F z).im from le_of_lt (C.up hz))⟩
      have e4 : Tendsto F (𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball (y : ℂ) ρ] (y : ℂ)) (𝓝 (F y)) := C.cont _ ⟨by simp, mem_ball_self C.rad⟩
      rw [hFy] at e4
      refine e4.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [hbH] with z hz using ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
    have e2 : Tendsto Complex.arg (𝓝[{z | 0 ≤ z.im}] (t : ℂ)) (𝓝 (t : ℂ).arg) := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (by simp)
      · exact (Complex.continuousAt_arg (Or.inl (by simpa using h))).continuousWithinAt
    have e3 : Tendsto (fun z => (deriv κ z).arg) (𝓝[H] (y : ℂ)) (𝓝 0) := by
      have := ((N59_2Fin.continuousOn_arg_deriv k1 k3).continuousAt (isOpen_ball.mem_nhds hyb)).tendsto
      rw [N59_2Fin.arg_deriv_real k1 k3 y hyb] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e4 := ((e2.comp e1).const_mul 2).add (e3.add_const ((n : ℝ) * (2 * π)))
    rw [zero_add] at e4
    refine tendsto_nhds_unique hrim (e4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb)] with z hz hzb using (k5 z hzb hz).symm
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne ht0 with h | h
    · exact ⟨n + 1, by rw [hdy, Complex.arg_ofReal_of_neg h]; push_cast; ring⟩
    · exact ⟨n, by rw [hdy, Complex.arg_ofReal_of_nonneg h.le]; ring⟩
  -- a small ball
  have hκc : ContinuousOn κ (ball (y : ℂ) R) := k1.diff.continuousOn
  obtain ⟨R', hR', hRR, hval⟩ : ∃ R' > 0, R' ≤ R ∧ ∀ z ∈ ball (y : ℂ) R', ContinuousAt m (cis (2 * π * (κ z).re)) ∧
      m (cis (2 * π * (κ z).re)) = valC p (p.clockwiseSum a) (2 * π * (κ z).re - 2 * π * j) := by
    have e1 : Tendsto (fun z => 2 * π * (κ z).re) (𝓝 (y : ℂ)) (𝓝 φ) := by
      have e2 := (Complex.continuous_re.continuousAt.comp (hκc.continuousAt (isOpen_ball.mem_nhds hyb))).tendsto.const_mul (2 * π)
      have e3 : 2 * π * (κ y).re = φ := by rw [hκy, Complex.ofReal_re]; field_simp
      simp only [Function.comp_apply, e3] at e2
      exact e2
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (e1.eventually (ev_val hp ha hφ hma))
    exact ⟨min ε R, lt_min hε hR, min_le_right _ _, fun z hz => h1 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub : ball (y : ℂ) R' ⊆ ball (y : ℂ) R := ball_subset_ball hRR
  have hsC : ∀ {r}, r ≤ ρ → hb y r ⊆ H ∩ ball (y : ℂ) ρ := fun h z hz => ⟨hz.2, ball_subset_ball h hz.1⟩
  have hup : ∀ z ∈ hb y R', 0 < (κ z).im := fun z hz => by
    rw [k4 z (hsub hz.1) (le_of_lt hz.2)]; exact tr_up (C.up (hsC (hRR.trans hRρ) hz))
  have hreal : ∀ z ∈ ball (y : ℂ) R', z.im = 0 → (κ z).im = 0 := fun z hz h0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [e]; exact k1.real _ (by rw [← e]; exact hsub hz)
  have hcrc : ∀ z ∈ ball (y : ℂ) R', z.im = 0 → crc 0 (κ z) = cis (2 * π * (κ z).re) := fun z hz h0 => by
    have e : κ z = ((κ z).re : ℂ) := Complex.ext (by simp) (by simp [hreal z hz h0])
    conv_lhs => rw [e]
    unfold crc cis fullTurn; congr 1; push_cast; ring
  have hγ : ContinuousOn (gam p κ (n * (2 * π))) (ball (y : ℂ) R' ∩ {z | 0 ≤ z.im}) := by
    have c1 : ContinuousOn κ (ball (y : ℂ) R' ∩ {z | 0 ≤ z.im}) := hκc.mono fun z hz => hsub hz.1
    have c2 : ContinuousOn (fun z => (deriv κ z).arg) (ball (y : ℂ) R' ∩ {z | 0 ≤ z.im}) := (N59_2Fin.continuousOn_arg_deriv k1 k3).mono fun z hz => hsub hz.1
    have c3 := Complex.continuous_re.comp_continuousOn c1
    have c4 := Complex.continuous_im.comp_continuousOn c1
    refine (((continuousOn_const.mul (((c2.add continuousOn_const).add (continuousOn_const.mul c3)).sub continuousOn_const)).sub
      (continuousOn_const.mul (continuousOn_const.mul c3))).sub (continuousOn_const.mul (continuousOn_const.mul c4))).sub fun z hz => ?_
    have c5 : ContinuousWithinAt (fun z => crc 0 (κ z)) (ball (y : ℂ) R' ∩ {z | 0 ≤ z.im}) z := (crc_diff 0).continuous.continuousAt.comp_continuousWithinAt (c1 z hz)
    refine ContinuousAt.comp_continuousWithinAt (g := m) (f := fun z => crc 0 (κ z)) ?_ c5
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · rw [hcrc z hz.1 h0.symm]; exact (hval z hz.1).1
    · exact ((N21_1.harmonic_harmonic _ _ _) _ (crc_H (hup z ⟨hz.1, h0⟩))).1.continuousAt
  have hconst : ∀ r : ℝ, (r : ℂ) ∈ ball (y : ℂ) R' → gam p κ (n * (2 * π)) r = p.coverHeight t - chi (dual p.K) * a₀ := fun r hr => by
    unfold gam
    rw [N59_2Fin.arg_deriv_real k1 k3 r (hsub hr), hreal r hr (by simp), hcrc r hr (by simp), ← hm, (hval r hr).2, hdy,
      ← cover_eq hp htφ ha hφ hφ0 (2 * π * (κ r).re) (n * (2 * π))]
    ring
  -- the zero part on the sheet
  have h1 := rd_neg (zero_crc hx 0 (φ / (2 * π)))
  have h2 := h1.germ hR' ⟨k1.diff.mono hsub, fun r hr => k1.real r (hsub hr)⟩ hup (fun z hz => k2 z (hsub hz)) (k3 _ hyb) hκy hγ hconst
  have h3 : RdAt (-(x.2 - regular dWin m)) (fun z => Complex.exp (coverTurn (F z)))
      (fun z => Goi.corr p (F z) + -chi (dual p.K) * α z - m (Complex.exp (coverTurn (F z)))) y (-0 + (p.coverHeight t - chi (dual p.K) * a₀)) := by
    refine h2.congr hR' (fun z hz => ?_) fun z hz => ?_
    · show _ = crc 0 (κ z)
      rw [k4 z (hsub hz.1) (le_of_lt hz.2), crc_tr]
    · show _ = 0 + gam p κ (n * (2 * π)) z
      rw [zero_add]
      exact gam_eq' hK (k4 z (hsub hz.1) (le_of_lt hz.2)) (k5 z (hsub hz.1) hz.2)
  obtain ⟨ε, ⟨hε, hερ⟩, a1, a2, a3, a4, a5⟩ := h3.small C.rad
  have hs := hsC hερ
  have fd := C.diff.mono hs
  have fi := C.inj.mono hs
  have fm := hFW.mono_left hs
  have ac : ContinuousOn (fun z => -chi (dual p.K) * α z) (hb y ε) := continuousOn_const.mul (C.lift.1.mono hs)
  have hcc : ContinuousOn (fun z => Goi.corr p (F z) + -chi (dual p.K) * α z) (hb y ε) := (Goi.corr_cont.comp fd.continuousOn (C.up.mono_left hs)).add ac
  rw [pa_mean (m := m) (b := fun z => Goi.corr p (F z) + -chi (dual p.K) * α z) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by
    rw [N46_1Noise.dpts]; exact fun z hz => (((N21_1.harmonic_harmonic _ _ _) z hz).1.continuousAt).continuousWithinAt), neg_zero, zero_add] at a5
  refine ⟨ε, hε, hερ, ?_⟩
  have b1 := Goi.proj_facts hW
  unfold Goi.plane
  rw [N4_6FieldCompose.pullAdd_comp b1.1 hWi b1.2 (Goi.corr_cont.mono hW) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts])]
  rw [N14_1.pullAdd_congrOn (f := localCoord coneProjection ∘ F) (g := fun z => Complex.exp (coverTurn (F z))) (b := fun z => Goi.corr p (F z) + -chi (dual p.K) * α z)
    (fun z hz => cone_loc (hW (fm (by rwa [HB_pts] at hz)))) (fun z _ => rfl)]
  exact a5

end IGBlueprint.Lib.N72_8Fin.Thg
