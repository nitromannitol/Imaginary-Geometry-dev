import IGBlueprint.Lib.N72_6FinGenVal
import IGBlueprint.Lib.N72_6FinGenGrm
import IGBlueprint.Lib.N72_6FinFibTrn
import IGBlueprint.Lib.N46_3FinRdXRes

/-!
# Node 72.6: `GenStep`, the heights on the traced intervals

The field of the disc minus its harmonic part is zero at the circle, on every sheet (`N72_4Fin.zero_ae`, `zero_crc`). At a traced point the chart of a cell is a real
germ in turns of the cover (`germ_at`), and the harmonic part with the added function of the cell is constant on the real line there (`gam_real`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Gen

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (cy cb cy_bij cb_bij cy_cb cb_cy dpts toH)
open IGBlueprint.Lib.N72_4Fin (crc crc_diff crc_H zero_ae zero_crc rd_neg pa_mean)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB hb HB_pts HB_le restr)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N46_1Noise (inAtlas)
open Fib (ech gch corr)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

/-- The outward field of a cell, from the field of the disc. -/
theorem outC_disc (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) (x' : DiskPair) :
    outC p d x' = pullAdd hWin (ech d) (corr p d) (-x'.2) := by
  have hG := Fib.gch_conf h hC hf
  rw [Fib.outC_eq h hC hf hg, toH, N4_6FieldCompose.pullAdd_comp cy_bij.1 cy_bij.2.injOn Fib.cy_maps continuousOn_const hG.hol hG.inj hG.maps
    (Fib.corr_cont h hC hf hg)]
  exact N21_2Fin.pullAdd_congr_window _ (fun z hz => Fib.cy_gch h hC hf hz) fun z hz => zero_add _

/-- The harmonic part with the added function of a cell, read by a germ `κ`. -/
def gam (p : ConeProfile) (κ : ℂ → ℂ) (n : ℝ) (z : ℂ) : ℝ :=
  chi p.K * ((deriv κ z).arg + n + 2 * π * (κ z).re - π / 2) - p.circular.strength p.K * (2 * π * (κ z).re) - p.b * (2 * π * (κ z).im) -
    (markedWord p).harmonic p.K p.C (crc 0 (κ z))

theorem crc_trn {z : ℂ} : crc 0 (trn d z) = ech d z := by
  unfold crc trn ech coverTurn fullTurn
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem turn_trn (z : ℂ) : (coverTurn (localCoord d.f z)).im = 2 * π * (trn d z).re ∧ (coverTurn (localCoord d.f z)).re = -(2 * π * (trn d z).im) := by
  have h1 : coverTurn (localCoord d.f z) = ((2 * π : ℝ) : ℂ) * (trn d z * Complex.I) := by
    unfold trn coverTurn
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h1, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_I_im, Complex.mul_I_re]
  exact ⟨rfl, by ring⟩

/-- In the half-plane the function `gam` is the added function of the cell minus the harmonic part. -/
theorem gam_eq (hK : 0 < p.K) {κ : ℂ → ℂ} {n : ℝ} {z : ℂ} (hz : z ∈ H) (hk : κ z = trn d z)
    (ha : d.arg z = 2 * (localCoord d.f z).arg + ((deriv κ z).arg + n)) :
    corr p d z - (markedWord p).harmonic p.K p.C (ech d z) = gam p κ n z := by
  unfold gam corr
  simp only [(turn_trn (d := d) z).1, (turn_trn (d := d) z).2]
  rw [N57_2Fin.arg_neg_inv hz, ha, hk, crc_trn, N72_4Fin.chi_neg hK]
  ring

theorem gen_step : GenStep := by
  intro p hp
  have hK := K_pos hp
  filter_upwards [zero_ae ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 _ (N72_2Fin.marked_ordered hp)).1.2] with x hx Z hs C hC d hf hgr y hy t ht hmk hrim
  have hg : Lift H (localCoord d.f) d.arg := hgr.2.1
  have hc := cell_cht hs hC hf
  set m := (markedWord p).harmonic p.K p.C with hm
  have ht0 : t ≠ 0 := fun e => hmk (Or.inl e)
  obtain ⟨κ, R, n, hR, k1, k2, k3, k4, k5⟩ := germ_at hs hC hf hg hy ht ht0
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
  have hFy : localCoord d.f y = t := by
    show value (d.f (realPt y)) = t
    rw [ht]; rfl
  have hyb : (y : ℂ) ∈ ball (y : ℂ) R := mem_ball_self hR
  have hκy : κ y = ((φ / (2 * π) : ℝ) : ℂ) := by
    rw [k4 _ hyb (by simp)]
    unfold trn; rw [hFy, hφd]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    push_cast; field_simp
  -- the argument at the point
  have hdy : d.arg y = 2 * (t : ℂ).arg + n * (2 * π) := by
    have hne : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N47_2FinLaw.cl_iff.2 (by simp))
    have e1 : Tendsto (localCoord d.f) (𝓝[H] (y : ℂ)) (𝓝[{z | 0 ≤ z.im}] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (show (0 : ℝ) ≤ (localCoord d.f z).im from le_of_lt (hc.maps hz))⟩
      have e2 : ContinuousWithinAt (fun z : ℂ => d.f (pt z)) {z | 0 ≤ z.im} (y : ℂ) :=
        ContinuousOn.comp (g := d.f) (f := fun z : ℂ => pt z) hf.1.1.1.2 OnePoint.continuous_coe.continuousOn (fun z hz => pt_cl hz) (y : ℂ) (le_of_eq (Complex.ofReal_im y).symm)
      have e3 := (N59_2Fin.continuousAt_value' (show d.f (pt (y : ℂ)) ≠ pole by
        rw [show d.f (pt (y : ℂ)) = pt (t : ℂ) from ht]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (f := fun z : ℂ => d.f (pt z)) e2
      have e4 : Tendsto (localCoord d.f) (𝓝[{z | 0 ≤ z.im}] (y : ℂ)) (𝓝 (localCoord d.f y)) := e3
      rw [hFy] at e4
      exact e4.mono_left (nhdsWithin_mono _ fun z hz => show (0 : ℝ) ≤ z.im from le_of_lt hz)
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
  have hup : ∀ z ∈ hb y R', 0 < (κ z).im := fun z hz => by
    rw [k4 z (hsub hz.1) (le_of_lt hz.2)]
    unfold trn; rw [Complex.im_ofReal_mul]
    exact mul_pos two_pi_inv (N47_2FinLaw.conf_neginv.maps (hc.maps hz.2))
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
  have hconst : ∀ r : ℝ, (r : ℂ) ∈ ball (y : ℂ) R' → gam p κ (n * (2 * π)) r = p.coverHeight t - chi (dual p.K) * d.arg y := fun r hr => by
    unfold gam
    rw [N59_2Fin.arg_deriv_real k1 k3 r (hsub hr), hreal r hr (by simp), hcrc r hr (by simp), ← hm, (hval r hr).2, hdy,
      ← cover_eq hp htφ ha hφ hφ0 (2 * π * (κ r).re) (n * (2 * π))]
    ring
  -- the zero part on the sheet
  have h1 := rd_neg (zero_crc hx 0 (φ / (2 * π)))
  have h2 := h1.germ hR' ⟨k1.diff.mono hsub, fun r hr => k1.real r (hsub hr)⟩ hup (fun z hz => k2 z (hsub hz)) (k3 _ hyb) hκy hγ hconst
  have h3 : RdAt (-(x.2 - regular dWin m)) (ech d) (fun z => corr p d z - m (ech d z)) y (-0 + (p.coverHeight t - chi (dual p.K) * d.arg y)) := by
    refine h2.congr hR' (fun z hz => ?_) fun z hz => ?_
    · show ech d z = crc 0 (κ z)
      rw [k4 z (hsub hz.1) (le_of_lt hz.2), crc_trn]
    · show corr p d z - m (ech d z) = 0 + gam p κ (n * (2 * π)) z
      rw [zero_add]
      exact gam_eq hK hz.2 (k4 z (hsub hz.1) (le_of_lt hz.2)) (k5 z (hsub hz.1) hz.2)
  obtain ⟨ε, hε, a1, a2, a3, a4, a5⟩ := h3
  have hsH : hb y ε ⊆ H := fun z hz => hz.2
  have hcc : ContinuousOn (corr p d) (hb y ε) := (Fib.corr_cont hs hC hf hg).mono hsH
  rw [pa_mean (m := m) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by
    rw [N46_1Noise.dpts]; exact fun z hz => (((N21_1.harmonic_harmonic _ _ _) z hz).1.continuousAt).continuousWithinAt), neg_zero, zero_add] at a5
  refine ⟨ε, hε, ?_⟩
  have hle : HB y ε ≤ hWin := fun z hz => by
    have h4 : z ∈ points (HB y ε) := hz
    rw [HB_pts] at h4; exact h4.2
  refine N46_3Fin.RdX.bv_up hle ?_
  rw [outC_disc hs hC hf hg, restr hle (Fib.ech_diff hs hC hf) (Fib.ech_inj hs hC hf) (fun z hz => by rw [dpts]; exact Fib.ech_D hs hC hf hz)
    (Fib.corr_cont hs hC hf hg)]
  exact a5

end IGBlueprint.Lib.N72_6Fin.Gen

namespace IGBlueprint.Lib.N72_6Fin

/-- **The heights on the traced intervals.** -/
theorem genStep : GenStep := Gen.gen_step

end IGBlueprint.Lib.N72_6Fin
