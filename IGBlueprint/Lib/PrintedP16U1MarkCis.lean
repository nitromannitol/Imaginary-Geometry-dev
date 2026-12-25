import IGBlueprint.Lib.PrintedP16U1Assembly
import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N21_2FinReflA
import IGBlueprint.Lib.N21_2FinRestart
import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1TipRead

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

/-! # The direction of the mark is a function of the curve

Two samples with the same curve up to `t` have the same field function, so their means differ by
a multiple of `r`; the difference of the means is the difference of two arguments. -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

variable {p : Seed} {J : Measure (PlanePair p)}

/-- Points of the disc separate the directions. -/
theorem dir_unique {a b : ℂ} {c : ℝ}
    (h : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 1 → (1 - y * a).arg - (1 - y * b).arg = c)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : a = b := by
  have hc : c = 0 := by
    let y : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hy0 : Tendsto y atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun n => ?_
        simp only [Function.comp, Nat.cast_add, Nat.cast_one]
        ring_nf
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h3
      exact h3
    have hlim : ∀ d : ℂ, Tendsto (fun n => (1 - y n * d).arg) atTop (𝓝 0) := by
      intro d
      have h1 : Tendsto (fun n => 1 - y n * d) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hy0.mul_const d)
      have h2 := (Complex.continuousAt_arg (x := 1) Complex.one_mem_slitPlane).tendsto.comp h1
      rwa [Complex.arg_one] at h2
    have hval : ∀ n, (1 - y n * a).arg - (1 - y n * b).arg = c := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      refine h _ (Complex.ofReal_ne_zero.2 hn.ne') ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hn.le, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h3 : Tendsto (fun _ : ℕ => c) atTop (𝓝 (0 - 0)) :=
      ((hlim a).sub (hlim b)).congr hval
    simpa using tendsto_nhds_unique tendsto_const_nhds h3
  have key : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 1 → ((1 - y * b) * (starRingEnd ℂ) (1 - y * a)).im = 0 := by
    intro y hy hy1
    have pos : ∀ d : ℂ, ‖d‖ = 1 → 0 < (1 - y * d).re := by
      intro d hd
      have h1 : (y * d).re ≤ ‖y‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, hd, mul_one]
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have ne : ∀ d : ℂ, ‖d‖ = 1 → 1 - y * d ≠ 0 := fun d hd h0 => by
      have := pos d hd
      rw [h0] at this
      simp at this
    have harg : (1 - y * a).arg = (1 - y * b).arg := by
      have := h y hy hy1
      linarith
    have h2 := (Complex.arg_eq_arg_iff (ne a ha) (ne b hb)).1 harg
    rw [← h2, mul_assoc, Complex.mul_conj, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have four : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 1 → (y * b).im = (y * a).im := by
    intro y hy hy1
    have h1 := key y hy hy1
    have h2 := key (-y) (neg_ne_zero.2 hy) (by rwa [norm_neg])
    simp only [map_sub, map_one, map_mul, neg_mul, sub_neg_eq_add, map_add, map_neg,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im] at h1 h2 ⊢
    nlinarith
  have hi := four (1 / 2) (by norm_num) (by norm_num)
  have hr := four (Complex.I / 2) (by simp [Complex.I_ne_zero]) (by
    rw [norm_div, Complex.norm_I]; norm_num)
  refine Complex.ext ?_ ?_
  · simp [Complex.mul_im, Complex.div_re, Complex.div_im] at hr
    linarith
  · simp [Complex.mul_im, Complex.div_re, Complex.div_im] at hi
    linarith

/-- The direction of the mark at a time is a Borel function of the curve up to it. -/
theorem cisX_read (hp : p.good) (hρ : p.ρ ≠ 0) (hJ : CurvePrescription p J) (t : ℝ) :
    ∃ g : Curve → ℂ, Measurable g ∧ ∀ᵐ x ∂J, cis (x.1.X t) = g (x.1.prefixTo t) := by
  have := hJ.1
  have hr := N21_2.seed_r_pos hp
  have : StandardBorelSpace (Fld (⊤ : Window)) := LQGMetric.standardBorelSpace_distOn _
  have hadm := hJ.2.2.1
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hstd : StdAe J := stdAe_plane hr hgood
  have hknown : ∀ s : ℝ, Known (J.map Prod.fst) (observed fun e : PlaneRay => e.prefixTo s)
      {_e | t ≤ s} := fun _ => ⟨_, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 (fun _ => t) aemeasurable_const hknown
  have hstarts : ∀ᵐ x ∂J, x.1 ∈ Starts := by
    filter_upwards [hadm, hgood] with x h1 h2
    exact starts_of h2 (h1.2 0).1.1
  have hF : AEMeasurable (fun x : PlanePair p => x.1.prefixTo t) J := by
    refine ⟨fun x => prefCurve (fun _ => t) x.1,
      (measurable_prefCurve measurable_const).comp measurable_fst, ?_⟩
    filter_upwards [hstarts] with x h1
    rw [prefCurve_eq _ h1]
  obtain ⟨Φ, hΦ, hMΦ⟩ := IGBlueprint.Lib.N22_1.factor_known hF hG.1 hG.2.1
  have hX : Measurable fun x : PlanePair p => cis (x.1.X t) :=
    continuous_cis.measurable.comp
      ((N22_1Fin.measurable_rayX t).comp measurable_fst)
  set E : Set (PlanePair p) :=
    {x | x.1.admissible ∧ M x = Φ (x.1.prefixTo t) ∧
      Harmonic (x.1.outside t) (x.1.mean p t) ∧
      ∃ n : ℤ, Represents (M x) (x.1.outside t) (fun w => x.1.mean p t w + n * p.r)}
  have hE : ∀ᵐ x ∂J, x ∈ E := by
    filter_upwards [hadm, hMΦ, hM] with x h1 h2 h3
    exact ⟨h1, h2, h3.1.1, h3.2⟩
  have hinj : ∀ x ∈ E, ∀ y ∈ E, x.1.prefixTo t = y.1.prefixTo t →
      cis (x.1.X t) = cis (y.1.X t) := by
    rintro x ⟨hax, hMx, hhx, n, hnx⟩ y ⟨hay, hMy, hhy, n', hny⟩ hxy
    have hgx : x.1.geometricTo t := (hax.2 t).1
    have hgy : y.1.geometricTo t := (hay.2 t).1
    have hη : EqOn x.1.η y.1.η (Iic t) := fun s hs => (match_time hgx hgy hxy hs).2
    have htr : x.1.trace t = y.1.trace t := N27_1.TipRead.trace_congr hη
    have hch : x.1.chartTerm p t = y.1.chartTerm p t := N27_1.StopAgree.chartTerm_congr p htr
    have hext : x.1.exterior t = y.1.exterior t := by
      unfold PlaneRay.exterior PlaneRay.domain
      rw [htr]
    have hj : x.1.jCoord t = y.1.jCoord t := by
      unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv
      rw [htr]
    have hcx := good_of_admissible hax
    have hcy := good_of_admissible hay
    have hU : cis (x.1.U t) = cis (y.1.U t) :=
      cis_U_le hgx hgy hη hcx.1 hcy.1 le_rfl
    have hgen : x.1.generated := fun T => (hax.2 T).1
    have hopen : IsOpen (x.1.exterior t) := N21_2Fin.isOpen_exterior hgen t
    have hsubx : x.1.exterior t ⊆ x.1.outside t := fun w hw hwt =>
      connectedComponentIn_subset _ _ hw ⟨w, hwt, rfl⟩
    have hsuby : x.1.exterior t ⊆ y.1.outside t := by
      unfold PlaneRay.outside at hsubx ⊢
      rwa [← htr]
    have heq : EqOn (fun w => x.1.mean p t w + n * p.r) (fun w => y.1.mean p t w + n' * p.r)
        (x.1.exterior t) := by
      refine N21_2Fin.eqOn_of_tested hopen ?_ ?_ fun ψ => ?_
      · exact (ContinuousOn.mono (fun w hw => (hhx w hw).1.continuousAt.continuousWithinAt) hsubx).add continuousOn_const
      · exact (ContinuousOn.mono (fun w hw => (hhy w hw).1.continuousAt.continuousWithinAt) hsuby).add continuousOn_const
      · have hs : tsupport (N21_2Fin.liftTest ψ : ℂ → ℝ) ⊆ x.1.exterior t := ψ.tsupport_subset
        have h1 := hnx (N21_2Fin.liftTest ψ) (hs.trans hsubx)
        have h2 := hny (N21_2Fin.liftTest ψ) (hs.trans hsuby)
        rw [hMx, hxy, ← hMy, h2] at h1
        exact h1.symm
    have hf : reciprocalDisk (x.1.trace t) t (x.1.inv t) := N24_3Fin.ray_spec hgx le_rfl
    set c : ℝ := Real.sqrt p.q / p.ρ *
      ((p.C - (-x.1.U t + p.ρ * (-x.1.V t) / 2) / Real.sqrt p.q + n * p.r) -
        (p.C - (-y.1.U t + p.ρ * (-y.1.V t) / 2) / Real.sqrt p.q + n' * p.r)) with hc
    have harg : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        (1 - z * cis (x.1.V t)).arg - (1 - z * cis (y.1.V t)).arg = c := by
      intro z hz hz1
      have hzp : z ∈ (N21_3.puncDisc : Set ℂ) := ⟨by rwa [mem_ball_zero_iff], hz⟩
      set w := N21_3.chart (x.1.inv t) z with hw
      have hwx : w ∈ x.1.exterior t := by
        rw [← N21_3.exterior_eq hf]
        exact ⟨z, hzp, rfl⟩
      have hjw : x.1.jCoord t w = z := N21_3.jCoord_chart hf hzp
      have h1 := heq hwx
      have hwy : w ∈ y.1.exterior t := hext ▸ hwx
      simp only [PlaneRay.mean, ite_eq_left hwx, ite_eq_left hwy, PlaneRay.extMean, PlaneRay.lifted] at h1
      rw [← hj, ← hch, hjw, N26_1Fin.harmonic_reciprocal, N26_1Fin.harmonic_reciprocal] at h1
      simp only [neg_neg] at h1
      rw [← hU] at h1
      have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
      have key : p.ρ / Real.sqrt p.q *
          ((1 - z * cis (x.1.V t)).arg - (1 - z * cis (y.1.V t)).arg) =
          (p.C - (-x.1.U t + p.ρ * (-x.1.V t) / 2) / Real.sqrt p.q + n * p.r) -
            (p.C - (-y.1.U t + p.ρ * (-y.1.V t) / 2) / Real.sqrt p.q + n' * p.r) := by
        linear_combination -h1
      have e : Real.sqrt p.q / p.ρ * (p.ρ / Real.sqrt p.q) = 1 := by
        rw [div_mul_div_comm, mul_comm (Real.sqrt p.q), div_self (mul_ne_zero hρ hq)]
      rw [hc, ← key, ← mul_assoc, e, one_mul]
    have hn : ∀ u : ℝ, ‖cis u‖ = 1 := fun u => by
      unfold cis; exact Complex.norm_exp_ofReal_mul_I u
    have hV : cis (x.1.V t) = cis (y.1.V t) := dir_unique harg (hn _) (hn _)
    have hVX : ∀ e : PlaneRay, cis (e.V t) = cis (e.U t) * cis (e.X t) := fun e => by
      unfold cis PlaneRay.V
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hVX, hVX, hU] at hV
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hV
  have : Nonempty ℂ := ⟨0⟩
  exact inj_factor (P := J) hstd hF hX.aemeasurable (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE hinj

end IGBlueprint.PrintedIV
