import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.Lib.N59_2FinBV

/-! # Three tools for the change of chart at a bank point

A holomorphic extension across the diameter of a map of a half disc into the disc whose modulus
tends to one there, rational disc charts with the boundary point in the inner quarter, and the
transport of a zero boundary value between two arbitrary real intervals. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N30_2Fin

/-- The extension across the diameter. It has modulus one on the reals and more than one below. -/
theorem bankAny_reflected {Θ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ Θ (halfDisk r))
    (hm : MapsTo Θ (halfDisk r) (ball 0 1))
    (h1 : ∀ x ∈ Ioo (-r) r, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x : ℂ)) (𝓝 1)) :
    ∃ q > 0, q ≤ r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 q) ∧ EqOn F Θ (halfDisk q) ∧
      (∀ z ∈ ball (0 : ℂ) q, z.im = 0 → ‖F z‖ = 1) ∧ ∀ z ∈ ball (0 : ℂ) q, z.im < 0 → 1 < ‖F z‖ := by
  have h2 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), 1/2 < ‖Θ z‖ :=
    (h1 0 ⟨by linarith, hr⟩).eventually (lt_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨s, hs, hb⟩ := h2
  set t := min s r with ht
  have ht0 : 0 < t := lt_min hs hr
  have htr : t ≤ r := min_le_right _ _
  have hne : ∀ z ∈ halfDisk t, Θ z ≠ 0 := fun z hz h => by
    obtain ⟨hz1, hz2⟩ := mem_halfDisk.1 hz
    have := hb (by rw [Complex.ofReal_zero, dist_zero_right]; exact hz2.trans_le (min_le_left _ _)) hz1
    rw [h, norm_zero] at this
    linarith
  let g : ℂ → ℝ := fun z => -Real.log ‖Θ z‖
  have hg : Harmonic (halfDisk t) g := by
    intro z hz
    have ha : AnalyticAt ℂ Θ z := hd.analyticAt ((isOpen_halfDisk r).mem_nhds (halfDisk_mono htr hz))
    exact (ha.harmonicAt_log_norm (hne z hz)).neg
  have hg0 : ∀ x ∈ Ioo (-t) t, Tendsto g (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have := ((Real.continuousAt_log (one_ne_zero)).tendsto.comp (h1 x ⟨by linarith [hx.1], hx.2.trans_le htr⟩)).neg
    simpa using this
  obtain ⟨q, hq, hqt, u, huh, hug, hodd⟩ := exists_oddAcross ht0 hg hg0
  obtain ⟨L, hL, hLu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq huh
  let E : ℂ → ℂ := fun z => Complex.exp (-L z)
  have hEa : AnalyticOnNhd ℂ E (ball 0 q) := fun z hz => (hL z hz).neg.cexp
  have hEn : ∀ z ∈ ball (0:ℂ) q, ‖E z‖ = Real.exp (-u z) := fun z hz => by
    simp only [E, Complex.norm_exp, Complex.neg_re]
    rw [show (L z).re = u z from hLu hz]
  have hEne : ∀ z, E z ≠ 0 := fun z => Complex.exp_ne_zero _
  have hEΘ : ∀ z ∈ halfDisk q, ‖E z‖ = ‖Θ z‖ := fun z hz => by
    rw [hEn z hz.2, hug hz, neg_neg, Real.exp_log (norm_pos_iff.2 (hne z (halfDisk_mono hqt hz)))]
  obtain ⟨z₀, hz₀⟩ := halfDisk_nonempty hq
  let c : ℂ := Θ z₀ / E z₀
  have hquot : ∀ z ∈ halfDisk q, ‖Θ z / E z‖ = 1 := fun z hz => by
    rw [norm_div, hEΘ z hz, div_self (norm_ne_zero_iff.2 (hne z (halfDisk_mono hqt hz)))]
  have hconst : EqOn (fun z => Θ z / E z) (Function.const ℂ (Θ z₀ / E z₀)) (halfDisk q) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_halfDisk q) (isOpen_halfDisk q)
      ((hd.mono (halfDisk_mono (hqt.trans htr))).div (fun z hz => (hEa z hz.2).differentiableAt.differentiableWithinAt)
        (fun z _ => hEne z)) hz₀ ?_
    intro z hz
    simp only [Function.comp, mem_ofPred_eq, hquot z hz, hquot z₀ hz₀, le_refl]
  have hcn : ‖c‖ = 1 := hquot z₀ hz₀
  let F : ℂ → ℂ := fun z => c * E z
  have hF : ∀ z ∈ halfDisk q, F z = Θ z := fun z hz => by
    have h := hconst hz
    simp only [Function.const] at h
    change Θ z₀ / E z₀ * E z = Θ z
    rw [← h, div_mul_cancel₀ _ (hEne z)]
  have hFn : ∀ z ∈ ball (0:ℂ) q, ‖F z‖ = Real.exp (-u z) := fun z hz => by
    rw [norm_mul, hcn, one_mul, hEn z hz]
  refine ⟨q, hq, hqt.trans htr, F, fun z hz =>
    (analyticAt_const.mul (hEa z hz)).differentiableAt.differentiableWithinAt, hF, fun z hz him => ?_,
    fun z hz him => ?_⟩
  · have h := hodd z hz
    rw [show star z = z from Complex.conj_eq_iff_im.2 him] at h
    rw [hFn z hz, show u z = 0 by linarith]
    simp
  · have hzc : star z ∈ halfDisk q := by
      refine mem_halfDisk.2 ⟨?_, ?_⟩
      · change 0 < (conj z).im
        rw [Complex.conj_im]; linarith
      · rw [norm_star]; simpa using hz
    have h5 := hodd z hz
    have h7 : ‖F (star z)‖ < 1 := by
      rw [hF _ hzc]
      simpa using hm (halfDisk_mono (hqt.trans htr) hzc)
    rw [hFn _ hzc.2, h5, neg_neg, Real.exp_lt_one_iff] at h7
    rw [hFn z hz, Real.one_lt_exp_iff]
    linarith

theorem bankAny_cayInv_im {u : ℂ} (h : 1 + u ≠ 0) :
    (cayInv u).im = (1 - ‖u‖ ^ 2) / ‖1 + u‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hN : Complex.normSq (1 + u) ≠ 0 := (Complex.normSq_pos.2 h).ne'
  rw [cayInv, Complex.div_im]
  simp [Complex.normSq_apply] at hN ⊢
  field_simp
  ring

/-- `exists_discChart` with the boundary point in the inner quarter of the half disc. -/
theorem bankAny_discChart {ω : ℂ} (hω : ‖ω‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a ρ : ℚ) (w₀ : ℝ), |w₀| < (ρ : ℝ) / 4 ∧ discChart a w₀ = ω ∧
      MapsTo (discChart a) (halfDisk ρ) (ball ω δ ∩ ball 0 1) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, cis a₀ = ω := by
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ω).1 hω
    exact ⟨θ, hθ⟩
  have hc : ContinuousAt cay 0 := (differentiableAt_cay (by simp)).continuousAt
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.continuousAt_iff.1 hc (δ/2) (by positivity)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn hρ₀
  have hcis : Continuous cis := by unfold cis; fun_prop
  let g : ℝ → ℂ := fun a => cayInv (ω * cis (-a))
  have hga : g a₀ = 0 := by
    have : ω * cis (-a₀) = 1 := by
      rw [← ha₀, cis, cis, ← Complex.exp_add]; simp
    simp [g, this, cayInv]
  have hgc : ContinuousAt g a₀ := by
    have h1 : ω * cis (-a₀) = 1 := by
      rw [← ha₀, cis, cis, ← Complex.exp_add]; simp
    have h2 : ContinuousAt cayInv (ω * cis (-a₀)) := by
      rw [h1]
      unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    exact ContinuousAt.comp (f := fun a : ℝ => ω * cis (-a)) h2 (by fun_prop)
  have hev : ∀ᶠ a in 𝓝 a₀, ‖g a‖ < (ρ : ℝ) / 4 ∧ ‖cis a - ω‖ < δ/2 ∧ 1 + ω * cis (-a) ≠ 0 := by
    have h1 : ∀ᶠ a in 𝓝 a₀, ‖g a‖ < (ρ : ℝ) / 4 := by
      have h := hgc.norm
      refine h.eventually_lt continuousAt_const ?_
      rw [hga, norm_zero]; linarith
    have h2 : ∀ᶠ a in 𝓝 a₀, ‖cis a - ω‖ < δ/2 := by
      have h : ContinuousAt (fun a => ‖cis a - ω‖) a₀ := by fun_prop
      refine h.eventually_lt continuousAt_const ?_
      rw [ha₀, sub_self, norm_zero]; positivity
    have h3 : ∀ᶠ a in 𝓝 a₀, 1 + ω * cis (-a) ≠ 0 := by
      have h : ContinuousAt (fun a => 1 + ω * cis (-a)) a₀ := by fun_prop
      refine h.eventually_ne ?_
      rw [show ω * cis (-a₀) = 1 by rw [← ha₀, cis, cis, ← Complex.exp_add]; simp]
      norm_num
    filter_upwards [h1, h2, h3] with a x y z using ⟨x, y, z⟩
  obtain ⟨u, hu, hau, hbu⟩ := (mem_nhds_iff_exists_Ioo_subset.1 hev)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hau.1.trans hau.2)
  obtain ⟨h1, h2, h3⟩ := hbu ⟨ha1, ha2⟩
  set z := ω * cis (-a) with hz
  have hzn : ‖z‖ = 1 := by rw [hz, norm_mul, hω, norm_cis, one_mul]
  have him : (cayInv z).im = 0 := by rw [bankAny_cayInv_im h3, hzn]; simp
  have hreal : ((cayInv z).re : ℂ) = cayInv z := Complex.ext (by simp) (by simp [him])
  refine ⟨a, ρ, (cayInv z).re, ?_, ?_, ?_⟩
  · have : ‖((cayInv z).re : ℂ)‖ < (ρ : ℝ) / 4 := by rw [hreal]; exact h1
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  · rw [hreal, discChart, cay_cayInv h3, hz]
    rw [mul_left_comm, cis, cis, ← Complex.exp_add]; simp
  · intro w hw
    refine ⟨?_, mapsTo_discChart a hw.1⟩
    have hw2 := (mem_halfDisk.1 hw).2
    have h4 : ‖cay w - 1‖ < δ/2 := by
      have := hb (show dist w 0 < ρ₀ by rw [dist_zero_right]; exact hw2.trans hρ')
      rwa [cay_zero, dist_eq_norm] at this
    rw [mem_ball, dist_eq_norm]
    calc ‖discChart a w - ω‖ = ‖cis a * (cay w - 1) + (cis a - ω)‖ := by unfold discChart; ring_nf
      _ ≤ ‖cis a * (cay w - 1)‖ + ‖cis a - ω‖ := norm_add_le _ _
      _ < δ := by rw [norm_mul, norm_cis, one_mul]; linarith

end IGBlueprint.Lib.N30_2Fin

end

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

variable {G Ψ : ℂ → ℂ} {p q r ρ : ℝ}

/-- `bv_transport` without the correction and with any two real intervals which `G` respects. -/
theorem bankAny_transport (h : Germ G Ψ p q r ρ) {ε ε' : ℝ} (hε : ε ≤ r) (hε' : ε' < ρ)
    (hm : MapsTo G (ball (p : ℂ) ε) (ball (q : ℂ) ε')) {U V : Window}
    (hU : points U = ball (p : ℂ) ε ∩ H) (hV : ball (q : ℂ) ε' ∩ H ⊆ points V)
    {A B : Set ℝ} (hA : ∀ y ∈ A, (y : ℂ) ∈ ball (p : ℂ) ε) (hBo : IsOpen B)
    (hBb : ∀ y ∈ B, (y : ℂ) ∈ ball (q : ℂ) ε') (hAB : ∀ y ∈ A, (G y).re ∈ B)
    {hB : Fld V} (hb : boundaryValue hB B 0) :
    boundaryValue (pullAdd U G (fun _ => 0) hB) A 0 := by
  intro K hK hKH hKI Φ hΦK ⟨c, hc⟩
  have hsub : ball (p : ℂ) ε ⊆ ball (p : ℂ) r := ball_subset_ball hε
  have hUb : points U ⊆ ball (p : ℂ) r := by rw [hU]; exact inter_subset_left.trans hsub
  obtain ⟨K', hK', hK'H, hK'I, R, t₁, ht₁, ht₁1, hflat⟩ := flat_region (h.rhG.mono hε)
    (fun z hz => h.re z (hsub hz)) (A := A) (B := B) hA hBo hBb hAB hK (fun z hz => hKH hz)
    (fun z hz => hKI ⟨z, hz, rfl⟩)
  obtain ⟨C, hC⟩ := transport_sobolev h.rhΨ h.injΨ hε' R
  obtain ⟨A₀, hA₀⟩ := sob_ge_ofReal
  have hd : ∀ w ∈ K', ∀ t, 0 < t → t < t₁ → sq t w ∈ ball (q : ℂ) ρ := fun w hw t h0 h1 =>
    ball_subset_ball hε'.le ((hflat t h0 h1).2 w hw).2
  have hKr : ∀ t, 0 < t → t < t₁ → ∀ z ∈ K, sq t z ∈ ball (p : ℂ) r ∧ thS t G z ∈ K' :=
    fun t h0 h1 z hz => ⟨hsub ((hflat t h0 h1).1 z hz).1, ((hflat t h0 h1).1 z hz).2⟩
  -- the transported family
  let F : ℕ → PlaneTest := fun n => if hn : tn n < t₁ then
    ⟨trF Ψ q ρ (tn n) (Φ n),
      trF_contDiff h (tn_pos n).ne' hK' (Φ n).contDiff (hΦK n) (hKr _ (tn_pos n) hn)
        (fun w hw => hd w hw _ (tn_pos n) hn),
      hK'.of_isClosed_subset (isClosed_tsupport _)
        (trF_tsupport h (tn_pos n).ne' hK' (hΦK n) (hKr _ (tn_pos n) hn)), subset_univ _⟩ else 0
  have hF1 : ∀ n, tn n < t₁ → ⇑(F n) = trF Ψ q ρ (tn n) (Φ n) := fun n hn => by
    simp only [F, dif_pos hn]
    rfl
  have hF2 : ∀ n, ¬ tn n < t₁ → ⇑(F n) = 0 := fun n hn => by
    simp only [F, dif_neg hn]
    rfl
  have hFK : ∀ n, tsupport (F n) ⊆ K' := by
    intro n
    by_cases hn : tn n < t₁
    · rw [hF1 n hn]
      exact trF_tsupport h (tn_pos n).ne' hK' (hΦK n) (hKr _ (tn_pos n) hn)
    · rw [hF2 n hn, tsupport_zero]
      exact empty_subset _
  have hFb : ∃ c', ∀ n, sobolevSq 3 (F n) ≤ c' := by
    refine ⟨A₀ * (C * c.toNNReal), fun n => ?_⟩
    suffices hs : InteractingSLE.Sobolev.sobolevSq 3 (⇑(F n)) ≤ ((C * c.toNNReal : NNReal) : ENNReal) by
      have h0 := hA₀ _ (F n).contDiff (F n).hasCompactSupport _ hs
      push_cast at h0
      exact h0
    by_cases hn : tn n < t₁
    · have h1 := hC (tn n) (tn_pos n) (hn.le.trans ht₁1) (Φ n) (Φ n).contDiff
        (Φ n).hasCompactSupport (F n) (F n).contDiff K' hK'
        (fun w hw => ⟨((hflat _ (tn_pos n) hn).2 w hw).1,
          ball_subset_closedBall ((hflat _ (tn_pos n) hn).2 w hw).2⟩) (hFK n)
        (by rw [hF1 n hn]; exact eqOn_indicator)
      refine h1.trans ?_
      push_cast
      gcongr
      exact sob_le_ofReal (Φ n).contDiff (Φ n).hasCompactSupport (hc n)
    · have h1 : InteractingSLE.Sobolev.sobolevSq 3 (⇑(F n)) ≤ 27 * ∫⁻ x, ENNReal.ofReal (D3 (F n) x ^ 2) :=
        sobolevSq_le (F n).contDiff (F n).hasCompactSupport
      have h2 : ∀ x, D3 (F n) x = 0 := fun x => D3_eq_zero (by rw [hF2 n hn]; simp)
      simp only [h2] at h1
      refine h1.trans ?_
      simp
  obtain ⟨-, hlim⟩ := hb K' hK' hK'H (by rintro _ ⟨z, hz, rfl⟩; exact hK'I z hz) F hFK hFb
  have hev : ∀ᶠ n in atTop, tn n < t₁ := tendsto_tn.eventually (gt_mem_nhds ht₁)
  have hsupp : ∀ n, tn n < t₁ → tsupport (thinTest (Φ n) n) ⊆ points U := by
    intro n hn
    refine (thin_tsupport hK (hΦK n)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hU]
    refine ⟨((hflat _ (tn_pos n) hn).1 z hz).1, ?_⟩
    show 0 < (sq (tn n) z).im
    rw [sq_im]
    exact mul_pos (tn_pos n) (hKH hz)
  refine ⟨hev.mono hsupp, ?_⟩
  -- the pulled back field
  have hmU : MapsTo G (points U) (points V) := by
    intro z hz
    rw [hU] at hz
    exact hV ⟨hm hz.1, im_pos_of_re h.rhG h.re (hsub hz.1) hz.2⟩
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := U)
    (b := fun _ => 0) (h.rhG.diff.mono hUb) (h.injG.mono hUb) hmU continuousOn_const
  -- the pushed test is the thin transported test
  have hpush : ∀ n, tn n < t₁ → ∀ w, P (asTest U (thinTest (Φ n) n)) w = thinTest (F n) n w := by
    intro n hn w
    have ht := tn_pos n
    have hthin : thinTest (F n) n w = (tn n)⁻¹ * trF Ψ q ρ (tn n) (Φ n) (sq (tn n)⁻¹ w) := by
      rw [thin_eq, hF1 n hn]
    by_cases hw : w ∈ G '' points U
    · obtain ⟨z, hz, rfl⟩ := hw
      have h1 := hPj (asTest U (thinTest (Φ n) n)) z hz
      rw [asTest_thin (hsupp n hn)] at h1
      have hzb := hUb hz
      have hne : deriv G z ≠ 0 := fun h0 => by
        have := h.re z hzb
        rw [h0] at this
        simp at this
      have hdΨ : deriv Ψ (G z) * deriv G z = 1 := by
        have h2 := ((h.rhΨ.diff.differentiableAt (isOpen_ball.mem_nhds (h.maps hzb))).hasDerivAt.comp z
          (h.rhG.diff.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt)
        have h3 : (Ψ ∘ G) =ᶠ[𝓝 z] id := by
          filter_upwards [isOpen_ball.mem_nhds hzb] with y hy using h.left y hy
        exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id z)
      have hdom : sq (tn n)⁻¹ (G z) ∈ flatDom (tn n) q ρ := by
        show sq (tn n) (sq (tn n)⁻¹ (G z)) ∈ ball (q : ℂ) ρ
        rw [sq_sq' ht.ne']
        exact h.maps hzb
      rw [hthin, trF, indicator_of_mem hdom, thT, thS, thJ, sq_sq' ht.ne', h.left z hzb, ← mul_assoc,
        ← thin_eq, ← h1, mul_assoc, ← mul_pow, ← norm_mul, mul_comm (deriv G z), hdΨ]
      simp
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (hPs _ hh), hthin]
      by_contra hne
      have h1 : trF Ψ q ρ (tn n) (Φ n) (sq (tn n)⁻¹ w) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hwd : sq (tn n)⁻¹ w ∈ flatDom (tn n) q ρ := mem_of_indicator_ne_zero h1
      rw [trF, indicator_of_mem hwd, thT] at h1
      have hwd' : w ∈ ball (q : ℂ) ρ := by
        have : sq (tn n) (sq (tn n)⁻¹ w) ∈ ball (q : ℂ) ρ := hwd
        rwa [sq_sq' ht.ne'] at this
      have h2 := hΦK n (subset_tsupport _ (left_ne_zero_of_mul h1))
      have h3 := ((hflat _ ht hn).1 _ h2).1
      have h4 : sq (tn n) (thS (tn n) Ψ (sq (tn n)⁻¹ w)) = Ψ w := by
        rw [thS, sq_sq' ht.ne', sq_sq' ht.ne']
      have h5 : 0 < (sq (tn n) (thS (tn n) Ψ (sq (tn n)⁻¹ w))).im := by
        rw [sq_im]; exact mul_pos ht (hKH h2)
      rw [h4] at h3 h5
      exact hw ⟨Ψ w, by rw [hU]; exact ⟨h3, h5⟩, h.right hwd' (hsub h3)⟩
  refine hlim.congr' ?_
  filter_upwards [hev] with n hn
  have e1 : P (asTest U (thinTest (Φ n) n)) = asTest V (thinTest (F n) n) := by
    symm
    have h1 := Classical.epsilon_spec (p := fun φ : Test V => ∀ z, φ z = thinTest (F n) n z)
      ⟨P (asTest U (thinTest (Φ n) n)), hpush n hn⟩
    exact DFunLike.ext _ _ fun z => (h1 z).trans (hpush n hn z).symm
  rw [hPe, e1]
  simp

end IGBlueprint.Lib.N59_2Fin
