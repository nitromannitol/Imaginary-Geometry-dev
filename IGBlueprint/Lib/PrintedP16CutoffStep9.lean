import IGBlueprint.Lib.PrintedP16CutoffStep9Tools

/-!
# Components cut off by the path: the explicit form of the corrected mean

`step9`: at a time before the cut, the corrected mean read in the normalized chart is given by the
arguments of `1 - h / tip` and `1 - h / mark` and by two logarithms which are regular in the disk,
up to a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace)

theorem step9 : Step9 := by
  intro p e F LF LD S t hp h hb ht y tip mark
  have hg := h.1
  have hD : IsOpen D := isOpen_ball
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hf := N24_3Fin.ray_spec hg ht.le
  obtain ⟨-, hex, hj⟩ := N24_3Fin.ray_trace hg ht.le
  have hK := hull_trace hg ht.le
  have hexo : IsOpen (e.exterior t) := hex ▸ hK.isOpen_ext
  have hjd : DifferentiableOn ℂ (e.jCoord t) (e.exterior t) := by
    rw [hex, hj]
    exact hK.J_diff
  have hm : MapsTo F D (e.exterior t) := h.mapsTo ht
  have hFd : DifferentiableOn ℂ F D := by
    obtain ⟨-, V, -, hF, -⟩ := h
    exact hF.2.1
  have hQs := N21_3.extLog_Q_spec hf
  have hLs := N21_3.extLog_L_spec hf
  obtain ⟨Q0, hQ0⟩ : ∃ q : ℂ → ℂ,
      q = e.extLog t (fun x => x * e.jCoord t x / Real.exp t) := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ q : ℂ → ℂ,
      q = e.extLog t (fun x => -x ^ 2 * deriv (e.jCoord t) x / Real.exp t) := ⟨_, rfl⟩
  simp only [← hQ0] at hQs
  simp only [← hL0] at hLs
  obtain ⟨hQd, -, hQe⟩ := hQs
  obtain ⟨hLd, -, hLe⟩ := hLs
  -- the two logarithms of the chart map
  obtain ⟨Lp, hLp⟩ : ∃ g : ℂ → ℂ, g = fun x => Q0 (F x) + (t : ℂ) - LF x := ⟨_, rfl⟩
  obtain ⟨Ld, hLd'⟩ : ∃ g : ℂ → ℂ,
      g = fun x => L0 (F x) + (t : ℂ) + LD x - (LF x + LF x) - (π : ℂ) * Complex.I := ⟨_, rfl⟩
  have hLpd : DifferentiableOn ℂ Lp D := by
    rw [hLp]
    exact ((hQd.comp hFd hm).add_const _).sub hb.1
  have hLdd : DifferentiableOn ℂ Ld D := by
    rw [hLd']
    exact ((((hLd.comp hFd hm).add_const _).add hb.2.1).sub (hb.1.add hb.1)).sub_const _
  have hne : ∀ x ∈ D, F x ≠ 0 := fun x hx => by
    rw [← (hb.2.2 x hx).1]
    exact Complex.exp_ne_zero _
  have he : ((Real.exp t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have hLpe : ∀ x ∈ D, Complex.exp (Lp x) = psi e F t x := fun x hx => by
    have h1 := hne x hx
    have h2 : psi e F t x = e.jCoord t (F x) := rfl
    rw [hLp, h2]
    dsimp only
    rw [Complex.exp_sub, Complex.exp_add, hQe _ (hm hx), (hb.2.2 x hx).1, ← Complex.ofReal_exp]
    field_simp
  have hLde : ∀ x ∈ D, Complex.exp (Ld x) = deriv (psi e F t) x := fun x hx => by
    have h1 := hne x hx
    have hc : deriv (psi e F t) x = deriv (e.jCoord t) (F x) * deriv F x :=
      ((hjd.differentiableAt (hexo.mem_nhds (hm hx))).hasDerivAt.comp x
        (hFd.differentiableAt (hD.mem_nhds hx)).hasDerivAt).deriv
    rw [hLd', hc]
    dsimp only
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      hLe _ (hm hx), (hb.2.2 x hx).1, (hb.2.2 x hx).2, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
    field_simp
  -- the normalization
  obtain ⟨o, c, ho, hc, -, hna⟩ := h.norm_aut ht
  have ho0 : o ≠ 0 := norm_ne_zero_iff.1 (by rw [ho]; exact one_ne_zero)
  have hcc : 1 - conj c * c ≠ 0 := aut_den hc hc.le
  have hoo : conj o * o = 1 := by
    rw [Complex.conj_mul', ho]
    simp
  have hy : y = -(o * c) := by
    show norm e F t 0 = _
    rw [hna]
    simp [aut]
  have hyn : ‖y‖ < 1 := by
    rw [hy, norm_neg, norm_mul, ho, one_mul]
    exact hc
  have hhm : ∀ x, hmap e F t x = o * ((psi e F t x - c) / (1 - conj c * psi e F t x)) :=
    fun x => by rw [hmap, hna, aut]
  have hpn : ∀ x ∈ D, ‖psi e F t x‖ < 1 := fun x hx => (h.psi_mem ht hx).1.1
  have hden : ∀ x ∈ D, 1 - conj c * psi e F t x ≠ 0 := fun x hx => aut_den hc (hpn x hx).le
  have hhn : ∀ x ∈ D, ‖hmap e F t x‖ < 1 := fun x hx => by
    rw [hmap, hna]
    exact aut_lt ho hc (hpn x hx)
  obtain ⟨w, hw⟩ : ∃ g : ℂ → ℂ, g = fun x => 1 - conj y * hmap e F t x := ⟨_, rfl⟩
  have hws : ∀ x ∈ D, w x ∈ Complex.slitPlane := fun x hx => by
    rw [hw]
    refine one_sub_mem_slit ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hhn x hx).le).trans_lt hyn
  have hwe : ∀ x ∈ D, w x = (1 - conj c * c) / (1 - conj c * psi e F t x) := fun x hx => by
    have h1 := hden x hx
    have h2 : conj y = -(conj o * conj c) := by rw [hy, map_neg, map_mul]
    have h3 : w x = 1 + conj c * ((psi e F t x - c) / (1 - conj c * psi e F t x)) := by
      rw [hw]
      dsimp only
      rw [h2, hhm]
      linear_combination (conj c * ((psi e F t x - c) / (1 - conj c * psi e F t x))) * hoo
    rw [h3, eq_div_iff h1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have hhy : ∀ x ∈ D, hmap e F t x - y = o * psi e F t x * w x := fun x hx => by
    have h1 := hden x hx
    have h1' : 1 - psi e F t x * conj c ≠ 0 := by rwa [mul_comm]
    rw [hhm, hwe x hx, hy]
    field_simp
    ring
  have hhd : DifferentiableOn ℂ (hmap e F t) D := fun x hx => by
    have h1 : DifferentiableAt ℂ (psi e F t) x := (h.psi_diff ht).differentiableAt (hD.mem_nhds hx)
    have h2 : hmap e F t = aut o c ∘ psi e F t := funext fun z => by rw [hmap, hna]; rfl
    rw [h2]
    exact ((aut_differentiableAt hc (hpn x hx).le).comp x h1).differentiableWithinAt
  have hhder : ∀ x ∈ D, deriv (hmap e F t) x =
      o * (1 - conj c * c) / (1 - conj c * psi e F t x) ^ 2 * deriv (psi e F t) x := fun x hx => by
    have h1 := hden x hx
    have h2 : HasDerivAt (aut o c) (o * (1 - conj c * c) / (1 - conj c * psi e F t x) ^ 2)
        (psi e F t x) := by
      have h3 := (((hasDerivAt_id (psi e F t x)).sub_const c).div
        (((hasDerivAt_id (psi e F t x)).const_mul (conj c)).const_sub 1) h1).const_mul o
      refine h3.congr_deriv ?_
      simp only [id_eq]
      ring
    have h4 : hmap e F t = aut o c ∘ psi e F t := funext fun z => by rw [hmap, hna]; rfl
    rw [h4]
    exact (h2.comp x ((h.psi_diff ht).differentiableAt (hD.mem_nhds hx)).hasDerivAt).deriv
  have hwd : DifferentiableOn ℂ w D := by
    rw [hw]
    exact (differentiableOn_const 1).sub (hhd.const_mul (conj y))
  have hwl : DifferentiableOn ℂ (fun x => Complex.log (w x)) D := hwd.clog hws
  have hw0 : ∀ x ∈ D, w x ≠ 0 := fun x hx => Complex.slitPlane_ne_zero (hws x hx)
  obtain ⟨P, hP⟩ : ∃ g : ℂ → ℂ, g = fun x =>
      Lp x + Complex.log (w x) + Complex.log (w x) + Complex.log o := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ g : ℂ → ℂ, g = fun x =>
      Ld x + Complex.log (w x) + Complex.log (w x) + Complex.log o -
        Complex.log (1 - conj c * c) := ⟨_, rfl⟩
  -- the two arguments of the singularities
  have hsplit : ∀ T : ℂ, ‖T‖ = 1 → ∃ κ : ℝ, ∀ x ∈ D,
      (1 - hmap e F t x / aut o c T).arg = (1 - psi e F t x / T).arg + (w x).arg + κ := by
    intro T hT
    have hT0 : T ≠ 0 := norm_ne_zero_iff.1 (by rw [hT]; exact one_ne_zero)
    have hTc : T - c ≠ 0 := sub_ne_zero.2 fun h1 => by rw [← h1, hT] at hc; exact lt_irrefl _ hc
    have hTd : 1 - conj c * T ≠ 0 := aut_den hc hT.le
    have hA : ‖aut o c T‖ = 1 := aut_one ho hc hT
    have hfs : ∀ x ∈ D, 1 - hmap e F t x / aut o c T ∈ Complex.slitPlane := fun x hx =>
      one_sub_mem_slit (by rw [norm_div, hA, div_one]; exact hhn x hx)
    have hgs : ∀ x ∈ D, 1 - psi e F t x / T ∈ Complex.slitPlane := fun x hx =>
      one_sub_mem_slit (by rw [norm_div, hT, div_one]; exact hpn x hx)
    have hid : ∀ x ∈ D, 1 - hmap e F t x / aut o c T =
        T / (T - c) * ((1 - psi e F t x / T) * w x) := fun x hx => by
      have h1 := hden x hx
      have h1' : 1 - psi e F t x * conj c ≠ 0 := by rwa [mul_comm]
      rw [hhm, hwe x hx, aut]
      field_simp
      ring
    obtain ⟨G, hG⟩ : ∃ g : ℂ → ℂ, g = fun x => Complex.log (1 - hmap e F t x / aut o c T) -
        Complex.log (1 - psi e F t x / T) - Complex.log (w x) := ⟨_, rfl⟩
    have hGd : DifferentiableOn ℂ G D := by
      rw [hG]
      exact ((((differentiableOn_const 1).sub (hhd.div_const _)).clog hfs).sub
        (((differentiableOn_const 1).sub ((h.psi_diff ht).div_const _)).clog hgs)).sub hwl
    have hGe : ∀ x ∈ D, Complex.exp (G x) = T / (T - c) := fun x hx => by
      have h1 := Complex.slitPlane_ne_zero (hgs x hx)
      have h2 := hw0 x hx
      rw [hG]
      dsimp only
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hfs x hx)),
        Complex.exp_log h1, Complex.exp_log h2, hid x hx, div_div, mul_div_cancel_right₀]
      exact mul_ne_zero h1 h2
    refine ⟨(G 0).im, fun x hx => ?_⟩
    have h1 := congrArg Complex.im (const_of_exp hGd hGe hx h0)
    have h2 : (G x).im = (1 - hmap e F t x / aut o c T).arg - (1 - psi e F t x / T).arg -
        (w x).arg := by
      rw [hG]
      simp only [Complex.sub_im, Complex.log_im]
    linarith
  have htip : tip = aut o c (cis (-e.U t)) := by
    show norm e F t _ = _
    rw [hna]
  have hmark : mark = aut o c (cis (-e.V t)) := by
    show norm e F t _ = _
    rw [hna]
    congr 2
    unfold PlaneRay.V
    ring
  obtain ⟨κT, hT⟩ := hsplit _ (norm_cis_one (-e.U t))
  obtain ⟨κB, hB⟩ := hsplit _ (norm_cis_one (-e.V t))
  refine ⟨P, Q, p.C - (-e.U t + p.ρ * (-e.V t) / 2) / Real.sqrt p.q + 2 / Real.sqrt p.q * κT +
    p.ρ / Real.sqrt p.q * κB - p.a * o.arg + p.σ * o.arg - p.σ * (1 - conj c * c).arg -
    2 * π * p.σ, ?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [hP]
    exact ((hLpd.add hwl).add hwl).add_const _
  · rw [hQ]
    exact (((hLdd.add hwl).add hwl).add_const _).sub_const _
  · have h2 : 1 - conj y * hmap e F t x = w x := by rw [hw]
    rw [hP]
    dsimp only
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, hLpe x hx,
      Complex.exp_log (hw0 x hx), Complex.exp_log ho0, hhy x hx, h2]
    ring
  · have h1 := hden x hx
    rw [hQ]
    dsimp only
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add, hLde x hx,
      Complex.exp_log (hw0 x hx), Complex.exp_log ho0, Complex.exp_log hcc, hhder x hx,
      hwe x hx]
    field_simp
  · have e1 : Ht p e F LF LD t x =
        (CircleWord.reciprocal (-e.U t) (-e.V t) p.ρ).harmonic p.q p.C (psi e F t x) +
          p.a * (Lp x).im - p.σ * (Ld x).im + p.b * (Lp x).re - 2 * π * p.σ := by
      have h2 : e.jCoord t (F x) = psi e F t x := rfl
      have h3 : p.A = p.a - 2 * p.σ := by unfold Seed.a; ring
      unfold Ht corrected PlaneRay.extMean
      simp only [PlaneRay.chartTerm, PlaneRay.lifted, ← hQ0, ← hL0, h2, hLp, hLd',
        Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.mul_I_im]
      rw [h3]
      ring
    have hPim : (P x).im = (Lp x).im + (w x).arg + (w x).arg + o.arg := by
      rw [hP]
      simp only [Complex.add_im, Complex.log_im]
    have hQim : (Q x).im = (Ld x).im + (w x).arg + (w x).arg + o.arg - (1 - conj c * c).arg := by
      rw [hQ]
      simp only [Complex.add_im, Complex.sub_im, Complex.log_im]
    have hlog : Real.log ‖psi e F t x‖ = (Lp x).re := by
      rw [← hLpe x hx, Complex.norm_exp, Real.log_exp]
    have hTa : (1 - psi e F t x * cis (- -e.U t)).arg =
        (1 - hmap e F t x / tip).arg - (w x).arg - κT := by
      rw [htip, hT x hx, neg_neg, ← cis_neg_inv (e.U t), ← div_eq_mul_inv]
      ring
    have hBa : (1 - psi e F t x * cis (- -e.V t)).arg =
        (1 - hmap e F t x / mark).arg - (w x).arg - κB := by
      rw [hmark, hB x hx, neg_neg, ← cis_neg_inv (e.V t), ← div_eq_mul_inv]
      ring
    rw [e1, word_harmonic, hTa, hBa, hPim, hQim, hlog]
    linear_combination (-(w x).arg) * two_a p hp

end IGBlueprint.PrintedIV.Cutoff
