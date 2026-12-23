import IGBlueprint.Lib.N62_7FinClo
import IGBlueprint.Lib.N62_7FinGeoA
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 62.7: the winding of the slit chart around the seed

`qm p`: the Möbius coordinate of the half-plane with the seam at infinity. `exists_log_ph`: the slit chart seen from the seed
has a continuous logarithm in this coordinate. `wind`: between the two corners, along the outer boundary, it changes by
exactly one turn. `lim_seam`: it has the same limit at the seam from both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

/-- The coordinate with the seam at infinity. -/
def qm (p : ℝ) (y : ℂ) : Sph := translate p (exchange (pt y))

theorem qm_cont (p : ℝ) : Continuous (qm p) :=
  (N5_2.continuous_translate _).comp (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe)

theorem qm_zero (p : ℝ) : qm p 0 = pole := by unfold qm; rw [exchange_zero, translate_pole]

theorem qm_of_ne (p : ℝ) {y : ℂ} (hy : y ≠ 0) : qm p y = pt (-y⁻¹ + p) := by
  unfold qm; rw [exchange_of_ne hy, translate_pt]

theorem qm_real (p : ℝ) {y : ℝ} (hy : y ≠ 0) : qm p (y : ℂ) = realPt (-y⁻¹ + p) := by
  rw [qm_of_ne p (Complex.ofReal_ne_zero.2 hy)]
  show pt _ = pt _
  congr 1; push_cast; rfl

theorem qm_mem (p : ℝ) {y : ℂ} (hy : y ∈ Hc) : qm p y ∈ closure half := by
  have h : MapsTo (qm p) H half := fun y hy => by
    rw [qm_of_ne p (ne_zero_of_H hy)]
    refine ⟨_, ?_, rfl⟩
    have := N7_1F.J_mem hy
    show 0 < (-y⁻¹ + (p : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact this
  exact h.closure (qm_cont p) (mem_closure_uh hy)

theorem qm_ne (p : ℝ) (y : ℂ) : qm p y ≠ realPt p := fun h => by
  by_cases hy : y = 0
  · rw [hy, qm_zero] at h; exact OnePoint.coe_ne_infty _ h.symm
  · rw [qm_of_ne p hy] at h
    have h1 : -y⁻¹ + (p : ℂ) = p := pt_inj h
    exact inv_ne_zero hy (neg_eq_zero.1 (add_eq_right.1 h1))

/-- The slit chart seen from the seed, in this coordinate. -/
def ph (A : Curve) (z : ℂ) (p : ℝ) (y : ℂ) : ℂ := bb z (A.hydroChart (qm p y))

theorem Slit.mapsTo (S : Slit A z x e p) : MapsTo A.hydroChart (closure half) (closure half) := by
  intro q hq
  induction q using OnePoint.rec with
  | infty => rw [show A.hydroChart OnePoint.infty = pole from S.f_pole]; exact N17_2Chart.pole_mem
  | coe v =>
    have hv := closure_half_im hq
    rw [show A.hydroChart (v : Sph) = pt (hf A v) from S.f_pt hv]
    refine pt_mem_closure ?_
    have h1 : MapsTo (hf A) H Hc := fun w hw => H_sub (S.ext_sub_H (S.bij.mapsTo hw)).1
    have hc : IsClosed Hc := isClosed_le continuous_const Complex.continuous_im
    have : (𝓝[H] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hv)
    refine hc.mem_of_tendsto ((S.cont v hv).tendsto.mono_left (nhdsWithin_mono _ H_sub)) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using h1 hw

theorem ph_cont (S : Slit A z x e p) : ContinuousOn (ph A z p) Hc :=
  ((bb_cont S.seed).comp S.contF S.mapsTo).comp (qm_cont p).continuousOn fun _ hy => qm_mem p hy

theorem ph_ne (S : Slit A z x e p) (hT : LogLift z A T) {y : ℂ} (hy : y ∈ Hc) : ph A z p y ≠ 0 := fun h =>
  qm_ne p y (seed_only S hT (qm_mem p hy) (bb_eq_zero S.seed (S.mapsTo (qm_mem p hy)) h))

/-- **A continuous logarithm of the slit chart seen from the seed.** -/
theorem exists_log_ph (S : Slit A z x e p) (hT : LogLift z A T) :
    ∃ Λ : ℂ → ℂ, ContinuousOn Λ Hc ∧ ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y := by
  let r : ℂ → ℂ := fun v => (v.re : ℂ) + (|v.im| : ℝ) * Complex.I
  have hr : Continuous r := by
    refine (Complex.continuous_ofReal.comp Complex.continuous_re).add ?_
    exact (Complex.continuous_ofReal.comp (continuous_abs.comp Complex.continuous_im)).mul continuous_const
  have hm : ∀ v, r v ∈ Hc := fun v => by
    show 0 ≤ (r v).im
    simp only [r, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add]
    exact abs_nonneg _
  have hf : ∀ v ∈ Hc, r v = v := fun v hv => by
    have h0 : (0:ℝ) ≤ v.im := hv
    simp only [r, abs_of_nonneg h0]; exact Complex.re_add_im v
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex (E := ℂ) convex_univ isOpen_univ univ_nonempty (q := ph A z p ∘ r)
    ((ph_cont S).comp hr.continuousOn fun v _ => hm v) fun v _ => ph_ne S hT (hm v)
  refine ⟨ℓ, h1.mono (subset_univ _), fun y hy => ?_⟩
  rw [h2 y trivial]
  show ph A z p (r y) = _
  rw [hf y hy]

/-- The corner in this coordinate. -/
def yc (p : ℝ) (e : Side → ℝ) (s : Side) : ℝ := -(e s - p)⁻¹

theorem yc_ne (S : Slit A z x e p) (s : Side) : yc p e s ≠ 0 := neg_ne_zero.2 (inv_ne_zero (sub_ne_zero.2 (S.corner_ne s)))

theorem yc_sign (S : Slit A z x e p) : yc p e .right < 0 ∧ 0 < yc p e .left := by
  have h := S.mid
  constructor
  · exact neg_neg_of_pos (inv_pos.2 (sub_pos.2 h.2))
  · exact neg_pos.2 (inv_lt_zero.2 (sub_neg.2 h.1))

theorem qm_yc (S : Slit A z x e p) (s : Side) : qm p (yc p e s : ℂ) = realPt (e s) := by
  rw [qm_real p (yc_ne S s)]; unfold yc; congr 1; rw [inv_neg, inv_inv]; ring

/-- The outer boundary: the coordinate runs through infinity between the corners. -/
theorem outer (S : Slit A z x e p) {y : ℝ} (hy : y ∈ Ico (yc p e .right) (yc p e .left)) :
    qm p (y : ℂ) ∈ closure half \ realPt '' dropped p (e .left) (e .left) := by
  refine ⟨qm_mem p (ofReal_mem_Hc y), ?_⟩
  rintro ⟨v, hv, h⟩
  have hv' : v ∈ Icc (e .left) p := by
    rcases hv with hv | hv
    · rw [← uIcc_of_ge S.mid.1.le]; exact hv.1
    · rw [mem_singleton_iff.1 hv]; exact ⟨le_rfl, S.mid.1.le⟩
  by_cases h0 : y = 0
  · rw [h0, Complex.ofReal_zero, qm_zero] at h; exact OnePoint.coe_ne_infty _ h
  rw [qm_real p h0] at h
  have h1 := N43_3Fin.realPt_injective h
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · have := inv_lt_zero.2 h2
    linarith [hv'.2]
  · have h3 : y < (p - e .left)⁻¹ := by
      have := hy.2
      unfold yc at this
      rwa [← inv_neg, neg_sub] at this
    have h4 : 0 < p - e .left := sub_pos.2 S.mid.1
    have h5 : p - e .left < y⁻¹ := by
      rw [lt_inv_comm₀ h4 h2]; exact h3
    linarith [hv'.1]

theorem norm_outer (S : Slit A z x e p) {y : ℝ} (hy : y ∈ Icc (yc p e .right) (yc p e .left)) : ‖ph A z p (y : ℂ)‖ = 1 := by
  unfold ph
  by_cases h0 : y = 0
  · rw [h0, Complex.ofReal_zero, qm_zero, S.f_pole, bb_pole, norm_one]
  rw [qm_real p h0]
  by_cases h1 : -y⁻¹ + p ∈ Icc (e .left) (e .right)
  · have h2 : A.hydroChart (realPt (-y⁻¹ + p)) = realPt x := by
      refine (S.corner _).2 ?_
      rcases lt_or_gt_of_ne h0 with h2 | h2
      · right
        refine le_antisymm h1.2 ?_
        have h3 : yc p e .right ≤ y := hy.1
        unfold yc at h3
        have h4 : 0 < e .right - p := sub_pos.2 S.mid.2
        have h5 : (-y) ≤ (e .right - p)⁻¹ := by linarith
        have h6 : e .right - p ≤ (-y)⁻¹ := (le_inv_comm₀ (by linarith) h4).1 h5
        rw [inv_neg] at h6
        linarith
      · left
        refine le_antisymm ?_ h1.1
        have h3 : y ≤ yc p e .left := hy.2
        unfold yc at h3
        rw [← inv_neg, neg_sub] at h3
        have h4 : 0 < p - e .left := sub_pos.2 S.mid.1
        have h6 : p - e .left ≤ y⁻¹ := (le_inv_comm₀ h2 h4).1 h3
        linarith
    rw [h2]; exact bb_norm_real S.seed x
  · obtain ⟨-, h2⟩ := S.out_real h1
    rw [S.f_real, h2]; exact bb_norm_real S.seed _

/-- **Along the outer boundary the logarithm changes by one turn.** -/
theorem wind (S : Slit A z x e p) {Λ : ℂ → ℂ} (hc : ContinuousOn Λ Hc)
    (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ Λ (yc p e .left) = Λ (yc p e .right) + n * (2 * π * Complex.I) := by
  set a := yc p e .right
  set b := yc p e .left
  have hab : a < b := (yc_sign S).1.trans (yc_sign S).2
  have hinj := (geomStep A z x e p S).2.2 .left .left
  have hφ : ∀ y ∈ Ico a b, ∀ y' ∈ Ico a b, Complex.exp (Λ (y:ℂ)) = Complex.exp (Λ (y':ℂ)) → y = y' := by
    intro y hy y' hy' h
    rw [hΛ _ (ofReal_mem_Hc y), hΛ _ (ofReal_mem_Hc y')] at h
    have h1 := hinj (outer S hy) (outer S hy') (bb_inj S.seed (S.mapsTo (outer S hy).1) (S.mapsTo (outer S hy').1) h)
    unfold qm at h1
    have h2 := congrArg (translate (-(p:ℂ))) h1
    have h3 : ∀ q : Sph, translate (-(p:ℂ)) (translate p q) = q := fun q => by
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w =>
        show translate (-(p:ℂ)) (translate p (pt w)) = pt w
        rw [translate_pt, translate_pt]; congr 1; ring
    rw [h3, h3] at h2
    have h4 := congrArg exchange h2
    rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at h4
    exact Complex.ofReal_injective (pt_inj h4)
  have hre : ∀ y ∈ Icc a b, (Λ (y:ℂ)).re = 0 := fun y hy => by
    have h := norm_outer S hy
    rwa [← hΛ _ (ofReal_mem_Hc y), Complex.norm_exp, Real.exp_eq_one_iff] at h
  set t : ℝ → ℝ := fun y => (Λ (y:ℂ)).im
  have ht : ContinuousOn t (Icc a b) := Complex.continuous_im.comp_continuousOn
    (hc.comp Complex.continuous_ofReal.continuousOn fun y _ => ofReal_mem_Hc y)
  have hval : ∀ y ∈ Icc a b, Λ (y:ℂ) = (t y : ℝ) * Complex.I := fun y hy =>
    Complex.ext (by simp [hre y hy]) (by simp [t])
  have hbad : ∀ y ∈ Ico a b, ∀ y' ∈ Ico a b, ∀ m : ℤ, t y = t y' + m * (2 * π) → y = y' := by
    intro y hy y' hy' m h
    refine hφ y hy y' hy' ?_
    rw [hval y (Ico_subset_Icc_self hy), hval y' (Ico_subset_Icc_self hy'), h]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  have ha' : a ∈ Ico a b := ⟨le_rfl, hab⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Λ (b:ℂ) = Λ (a:ℂ) + n * (2 * π * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hΛ _ (ofReal_mem_Hc b), hΛ _ (ofReal_mem_Hc a)]
    unfold ph
    rw [qm_yc S .left, qm_yc S .right, (S.corner _).2 (.inl rfl), (S.corner _).2 (.inr rfl)]
  have htn : t b = t a + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa [t] using this
  refine ⟨n, ?_, hn⟩
  have hpi := Real.two_pi_pos
  -- a value of `t` cannot be attained at an inner point if it is a full turn away
  have hin : ∀ m : ℤ, m ≠ 0 → ∀ y ∈ Ioo a b, t y ≠ t a + m * (2 * π) := fun m _ y hy h =>
    hy.1.ne' (hbad y ⟨hy.1.le, hy.2⟩ a ha' m h)
  have hiv : ∀ c d : ℝ, c ∈ Icc a b → d ∈ Icc a b → c < d → ∀ r, (t c < r ∧ r < t d ∨ t d < r ∧ r < t c) → ∃ y ∈ Ioo c d, t y = r := by
    intro c d hc hd hcd r hr
    have h1 : ContinuousOn t (Icc c d) := ht.mono (Icc_subset_Icc hc.1 hd.2)
    rcases hr with hr | hr
    · exact intermediate_value_Ioo hcd.le h1 hr
    · exact intermediate_value_Ioo' hcd.le h1 hr
  have hI := left_mem_Icc.2 hab.le
  have hJ := right_mem_Icc.2 hab.le
  by_contra hcon
  push Not at hcon
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : n < -1 := lt_of_le_of_ne (by omega) hcon.2
    have h2 : (n:ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
    obtain ⟨y, hy, hy'⟩ := hiv a b hI hJ hab (t a - 2 * π) (.inr ⟨by rw [htn]; nlinarith, by linarith⟩)
    exact hin (-1) (by norm_num) y hy (by rw [hy']; push_cast; ring)
  · rw [h] at htn
    have h0 : t b = t a := by rw [htn]; simp
    set m := (a+b)/2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have hmI := Ioo_subset_Icc_self hm
    have h1 : t m ≠ t a := fun h => hm.1.ne' (hbad m ⟨hm.1.le, hm.2⟩ a ha' 0 (by rw [h]; simp))
    obtain ⟨y, hy, hy'⟩ := hiv a m hI hmI hm.1 ((t a + t m)/2) (by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩)
    obtain ⟨y', hy1, hy1'⟩ := hiv m b hmI hJ hm.2 ((t a + t m)/2) (by
      rw [h0]
      rcases lt_or_gt_of_ne h1 with h | h
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩)
    have := hbad y ⟨hy.1.le, hy.2.trans hm.2⟩ y' ⟨(hm.1.trans hy1.1).le, hy1.2⟩ 0 (by rw [hy', hy1']; simp)
    linarith [hy.2, hy1.1]
  · have h1 : 1 < n := lt_of_le_of_ne (by omega) (Ne.symm hcon.1)
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    obtain ⟨y, hy, hy'⟩ := hiv a b hI hJ hab (t a + 2 * π) (.inl ⟨by linarith, by rw [htn]; nlinarith⟩)
    exact hin 1 one_ne_zero y hy (by rw [hy']; push_cast; ring)

/-- **The logarithm has the same limit at the seam from both sides**, if the seam is not sent to the seed. -/
theorem lim_seam (S : Slit A z x e p) (hz : A.hydroChart (realPt p) ≠ pt z) {Λ : ℂ → ℂ} (hc : ContinuousOn Λ Hc)
    (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) :
    ∃ c : ℂ, Tendsto (fun y : ℝ => Λ y) atTop (𝓝 c) ∧ Tendsto (fun y : ℝ => Λ y) atBot (𝓝 c) := by
  set φ₀ := bb z (A.hydroChart (realPt p))
  have h0 : φ₀ ≠ 0 := fun h => hz (bb_eq_zero S.seed (S.mapsTo (Slit.realPt_closure p)) h)
  -- the limit of the chart at infinity
  have hq : Tendsto (qm p) (comap norm atTop) (𝓝 (realPt p)) := by
    have h1 : Tendsto (fun y : ℂ => exchange (pt y)) (comap norm atTop) (𝓝 (pt 0)) := by
      rw [← exchange_pole]
      refine (N17_2Rev.continuous_exchange.tendsto pole).comp ?_
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rwa [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h2
    have h2 := ((N5_2.continuous_translate (p:ℂ)).tendsto (pt 0)).comp h1
    rw [translate_pt, zero_add] at h2
    exact h2
  have hlim : Tendsto (ph A z p) (comap norm atTop ⊓ 𝓟 Hc) (𝓝 φ₀) := by
    have h1 := ((bb_cont S.seed).comp S.contF S.mapsTo) (realPt p) (Slit.realPt_closure p)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq.mono_left inf_le_left, ?_⟩)
    exact eventually_inf_principal.2 (Eventually.of_forall fun y hy => qm_mem p hy)
  have hnear : ∀ᶠ y in comap norm atTop ⊓ 𝓟 Hc, ph A z p y / φ₀ ∈ Complex.slitPlane := by
    have h1 := hlim.div_const φ₀
    rw [div_self h0] at h1
    exact h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ y ∈ Hc, R < ‖y‖ → ph A z p y / φ₀ ∈ Complex.slitPlane := by
    obtain ⟨s, hs, hs'⟩ := mem_comap.1 (eventually_inf_principal.1 hnear)
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun y hy h => hs' (hR _ ((le_max_left _ _).trans h.le)) hy⟩
  set S' : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi R ×ˢ Icc 0 π)
  have hS' : IsPreconnected S' := by
    refine IsPreconnected.image (isPreconnected_Ioi.prod isPreconnected_Icc) _ (Continuous.continuousOn ?_)
    fun_prop
  have hS1 : ∀ y ∈ S', y ∈ Hc ∧ R < ‖y‖ := by
    rintro _ ⟨⟨ρ, t⟩, ⟨h1, h2⟩, rfl⟩
    have h1' : R < ρ := h1
    have h3 : 0 < ρ := hR0.trans h1'
    constructor
    · show 0 ≤ ((ρ : ℂ) * Complex.exp (t * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg h3.le (Real.sin_nonneg_of_mem_Icc h2)
    · show R < ‖(ρ : ℂ) * Complex.exp (t * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
      exact h1'
  have hS2 : ∀ y : ℝ, R < |y| → (y : ℂ) ∈ S' := by
    intro y hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hy
      exact ⟨⟨y, 0⟩, ⟨hy, ⟨le_rfl, Real.pi_pos.le⟩⟩, by simp⟩
    · rw [abs_of_nonpos h] at hy
      exact ⟨⟨-y, π⟩, ⟨hy, ⟨Real.pi_pos.le, le_rfl⟩⟩, by simp⟩
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq hS' (f₁ := Λ)
    (f₂ := fun y => Complex.log (ph A z p y / φ₀) + Complex.log φ₀)
    (hc.mono fun y hy => (hS1 y hy).1)
    ((ContinuousOn.clog (((ph_cont S).mono fun y hy => (hS1 y hy).1).div_const _) fun y hy =>
      hR y (hS1 y hy).1 (hS1 y hy).2).add continuousOn_const) fun y hy => by
        rw [hΛ y (hS1 y hy).1, Complex.exp_add, Complex.exp_log h0,
          Complex.exp_log (Complex.slitPlane_ne_zero (hR y (hS1 y hy).1 (hS1 y hy).2)), div_mul_cancel₀ _ h0]
  have key : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => |y|) l atTop →
      Tendsto (fun y : ℝ => Λ y) l (𝓝 (Complex.log φ₀ + n * (2 * π * Complex.I))) := by
    intro l hl
    have h1 : Tendsto (fun y : ℝ => (y : ℂ)) l (comap norm atTop ⊓ 𝓟 Hc) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall fun y => ofReal_mem_Hc y)⟩
      refine hl.congr fun y => ?_
      show |y| = ‖(y:ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : Tendsto (fun y : ℝ => ph A z p y / φ₀) l (𝓝 1) := by
      have := (hlim.comp h1).div_const φ₀
      rwa [div_self h0] at this
    have h3 := (h2.clog Complex.one_mem_slitPlane).add_const (Complex.log φ₀ + n * (2 * π * Complex.I))
    rw [Complex.log_one, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop R)] with y hy
    rw [hn _ (hS2 y hy)]; ring
  exact ⟨_, key _ tendsto_abs_atTop_atTop, key _ tendsto_abs_atBot_atTop⟩

end IGBlueprint.Lib.N62_7Fin
