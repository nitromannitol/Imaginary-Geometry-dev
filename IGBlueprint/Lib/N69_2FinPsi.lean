import IGBlueprint.Lib.N69_2FinWnd

/-!
# Node 69.2: the lifted chart

`Shs`: the logarithm `Λ` of the slit chart in the coordinate `qm p`, normalised so that the eastern bank lies on the sheet `0`; then the western bank lies on the sheet `1`.
`psi`: the lifted chart. `psi_cont`, `psi_cover`, `psi_inj`: it is continuous on the closed half-plane, it covers the slit chart, and it is injective.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ} {Λ : ℂ → ℂ} {τ : Side → ℝ} {σ : Side → ℝ → ℝ} {N : ℤ}

/-- The sheet of a bank. -/
def shOf (s : Side) : ℤ := if s = .left then 1 else 0

/-- The normalised logarithm of the slit chart. -/
structure Shs (A : Curve) (z : ℂ) (x : ℝ) (e : Side → ℝ) (p : ℝ) (T : ℝ → ℂ) (Λ : ℂ → ℂ) (τ : Side → ℝ) (σ : Side → ℝ → ℝ) (N : ℤ) : Prop where
  slit : Slit A z x e p
  log : LogLift z A T
  cont : ContinuousOn Λ Hc
  exp : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y
  clk : ∀ s, BankClock A p (e s) (τ s) (σ s)
  bank : ∀ s, ∀ θ ∈ Ioc (0:ℝ) 1, Λ (yb p (e s) θ : ℂ) = T (σ s θ) + shOf s * (2 * π * Complex.I)
  turn : Turn Λ p e N

theorem yb_one (p : ℝ) (e : Side → ℝ) (s : Side) : yb p (e s) 1 = yc p e s := by unfold yb yc; rw [one_mul]

theorem exists_shs (S : Slit A z x e p) (hT : LogLift z A T) : ∃ Λ τ σ N, Shs A z x e p T Λ τ σ N := by
  obtain ⟨Λ₀, hc, hΛ⟩ := exists_log_ph S hT
  choose τ σ hσ using fun s => bank_clock S hT s
  choose m hm using fun s => exists_sheet S hT hc hΛ (hσ s)
  let Λ : ℂ → ℂ := fun y => Λ₀ y - m .right * (2 * π * Complex.I)
  have hc' : ContinuousOn Λ Hc := hc.sub continuousOn_const
  have hΛ' : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y := fun y hy => by
    rw [← hΛ y hy]
    have := exp_sheet (Λ y) (m .right)
    rw [← this]; congr 1; simp only [Λ]; ring
  obtain ⟨N, hN⟩ := exists_turn S hc' hΛ'
  have h1 : ∀ s, Λ (yc p e s : ℂ) = T 1 + (m s - m .right) * (2 * π * Complex.I) := fun s => by
    have h2 := hm s 1 ⟨one_pos, le_rfl⟩
    rw [yb_one, (hσ s).one] at h2
    simp only [Λ]; rw [h2]; ring
  have h2 : m .left = m .right + 1 := by
    have h3 := hN.one
    rw [h1, h1] at h3
    simp at h3
    have h4 : ((m .left : ℝ) - m .right) = 1 := h3
    have h6 : ((m .left : ℤ) : ℝ) = ((m .right + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h6
  refine ⟨Λ, τ, σ, N, S, hT, hc', hΛ', hσ, fun s θ hθ => ?_, hN⟩
  simp only [Λ]
  rw [hm s θ hθ]
  cases s
  · rw [h2]; unfold shOf; push_cast; simp; ring
  · unfold shOf; simp

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

/-- The value at the seam is the same from both banks. -/
theorem seam_eq : lm T 1 (τ .left) = lm T 0 (τ .right) := by
  have S := h.slit
  have hT := h.log
  by_cases hz : A.hydroChart (realPt p) = pt z
  · rw [(bank_start S hT (h.clk .left)).2.1 hz, (bank_start S hT (h.clk .right)).2.1 hz, lm_zero, lm_zero]
  · have h0 : ∀ s, τ s ≠ 0 := fun s h1 => hz ((bank_start S hT (h.clk s)).2.2 h1)
    obtain ⟨c, hc⟩ := lim_seam S hz h.cont h.exp
    have h2 := fun s => sheet_lim S hT (h.clk s) (h0 s) (h.bank s) hc
    have h3 : ∀ s, 0 < τ s := fun s => lt_of_le_of_ne (h.clk s).tau.1 (Ne.symm (h0 s))
    rw [lm_pos _ (h3 _), lm_pos _ (h3 _)]
    have h4 := (h2 .left).trans (h2 .right).symm
    exact congrArg up h4

end Shs

open scoped Classical in
/-- **The lifted chart.** -/
def psi (T : ℝ → ℂ) (Λ : ℂ → ℂ) (τ : Side → ℝ) (p : ℝ) : SphereMap := fun q => if q = realPt p then lm T 0 (τ .right) else up (Λ (iq p q))

theorem psi_of {q : Sph} (hq : q ≠ realPt p) : psi T Λ τ p q = up (Λ (iq p q)) := by unfold psi; exact ite_eq_right hq
theorem psi_seam : psi T Λ τ p (realPt p) = lm T 0 (τ .right) := by unfold psi; exact ite_eq_left rfl
theorem psi_qm (y : ℂ) : psi T Λ τ p (qm p y) = up (Λ y) := by rw [psi_of (qm_ne p y), iq_qm]

theorem iq_mem {q : Sph} (hq : q ∈ closure half) (h : q ≠ realPt p) : iq p q ∈ Hc := by
  have hm : MapsTo (translate (-(p:ℂ))) (closure half) (closure half) :=
    MapsTo.closure (fun q hq => by
      obtain ⟨v, hv, rfl⟩ := hq
      rw [translate_pt]; refine ⟨_, ?_, rfl⟩
      show 0 < (v + -(p:ℂ)).im
      simp; exact hv) (N5_2.continuous_translate _)
  have h1 := hm hq
  have h2 := tr_ne h
  show 0 ≤ (wc _).im
  have h3 := N17_2Raw.mapsTo_exchange h1
  rw [exchange_eq h2] at h3
  exact closure_half_im h3

theorem iq_cont {q : Sph} (h : q ≠ realPt p) : ContinuousAt (iq p) q :=
  ContinuousAt.comp (f := translate (-(p:ℂ))) (continuousAt_wc (tr_ne h)) (N5_2.continuous_translate _).continuousAt

/-- The chart at infinity of the coordinate. -/
theorem ph_lim (S : Slit A z x e p) : Tendsto (ph A z p) (comap norm atTop ⊓ 𝓟 Hc) (𝓝 (bb z (A.hydroChart (realPt p)))) := by
  have hq : Tendsto (qm p) (comap norm atTop) (𝓝 (realPt p)) := by
    have h1 : Tendsto (fun y : ℂ => exchange (pt y)) (comap norm atTop) (𝓝 (pt 0)) := by
      rw [← exchange_pole]
      refine (N17_2Rev.continuous_exchange.tendsto pole).comp ?_
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rwa [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h2
    have h2 := ((N5_2.continuous_translate (p:ℂ)).tendsto (pt 0)).comp h1
    rw [translate_pt, zero_add] at h2
    exact h2
  have h1 := ((bb_cont S.seed).comp S.contF S.mapsTo) (realPt p) (Slit.realPt_closure p)
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq.mono_left inf_le_left, ?_⟩)
  exact eventually_inf_principal.2 (Eventually.of_forall fun y hy => qm_mem p hy)

/-- `iq` runs to infinity at the seam. -/
theorem iq_lim (p : ℝ) : Tendsto (iq p) (𝓝[closure half \ {realPt p}] (realPt p)) (comap norm atTop ⊓ 𝓟 Hc) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · have h1 : Tendsto (fun q => exchange (translate (-(p:ℂ)) q)) (𝓝[closure half \ {realPt p}] (realPt p)) (𝓝[≠] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := ((N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate (-(p:ℂ)))).tendsto (realPt p)).mono_left
          (nhdsWithin_le_nhds (s := closure half \ {realPt p}))
        have h3 : (exchange ∘ translate (-(p:ℂ))) (realPt p) = pole := by
          show exchange (translate (-(p:ℂ)) (pt p)) = pole
          rw [translate_pt, add_neg_cancel, exchange_zero]
        rw [h3] at h2; exact h2
      · filter_upwards [self_mem_nhdsWithin] with q hq h4
        rw [exchange_eq (tr_ne hq.2)] at h4
        exact OnePoint.coe_ne_infty _ h4
    have h2 : comap ((↑) : ℂ → OnePoint ℂ) (𝓝[≠] (OnePoint.infty : OnePoint ℂ)) = comap norm atTop := by
      rw [OnePoint.nhdsNE_infty_eq, Filter.comap_map OnePoint.coe_injective, Filter.coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    rw [← h2, tendsto_comap_iff]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact exchange_eq (tr_ne hq.2)
  · filter_upwards [self_mem_nhdsWithin] with q hq using iq_mem hq.1 hq.2

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

/-- On a bank the lifted chart runs along the lift of the stem. -/
theorem psi_bank (s : Side) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) : psi T Λ τ p (realPt (p + θ * (e s - p))) = lm T (shOf s) (σ s θ) := by
  rcases hθ.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, add_zero, psi_seam, (h.clk s).zero]
    cases s
    · exact h.seam_eq.symm
    · rfl
  · rw [← qm_yb (h.slit.corner_ne s) h0, psi_qm, h.bank s θ ⟨h0, hθ.2⟩, lm_pos _ ((h.clk s).pos h.slit ⟨h0, hθ.2⟩).1]

/-- **The lifted chart covers the slit chart.** -/
theorem psi_cover {q : Sph} (hq : q ∈ closure half) : coverOut (-z⁻¹) (psi T Λ τ p q) = A.hydroChart q := by
  obtain ⟨hu, hzu⟩ := dual_seed h.slit.seed
  by_cases hp : q = realPt p
  · rw [hp, psi_seam, lm_cover h.slit h.log 0 ⟨(h.clk _).tau.1, (h.clk _).tau.2.le⟩]
    exact (bank_start h.slit h.log (h.clk .right)).1
  · rw [psi_of hp]
    have h1 := h.exp _ (iq_mem hq hp)
    unfold ph at h1
    rw [qm_iq hp] at h1
    refine bb_inj h.slit.seed ?_ (h.slit.mapsTo hq) ?_
    · have h2 := bb_cover hu (up_ne (Λ (iq p q)))
      by_cases h3 : ex (up (Λ (iq p q))) = 1
      · rw [coverOut_of_eq hu (up_ne _) h3]; exact N17_2Chart.pole_mem
      · rw [ex_up] at h3
        have h4 : A.hydroChart q ≠ pole := fun h5 => h3 (by rw [h1, h5, bb_pole])
        have h5 := cover_up (z := z) h.slit.seed (T := Λ (iq p q)) (w := value (A.hydroChart q))
          (closure_half_im (by rw [pt_value h4]; exact h.slit.mapsTo hq)) (by rw [pt_value h4]; exact h1)
        rw [h5, pt_value h4]; exact h.slit.mapsTo hq
    · have h2 := bb_cover hu (up_ne (Λ (iq p q)))
      rw [hzu] at h2
      rw [h2, ex_up, h1]

end Shs

/-- **The two-dimensional limit at the seam**, if the seam is not sent to the seed. -/
theorem lim_in (S : Slit A z x e p) (hz : A.hydroChart (realPt p) ≠ pt z) (hc : ContinuousOn Λ Hc)
    (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) : ∃ c : ℂ, Tendsto Λ (comap norm atTop ⊓ 𝓟 Hc) (𝓝 c) := by
  set φ₀ := bb z (A.hydroChart (realPt p))
  have h0 : φ₀ ≠ 0 := fun h => hz (bb_eq_zero S.seed (S.mapsTo (Slit.realPt_closure p)) h)
  have hlim : Tendsto (ph A z p) (comap norm atTop ⊓ 𝓟 Hc) (𝓝 φ₀) := ph_lim S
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
  have hS2 : ∀ y ∈ Hc, R < ‖y‖ → y ∈ S' := fun y hy h =>
    ⟨⟨‖y‖, y.arg⟩, ⟨h, Complex.arg_nonneg_iff.2 hy, Complex.arg_le_pi y⟩, Complex.norm_mul_exp_arg_mul_I y⟩
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq hS' (f₁ := Λ)
    (f₂ := fun y => Complex.log (ph A z p y / φ₀) + Complex.log φ₀)
    (hc.mono fun y hy => (hS1 y hy).1)
    ((ContinuousOn.clog (((ph_cont S).mono fun y hy => (hS1 y hy).1).div_const _) fun y hy =>
      hR y (hS1 y hy).1 (hS1 y hy).2).add continuousOn_const) fun y hy => by
        rw [hΛ y (hS1 y hy).1, Complex.exp_add, Complex.exp_log h0,
          Complex.exp_log (Complex.slitPlane_ne_zero (hR y (hS1 y hy).1 (hS1 y hy).2)), div_mul_cancel₀ _ h0]
  refine ⟨Complex.log φ₀ + n * (2 * π * Complex.I), ?_⟩
  have h2 := hlim.div_const φ₀
  rw [div_self h0] at h2
  have h3 := (h2.clog Complex.one_mem_slitPlane).add_const (Complex.log φ₀ + n * (2 * π * Complex.I))
  rw [Complex.log_one, zero_add] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ y : ℂ in comap norm atTop ⊓ 𝓟 Hc, R < ‖y‖ := (tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop R)
  filter_upwards [h4, (le_principal_iff.1 inf_le_right : Hc ∈ comap norm atTop ⊓ 𝓟 Hc)] with y hy hy'
  rw [hn _ (hS2 y hy' hy)]; ring

theorem real_lim {l : Filter ℝ} (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun y : ℝ => (y : ℂ)) l (comap norm atTop ⊓ 𝓟 Hc) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall fun y => ofReal_mem_Hc y)⟩
  refine hl.congr fun y => ?_
  show |y| = ‖(y:ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs]

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

/-- **The lifted chart is continuous on the closed half-plane.** -/
theorem psi_cont : ContinuousOn (psi T Λ τ p) (closure half) := by
  have S := h.slit
  intro q hq
  by_cases hp : q = realPt p
  · subst hp
    have key : Tendsto (psi T Λ τ p) (𝓝[closure half \ {realPt p}] (realPt p)) (𝓝 (psi T Λ τ p (realPt p))) := by
      have h1 : Tendsto (fun q => up (Λ (iq p q))) (𝓝[closure half \ {realPt p}] (realPt p)) (𝓝 (psi T Λ τ p (realPt p))) := by
        rw [psi_seam]
        by_cases hz : A.hydroChart (realPt p) = pt z
        · rw [(bank_start S h.log (h.clk .right)).2.1 hz, lm_zero]
          refine up_tendsto ?_
          have h2 : Tendsto (fun y => ‖ph A z p y‖) (comap norm atTop ⊓ 𝓟 Hc) (𝓝[>] 0) := by
            have h3 := (ph_lim S).norm
            rw [hz, bb_seed, norm_zero] at h3
            refine tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩
            filter_upwards [(le_principal_iff.1 inf_le_right : Hc ∈ comap norm atTop ⊓ 𝓟 Hc)] with y hy
            exact norm_pos_iff.2 (ph_ne S h.log hy)
          have h3 := (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)).comp (iq_lim p)
          refine tendsto_atTop_mono' _ ?_ h3
          filter_upwards [self_mem_nhdsWithin] with q hq
          show |Real.log ‖ph A z p (iq p q)‖| ≤ _
          rw [← h.exp _ (iq_mem hq.1 hq.2), Complex.norm_exp, Real.log_exp]
          exact Complex.abs_re_le_norm _
        · obtain ⟨c, hc⟩ := lim_in S hz h.cont h.exp
          have h0 : τ .right ≠ 0 := fun h1 => hz ((bank_start S h.log (h.clk _)).2.2 h1)
          have h2 := sheet_lim S h.log (h.clk .right) h0 (h.bank .right) (c := c)
            ⟨hc.comp (real_lim tendsto_abs_atTop_atTop), hc.comp (real_lim tendsto_abs_atBot_atTop)⟩
          rw [lm_pos _ (lt_of_le_of_ne (h.clk .right).tau.1 (Ne.symm h0))]
          have h3 : T (τ .right) + (0:ℤ) * (2 * π * Complex.I) = c := h2
          rw [h3]
          exact (up_cont.tendsto c).comp (hc.comp (iq_lim p))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using (psi_of hq.2).symm
    exact continuousWithinAt_sdiff_self.1 key
  · have h1 : ContinuousWithinAt (fun q => up (Λ (iq p q))) (closure half \ {realPt p}) q :=
      (up_cont.continuousAt).comp_continuousWithinAt
        ((h.cont _ (iq_mem hq hp)).comp (iq_cont hp).continuousWithinAt fun q hq => iq_mem hq.1 hq.2)
    have h2 : ContinuousWithinAt (psi T Λ τ p) (closure half \ {realPt p}) q :=
      h1.congr (fun q hq => psi_of hq.2) (psi_of hp)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hp))

end Shs

end IGBlueprint.Lib.N69_2Fin
