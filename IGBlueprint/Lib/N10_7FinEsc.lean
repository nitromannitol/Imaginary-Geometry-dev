import IGBlueprint.Lib.N10_7FinFst
import IGBlueprint.Lib.N10_3FinRet

/-!
# Node 10.7: the way out of the tested end

`far_low`: off a ball outside which the bank is high, a chord rarely comes low. `esc_le`: after its first
exit from a small ball, the first piece of a pass away from the tested end rarely comes low.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_real rim_cases prob_chordal)
open IGBlueprint.Lib.N10_3Fin (Ret pt_mem_outB)
open IGBlueprint.Lib.N10_6Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The region outside a semicircle. -/
theorem reg_far {f : SphereMap} {s : Side} {r t a : ℝ} (ht : a ≤ Real.exp t)
    (h1 : ∀ p ∈ arcAt t, f p ∉ lowC r) (h2 : ∀ x, a ≤ x → f (realPt (s.sign * x)) ∉ lowC r)
    (h3 : f pole ∉ lowC r) :
    Reg f s (((lowC (Real.exp t))ᶜ \ {pole}) ∩ closure half) r where
  isOpen := ⟨_, (isClosed_lowC _).isOpen_compl.sdiff isClosed_singleton, rfl⟩
  zero := fun h => h.1.1 (mem_lowC.2 (by simpa using (Real.exp_pos t).le))
  pole := fun h => h.1.2 rfl
  high := fun p hp hpc hp' => by
    by_cases hinf : p = pole
    · rw [hinf]; exact h3
    obtain ⟨z, rfl⟩ : ∃ z, p = pt z := ⟨value p, (N17_2Chart.pt_value hinf).symm⟩
    have hz : Real.exp t ≤ ‖z‖ := by
      by_contra hc
      have hO : IsOpen (pt '' ball (0 : ℂ) (Real.exp t)) := OnePoint.isOpenMap_coe _ isOpen_ball
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hpc _ hO ⟨z, mem_ball_zero_iff.2 (not_le.1 hc), rfl⟩
      exact hq2.1.1 (image_mono ball_subset_closedBall hq1)
    rcases hp' with h4 | h4
    · have h5 : ‖z‖ = Real.exp t := by
        by_contra hne
        exact h4 ⟨⟨fun h => hne (le_antisymm (mem_lowC.1 h) hz), hinf⟩, hp⟩
      refine h1 _ ⟨hp, fun h => ?_, hinf, ?_⟩
      · have : z = 0 := OnePoint.coe_injective h
        rw [this, norm_zero] at h5
        exact (Real.exp_pos t).ne h5
      · show Real.log ‖z‖ = t
        rw [h5, Real.log_exp]
    · obtain ⟨x, hx, e⟩ := h4
      have e1 : z = (x : ℂ) := (OnePoint.coe_injective e).symm
      have hx' : 0 < s.sign * x := hx
      have := h2 (s.sign * x) (by
        have h5 : |x| = s.sign * x := by rw [← abs_of_pos hx', abs_sgn]
        rw [e1, Complex.norm_real, Real.norm_eq_abs, h5] at hz
        exact ht.trans hz)
      rwa [sgn, show realPt x = pt z by rw [e1]; rfl] at this

/-- A chord rarely comes low off the ball outside which the bank is high. -/
theorem far_low {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {f : SphereMap} {ρ r L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → w.cum s z ≤ B) → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → Cht f → 0 < r →
      0 < ρ → 0 ≤ L → (∀ x, Real.exp (-1) * ρ ≤ x → f (realPt (s.sign * x)) ∉ lowC r) →
      f pole ∉ lowC r →
      (chordal k w).real {c | c.trace ⊆ closure half ∧ ∃ p ∈ c.trace, p ∉ pt '' ball (0 : ℂ) ρ ∧
        f p ∈ lowC (Real.exp (-L) * r)} ≤ K * Real.exp (-c * L) := by
  obtain ⟨K, c, hK, hc, h⟩ := low_bound hk hB
  set L₀ := Real.pi * eA + 1 with hL₀
  have hL0 : 0 < L₀ := by have := eA_pos; positivity
  refine ⟨(K + 1) * Real.exp (c * L₀), c, by positivity, hc,
    fun {w s f ρ r L} hw h1 h2 hf hr hρ hL hbk hpl => ?_⟩
  have hP := prob_chordal hk hw
  have hE : 0 < Real.exp (-c * L) := Real.exp_pos _
  by_cases hLL : L < L₀
  · refine measureReal_le_one.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h3 : 1 ≤ Real.exp (c * L₀ + -c * L) := Real.one_le_exp (by nlinarith)
    nlinarith
  push Not at hLL
  have hexp : ∀ x, Real.log ρ - 1 < x → Real.exp (-1) * ρ ≤ Real.exp x := fun x hx => by
    have h3 := Real.exp_le_exp.2 hx.le
    rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log hρ, mul_comm] at h3
  obtain ⟨t, ht, harc⟩ := slice_high hf (s := s) (a := Real.log ρ - 1) hr (L := L₀) (by linarith)
    (fun x hx => hbk _ (hexp x hx.1))
  have ht2 : Real.exp t < ρ := by
    have := Real.exp_lt_exp.2 ht.2; rwa [sub_add_cancel, Real.exp_log hρ] at this
  have hr' : Real.exp (-L₀) * r ≤ r := by
    have : Real.exp (-L₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hrL : Real.exp (-L) * r ≤ r := by
    have : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hreg := reg_far (hexp t ht.1) harc (fun x hx hl => hbk x hx (lowC_mono hr' hl))
    (fun hl => hpl (lowC_mono hr' hl))
  have h4 := h hw h1 h2 hf.zp (by positivity) (L := L - L₀) (by linarith) hreg
  refine le_trans (measureReal_mono ?_) (h4.trans ?_)
  · rintro d ⟨hd, p, hp, hpb, hlow⟩
    refine ⟨p, hp, ⟨⟨fun h5 => hpb ?_, fun hp0 => ?_⟩, hd hp⟩, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := h5
      exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt ht2), rfl⟩
    · rw [show p = pole from hp0] at hlow
      exact hpl (lowC_mono hrL hlow)
    · rw [← mul_assoc, ← Real.exp_add]
      rwa [show -(L - L₀) + -L₀ = -L by ring]
  · have h5 : Real.exp (-c * (L - L₀)) = Real.exp (c * L₀) * Real.exp (-c * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    have h6 : 0 < Real.exp (c * L₀) := Real.exp_pos _
    nlinarith [mul_pos h6 hE]

/-- The end of a piece lies beyond the first mark. -/
theorem fin_far {k : ℝ} (hk : ordinary k) {w : Word} {s : Side} (hw : w.ready)
    (hopp : ∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) {X : ℝ}
    (hX : ∀ m ∈ w.sites s, 0 < s.sign * m → X ≤ s.sign * m) :
    ∀ᵐ a ∂stageLaw k w, a.path.finish ∈ outB X := by
  filter_upwards [N8_1Fin.aeFit hk s w hw hopp] with a hF
  by_cases hl : a.life = ⊤
  · rw [path_finish' hF.gen hl]; exact Or.inl rfl
  · obtain ⟨x, hSt, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
    obtain ⟨A, hA⟩ := N8_4Fin.ax_of_stop hSt
    obtain ⟨m, hm, hm0, hmx⟩ := mark_of_cum hw.1 hw hSt.lnd.pos (N8_4Fin.cum_land hk hw.1 hF hl hA)
    rw [hSt.fin]
    show pt _ ∈ outB X
    rw [pt_mem_outB, Complex.norm_real, Real.norm_eq_abs]
    refine ((hX m hm hm0).trans hmx).trans ?_
    rw [← abs_of_pos hSt.lnd.pos, abs_sgn]

/-- A return of the path is a return of the stage, for a path that ends outside the ball. -/
theorem back_of_ret' {w : Word} {a : Stage} (hF : Facts w a) (hG : a ∈ Gd) (hl : 0 < a.life)
    {R ρ : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) (hfin : a.path.run 1 ∈ outB R) (h : a.path ∈ Ret R ρ) :
    a ∈ Back R ρ := by
  obtain ⟨t, ⟨ht0, ht1⟩, z, hz, hzt⟩ := h
  rw [mem_ball_zero_iff] at hz
  obtain ⟨φ, hφm, hφs, hφ0, hφ1, hrun, hlife⟩ := N5_2Fin.path_clock hF.gen hF.simple hl
  obtain ⟨hτI, hτ⟩ := N5_4Fin.firstTime_hit (isClosed_outB R) a.path
  set τ := a.path.firstTime (outB R) with hτd
  have hτ' : a.path.run τ ∈ outB R := by
    rcases hτ with h1 | h1
    · exact h1
    · rw [h1]; exact hfin
  have hne : t ≠ τ := fun h => by
    rw [← h, ← hzt, pt_mem_outB] at hτ'
    linarith
  have hτt : τ < t := lt_of_le_of_ne ht0 hne.symm
  have ht1' : t ≠ 1 := fun h => by
    rw [← h, ← hzt, pt_mem_outB] at hfin
    linarith
  obtain ⟨u₀, hu₀⟩ := hφs ⟨τ, hτI⟩
  obtain ⟨u, hu⟩ := hφs ⟨t, hτI.1.trans ht0, ht1⟩
  have hv₀ : (φ u₀ : ℝ) = τ := congrArg Subtype.val hu₀
  have hv : (φ u : ℝ) = t := congrArg Subtype.val hu
  obtain ⟨hu1, hsl⟩ := hlife u (by rw [hv]; exact lt_of_le_of_ne ht1 ht1')
  obtain ⟨hu₀1, hs₀l⟩ := hlife u₀ (by rw [hv₀]; exact hτt.trans (lt_of_le_of_ne ht1 ht1'))
  have huu : (u₀ : ℝ) ≤ u := by
    by_contra hn
    have := hφm (show u ≤ u₀ from (not_le.1 hn).le)
    have h2 : (φ u : ℝ) ≤ φ u₀ := this
    rw [hv, hv₀] at h2
    linarith
  have e0 := hrun u₀
  have e1 := hrun u
  rw [hv₀] at e0
  rw [hv, ← hzt] at e1
  unfold Stage.fromTime at e0 e1
  rw [ite_eq_left hu₀1] at e0
  rw [ite_eq_left hu1] at e1
  set s₀ : ℝ≥0 := ((u₀ : ℝ) / (1 - u₀)).toNNReal with hs₀
  set s : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal with hs
  have hss : s₀ ≤ s := by
    refine Real.toNNReal_le_toNNReal ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hz' : a.η s = z := (OnePoint.coe_injective e1).symm
  rw [e0, pt_mem_outB] at hτ'
  obtain ⟨hE, -, hle⟩ := of_hit (exitS_valid R) hG (u := s₀) hs₀l (not_disjoint_iff.2
    ⟨pt (a.η s₀), (mem_seg hF.gen).2 ⟨s₀, le_rfl, rfl⟩, N8_3Fin.pt_mem_farSet.2 hτ'⟩)
  obtain ⟨-, -, hTn⟩ := exit_spec hR hE
  rw [(ES_spec (exitS_valid R) hE).2.2.2] at hle
  have hTs : Tm (exitS R) a ≤ s := (ENNReal.coe_le_coe.1 hle).trans hss
  refine ⟨hE, s, lt_of_le_of_ne hTs fun h => ?_, hsl, z, mem_ball_zero_iff.2 hz, by rw [hz']⟩
  rw [h, hz'] at hTn
  linarith

/-- The curves that come low after the first exit from the ball of radius `ρ`, or that do not leave it. -/
def Esc (Φ : SphereMap) (ρ b : ℝ) : Set Curve :=
  {c | c.run 1 ∉ outB ρ ∨ ∃ u ∈ Icc (c.firstTime (outB ρ)) 1, Φ (c.run u) ∈ lowC b}

/-- **The first piece does not come back.** -/
theorem esc_le {k : ℝ} (hk : ordinary k) {r₀ B : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {Φ : SphereMap} {X ρ r L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) →
      (∀ z ∈ Ico 0 X, r₀ ≤ w.cum s z) → (∀ m ∈ w.sites s, 0 < s.sign * m → X ≤ s.sign * m) →
      0 < ρ → 40 * ρ ≤ X → Cht Φ → 0 < r → 0 ≤ L →
      (∀ x, Real.exp (-1) * (Real.exp (-L) * ρ) ≤ x → Φ (realPt (s.sign * x)) ∉ lowC r) →
      Φ pole ∉ lowC r →
      chordal k w (Esc Φ ρ (Real.exp (-L) * r)) ≤ ENNReal.ofReal (K * Real.exp (-c * L)) := by
  obtain ⟨K₁, c₁, hK₁, hc₁, h1⟩ := no_return hk hr₀ hB
  obtain ⟨K₂, c₂, hK₂, hc₂, h2⟩ := far_low hk hB
  refine ⟨K₁ + K₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  intro w s Φ X ρ r L hw hopp hb hin hmk hρ hX hΦ hr hL hbk hpl
  have hP := prob_chordal hk hw
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hw.1
  have hE : ∀ c' : ℝ, min c₁ c₂ ≤ c' → Real.exp (-c' * L) ≤ Real.exp (-(min c₁ c₂) * L) := fun c' h =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) hL)
  set ρ₁ := Real.exp (-L) * ρ with hρ₁
  have hρ1 : 0 < ρ₁ := by positivity
  have hρρ : ρ₁ ≤ ρ := mul_le_of_le_one_left hρ.le (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨g1, g2, -, -⟩ := N8_1Fin.rdr_spec hk hw
  have back : ∀ {p : Stage → Prop}, (∀ᵐ a ∂stageLaw k w, p a) →
      ∀ᵐ c ∂chordal k w, p (N8_1Fin.rdr k w c) := fun h => by
    rw [← g2] at h; exact ae_of_ae_map g1.aemeasurable h
  have hfin := fin_far hk hw hopp hmk
  have hsub : ∀ᵐ c ∂chordal k w, c ∈ Esc Φ ρ (Real.exp (-L) * r) →
      N8_1Fin.rdr k w c ∈ Back ρ ρ₁ ∨ (c.trace ⊆ closure half ∧ ∃ p ∈ c.trace,
        p ∉ pt '' ball (0 : ℂ) ρ₁ ∧ Φ p ∈ lowC (Real.exp (-L) * r)) := by
    filter_upwards [back (ae_Gd hk.1 hw.1), back hfin, back (N8_1Fin.aeFit hk s w hw hopp),
      (N8_1Fin.rdr_spec hk hw).2.2.1, back (N6_2Assembly.ae_life_pos hk hw)] with c h3 h4 h5 h6 h7 hc
    rw [h6.1] at h4
    have h4' : c.run 1 ∈ outB ρ := by
      rcases h4 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (le_trans (by linarith) h4)
    rcases hc with hc | ⟨u, hu, hlow⟩
    · exact absurd h4' hc
    · have hu0 : u ∈ unitInterval :=
        ⟨(N5_4Fin.firstTime_hit (isClosed_outB ρ) c).1.1.trans hu.1, hu.2⟩
      by_cases h8 : c.run u ∈ pt '' ball (0 : ℂ) ρ₁
      · left
        refine back_of_ret' h6.2 h3 h7 hρ hρρ (by rw [h6.1]; exact h4') ?_
        rw [h6.1]; exact ⟨u, hu, h8⟩
      · right
        refine ⟨?_, c.run u, ⟨u, hu0, rfl⟩, h8, hlow⟩
        rw [← h6.1]; exact h5.walk.sub
  calc _ ≤ chordal k w ((N8_1Fin.rdr k w) ⁻¹' Back ρ ρ₁ ∪ {c | c.trace ⊆ closure half ∧
        ∃ p ∈ c.trace, p ∉ pt '' ball (0 : ℂ) ρ₁ ∧ Φ p ∈ lowC (Real.exp (-L) * r)}) :=
        measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (K₁ * Real.exp (-c₁ * L)) + ENNReal.ofReal (K₂ * Real.exp (-c₂ * L)) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · refine (Measure.le_map_apply g1.aemeasurable _).trans ?_
          rw [g2]
          exact h1 hw hopp hb hρ hX hin hL
        · exact ofReal_bound hk hw (h2 hw (fun z hz => (le_abs_self _).trans (hb s z hz)) hopp hΦ hr hρ1
            hL hbk hpl)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hE c₁ (min_le_left _ _)) hK₁.le)
          (mul_le_mul_of_nonneg_left (hE c₂ (min_le_right _ _)) hK₂.le)

end IGBlueprint.Lib.N10_7Fin
