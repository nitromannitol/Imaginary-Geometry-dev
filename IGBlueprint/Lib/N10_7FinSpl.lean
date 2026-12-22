import IGBlueprint.Lib.N10_7FinFst
import IGBlueprint.Lib.N10_7FinAwl
import IGBlueprint.Lib.N10_3FinRet

/-!
# Node 10.7: the first piece away from the root of the side disk

`split_le`: the first piece of the pass along the shore splits between two levels, outside an event of
exponentially small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)

variable {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ}

/-- The shore is stretched by the chart of the side disk. -/
theorem Dsk.ratio (h : Dsk s D T) {u L : ℝ} (hu : 0 < u) (hL : 4 * (Real.pi * eA) < L) :
    Real.log (T (Real.exp (-L) * u)) + (Real.pi * L / (4 * eA) - 2) ≤ Real.log (T u) := by
  have hA := eA_pos
  have hπ := Real.pi_pos
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hT : ∀ x, 0 < x → 0 < T x := fun x hx => by rw [← h.t0]; exact T.strictMono hx
  have h1 := hT u hu
  have h2 := hT (Real.exp (-L) * u) (by positivity)
  have h12 : T (Real.exp (-L) * u) ≤ T u := T.monotone
    (mul_le_of_le_one_left hu.le (Real.exp_le_one_iff.2 (by linarith)))
  have h3 := ratio_down h.cht (s := s) (r := u) (L := L / 4) (a := Real.log (T (Real.exp (-L) * u)) - 1)
    (b := Real.log (T u)) hu (by linarith) (by rw [sub_add_cancel]; exact Real.log_le_log h2 h12)
    (fun x hx => by
      obtain ⟨g1, g2⟩ := h.of (Real.exp_pos x).le
      rw [g2, real_low g1, not_le, ← T.lt_iff_lt, T.apply_symm_apply, ← Real.exp_log h1]
      exact Real.exp_lt_exp.2 hx.1)
    (fun x hx => by
      obtain ⟨g1, g2⟩ := h.of (Real.exp_pos x).le
      rw [g2, real_low g1, ← T.le_iff_le, T.apply_symm_apply,
        show -(4 * (L / 4)) = -L by ring, ← Real.exp_log h2]
      exact Real.exp_le_exp.2 (by linarith [hx.2]))
  have h4 : Real.pi * L / (4 * eA) ≤ Real.log (T u) - (Real.log (T (Real.exp (-L) * u)) - 1) + 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The exponent of the first piece. -/
def kap : ℝ := min (1 / 2) (Real.pi / (8 * eA))

theorem kap_pos : 0 < kap := by have := eA_pos; have := Real.pi_pos; unfold kap; positivity

theorem low_of_exch {q : Sph} {a : ℝ} (ha : 0 < a) (h : exchange q ∉ lowC a⁻¹) : q ∈ lowC a := by
  have := mem_of_exchange (inv_pos.2 ha) h
  rwa [inv_inv] at this

/-- The curves of the closed half-plane that split between two levels. -/
theorem split_of {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) (hD : Cht D)
    (hz : D (pt 0) = pt 0) {ρ a b : ℝ} (ha : 0 < a)
    (h1 : ∀ p ∈ c.trace, p ∈ lowC ρ → D p ∈ lowC a) (h2 : c ∉ Esc D ρ b) : SplitAt D c a b := by
  have ht := N5_4Fin.firstTime_hit (isClosed_outB ρ) c
  have hlow : ∀ u ∈ Ico 0 (c.firstTime (outB ρ)), D (c.run u) ∈ lowC a := fun u hu => by
    have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.le.trans ht.1.2⟩
    have h3 : c.run u ∉ outB ρ := fun h => absurd (N37_3.firstTime_le hu1 h) (not_le.2 hu.2)
    refine h1 _ ⟨u, hu1, rfl⟩ ?_
    generalize c.run u = q at h3
    induction q using OnePoint.rec with
    | infty => exact absurd (Or.inl rfl) h3
    | coe z =>
      refine mem_lowC.2 (le_of_not_ge fun h => h3 ?_)
      exact N10_3Fin.pt_mem_outB.2 h
  refine ⟨c.firstTime (outB ρ), ht.1, fun u hu => ?_, fun u hu hl => h2 (Or.inr ⟨u, hu, hl⟩)⟩
  rcases hu.2.lt_or_eq with h3 | h3
  · exact hlow u ⟨hu.1, h3⟩
  rcases hu.1.lt_or_eq with h4 | h4
  · have hcont : ContinuousOn (fun v => D (c.run v)) unitInterval :=
      hD.cont.comp (N17_2Window.continuous_run c).continuousOn fun v hv => hc ⟨v, hv, rfl⟩
    have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.trans ht.1.2⟩
    have h5 : ContinuousWithinAt (fun v => D (c.run v)) (Ico 0 u) u :=
      (hcont u hu1).mono fun v hv => ⟨hv.1, hv.2.le.trans hu1.2⟩
    have h6 := h5.mem_closure_image (by rw [closure_Ico h4.ne]; exact ⟨hu.1, le_rfl⟩)
    refine closure_minimal ?_ (isClosed_lowC a) h6
    rintro _ ⟨v, hv, rfl⟩
    exact hlow v ⟨hv.1, hv.2.trans_le hu.2⟩
  · rw [← h4]
    show D c.start ∈ _
    rw [h0, hz]
    exact mem_lowC.2 (by simpa using ha.le)

/-- **The first piece splits between two levels.** -/
theorem split_le {k : ℝ} (hk : ordinary k) {β BB : ℝ} (hβ : 0 < β) (hBB : 0 ≤ BB) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ} {a L : ℝ}, w.ready →
      Dsk s D T → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ BB) →
      (∀ z ∈ Ico 0 (T 1), -2 + β ≤ w.cum s z) → (∀ m ∈ w.sites s, 0 < s.sign * m → T 1 ≤ s.sign * m) →
      0 < a → a ≤ 1 → 0 ≤ L →
      chordal k w {c | ¬ SplitAt D c a (Real.exp (-(3 * L)) * a)} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨K₁, c₁, hK₁, hc₁, h1⟩ := in_low hk hBB
  obtain ⟨K₂, c₂, hK₂, hc₂, h2⟩ := esc_le hk (r₀ := -2 + β) (by linarith) hBB
  have hA := eA_pos
  have hπ := Real.pi_pos
  have hκ := kap_pos
  set L₀ : ℝ := 4 * (Real.pi * eA) + 56 * eA / Real.pi with hL₀
  set c : ℝ := kap * min c₁ c₂ with hc
  have hc0 : 0 < c := mul_pos hκ (lt_min hc₁ hc₂)
  refine ⟨Real.exp (c * L₀) + (K₁ + K₂), c, by positivity, hc0, ?_⟩
  intro w s D T a L hw hD hopp hB hin hmk ha ha1 hL0
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  rcases le_or_gt L L₀ with hL | hL
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((const_exp hc0 hL).trans ?_)
    rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hLp : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hL4 : 4 * (Real.pi * eA) < L := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hL
  have hL7 : 7 ≤ Real.pi * L / (8 * eA) := by
    rw [le_div_iff₀ (by positivity)]
    have : 56 * eA / Real.pi ≤ L := le_trans (le_add_of_nonneg_left (by positivity)) hL.le
    rw [div_le_iff₀ hπ] at this
    linarith
  have hκ1 : kap ≤ 1 / 2 := min_le_left _ _
  have hκ2 : kap * L ≤ Real.pi * L / (8 * eA) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (Real.pi / (8 * eA))) hL0
    refine this.trans (le_of_eq (by ring))
  have hgap : kap * L + 5 ≤ Real.pi * L / (4 * eA) - 2 := by
    have : Real.pi * L / (4 * eA) = 2 * (Real.pi * L / (8 * eA)) := by field_simp; ring
    linarith
  have hκL : 0 < kap * L := mul_pos hκ hLp
  have hT : ∀ x, 0 < x → 0 < T x := fun x hx => by rw [← hD.t0]; exact T.strictMono hx
  set x₁ := T (Real.exp (-(2 * L)) * a) with hx₁
  set x₂ := T (Real.exp (-L) * a) with hx₂
  have hx1 : 0 < x₁ := hT _ (by positivity)
  have hx2 : 0 < x₂ := hT _ (by positivity)
  have e12 : Real.exp (kap * L + 5) * x₁ ≤ x₂ := by
    have := hD.ratio (u := Real.exp (-L) * a) (by positivity) hL4
    rw [show Real.exp (-L) * (Real.exp (-L) * a) = Real.exp (-(2 * L)) * a by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring] at this
    rw [← Real.log_le_log_iff (by positivity) hx2, Real.log_mul (Real.exp_pos _).ne' hx1.ne', Real.log_exp]
    linarith
  have e23 : Real.exp 5 * x₂ ≤ T 1 := by
    have h3 := hD.ratio (u := 1) one_pos hL4
    have h4 : x₂ ≤ T (Real.exp (-L) * 1) := T.monotone (mul_le_mul_of_nonneg_left ha1 (Real.exp_pos _).le)
    have h5 : Real.exp 5 * T (Real.exp (-L) * 1) ≤ T 1 := by
      have h6 := hT (Real.exp (-L) * 1) (by positivity)
      rw [← Real.log_le_log_iff (by positivity) (hT 1 one_pos), Real.log_mul (Real.exp_pos _).ne' h6.ne',
        Real.log_exp]
      linarith
    exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans h5
  set ρ := Real.exp (kap * L + 2) * x₁ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : Real.exp 1 * ρ < x₂ := by
    refine lt_of_lt_of_le ?_ e12
    rw [hρ, ← mul_assoc, ← Real.exp_add]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hx1
  have h40 : 40 * ρ ≤ T 1 := by
    refine le_trans ?_ e23
    have h3 : (40 : ℝ) ≤ Real.exp 5 := by
      have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := Real.exp_one_gt_d9
      rw [h3]
      calc (40 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h4 : ρ ≤ x₂ := by
      refine le_trans ?_ hρ2.le
      exact le_mul_of_one_le_left hρ0.le (Real.one_le_exp zero_le_one)
    exact mul_le_mul h3 h4 hρ0.le (Real.exp_pos _).le
  -- the part before the exit
  have b1 := h1 (w := w) (s := s) (f := exchange ∘ D) (b := ρ) (r := Real.exp (kap * L) * a⁻¹) (L := kap * L)
    hw (fun z hz => (le_abs_self _).trans (hB s z hz)) hopp (N9_3Fin.cht_exchange.comp hD.cht)
    (by positivity) hρ0 hκL.le (fun x hx => by
      obtain ⟨g1, g2⟩ := hD.of hx.1
      refine exchange_notMem (ρ := Real.exp (-L) * a) (by positivity) ?_ ?_
      · rw [show Real.exp (-L) * a * (Real.exp (kap * L) * a⁻¹) =
          Real.exp (-L) * Real.exp (kap * L) * (a * a⁻¹) by ring, mul_inv_cancel₀ ha.ne', mul_one,
          ← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by nlinarith)
      · rw [g2, real_low g1, ← T.le_iff_le, T.apply_symm_apply]
        exact hx.2.trans hρ2.le)
  -- the part after the exit
  have b2 := h2 (w := w) (s := s) (Φ := D) (X := T 1) (ρ := ρ) (r := Real.exp (-(2 * L)) * a) (L := kap * L)
    hw hopp hB hin hmk hρ0 h40 hD.cht (by positivity) hκL.le (fun x hx => by
      have hx' : x₁ < x := by
        refine lt_of_lt_of_le ?_ hx
        rw [hρ, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
          show -1 + -(kap * L) + (kap * L + 2) = 1 by ring]
        have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
        nlinarith
      obtain ⟨g1, g2⟩ := hD.of (hx1.trans hx').le
      rw [g2, real_low g1, not_le, ← T.lt_iff_lt, T.apply_symm_apply]
      exact hx') (by rw [hD.inf]; exact pole_lowC _)
  have hstart : ∀ᵐ c ∂chordal k w, c.start = pt 0 := by
    obtain ⟨g1, g2, -, -⟩ := N8_1Fin.rdr_spec hk hw
    have back : ∀ {p : Stage → Prop}, (∀ᵐ a ∂stageLaw k w, p a) →
        ∀ᵐ c ∂chordal k w, p (N8_1Fin.rdr k w c) := fun h => by
      rw [← g2] at h; exact ae_of_ae_map g1.aemeasurable h
    filter_upwards [back (N8_1Fin.aeFit hk s w hw hopp), (N8_1Fin.rdr_spec hk hw).2.2.1] with c h5 h6
    have := h5.walk.start
    rwa [h6.1] at this
  refine (measure_mono_ae (t := {c | c.trace ⊆ closure half ∧ ∃ p ∈ c.trace, p ∈ lowC ρ ∧
    (exchange ∘ D) p ∈ lowC (Real.exp (-(kap * L)) * (Real.exp (kap * L) * a⁻¹))} ∪
      Esc D ρ (Real.exp (-(kap * L)) * (Real.exp (-(2 * L)) * a))) ?_).trans ?_
  · filter_upwards [ae_simple_sub hk (s := s) hw hopp, hstart] with c hc hs hn
    by_contra h
    simp only [mem_union, not_or] at h
    refine hn (split_of (ρ := ρ) hc.2 hs hD.cht hD.zero ha (fun p hp hpl => ?_) fun h3 => h.2 ?_)
    · refine low_of_exch ha fun h3 => h.1 ⟨hc.2, p, hp, hpl, ?_⟩
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rcases h3 with h3 | ⟨u, hu, h3⟩
      · exact Or.inl h3
      · refine Or.inr ⟨u, hu, lowC_mono ?_ h3⟩
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ha.le
        nlinarith
  · refine (measure_union_le _ _).trans ((add_le_add (ofReal_bound hk hw b1) b2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g : ∀ c' : ℝ, min c₁ c₂ ≤ c' → Real.exp (-c' * (kap * L)) ≤ Real.exp (-c * L) := fun c' h =>
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right h hκL.le
        rw [hc]; linarith)
    have g1 := mul_le_mul_of_nonneg_left (g c₁ (min_le_left _ _)) hK₁.le
    have g2 := mul_le_mul_of_nonneg_left (g c₂ (min_le_right _ _)) hK₂.le
    have g3 : 0 ≤ Real.exp (c * L₀) * Real.exp (-c * L) := by positivity
    linarith

end IGBlueprint.Lib.N10_7Fin
