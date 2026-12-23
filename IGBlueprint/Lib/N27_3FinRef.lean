import IGBlueprint.Lib.N27_3FinNeg
import IGBlueprint.Lib.N27_3FinVerdict
import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Spec.Restart.ClockFlow

/-!
# Node 27.3: the reference rule for two boundary flow lines (right arrivals)

`ae_ref_right`: at an interior contact of the line from `x₁` with the line from `x₂ < x₁` that the
first line has not met before, the outcome is the one of `Ref`: crossing, merging or bouncing by
the sign of the height gap. The angle gap is assumed below `π`; the lower bound is then trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open InteractingSLE
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide closedRightSide)
open InteractingSLE.Restart (IsPathGood)

/-- A path with real times. -/
def realTime (η : ℝ≥0 → ℂ) (x : ℝ) : ℂ := η x.toNNReal

theorem realTime_coe (η : ℝ≥0 → ℂ) (x : ℝ≥0) : realTime η x = η x := by simp [realTime]

theorem exists_real_lt {t : ℝ≥0} {ζ : ℝ≥0∞} (ht : (t : ℝ≥0∞) < ζ) :
    ∃ T : ℝ≥0, t < T ∧ (T : ℝ≥0∞) < ζ := by
  obtain ⟨T, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  exact ⟨T, ENNReal.coe_lt_coe.1 h1, h2⟩

/-- No common arc in the sense of images gives no common directed piece. -/
theorem noShare_of_images {α β : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {s t : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < ζ) (ht : (t : ℝ≥0∞) < ξ)
    (hno : ∀ c c' a : ℝ≥0, c < c' → (c' : ℝ≥0∞) < ζ → (a : ℝ≥0∞) < ξ →
      ¬ α '' Ioo c c' ⊆ β '' Icc 0 a) :
    NoShare (realTime α) (realTime β) s t := by
  obtain ⟨S, hS, hSζ⟩ := exists_real_lt hs
  obtain ⟨T, hT, hTξ⟩ := exists_real_lt ht
  have hSr : (s : ℝ) < S := NNReal.coe_lt_coe.2 hS
  have hTr : (t : ℝ) < T := NNReal.coe_lt_coe.2 hT
  have hs0r : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
  refine ⟨min (min (S - s) (T - t)) s, lt_min (lt_min (by linarith) (by linarith)) hs0r, ?_⟩
  intro p hp q hq u hu v hv hF
  have e1 := (min_le_left (min ((S : ℝ) - s) (T - t)) s).trans (min_le_left _ _)
  have e2 := (min_le_left (min ((S : ℝ) - s) (T - t)) s).trans (min_le_right _ _)
  have e3 := min_le_right (min ((S : ℝ) - s) (T - t)) s
  obtain ⟨σ, -, hm, rfl, rfl, he⟩ := hF
  have hp0 : 0 < p := by linarith [hp.1]
  refine hno p.toNNReal u.toNNReal (σ u).toNNReal
    ((Real.toNNReal_lt_toNNReal_iff (hp0.trans hu.1)).2 hu.1) ?_ ?_ ?_
  · refine (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ?_)).trans_lt hSζ
    linarith [hu.2]
  · refine (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ?_)).trans_lt hTξ
    linarith [hv.2]
  · rintro _ ⟨r, hr, rfl⟩
    have h1 : p < r := (Real.toNNReal_lt_iff_lt_coe hp0.le).1 hr.1
    have h2 : (r : ℝ) < u := Real.lt_toNNReal_iff_coe_lt.1 hr.2
    have hrI : (r : ℝ) ∈ Icc p u := ⟨h1.le, h2.le⟩
    have h3 := he r hrI
    rw [realTime_coe] at h3
    exact ⟨(σ r).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal (Follow.maps hm hrI).2⟩, h3⟩

/-- Agreement after a contact gives arbitrarily short common directed pieces. -/
theorem follow_of_agree {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ₁)
    (ht : (t : ℝ≥0∞) < ζ₂) (h : AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) {t₁ s₁ : ℝ} (ht₁ : (t : ℝ) < t₁)
    (hs₁ : (s : ℝ) < s₁) :
    ∃ u ∈ Ioc (t : ℝ) t₁, ∃ v ∈ Ioc (s : ℝ) s₁, Follow (realTime η₂) (realTime η₁) t u s v := by
  obtain ⟨a, c, hsa, haζ, htc, hcζ, hor, e, he⟩ := h
  -- a later point of the second path in the common part
  obtain ⟨T, hT, hTc⟩ : ∃ T : ℝ≥0, t < T ∧ (T : ℝ≥0∞) ≤ c := by
    rcases hor with h1 | h1
    · obtain ⟨S, hS, hSa⟩ := exists_real_lt (h1 ▸ hs)
      let x₀ : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ a} := ⟨s, le_rfl, hsa⟩
      let x₁ : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ a} := ⟨S, hS.le, hSa.le⟩
      have h2 : e x₀ < e x₁ := e.lt_iff_lt.2 (show s < S from hS)
      exact ⟨(e x₁).1, (e x₀).2.1.trans_lt h2, (e x₁).2.2⟩
    · obtain ⟨S, hS, hSa⟩ := exists_real_lt (h1 ▸ ht)
      exact ⟨S, hS, hSa.le⟩
  have hTr : (t : ℝ) < T := NNReal.coe_lt_coe.2 hT
  have hmem : ∀ r : ℝ, r ∈ Icc (t : ℝ) T → t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ c := fun r hr =>
    ⟨(Real.le_toNNReal_iff_coe_le (t.2.trans hr.1)).2 hr.1,
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTc⟩
  let σ : ℝ → ℝ := fun r => if h : r ∈ Icc (t : ℝ) T then ((e.symm ⟨r.toNNReal, hmem r h⟩).1 : ℝ) else 0
  have hσ : ∀ r (h : r ∈ Icc (t : ℝ) T), σ r = ((e.symm ⟨r.toNNReal, hmem r h⟩).1 : ℝ) := fun r h => dite_eq_left h
  have hmono : StrictMonoOn σ (Icc (t : ℝ) T) := fun r hr r' hr' hrr => by
    rw [hσ r hr, hσ r' hr', NNReal.coe_lt_coe]
    refine e.symm.lt_iff_lt.2 ?_
    exact (Real.toNNReal_lt_toNNReal_iff ((t.2.trans hr.1).trans_lt hrr)).2 hrr
  have htI : (t : ℝ) ∈ Icc (t : ℝ) T := ⟨le_rfl, hTr.le⟩
  have hbot : σ t = s := by
    rw [hσ _ htI]
    have h1 : e.symm ⟨(t : ℝ).toNNReal, hmem _ htI⟩ ≤ ⟨s, le_rfl, hsa⟩ := by
      rw [e.symm_apply_le]
      show (t : ℝ).toNNReal ≤ (e ⟨s, le_rfl, hsa⟩).1
      rw [Real.toNNReal_coe]; exact (e _).2.1
    exact congrArg NNReal.toReal (congrArg Subtype.val (le_antisymm h1
      (e.symm ⟨(t : ℝ).toNNReal, hmem _ htI⟩).2.1))
  -- the image is an interval, so the clock is continuous
  have hsurj : ∀ y ∈ Icc (s : ℝ) (σ T), ∃ r ∈ Icc (t : ℝ) T, σ r = y := by
    intro y hy
    have hTI : (T : ℝ) ∈ Icc (t : ℝ) T := ⟨hTr.le, le_rfl⟩
    have hy0 : (0 : ℝ) ≤ y := s.2.trans hy.1
    have h1 : y.toNNReal ≤ (e.symm ⟨(T : ℝ).toNNReal, hmem _ hTI⟩).1 := by
      rw [Real.toNNReal_le_iff_le_coe, ← hσ _ hTI]; exact hy.2
    have hyp : s ≤ y.toNNReal ∧ ((y.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a :=
      ⟨(Real.le_toNNReal_iff_coe_le hy0).2 hy.1,
        (ENNReal.coe_le_coe.2 h1).trans (e.symm ⟨(T : ℝ).toNNReal, hmem _ hTI⟩).2.2⟩
    have h2 : e ⟨y.toNNReal, hyp⟩ ≤ ⟨(T : ℝ).toNNReal, hmem _ hTI⟩ := by
      rw [← e.le_symm_apply]; exact h1
    have h3 : (e ⟨y.toNNReal, hyp⟩).1 ≤ T := by
      have : (e ⟨y.toNNReal, hyp⟩).1 ≤ (T : ℝ).toNNReal := h2
      rwa [Real.toNNReal_coe] at this
    have hrI : ((e ⟨y.toNNReal, hyp⟩).1 : ℝ) ∈ Icc (t : ℝ) T :=
      ⟨NNReal.coe_le_coe.2 (e _).2.1, NNReal.coe_le_coe.2 h3⟩
    refine ⟨_, hrI, ?_⟩
    rw [hσ _ hrI]
    have h4 : (⟨((e ⟨y.toNNReal, hyp⟩).1 : ℝ).toNNReal, hmem _ hrI⟩ :
        {r : ℝ≥0 // t ≤ r ∧ (r : ℝ≥0∞) ≤ c}) = e ⟨y.toNNReal, hyp⟩ :=
      Subtype.ext (Real.toNNReal_coe)
    rw [h4, e.symm_apply_apply]
    exact Real.coe_toNNReal _ hy0
  have hcont : ContinuousOn σ (Icc (t : ℝ) T) := by
    have hTI : (T : ℝ) ∈ Icc (t : ℝ) T := ⟨hTr.le, le_rfl⟩
    let g : Icc (t : ℝ) T → Icc (s : ℝ) (σ T) := fun r => ⟨σ r, by
      rw [← hbot]; exact Follow.maps hmono r.2⟩
    have hg : Monotone g := fun r r' h => hmono.monotoneOn r.2 r'.2 h
    have hgs : Function.Surjective g := fun y => by
      obtain ⟨r, hr, h⟩ := hsurj y y.2
      exact ⟨⟨r, hr⟩, Subtype.ext h⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (hg.continuous_of_surjective hgs)
  have hF : Follow (realTime η₂) (realTime η₁) t T s (σ T) := by
    refine ⟨σ, hcont, hmono, hbot, rfl, fun r hr => ?_⟩
    rw [hσ r hr, realTime_coe, ← he, e.apply_symm_apply]
    rfl
  have hε : 0 < min (t₁ - t) (s₁ - s) := lt_min (by linarith) (by linarith)
  obtain ⟨u, hu, v, hv, -, -, h⟩ := hF.initial hTr hε
  exact ⟨u, ⟨hu.1, by linarith [hu.2, min_le_left (t₁ - (t : ℝ)) (s₁ - s)]⟩, v,
    ⟨hv.1, by linarith [hv.2, min_le_right (t₁ - (t : ℝ)) (s₁ - s)]⟩, h⟩

/-- The height constants for `κ < 4`. -/
theorem critical_gap {k : ℝ} (hk : flowing k) :
    Real.pi * k / (4 - k) * chi k = 2 * lam k - π * chi k ∧ 0 < 2 * lam k - π * chi k ∧ 0 < chi k := by
  have hk0 := hk.1
  have hk4 : 0 < 4 - k := by linarith [hk.2]
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hl : lam k = π / Real.sqrt k := rfl
  have hc : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
  have hc' : chi k = (4 - k) / (2 * Real.sqrt k) := by
    rw [hc]; field_simp; nlinarith
  have hval : 2 * lam k - π * chi k = π * k / (2 * Real.sqrt k) := by
    rw [hl, hc']; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, hc']; field_simp
  · rw [hval]; positivity
  · rw [hc']; positivity

/-- Move a point of the real line to the origin. -/
theorem recentre {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift univ F L) {p : ℂ} (hp : (F p).im = 0) :
    PairLift univ (F.trans (Homeomorph.addRight (-F p))) L ∧
      (∀ z, ((F.trans (Homeomorph.addRight (-F p))) z).im = (F z).im) ∧
      ∀ z, ((F.trans (Homeomorph.addRight (-F p))) z).re = (F z).re - (F p).re := by
  refine ⟨⟨h.1, fun z hz w hw hzw => ?_⟩, fun z => ?_, fun z => ?_⟩
  · have e : (F.trans (Homeomorph.addRight (-F p))) w - (F.trans (Homeomorph.addRight (-F p))) z =
        F w - F z := by
      show F w + -F p - (F z + -F p) = _
      ring
    rw [e]; exact h.2 z hz w hw hzw
  · show (F z + -F p).im = _
    rw [Complex.add_im, Complex.neg_im, hp]; ring
  · show (F z + -F p).re = _
    rw [Complex.add_re, Complex.neg_re]; ring

/-- **The reference rule for right arrivals.** -/
theorem ae_ref_right {k : ℝ} (hk : flowing k) {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂ + π)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b J)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine k b J x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine k b J x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, IsInteriorAvailableContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t →
      (∀ s' < s, ∀ t' ≤ t, η₁ ω s' ≠ η₂ ω t') → ∀ t₁ > (t : ℝ), ∀ s₁ > (s : ℝ),
        Ref k (realTime (η₂ ω)) (realTime (η₁ ω)) t t₁ s s₁ .right ((θ₂ - θ₁) * chi k) := by
  obtain ⟨hgap, hcrit, hχ⟩ := critical_gap hk
  have g₁ := Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hη₁
  have g₂ := Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hη₂
  have hN := eventually_imp_distrib_left.2 fun h1 : θ₂ < θ₁ =>
    (AuditFix.strongCrossStatement_holds.{0} hk.1 hk.2 b J hb hx h1 hθ hh hη₁ hη₂).1
  have hZ : ∀ᵐ ω ∂P, θ₁ = θ₂ → ∀ s t : ℝ≥0,
      IsInteriorAvailableContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t →
        AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t := by
    refine eventually_imp_distrib_left.2 fun h1 => ?_
    subst h1
    exact Seal.Final.IsFlowLine_merges hk.1 hk.2 hb hx.le hh hη₁ hη₂
  have hP := eventually_imp_distrib_left.2 fun h1 : θ₁ < θ₂ =>
    (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb hx.le h1 hh hη₁ hη₂).1
  have hQ := eventually_imp_distrib_left.2 fun h1 : θ₁ < θ₂ ∧ Real.pi * k / (4 - k) ≤ θ₂ - θ₁ =>
    (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb hx.le h1.1 hh hη₁ hη₂).2 h1.2
  have hW := eventually_imp_distrib_left.2 fun h1 : θ₁ < θ₂ =>
    AuditFix.Cross.w0bStatement_zero_closed k hk.1 hk.2 _ _ hb _ _ _ _ hx.le h1 _ _ hh _ _ _ _ hη₁ hη₂
  filter_upwards [g₁, g₂, hN, hZ, hP, hQ, hW] with ω p₁ p₂ hN hZ hP hQ hW s t hc hmiss t₁ ht₁ s₁ hs₁
  obtain ⟨hs, ht, hst, hH⟩ := id hc
  have hs0 : 0 < s := pos_of_ne_zero fun h => by
    rw [h] at hH; exact absurd p₁.seed (ne_of_gt hH)
  have ht0 : 0 < t := pos_of_ne_zero fun h => by
    rw [hst, h] at hH; exact absurd p₂.seed (ne_of_gt hH)
  have hsign : ∀ y : ℝ, Side.right.sign * y = y := fun y => by
    rw [show Side.right.sign = 1 from rfl, one_mul]
  refine ⟨?_, ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · nlinarith
  · rcases lt_or_ge θ₁ θ₂ with h1 | h1
    · have h2 : θ₂ - θ₁ < Real.pi * k / (4 - k) := by
        by_contra! h3
        exact hQ ⟨h1, h3⟩ s t hc
      rw [← hgap]; exact mul_lt_mul_of_pos_right h2 hχ
    · have : (θ₂ - θ₁) * chi k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hχ.le
      linarith
  · -- crossing
    have h2 : θ₂ < θ₁ := by
      by_contra! h3
      exact absurd (mul_nonneg (sub_nonneg.2 h3) hχ.le) (not_le.2 h1)
    obtain ⟨s₀, t₀, hf, hC, ha, hc'⟩ := hN h2 s t hc
    have hle := hf.2.2.2 s t hs.le ht.le hst
    have es : s₀ = s := by
      by_contra h3
      exact hmiss s₀ (lt_of_le_of_ne hle.1 h3) t₀ hle.2 hf.2.2.1
    subst es
    have et : t₀ = t := p₂.1 hf.2.1 ht.le (hf.2.2.1.symm.trans hst)
    subst et
    refine ⟨noShare_of_images ht0 ht hs fun c c' a hcc hcζ haζ hsub => ?_, ?_⟩
    · have hle' : ∀ r ∈ Ioo c c', t₀ ≤ r ∧ ∃ y : ℝ≥0, s₀ ≤ y ∧ (y : ℝ≥0∞) < ζ₁ ω ∧ η₁ ω y = η₂ ω r := by
        intro r hr
        obtain ⟨y, hy, he⟩ := hsub ⟨r, hr, rfl⟩
        have hyζ : (y : ℝ≥0∞) < ζ₁ ω := (ENNReal.coe_le_coe.2 hy.2).trans_lt haζ
        have := hf.2.2.2 y r hyζ.le ((ENNReal.coe_le_coe.2 hr.2.le).trans hcζ.le) he
        exact ⟨this.2, y, this.1, hyζ, he⟩
      have htc : t₀ ≤ c := by
        by_contra! h3
        obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min h3 hcc)
        exact absurd (hle' r ⟨hr1, hr2.trans_le (min_le_right _ _)⟩).1
          (not_le.2 (hr2.trans_le (min_le_left _ _)))
      refine hc' c c' htc hcc hcζ.le ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨-, y, h3, h4, h5⟩ := hle' r hr
      exact ⟨y, ⟨h3, h4⟩, h5⟩
    · obtain ⟨f, hP', hS, hfr⟩ := left_of_crosses p₁ p₂ hf hs ht hH hC ha
      exact ⟨f, hP', hS, hfr.mono fun v hv => by rw [hsign]; exact hv⟩
  · -- merging
    have h2 : θ₁ = θ₂ := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · linarith
      · exact absurd h3 hχ.ne'
    exact follow_of_agree hs ht (hZ h2 s t hc) ht₁ hs₁
  · -- bouncing
    have h2 : θ₁ < θ₂ := by
      by_contra! h3
      exact absurd (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h3) hχ.le) (not_le.2 h1)
    refine ⟨noShare_of_images ht0 ht hs fun c c' a hcc hcζ haζ hsub => ?_, ?_⟩
    · exact (AuditFix.Cross.noArcStrict_of_ordered (hP h2) (hW h2) a c' haζ hcζ).2
        ⟨c, c', hcc, le_rfl, hsub⟩
    obtain ⟨A, hA, hAζ⟩ := exists_real_lt hs
    obtain ⟨C, hC, hCζ⟩ := exists_real_lt ht
    obtain ⟨α', β', hα, hβ, hsub⟩ := hP h2 A C hAζ hCζ
    have a0 : α' 0 = x₁ := by rw [hα.2.2.2.2 0 zero_le]; exact Sec7.IsPathGood.zero p₁
    have b0 : β' 0 = x₂ := by rw [hβ.2.2.2.2 0 zero_le]; exact Sec7.IsPathGood.zero p₂
    have q₁ := Supp9B.isProperCurve_of_isProperCompletion hα
    have q₂ := Supp9B.isProperCurve_of_isProperCompletion hβ
    have b0i : (β' 0).im = 0 := by rw [b0]; simp
    have hright := Supp9B.range_subset_closedRightSide q₁ q₂ (by rw [a0]; simp) b0i
      (by rw [a0, b0]; simpa using hx.le) hsub
    obtain ⟨f, hfP, hline, hmono, -, hR⟩ := N27_4Fin.exists_flat q₂ b0i
    have hCr : (t : ℝ) < C := NNReal.coe_lt_coe.2 hC
    have ht0r : (0 : ℝ) < t := NNReal.coe_pos.2 ht0
    have hval : ∀ u : ℝ, 0 ≤ u → u ≤ C → realTime (η₂ ω) u = Supp9B.seedLine β' u := by
      intro u h0 hu
      have h3 := Supp9B.seedLine_coe β' u.toNNReal
      rw [Real.coe_toNNReal _ h0] at h3
      rw [h3]
      exact (hβ.2.2.2.2 _ (Real.toNNReal_le_iff_le_coe.2 hu)).symm
    have hpr : (f.F (realTime (η₂ ω) t)).im = 0 := by rw [hval t ht0r.le hCr.le]; exact hline _
    obtain ⟨r1, r2, r3⟩ := recentre hfP hpr
    refine ⟨⟨f.F.trans (Homeomorph.addRight (-f.F (realTime (η₂ ω) t))), f.L⟩, r1,
      ⟨min t (C - t), lt_min ht0r (by linarith), ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩, ?_⟩
    · show f.F (realTime (η₂ ω) t) + -f.F (realTime (η₂ ω) t) = 0
      ring
    · have hm := fun w (hw : w ∈ Icc ((t : ℝ) - min (t : ℝ) (C - t)) (t + min (t : ℝ) (C - t))) =>
        hval w (by linarith [hw.1, min_le_left (t : ℝ) (C - t)])
          (by linarith [hw.2, min_le_right (t : ℝ) (C - t)])
      simp only [r3, hm u hu, hm v hv]
      exact sub_lt_sub_right (hmono huv) _
    · refine (r2 _).trans ?_
      rw [hval u (by linarith [hu.1, min_le_left (t : ℝ) (C - t)])
        (by linarith [hu.2, min_le_right (t : ℝ) (C - t)])]
      exact hline _
    · have hAr : (s : ℝ) < A := NNReal.coe_lt_coe.2 hA
      filter_upwards [gt_mem_nhds hAr] with v hv
      have h3 : realTime (η₁ ω) v = α' v.toNNReal :=
        (hα.2.2.2.2 _ (Real.toNNReal_le_iff_le_coe.2 hv.le)).symm
      have h4 : (f.F (realTime (η₁ ω) v)).im ≤ 0 := by
        rw [h3]
        rcases hright ⟨v.toNNReal, rfl⟩ with h5 | h5
        · exact (hR _ h5).le
        · obtain ⟨y, hy⟩ := Supp9B.seedLine_surj b0i h5
          rw [← hy]; exact (hline y).le
      have h5 := r2 (realTime (η₁ ω) v)
      rw [neg_mul, hsign]
      show 0 ≤ -((f.F.trans (Homeomorph.addRight (-f.F (realTime (η₂ ω) t)))) (realTime (η₁ ω) v)).im
      linarith

end IGBlueprint.Lib.N27_3Fin
