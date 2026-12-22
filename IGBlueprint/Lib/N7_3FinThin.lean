import IGBlueprint.Lib.N7_3FinFit
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N5_2FinM

/-!
# Node 7.3: the path of a simple stage

`interior_time'`: every time interval before the lifetime contains an interior tip. `path_simple`: the
path is simple when the tip at the lifetime is new. `path_thin`: the path contains no interval of
the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE

variable {a : Stage}

theorem interior_time' (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t₁ t₂ : ℝ≥0}
    (h12 : t₁ < t₂) (h2 : (t₂ : ℝ≥0∞) ≤ a.life) : ∃ t, t₁ < t ∧ t < t₂ ∧ 0 < (a.η t).im := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht1, ht2⟩ := exists_between h12
  have hreal : ∀ u, t₁ < u → u < t₂ → a.η u ∉ QuantumZipper.H := fun u h1 h2 h3 =>
    absurd (show 0 < (a.η u).im from h3) (not_lt.2 (hc u h1 h2))
  have hl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 ht2).trans_le h2
  have hl1 : (t₁ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 ht1).trans hl
  have hf := hg.1.2.2 t hl
  have hf1 := hg.1.2.2 t₁ hl1
  have he : (a.η '' Icc 0 t₁) ∩ QuantumZipper.H = (a.η '' Icc 0 t) ∩ QuantumZipper.H := by
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      exact ⟨⟨u, ⟨hu.1, hu.2.trans ht1.le⟩, rfl⟩, hz⟩
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      refine ⟨⟨u, ⟨hu.1, ?_⟩, rfl⟩, hz⟩
      by_contra hlt
      exact hreal u (not_le.1 hlt) (hu.2.trans_lt ht2) hz
  have hf1' := Restart.FlowStopIdentCMI.isFilling_of_inter_H he hf1
  have hWr : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  refine fwdHull_ne_of_lt hWr hW0 t₁.coe_nonneg (NNReal.coe_lt_coe.2 ht1) ?_
  refine LP.eq_of_isFilling_of_subset hf1' hf ?_ ?_ ?_
  · exact fun z h1 _ h2 => absurd h1 h2
  · exact (QuantumZipper.fwdHull_mono).1 (NNReal.coe_le_coe.2 ht1.le)
  · exact fun z hz => hz.1

theorem path_simple (hg : a.generated) (hs : N2_8.SimpleStage a) (hl : 0 < a.life)
    (hlast : a.life ≠ ⊤ → ∀ u < a.life.toNNReal, a.η u ≠ a.η a.life.toNNReal) : a.path.Simple := by
  have hi := N5_2Fin.run_inj hg hs hl
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := N5_2Fin.path_clock hg hs hl
  have h1 : ∀ s ∈ Ico (0 : ℝ) 1, a.path.run s ≠ a.path.run 1 := by
    intro s hs' he
    obtain ⟨u, hu⟩ := hsurj ⟨s, hs'.1, hs'.2.le⟩
    have hu' : (φ u : ℝ) = s := congrArg Subtype.val hu
    obtain ⟨u1, u2⟩ := hlife u (by rw [hu']; exact hs'.2)
    have hf : a.path.run 1 = a.endPoint := N6_3Fin.path_finish_eq hg
    rw [← hu', hrun, hf, Stage.fromTime, ite_eq_left u1, Stage.endPoint] at he
    split_ifs at he with htop
    · exact absurd he (OnePoint.coe_ne_infty _)
    · refine hlast htop _ ?_ (OnePoint.coe_injective he)
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]
      exact u2
  intro s hs' t ht he
  rcases hs'.2.lt_or_eq with h2 | rfl
  · rcases ht.2.lt_or_eq with h3 | rfl
    · exact hi ⟨hs'.1, h2⟩ ⟨ht.1, h3⟩ he
    · exact absurd he (h1 s ⟨hs'.1, h2⟩)
  · rcases ht.2.lt_or_eq with h3 | rfl
    · exact absurd he.symm (h1 t ⟨ht.1, h3⟩)
    · rfl

/-- Visits of points of one ray come in the order of the ray. -/
theorem visit_lt (hs : N2_8.SimpleStage a) {s : Side} {x y : ℝ} (hx : 0 < s.sign * x)
    (hxy : s.sign * x < s.sign * y) {t u : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hu0 : 0 < t) (hηt : a.η t = x) (hηu : a.η u = y) : t < u := by
  by_contra hc
  obtain ⟨s', h1, h2, h3⟩ := hs.2.1 t hu0 ht (by rw [hηt]; exact Complex.ofReal_im x)
  rw [hηt, Complex.ofReal_re] at h2
  have hss : s' = s := N8_1Fin.mem_ray_unique h2 (show x ∈ s.ray from hx)
  subst hss
  rcases (not_lt.1 hc).lt_or_eq with h4 | rfl
  · have h5 := h3 u h4 (by rw [hηu]; exact Complex.ofReal_im y)
    rw [hηt, hηu, Complex.ofReal_re, Complex.ofReal_re] at h5
    exact absurd h5 (not_lt.2 hxy.le)
  · rw [hηt] at hηu
    rw [Complex.ofReal_injective hηu] at hxy
    exact lt_irrefl _ hxy

/-- **No interval of a ray is covered before the lifetime.** -/
theorem thin_ray (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hs : N2_8.SimpleStage a)
    {s : Side} {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ z ∈ Icc x y, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ ((s.sign * z : ℝ) : ℂ) := by
  by_contra hc
  push Not at hc
  choose! τ hτ using hc
  have hsq := sign_sq s
  have hpos : ∀ z ∈ Icc x y, 0 < τ z := fun z hz => by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h1 := (hτ z hz).2
    rw [h, hg.1.1] at h1
    have h2 : s.sign * z = 0 := by exact_mod_cast h1.symm
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sign_ne s h3
    · linarith [hz.1]
  have hmono : ∀ z ∈ Icc x y, ∀ z' ∈ Icc x y, z < z' → τ z < τ z' := fun z hz z' hz' h => by
    refine visit_lt hs (s := s) (x := s.sign * z) (y := s.sign * z') ?_ ?_ (hτ z hz).1 (hpos z hz)
      (hτ z hz).2 (hτ z' hz').2
    · rw [← mul_assoc, hsq, one_mul]; linarith [hz.1]
    · rw [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul]; exact h
  have hxm : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
  have hym : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
  obtain ⟨t, h1, h2, h3⟩ := interior_time' hg hW h0 (hmono x hxm y hym hxy) (hτ y hym).1.le
  -- the last visit before `t` and the first after `t`
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  set B : Set ℂ := (fun z : ℝ => ((s.sign * z : ℝ) : ℂ)) '' Icc x y with hB
  have hBc : IsClosed B :=
    (isCompact_Icc.image (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).isClosed
  have hK1 : IsCompact (Icc 0 t ∩ a.η ⁻¹' B) := isCompact_Icc.inter_right (hBc.preimage hηc)
  have hK2 : IsCompact (Icc t (τ y) ∩ a.η ⁻¹' B) := isCompact_Icc.inter_right (hBc.preimage hηc)
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := hK1.exists_isGreatest
    ⟨τ x, ⟨bot_le, h1.le⟩, ⟨x, hxm, (hτ x hxm).2.symm⟩⟩
  obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := hK2.exists_isLeast
    ⟨τ y, ⟨h2.le, le_rfl⟩, ⟨y, hym, (hτ y hym).2.symm⟩⟩
  obtain ⟨z₁, hz₁, he₁⟩ := hu2
  obtain ⟨z₂, hz₂, he₂⟩ := hv2
  have hlife : ∀ r ≤ τ y, (r : ℝ≥0∞) < a.life := fun r hr =>
    (ENNReal.coe_le_coe.2 hr).trans_lt (hτ y hym).1
  have hut : u ≤ τ y := hu1.2.trans h2.le
  have e₁ : τ z₁ = u := hs.1 (hτ z₁ hz₁).1 (hlife u hut) ((hτ z₁ hz₁).2.trans he₁)
  have e₂ : τ z₂ = v := hs.1 (hτ z₂ hz₂).1 (hlife v hv1.2) ((hτ z₂ hz₂).2.trans he₂)
  have hreal : ∀ z ∈ Icc x y, τ z ≠ t := fun z hz he => by
    have h4 := (hτ z hz).2
    rw [he] at h4
    rw [h4, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  have hut' : u < t := lt_of_le_of_ne hu1.2 (e₁ ▸ hreal z₁ hz₁)
  have htv : t < v := lt_of_le_of_ne hv1.1 (e₂ ▸ (hreal z₂ hz₂).symm)
  have h12 : z₁ < z₂ := by
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h4 | h4
    · have := hmono z₂ hz₂ z₁ hz₁ h4
      rw [e₁, e₂] at this
      exact absurd (hut'.trans htv) (not_lt.2 this.le)
    · rw [← h4, e₂] at e₁
      exact absurd (hut'.trans htv) (e₁ ▸ lt_irrefl _)
  obtain ⟨z, hz1, hz2⟩ := exists_between h12
  have hz : z ∈ Icc x y := ⟨hz₁.1.trans hz1.le, hz2.le.trans hz₂.2⟩
  have h4 := hmono z₁ hz₁ z hz hz1
  have h5 := hmono z hz z₂ hz₂ hz2
  rw [e₁] at h4
  rw [e₂] at h5
  have hzB : a.η (τ z) ∈ B := ⟨z, hz, (hτ z hz).2.symm⟩
  rcases le_total (τ z) t with h6 | h6
  · exact absurd (hu3 ⟨⟨bot_le, h6⟩, hzB⟩) (not_le.2 h4)
  · exact absurd (hv3 ⟨⟨h6, h5.le.trans hv1.2⟩, hzB⟩) (not_le.2 h5)

/-- **The path contains no interval of the line.** -/
theorem path_thin (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hs : N2_8.SimpleStage a)
    (x y : ℝ) (hxy : x < y) : ∃ z ∈ Icc x y, realPt z ∉ a.path.trace := by
  -- an interval of one ray without the end of the path
  obtain ⟨s, p, q, hp, hpq, hsub, hend⟩ : ∃ (s : Side) (p q : ℝ), 0 < p ∧ p < q ∧
      (∀ z ∈ Icc p q, s.sign * z ∈ Icc x y) ∧ ∀ z ∈ Icc p q, a.path.finish ≠ realPt (s.sign * z) := by
    have h1 : ∃ (s : Side) (p q : ℝ), 0 < p ∧ p < q ∧ ∀ z ∈ Icc p q, s.sign * z ∈ Icc x y := by
      rcases lt_or_ge 0 y with hy | hy
      · refine ⟨.right, (max x 0 + y) / 2, y, ?_, ?_, fun z hz => ?_⟩
        · have := le_max_right x 0; linarith
        · have := max_lt hxy hy; linarith
        · have h2 := le_max_left x 0
          have h3 := max_lt hxy hy
          simp only [Side.sign, one_mul]
          exact ⟨by linarith [hz.1], hz.2⟩
      · refine ⟨.left, -(x + y) / 2, -x, ?_, ?_, fun z hz => ?_⟩
        · linarith
        · linarith
        · simp only [Side.sign]
          exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    obtain ⟨s, p, q, hp, hpq, h2⟩ := h1
    by_cases hf : ∃ z ∈ Icc p ((p + q) / 2), a.path.finish = realPt (s.sign * z)
    · obtain ⟨z, hz, he⟩ := hf
      refine ⟨s, (p + 3 * q) / 4, q, by linarith, by linarith, fun z' hz' =>
        h2 z' ⟨by linarith [hz'.1], hz'.2⟩, fun z' hz' he' => ?_⟩
      have h3 := realPt_inj (he.symm.trans he')
      have h4 := mul_left_cancel₀ (sign_ne s) h3
      linarith [hz.2, hz'.1]
    · push Not at hf
      exact ⟨s, p, (p + q) / 2, hp, by linarith, fun z hz => h2 z ⟨hz.1, by linarith [hz.2]⟩, hf⟩
  obtain ⟨z, hz, hne⟩ := thin_ray hg hW h0 hs (s := s) hp hpq
  refine ⟨s.sign * z, hsub z hz, fun hm => ?_⟩
  obtain ⟨t, ht, he⟩ := N8_1Fin.mem_trace_path hg hm (hend z hz)
  exact hne t ht (OnePoint.coe_injective he)

end IGBlueprint.Lib.N7_3Fin
