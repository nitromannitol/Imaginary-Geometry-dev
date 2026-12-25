/-
The area rate of the line from a singular point: in every coupling the area of the `2^{-n}`
neighbourhood of the line up to a time before the lifetime is `o(1/n)`, from the equation of the
driving function.
-/
import IGBlueprint.Lib.PrintedP4AreaRate
import InteractingSLE.Spec.Sec2.RestartMarkov

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Ito

section Bound

variable {Ω : Type} {S : Sys Ω} [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {P : Measure Ω}

/-- The event that the flow from `w` reaches conformal radius below `e` at some time, within the
bounds. -/
def evR (S : Sys Ω) (w : ℂ) (c m e : ℝ) (N : ℝ≥0) : Set Ω :=
  ⋃ i : ℕ, {ω | ∃ s : ℝ≥0, s ≤ N ∧ (s : ℝ≥0∞) < S.ζ ω ∧ (∀ r ≤ s, S.size r ω ≤ m) ∧
    2 * c ≤ (fwdMap (S.path ω) s S.z).im ∧
    2 * (w.im / (i + 1) / 2) ≤ (fwdMap (S.path ω) s w).im ∧
    (fwdMap (S.path ω) s w).im * Real.exp (-(logDerivFwd (S.path ω) s w).re) < e}

theorem measure_evR_le [IsProbabilityMeasure P] (hS : S.Good 𝓕 P) [𝓕.IsRightContinuous]
    {w : ℂ} (hw : 0 < w.im) {c m e : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (he : 0 < e) (N : ℝ≥0) :
    P (evR S w c m e N) ≤ ENNReal.ofReal
      (2 * Real.exp (Real.pi / 2 * ((∑ i, |S.ρL i|) + ∑ i, |S.ρR i|))
          * Real.exp (S.Mc c * w.im / 2) * (e / w.im) ^ (min (4 - S.κ) (S.κ / 2) / 8)) := by
  unfold evR
  rw [Monotone.measure_iUnion]
  · refine iSup_le fun i => ?_
    have hδ : 0 < w.im / ((i : ℝ) + 1) / 2 := by positivity
    have hδw : w.im / ((i : ℝ) + 1) / 2 ≤ w.im := by
      have h1 : w.im / ((i : ℝ) + 1) ≤ w.im := div_le_self hw.le (by
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith)
      linarith
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (one_point hS hc hδ hδw hm he N)
  · intro i i' hii ω ⟨s, h1, h2, h3, h4, h5, h6⟩
    refine ⟨s, h1, h2, h3, h4, le_trans ?_ h5, h6⟩
    have : w.im / ((i' : ℝ) + 1) ≤ w.im / ((i : ℝ) + 1) := by
      refine div_le_div_of_nonneg_left hw.le (by positivity) ?_
      have : (i : ℝ) ≤ i' := Nat.cast_le.2 hii
      linarith
    linarith

end Bound

/-- A continuous function which is at most `m` at the rational times up to a rational time is at
most `m` at all times up to it. -/
theorem le_of_le_rat {f : ℝ≥0 → ℝ} {q : ℚ≥0} {m : ℝ} (hf : ContinuousOn f (Iic (q : ℝ≥0)))
    (h : ∀ r : ℚ≥0, r ≤ q → f r ≤ m) {r : ℝ≥0} (hr : r ≤ q) : f r ≤ m := by
  rcases hr.eq_or_lt with rfl | hr
  · exact h q le_rfl
  by_contra hc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hf r hr.le) (f r - m)
    (sub_pos.2 (not_le.1 hc))
  have hlt : (r : ℝ) < min (((q : ℝ≥0)) : ℝ) (r + δ) :=
    lt_min (by exact_mod_cast hr) (by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
  have ha0 : (0 : ℚ) ≤ a := by exact_mod_cast (NNReal.coe_nonneg r).trans ha1.le
  set a' : ℚ≥0 := ⟨a, ha0⟩ with ha'
  have hac : (((a' : ℝ≥0)) : ℝ) = (a : ℝ) := by rw [ha']; rfl
  have haq : (a' : ℝ≥0) ≤ q := by
    rw [← NNReal.coe_le_coe, hac]
    exact (ha2.trans_le (min_le_left _ _)).le
  have haq' : a' ≤ q := by exact_mod_cast haq
  have hd : dist (a' : ℝ≥0) r < δ := by
    rw [NNReal.dist_eq, hac, abs_of_nonneg (by linarith)]
    have := ha2.trans_le (min_le_right _ _)
    linarith
  have h1 := hδ haq hd
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := h a' haq'
  linarith [h1.1]

/-- **The area rate of the line from a singular point**, from the equation of its driving
function. -/
theorem area_rate_of_drive_equation (κ α β x θ : ℝ) (z : ℂ) (hκ : 0 < κ) (hκ4 : κ < 4)
    (hz : 0 < z.im) (b : Steps) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ)
    (hpath : ∀ᵐ ω ∂P,
      SingularPath (InteractingSLE.flowLineXL b.value b.changes x)
        (InteractingSLE.flowLineXR b.value b.changes x)
        (InteractingSLE.flowLineRhoL κ b.value b.changes x θ)
        (InteractingSLE.flowLineRhoR κ b.value b.changes x θ) (z - x) (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω) ∧
      η ω 0 = x ∧ ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          ((fun s => η ω s - x) '' Icc 0 t))
    (heq : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (pr : Ω' → Ω)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (B : ℝ≥0 → Ω' → ℝ),
      MeasurePreserving pr P' P ∧ InteractingSLE.IsFilteredBrownianReal 𝓕 B P' ∧
      InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => W t (pr ω)) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VL i t (pr ω))) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VR i t (pr ω))) ∧
      ∀ᵐ ω ∂P', ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
        IntervalIntegrable (fun s : ℝ => singularDrift κ α β
            (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x)) volume 0 t ∧
        W t (pr ω) = Real.sqrt κ * B t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoL κ b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoR κ b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VR i s.toNNReal (pr ω)))
          + ∫ s in (0 : ℝ)..t, singularDrift κ α β (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      Tendsto (fun n : ℕ => (n : ℝ≥0∞) * volume (Metric.thickening ((1 / 2 : ℝ) ^ n)
        (η ω '' Icc 0 t))) atTop (𝓝 0) := by
  obtain ⟨Ω', mΩ', P', hP', pr, 𝓕, B, hpr, hB, adW, adL, adR, heq⟩ := heq
  set PP : Ω → Prop := fun ω =>
    SingularPath (InteractingSLE.flowLineXL b.value b.changes x)
        (InteractingSLE.flowLineXR b.value b.changes x)
        (InteractingSLE.flowLineRhoL κ b.value b.changes x θ)
        (InteractingSLE.flowLineRhoR κ b.value b.changes x θ) (z - x) (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω) ∧
      η ω 0 = x ∧ ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          ((fun s => η ω s - x) '' Icc 0 t) with hPP
  set N0 := toMeasurable P {ω | ¬ PP ω} with hN0
  have hN00 : P N0 = 0 := by
    rw [hN0, measure_toMeasurable]
    exact ae_iff.1 hpath
  set G : Set Ω := N0ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGP : ∀ ω ∈ G, PP ω := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    refine ae_iff.2 ?_
    have : {ω | ω ∉ G} = N0 := by
      ext ω
      simp [hG]
    rw [this]
    exact hN00
  set ζ1 : Ω → ℝ≥0∞ := G.indicator ζ with hζ1
  have hζ1G : ∀ (q : ℝ≥0) (ω : Ω), (q : ℝ≥0∞) < ζ1 ω → ω ∈ G ∧ (q : ℝ≥0∞) < ζ ω := by
    intro q ω h
    by_cases hω : ω ∈ G
    · rw [hζ1, indicator_of_mem hω] at h
      exact ⟨hω, h⟩
    · rw [hζ1, indicator_of_notMem hω] at h
      simp at h
  set S : Sys Ω :=
    { κ := κ, α := α, β := β, z := z - x
      nL := InteractingSLE.flowLineNL b.value b.changes x
      nR := InteractingSLE.flowLineNR b.value b.changes x
      xL := InteractingSLE.flowLineXL b.value b.changes x
      xR := InteractingSLE.flowLineXR b.value b.changes x
      ρL := InteractingSLE.flowLineRhoL κ b.value b.changes x θ
      ρR := InteractingSLE.flowLineRhoR κ b.value b.changes x θ
      B := fun _ _ => 0, W := W, VL := VL, VR := VR, ζ := ζ1 } with hS
  have hzS : 0 < S.z.im := by
    show 0 < (z - (x : ℂ)).im
    simpa using hz
  have hc : ∀ (q : ℝ≥0) (ω : Ω), (q : ℝ≥0∞) < S.ζ ω →
      ContinuousOn (fun s => S.W s ω) (Iic q) := by
    intro q ω h
    obtain ⟨hω, hq⟩ := hζ1G q ω h
    exact (hGP ω hω).1.2.2.2.1.mono fun s hs => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hq
  have h0 : ∀ (q : ℝ≥0) (ω : Ω), (q : ℝ≥0∞) < S.ζ ω → S.W 0 ω = 0 := by
    intro q ω h
    exact (hGP ω (hζ1G q ω h).1).1.1
  have had : ∀ (X : ℝ≥0 → Ω → ℝ) (A' : Set (ℝ × (Fin S.nL → ℝ) × (Fin S.nR → ℝ)))
      (q : ℝ≥0) (A : Set ℝ), MeasurableSet A' →
      (∀ ω, (W q ω, (fun i => VL i q ω), fun i => VR i q ω) ∈ A' ↔ X q ω ∈ A) →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ X q ω ∈ A} := by
    intro X A' q A hA' hiff
    have e1 : {ω | (q : ℝ≥0∞) < S.ζ ω ∧ X q ω ∈ A} = G ∩ {ω | (q : ℝ≥0∞) < ζ ω ∧
        (W q ω, (fun i => VL i q ω), fun i => VR i q ω) ∈ A'} := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨hω, hq⟩ := hζ1G q ω h1
        exact ⟨hω, hq, (hiff ω).2 h2⟩
      · rintro ⟨hω, h1, h2⟩
        refine ⟨?_, (hiff ω).1 h2⟩
        show (q : ℝ≥0∞) < ζ1 ω
        rwa [hζ1, indicator_of_mem hω]
    rw [e1]
    exact hGm.inter (hX q A' hA')
  have hWm : ∀ (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.W q ω ∈ A} := fun q A hA =>
    had W (Prod.fst ⁻¹' A) q A (measurable_fst hA) fun _ => Iff.rfl
  have hLm : ∀ i (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.VL i q ω ∈ A} := fun i q A hA =>
    had (VL i) ((fun p => p.2.1 i) ⁻¹' A) q A
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) hA) fun _ => Iff.rfl
  have hRm : ∀ i (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.VR i q ω ∈ A} := fun i q A hA =>
    had (VR i) ((fun p => p.2.2 i) ⁻¹' A) q A
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) hA) fun _ => Iff.rfl
  have hevm : ∀ (w : ℂ) (c m e : ℝ) (N : ℝ≥0), MeasurableSet (ev S w c m e N) :=
    fun w c m e N => measurableSet_ev hc h0 hWm hLm hRm w c m e N
  -- the space with the Brownian motion
  obtain ⟨B1, hB1m, hB1c, hB10, hB1, hB1eq⟩ := QuantumZipper.RS.exists_good_version0 hB.1
  set 𝓖 := InteractingSLE.usualAugmentation 𝓕 P' with h𝓖
  have : 𝓖.IsRightContinuous := InteractingSLE.Ito.isRightContinuous_usualAugmentation _ _
  have hBG : InteractingSLE.IsFilteredBrownianReal 𝓖 B1 P' := by
    have hU := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hB
    have hae' : ∀ t, B t =ᵐ[P'] B1 t := fun t => hB1eq.mono fun ω h => (h t).symm
    refine ⟨hB1, fun t => ?_, fun s t hst => ?_⟩
    · exact InteractingSLE.Sec2.Restart.measurable_of_ae_eq_of_null (𝓖.le t)
        (fun A hA hA0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hA hA0 t)
        (hU.2.1 t) (hB1m t) (hae' t)
    · refine InteractingSLE.Sec2.Restart.indep_comap_congr ?_ (hU.2.2 s t hst)
      filter_upwards [hB1eq] with ω h
      simp [h]
  set Bad' : Set Ω' := {ω | ¬ ((∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
      IntervalIntegrable (fun s : ℝ => singularDrift κ α β
          (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x)) volume 0 t ∧
      W t (pr ω) = Real.sqrt κ * B t ω
        + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoL κ b.value b.changes x θ i /
            (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
        + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoR κ b.value b.changes x θ i /
            (W s.toNNReal (pr ω) - VR i s.toNNReal (pr ω)))
        + ∫ s in (0 : ℝ)..t, singularDrift κ α β (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x))
      ∧ ∀ t, B1 t ω = B t ω)} with hBad
  have hBad0 : P' Bad' = 0 := ae_iff.1 (heq.and hB1eq)
  set G' : Set Ω' := (toMeasurable P' Bad')ᶜ ∩ pr ⁻¹' G with hG'
  have hG'm : MeasurableSet G' :=
    (measurableSet_toMeasurable _ _).compl.inter (hpr.measurable hGm)
  have hG'0 : P' G'ᶜ = 0 := by
    rw [hG', compl_inter, compl_compl]
    refine measure_union_null (by rw [measure_toMeasurable]; exact hBad0) ?_
    rw [← preimage_compl, hpr.measure_preimage hGm.compl.nullMeasurableSet, hG, compl_compl]
    exact hN00
  set ζ2 : Ω' → ℝ≥0∞ := G'.indicator (fun ω => ζ (pr ω)) with hζ2
  have hζ2G : ∀ (q : ℝ≥0) (ω : Ω'), (q : ℝ≥0∞) < ζ2 ω → ω ∈ G' ∧ (q : ℝ≥0∞) < ζ (pr ω) := by
    intro q ω h
    by_cases hω : ω ∈ G'
    · rw [hζ2, indicator_of_mem hω] at h
      exact ⟨hω, h⟩
    · rw [hζ2, indicator_of_notMem hω] at h
      simp at h
  set S' : Sys Ω' :=
    { κ := κ, α := α, β := β, z := z - x
      nL := InteractingSLE.flowLineNL b.value b.changes x
      nR := InteractingSLE.flowLineNR b.value b.changes x
      xL := InteractingSLE.flowLineXL b.value b.changes x
      xR := InteractingSLE.flowLineXR b.value b.changes x
      ρL := InteractingSLE.flowLineRhoL κ b.value b.changes x θ
      ρR := InteractingSLE.flowLineRhoR κ b.value b.changes x θ
      B := B1, W := fun t ω => W t (pr ω), VL := fun i t ω => VL i t (pr ω)
      VR := fun i t ω => VR i t (pr ω), ζ := ζ2 } with hS'
  have had' : ∀ (X : ℝ≥0 → Ω' → ℝ),
      InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) X →
      InteractingSLE.AdaptedBefore 𝓖 ζ2 X := by
    intro X hXa t A hA
    have e1 : {ω | (t : ℝ≥0∞) < ζ2 ω ∧ X t ω ∈ A}
        = G' ∩ {ω | (t : ℝ≥0∞) < ζ (pr ω) ∧ X t ω ∈ A} := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨hω, ht⟩ := hζ2G t ω h1
        exact ⟨hω, ht, h2⟩
      · rintro ⟨hω, h1, h2⟩
        refine ⟨?_, h2⟩
        rwa [hζ2, indicator_of_mem hω]
    rw [e1]
    have hnull : P' G'ᶜ = 0 := hG'0
    have h1 : MeasurableSet[𝓖 t] G' := by
      have := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓕) hG'm.compl
        hnull t
      have h2 := this.compl
      rwa [compl_compl] at h2
    exact h1.inter (InteractingSLE.Ito.le_usualAugmentation 𝓕 P' t _ (hXa t A hA))
  have hGood : S'.Good 𝓖 P' := by
    refine ⟨hκ, hκ4, hzS, hBG, hB1c, hB10, had' _ adW, fun i => had' _ (adL i),
      fun i => had' _ (adR i), fun ω t ht => ?_⟩
    obtain ⟨hω, htζ⟩ := hζ2G t ω ht
    have hgood := hω.1
    have hP := hGP (pr ω) hω.2
    obtain ⟨⟨w0, vL0, vR0, cw, cvl, cvr, hord, heqv, nullL, nullR, hthr, -, -⟩, -⟩ := hP
    have hb : (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
        IntervalIntegrable (fun s : ℝ => singularDrift κ α β
            (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x)) volume 0 t ∧
        W t (pr ω) = Real.sqrt κ * B t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoL κ b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoR κ b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VR i s.toNNReal (pr ω)))
          + ∫ s in (0 : ℝ)..t, singularDrift κ α β (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x))
        ∧ ∀ t, B1 t ω = B t ω := by
      by_contra h
      exact hgood (subset_toMeasurable _ _ h)
    have hsub : Iic t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < ζ (pr ω)} := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) htζ
    have hmem : ∀ s ∈ Icc (0 : ℝ) t, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ (pr ω) := fun s hs =>
      hsub (Real.toNNReal_le_iff_le_coe.2 hs.2)
    refine
      { contW := cw.mono hsub
        contL := fun i => (cvl i).mono hsub
        contR := fun i => (cvr i).mono hsub
        zero := w0
        zeroL := vL0
        zeroR := vR0
        le := (hord t htζ).2.1
        ge := (hord t htζ).2.2.1
        eqL := (heqv t htζ).1
        eqR := (heqv t htζ).2
        hz := (hthr t htζ).2
        nullL := fun i => by
          refine measure_mono_null ?_ (nullL i)
          intro s hs
          exact ⟨hs.1.1, hmem s hs.1, hs.2⟩
        nullR := fun i => by
          refine measure_mono_null ?_ (nullR i)
          intro s hs
          exact ⟨hs.1.1, hmem s hs.1, hs.2⟩
        drift := (hb.1 t htζ).1
        eq := ?_ }
    show W t (pr ω) = Real.sqrt κ * B1 t ω + _ + _ + _
    rw [hb.2 t]
    exact (hb.1 t htζ).2
  -- the bound on the events
  set d := min (4 - κ) (κ / 2) / 8 with hd
  have hd0 : 0 < d := by
    have h1 : 0 < 4 - κ := by linarith
    have h2 : 0 < κ / 2 := by linarith
    have := lt_min h1 h2
    rw [hd]
    positivity
  set K := 2 * Real.exp (Real.pi / 2 * ((∑ i, |S.ρL i|) + ∑ i, |S.ρR i|)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ (c m : ℝ), 0 < c → ∀ (N : ℝ≥0) (w : ℂ) (e : ℝ), 0 < w.im → 0 < e →
      P (ev S w c m e N) ≤ ENNReal.ofReal
        (K * Real.exp (S.Mc (c / 2) / 2 * w.im) * (e / w.im) ^ d) := by
    intro c m hc0 N w e hw he
    set bb : ℝ := (m + (∑ i, |S.ρL i| * ((m + |S.xL i|) / 2))
      + (∑ i, |S.ρR i| * ((m + |S.xR i|) / 2)) + S.Mc c * N) / Real.sqrt κ with hbb
    set m' := max 0 (m + bb) with hm'
    have hsub : pr ⁻¹' (ev S w c m e N) ⊆ evR S' w (c / 2) m' e N ∪ G'ᶜ := by
      intro ω hω
      by_cases hωG : ω ∈ G'
      swap
      · exact Or.inr hωG
      left
      have hω' : pr ω ∈ ev S w c m e N := hω
      obtain ⟨q, hqN, hqζ, hsize, hcz, hw0, hval⟩ := mem_iUnion.1 hω'
      have hqζ' : (((q : ℝ≥0)) : ℝ≥0∞) < ζ (pr ω) := (hζ1G _ _ hqζ).2
      have hq2 : (((q : ℝ≥0)) : ℝ≥0∞) < S'.ζ ω := by
        show _ < ζ2 ω
        rwa [hζ2, indicator_of_mem hωG]
      have hAq := hGood.at_ ω q hq2
      have hsc : ContinuousOn (fun r => S.size0 r (pr ω)) (Iic (q : ℝ≥0)) := by
        unfold Sys.size0
        refine (hAq.contW.abs.add ?_).add ?_
        · exact continuousOn_finsetSum _ fun i _ => (hAq.contL i).abs
        · exact continuousOn_finsetSum _ fun i _ => (hAq.contR i).abs
      have hsize' : ∀ r : ℝ≥0, r ≤ q → S.size0 r (pr ω) ≤ m :=
        fun r hr => le_of_le_rat hsc hsize hr
      have hzq := alive_z (S := S') hAq hzS
      have hVq : Continuous (S'.stop ω q) := stop_cont hAq
      have hzim : ∀ s : ℝ, 0 ≤ s → s ≤ ((q : ℝ≥0) : ℝ) → c ≤ (fwdMap (S'.path ω) s S'.z).im := by
        intro s hs0 hs
        rw [(stop_flow (S := S') ω (T := (q : ℝ≥0)) hs0 hs S'.z).1]
        have h1 := (im_fwdMap_le_of_le hVq hs0 hs hzq).1
        rw [← (stop_flow (S := S') ω (T := (q : ℝ≥0)) (NNReal.coe_nonneg _) le_rfl S'.z).1] at h1
        exact hcz.le.trans h1
      have hMc : 0 ≤ S.Mc c := by
        unfold Sys.Mc
        positivity
      have hB : ∀ r : ℝ≥0, r ≤ q → |B1 r ω| ≤ bb := by
        intro r hr
        have hrζ : (r : ℝ≥0∞) < S'.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hq2
        have hA := hGood.at_ ω r hrζ
        have hsr := hsize' r hr
        unfold Sys.size0 at hsr
        have hsL : 0 ≤ ∑ i, |S.VL i r (pr ω)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsR : 0 ≤ ∑ i, |S.VR i r (pr ω)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hW : |W r (pr ω)| ≤ m := by
          have : |S.W r (pr ω)| ≤ m := by linarith
          exact this
        have hforce : ∀ (V : ℝ → ℝ) (y v ρ : ℝ), |v| ≤ m →
            v = y + ∫ s in (0 : ℝ)..r, 2 / (V s - S'.path ω s) →
            |∫ s in (0 : ℝ)..r, ρ / (S'.path ω s - V s)| ≤ |ρ| * ((m + |y|) / 2) := by
          intro V y v ρ hv he'
          have h1 : (∫ s in (0 : ℝ)..r, 2 / (V s - S'.path ω s))
              = -2 * ∫ s in (0 : ℝ)..r, (S'.path ω s - V s)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ => ?_
            show 2 / (V s - S'.path ω s) = -2 * (S'.path ω s - V s)⁻¹
            rw [← neg_sub (S'.path ω s) (V s), div_neg, div_eq_mul_inv, neg_mul]
          have h2 : (∫ s in (0 : ℝ)..r, ρ / (S'.path ω s - V s)) = ρ * ((y - v) / 2) := by
            have h3 : (∫ s in (0 : ℝ)..r, (S'.path ω s - V s)⁻¹) = (y - v) / 2 := by
              rw [h1] at he'
              linarith
            rw [← h3, ← intervalIntegral.integral_const_mul]
            simp only [div_eq_mul_inv]
          rw [h2, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_div, abs_two]
          have := abs_sub y v
          linarith
        have hL : ∀ i, |∫ s in (0 : ℝ)..r, S.ρL i / (S'.path ω s - S'.VL i s.toNNReal ω)|
            ≤ |S.ρL i| * ((m + |S.xL i|) / 2) := by
          intro i
          refine hforce (fun s => S'.VL i s.toNNReal ω) (S.xL i) (S'.VL i r ω) (S.ρL i) ?_
            (hA.eqL i).2
          have := Finset.single_le_sum (f := fun i => |S.VL i r (pr ω)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          have h4 : |S.VL i r (pr ω)| ≤ m := by
            have := abs_nonneg (S.W r (pr ω))
            linarith
          exact h4
        have hR : ∀ i, |∫ s in (0 : ℝ)..r, S.ρR i / (S'.path ω s - S'.VR i s.toNNReal ω)|
            ≤ |S.ρR i| * ((m + |S.xR i|) / 2) := by
          intro i
          refine hforce (fun s => S'.VR i s.toNNReal ω) (S.xR i) (S'.VR i r ω) (S.ρR i) ?_
            (hA.eqR i).2
          have := Finset.single_le_sum (f := fun i => |S.VR i r (pr ω)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          have h4 : |S.VR i r (pr ω)| ≤ m := by
            have := abs_nonneg (S.W r (pr ω))
            linarith
          exact h4
        have hD : |∫ s in (0 : ℝ)..r, singularDrift κ α β (S'.path ω) s S'.z|
            ≤ S.Mc c * N := by
          have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := (r : ℝ)) (C := S.Mc c)
            (f := fun s => singularDrift κ α β (S'.path ω) s S'.z) fun s hs => by
              rw [uIoc_of_le (NNReal.coe_nonneg r)] at hs
              rw [Real.norm_eq_abs]
              refine abs_drift_le (S := S') hc0 (S'.path ω) s S'.z (hzim s hs.1.le ?_)
              exact hs.2.trans (by exact_mod_cast hr)
          rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)] at h5
          refine h5.trans (mul_le_mul_of_nonneg_left ?_ hMc)
          exact_mod_cast hr.trans hqN
        have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
        have hsumL := (Finset.abs_sum_le_sum_abs (fun i => ∫ s in (0 : ℝ)..r,
          S.ρL i / (S'.path ω s - S'.VL i s.toNNReal ω)) Finset.univ).trans
            (Finset.sum_le_sum fun i _ => hL i)
        have hsumR := (Finset.abs_sum_le_sum_abs (fun i => ∫ s in (0 : ℝ)..r,
          S.ρR i / (S'.path ω s - S'.VR i s.toNNReal ω)) Finset.univ).trans
            (Finset.sum_le_sum fun i _ => hR i)
        have heqr : W r (pr ω) = Real.sqrt κ * B1 r ω
            + (∑ i, ∫ s in (0 : ℝ)..r, S.ρL i / (S'.path ω s - S'.VL i s.toNNReal ω))
            + (∑ i, ∫ s in (0 : ℝ)..r, S.ρR i / (S'.path ω s - S'.VR i s.toNNReal ω))
            + ∫ s in (0 : ℝ)..r, singularDrift κ α β (S'.path ω) s S'.z := hA.eq
        rw [hbb, le_div_iff₀ hsq]
        have h6 : |Real.sqrt κ * B1 r ω| = |B1 r ω| * Real.sqrt κ := by
          rw [abs_mul, abs_of_pos hsq, mul_comm]
        rw [← h6, abs_le]
        obtain ⟨a1, a2⟩ := abs_le.1 hW
        obtain ⟨b1, b2⟩ := abs_le.1 hsumL
        obtain ⟨c1, c2⟩ := abs_le.1 hsumR
        obtain ⟨d1, d2⟩ := abs_le.1 hD
        constructor <;> linarith
      obtain ⟨i, hi⟩ := exists_nat_ge (w.im / (fwdMap (S.path (pr ω)) (q : ℝ≥0) w).im)
      refine mem_iUnion.2 ⟨i, (q : ℝ≥0), hqN, hq2, fun r hr => ?_, ?_, ?_, hval⟩
      · have h1 : S'.size r ω = S.size0 r (pr ω) + |B1 r ω| := by
          unfold Sys.size Sys.size0
          show |W r (pr ω)| + |B1 r ω| + (∑ i, |VL i r (pr ω)|) + ∑ i, |VR i r (pr ω)|
            = |W r (pr ω)| + (∑ i, |VL i r (pr ω)|) + (∑ i, |VR i r (pr ω)|) + |B1 r ω|
          ring
        rw [h1]
        exact (add_le_add (hsize' r hr) (hB r hr)).trans (le_max_right _ _)
      · have : 2 * (c / 2) = c := by ring
        rw [this]
        exact hcz.le
      · have h1 : w.im / ((i : ℝ) + 1) ≤ (fwdMap (S.path (pr ω)) (q : ℝ≥0) w).im := by
          rw [div_le_iff₀ (by positivity)]
          have h2 := (div_le_iff₀ hw0).1 hi
          linarith
        have h3 : 2 * (w.im / ((i : ℝ) + 1) / 2) = w.im / ((i : ℝ) + 1) := by ring
        rw [h3]
        exact h1
    have hevR := measure_evR_le (S := S') (w := w) (c := c / 2) (m := m') (e := e) hGood hw
      (by positivity) (le_max_left _ _) he N
    rw [← hpr.measure_preimage (hevm w c m e N).nullMeasurableSet]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hG'0, add_zero]
    refine hevR.trans (le_of_eq ?_)
    have h7 : S'.Mc (c / 2) * w.im / 2 = S.Mc (c / 2) / 2 * w.im := by
      show S.Mc (c / 2) * w.im / 2 = S.Mc (c / 2) / 2 * w.im
      ring
    rw [h7]
  -- the squares which are hit
  have h1 : ∀ i m N M : ℕ, ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => (j : ℝ≥0∞) *
      hitArea S (1 / (i + 1)) m N (M + 1) j ω) atTop (𝓝 0) := by
    intro i m N M
    have hc0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hMc : 0 ≤ S.Mc (1 / ((i : ℝ) + 1) / 2) / 2 := by
      unfold Sys.Mc
      positivity
    exact tendsto_hitArea (M := M + 1) (by omega) (fun w e => hevm w _ _ e _) hK0 hMc hd0
      fun w e hw he => hbound _ _ hc0 _ w e hw he
  have h2 : ∀ᵐ ω ∂P, ∀ i m N M : ℕ, Tendsto (fun j : ℕ => (j : ℝ≥0∞) *
      hitArea S (1 / (i + 1)) m N (M + 1) j ω) atTop (𝓝 0) := by
    simp only [ae_all_iff]
    exact h1
  filter_upwards [h2, hGae] with ω hω hωG t ht
  obtain ⟨T, htT, hTζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := by exact_mod_cast htT
  obtain ⟨⟨w0, -, -, cw, cvl, cvr, -, -, -, -, hthr, -, -⟩, hη0, hηc, hfil⟩ := hGP ω hωG
  have hsub : Iic T ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hTζ
  have hζS : (T : ℝ≥0∞) < S.ζ ω := by
    show _ < ζ1 ω
    rwa [hζ1, indicator_of_mem hωG]
  have hA := area_of_hits (S := S) (γ := fun s => η ω s - x) (ω := ω) (t := t) (T := T) htT' hζS
    (cw.mono hsub) (fun i => (cvl i).mono hsub) (fun i => (cvr i).mono hsub) w0 hzS (hthr T hTζ).2
    ((hηc.mono ((Iic_subset_Iic.2 htT'.le).trans hsub)).sub continuousOn_const)
    (by simp [hη0])
    (fun s hs => hfil s (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) ht)) hω
  refine hA.congr fun n => ?_
  have e1 : thickening ((1 / 2 : ℝ) ^ n) ((fun s => η ω s - x) '' Icc 0 t)
      = (fun p : ℂ => p + x) ⁻¹' thickening ((1 / 2 : ℝ) ^ n) (η ω '' Icc 0 t) := by
    ext p
    simp only [mem_preimage, mem_thickening_iff, exists_mem_image]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have : dist p (η ω u - x) = dist (p + x) (η ω u) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ring
    rw [this]
  rw [e1, measure_preimage_add_right]

end IGBlueprint.PrintedIV.AreaRate
