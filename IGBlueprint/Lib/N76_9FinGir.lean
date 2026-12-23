import IGBlueprint.Lib.N49_1FinAcf
import IGBlueprint.Lib.GapPath
import IGBlueprint.Lib.OneStrong
import IGBlueprint.Lib.OneUnique
import IGBlueprint.Lib.RepDiskUniq
import QuantumZipper.Proofs.Probability.CameronMartin

/-! # Node 76.9: the drifted noise of one radial force

The path of the gap up to time `z` is a function of the noise up to `z`. Adding the drift `q μ` to the equation is the same as adding the drift
`√q μ` to the noise, and up to time `z` this changes the law of the noise by the density of Cameron and Martin. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_9Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneStrong QuantumZipper.RS
open QuantumZipper.CameronMartin

/-- Two gaps with the same start and the same noise up to `t` agree at `t`. -/
theorem gap_uniq {X X' : Angle} {t : ℝ≥0} {a : ℝ} (ha : 0 < a) (hX : Continuous X) (hX' : Continuous X') (h : noCollisionTime X t)
    (h' : noCollisionTime X' t) (e : ∀ s ≤ t, X s - X' s = a * (cotInt X s - cotInt X' s)) : X t = X' t := by
  have i1 := GapContraction.intervalIntegrable_cot hX h
  have i2 := GapContraction.intervalIntegrable_cot hX' h'
  have a1 := i1.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := (0:ℝ)) (b := t))
  have a2 := i2.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := (0:ℝ)) (b := t))
  have e' : ∀ x ∈ Icc (0:ℝ) t, a * ((∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2))) =
      X x.toNNReal - X' x.toNNReal := fun x hx => by
    have := e x.toNNReal (by rw [Real.toNNReal_le_iff_le_coe]; exact hx.2)
    unfold cotInt at this
    rw [Real.coe_toNNReal x hx.1] at this
    exact this.symm
  have hu1 : uIcc 0 (t:ℝ) = Icc 0 (t:ℝ) := uIcc_of_le t.coe_nonneg
  have key := N49_1Fin.zero_of_ac (d := fun x => Real.cot (X x.toNNReal / 2) - Real.cot (X' x.toNNReal / 2)) t.coe_nonneg (a1.sub a2) (by simp) (by
    have d1 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) (Real.cot (X x.toNNReal / 2)) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [i1.ae_hasDerivAt_integral] with x h5 hx
      exact h5 (by rwa [hu1]) 0 (by simp)
    have d2 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2)) (Real.cot (X' x.toNNReal / 2)) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [i2.ae_hasDerivAt_integral] with x h5 hx
      exact h5 (by rwa [hu1]) 0 (by simp)
    filter_upwards [d1, d2, h.1, h'.1, ae_restrict_mem measurableSet_Icc] with x b1 b2 b3 b4 hx
    refine ⟨b1.sub b2, ?_⟩
    show _ * ((∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2))) ≤ 0
    have h6 := e' x hx
    rcases le_total (X x.toNNReal) (X' x.toNNReal) with h7 | h7
    · refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (GapPath.antitoneOn_cot_half' b3 b4 h7)) ?_
      by_contra hc
      nlinarith [mul_pos ha (not_le.1 hc)]
    · refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (GapPath.antitoneOn_cot_half' b4 b3 h7)) ?_
      by_contra hc
      nlinarith [mul_neg_of_pos_of_neg ha (not_le.1 hc)])
  have h1 := e' t ⟨t.coe_nonneg, le_rfl⟩
  rw [Real.toNNReal_coe] at h1
  have h2 : (∫ u in (0:ℝ)..t, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..t, Real.cot (X' u.toNNReal / 2)) = 0 := key
  rw [h2, mul_zero] at h1
  linarith

theorem weight_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {g : X → Y} (hg : Measurable g) {f : Y → ℝ}
    (hf : Measurable f) : weight (μ.map g) f = (weight μ (f ∘ g)).map g := by
  unfold weight
  ext s hs
  have h : Measurable fun y => ENNReal.ofReal (f y) := ENNReal.measurable_ofReal.comp hf
  rw [withDensity_apply _ hs, setLIntegral_map hs h hg, Measure.map_apply hg hs, withDensity_apply _ (hg hs)]
  rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x b : ℝ} {z : ℝ≥0}

/-- The noise with a drift up to time `z`. -/
def drf (b : ℝ) (z : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := B t ω + b * (min t z : ℝ≥0)

theorem measurable_drf (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) : Measurable (drf b z B t) := (hBm t).add_const _

omit mΩ in
theorem continuous_drf (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (drf b z B · ω) :=
  (hBc ω).add (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

/-- The density of the drift. -/
def dns (b : ℝ) (z : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := Real.exp (b * B z ω - b^2 * z / 2)

/-- **Cameron–Martin for the drift up to `z`**, on the space of continuous paths. -/
theorem cm_drift (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) :
    (weight P (dns b z B)).map (toCPath B hBc) = P.map (toCPath (drf b z B) (continuous_drf hBc)) := by
  have hp := hB.toIsPreBrownianReal
  have hcm := map_tiltMeasure_path hp.isGaussianProcess hBm hp.integral_eval (Finsupp.single z b)
  have hcs : ∀ t, covShift B P (Finsupp.single z b) t = b * (min t z : ℝ≥0) := fun t => by
    unfold covShift covK
    by_cases hb : b = 0
    · simp [hb]
    · rw [Finsupp.support_single _ hb, Finset.sum_singleton, Finsupp.single_eq_same, hp.covariance_eval]
  have hcn : covNorm B P (Finsupp.single z b) = b^2 * z := by
    unfold covNorm
    by_cases hb : b = 0
    · simp [hb]
    · rw [Finsupp.support_single _ hb, Finset.sum_singleton, Finsupp.single_eq_same, hcs, min_self]; ring
  have hco : ∀ ω, comb B (Finsupp.single z b) ω = b * B z ω := fun ω => by
    unfold comb
    by_cases hb : b = 0
    · simp [hb]
    · rw [Finsupp.support_single _ hb, Finset.sum_singleton, Finsupp.single_eq_same]
  have ht : tiltMeasure B P (Finsupp.single z b) = weight P (dns b z B) := by
    unfold tiltMeasure weight tiltDensity dns
    congr 1
    funext ω
    rw [hco, hcn]
    rfl
  rw [ht] at hcm
  have hm1 := measurable_toCPath hBm hBc
  have hm2 := measurable_toCPath (measurable_drf (b := b) (z := z) hBm) (continuous_drf hBc)
  refine map_val_injective_rs ?_
  rw [Measure.map_map measurable_subtype_coe hm1, Measure.map_map measurable_subtype_coe hm2]
  refine Eq.trans hcm (congrArg (fun F => P.map F) ?_)
  funext ω t
  show B t ω + _ = B t ω + _
  rw [hcs]

omit mΩ in
/-- A continuous path is read by the coordinate process. -/
theorem good_read {C : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (C · ω)) {ω : Ω}
    (h : Fin q ρ μ x canonBM (toCPath C hc ω) ∧ GoodGap q ρ μ x (fun t => canonBM t (toCPath C hc ω)) (gapPath q ρ μ x canonBM (toCPath C hc ω))) :
    Fin q ρ μ x C ω ∧ GoodGap q ρ μ x (fun t => C t ω) (gapPath q ρ μ x C ω) := h

/-- The gap of the equation is good for the drifted noise. -/
theorem ae_good_drf (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) : ∀ᵐ ω ∂P, Fin q ρ μ x (drf b z B) ω ∧
      GoodGap q ρ μ x (fun t => drf b z B t ω) (gapPath q ρ μ x (drf b z B) ω) := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hm1 := measurable_toCPath hBm hBc
  have hm2 := measurable_toCPath (measurable_drf (b := b) (z := z) hBm) (continuous_drf hBc)
  have h1 := ae_fin_eq (q := q) (ρ := ρ) (μ := μ) (x := x) (isBrownianReal_canonBM hB.toIsPreBrownianReal hBm hBc) measurable_canonBM continuous_canonBM hρ hx
  have hac : P.map (toCPath (drf b z B) (continuous_drf hBc)) ≪ P.map (toCPath B hBc) := by
    rw [← cm_drift hB hBm hBc]
    exact (withDensity_absolutelyContinuous _ _).map hm1
  filter_upwards [ae_of_ae_map hm2.aemeasurable (hac.ae_le h1)] with ω h2
  exact good_read (continuous_drf hBc) ⟨h2.1, goodGap_gapPath (B := canonBM) continuous_canonBM hρ h2.1 h2.2⟩

/-- **The drift of the equation is a drift of the noise**, for the past at `z`. -/
theorem past_drf (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) (hb : q * μ = Real.sqrt q * b) :
    ∀ᵐ ω ∂P, (radProc q ρ μ w x B ω).past z = (radProc q ρ 0 w x (drf b z B) ω).past z := by
  filter_upwards [ae_good_drf (q := q) (μ := 0) (b := b) (z := z) hB hBm hBc hρ hx, ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with ω h1 h2
  have h3 := goodGap_gapPath hBc hρ h2.1 h2.2
  unfold radProc
  rw [ite_eq_left h1.1, ite_eq_left h2.1]
  refine past_build_congr fun u hu => ?_
  refine gap_uniq (a := (ρ+2)/2) (by linarith) h3.1 h1.2.1 (h3.2.2.1 u) (h1.2.2.2.1 u) fun s hs => ?_
  have h4 : drf b z B s ω = B s ω + b * s := by unfold drf; rw [min_eq_left (hs.trans hu)]
  rw [h3.2.2.2 s, h1.2.2.2.2 s]
  beta_reduce
  rw [h4, hb]
  ring

end IGBlueprint.Lib.N76_9Fin
