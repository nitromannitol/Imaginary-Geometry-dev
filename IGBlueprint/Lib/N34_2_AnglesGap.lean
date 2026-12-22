import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib N20_0 N21_1Pair OneLaw
open QuantumZipper.RS (CPath)
open IGBlueprint.Lib.RadTransfer (canonBM0)

/-- The driving noise of a one force radial process. -/
def radNoise (q ρ μ : ℝ) (r : Radial) (t : ℝ≥0) : ℝ :=
  (r.W t - r.W 0 + ρ / 2 * (r.V 0 t - r.V 0 0) - q * μ * t) / Real.sqrt q

/-- The negated noise as a continuous path, read measurably from the code of the process. -/
def noisePath (q ρ μ : ℝ) (r : Radial) : CPath :=
  ⟨fun t => -radNoise q ρ μ (decodeRadial (encodeRadial r)) t, by
    have h := decodeRadial_continuous (encodeRadial r)
    have hW := h.1
    have hV := h.2 0
    exact ((((hW.sub continuous_const).add ((hV.sub continuous_const).const_mul _)).sub
      (continuous_const.mul NNReal.continuous_coe)).div_const _).neg⟩

theorem measurable_noisePath (q ρ μ : ℝ) : Measurable (noisePath q ρ μ) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun t => ?_)
  have hW (s : ℝ≥0) : Measurable fun r : Radial => (decodeRadial (encodeRadial r)).W s :=
    (measurable_pi_apply s).comp (measurable_decodeAngle.comp
      (measurable_fst.comp measurable_encodeRadial))
  have hV (s : ℝ≥0) : Measurable fun r : Radial => (decodeRadial (encodeRadial r)).V 0 s :=
    (measurable_pi_apply s).comp (measurable_decodeAngle.comp
      ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_encodeRadial))))
  change Measurable fun r : Radial => -(((decodeRadial (encodeRadial r)).W t -
    (decodeRadial (encodeRadial r)).W 0 + ρ / 2 * ((decodeRadial (encodeRadial r)).V 0 t -
      (decodeRadial (encodeRadial r)).V 0 0) - q * μ * t) / Real.sqrt q)
  exact ((((hW t).sub (hW 0)).add (((hV t).sub (hV 0)).const_mul _)).sub_const _ |>.div_const _).neg

theorem noisePath_of_continuous (q ρ μ : ℝ) {r : Radial}
    (hr : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) :
    (noisePath q ρ μ r).1 t = -radNoise q ρ μ r t := by
  change -radNoise q ρ μ (decodeRadial (encodeRadial r)) t = _
  rw [decodeRadial_encode hr]

/-- Two laws of continuous paths with Brownian marginals agree. -/
theorem cpath_brownian_unique {μ ν : Measure CPath}
    (hμ : IsPreBrownianReal (fun t (f : CPath) => f.1 t) μ)
    (hν : IsPreBrownianReal (fun t (f : CPath) => f.1 t) ν) : μ = ν := by
  haveI := hμ.isGaussianProcess.isProbabilityMeasure
  haveI := hν.isGaussianProcess.isProbabilityMeasure
  let c : CPath → (ℝ≥0 → ℝ) := Subtype.val
  have hc : Measurable c := measurable_subtype_coe
  have h1 := isProjectiveLimit_map (P := μ) (X := fun t (f : CPath) => f.1 t) hc.aemeasurable
  have h2 := isProjectiveLimit_map (P := ν) (X := fun t (f : CPath) => f.1 t) hc.aemeasurable
  have he : (fun I : Finset ℝ≥0 => μ.map fun f : CPath => I.restrict (fun t => f.1 t)) =
      fun I => ν.map fun f : CPath => I.restrict (fun t => f.1 t) :=
    funext fun I => (hμ.hasLaw I).map_eq.trans (hν.hasLaw I).map_eq.symm
  rw [he] at h1
  have hmap : μ.map c = ν.map c := h1.unique h2
  refine Measure.ext fun s hs => ?_
  obtain ⟨u, hu, rfl⟩ := hs
  rw [← Measure.map_apply hc hu, ← Measure.map_apply hc hu, hmap]

theorem atGap_recip (w v ρ x : ℝ) :
    (CircleWord.reciprocal w v ρ).atGap x = if v + 2 * π - w = x then ρ else 0 := by
  unfold CircleWord.atGap
  change (∑ i : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  have h1 : (CircleWord.reciprocal w v ρ).gap (0 : Fin 1) = v + 2 * π - w := by
    change v + 2 * π * ((1 : ℤ) : ℝ) - w = _
    push_cast
    ring
  have h2 : (CircleWord.reciprocal w v ρ).ρ (0 : Fin 1) = ρ := rfl
  rw [h1, h2]

theorem not_killed_recip {w v ρ : ℝ} (hρ : -2 < ρ) : ¬(CircleWord.reciprocal w v ρ).killed := by
  intro h
  rcases h with h | h <;> rw [atGap_recip] at h <;> split_ifs at h <;> linarith

theorem ordered_recip {θ χ ρ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) (2 * π)) :
    (CircleWord.reciprocal θ (θ - χ) ρ).ordered := by
  have hg (i : (CircleWord.reciprocal θ (θ - χ) ρ).Idx) :
      (CircleWord.reciprocal θ (θ - χ) ρ).gap i = 2 * π - χ := by
    revert i
    change ∀ i : Fin 1, _
    intro i
    rw [Fin.fin_one_eq_zero i]
    change θ - χ + 2 * π * ((1 : ℤ) : ℝ) - θ = _
    push_cast
    ring
  refine ⟨fun i j _ => by rw [hg i, hg j], fun i => ?_⟩
  rw [hg i]
  exact ⟨by linarith [hχ.2], by linarith [hχ.1]⟩

theorem cot_reflect (x : ℝ) : Real.cot ((2 * π - x) / 2) = -Real.cot (x / 2) := by
  rw [show (2 * π - x) / 2 = π - x / 2 by ring, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- A solution of the one force radial equation gives a solution of the gap equation. -/
theorem gapEq_of_solves {q ρ μ θ χ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {r : Radial} {B : Angle}
    (hB0 : B 0 = 0) (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (h : r.solves q μ (CircleWord.reciprocal θ (θ - χ) ρ) B) :
    r.W 0 = θ ∧ r.V 0 0 = θ - χ ∧ (∀ t, radNoise q ρ μ r t = B t) ∧
      GapEq q ρ (-μ) B (fun t => r.W t - r.V 0 t) := by
  set a := CircleWord.reciprocal θ (θ - χ) ρ with ha
  have hcut (t : ℝ≥0) : r.atCut a t = CircleWord.reciprocal (r.W t) (r.V 0 t) ρ := rfl
  have hlife : r.life = ⊤ := by
    by_contra hne
    have he : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal hne
    have hk := ((h.2 r.life.toNNReal he.le).2.1).2 he
    rw [hcut] at hk
    exact not_killed_recip hρ hk
  have hat (t : ℝ≥0) := h.2 t (by rw [hlife]; exact le_top)
  let i0 : a.Idx := (0 : Fin 1)
  let G : Angle := r.gap a i0
  let X : Angle := fun t => r.W t - r.V 0 t
  have hG (t : ℝ≥0) : G t = r.V 0 t + 2 * π - r.W t := by
    change r.V 0 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _
    push_cast
    ring
  have hXG (t : ℝ≥0) : X t = 2 * π - G t := by
    rw [hG]
    simp only [X]
    ring
  have hcot (t : ℝ≥0) : cotInt X t = -cotInt G t := by
    unfold cotInt
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change Real.cot (X u.toNNReal / 2) = -Real.cot (G u.toNNReal / 2)
    rw [hXG, cot_reflect]
  have hV (t : ℝ≥0) : r.V 0 t = θ - χ + cotInt G t := ((hat t).2.2.1 i0).2
  have hW (t : ℝ≥0) : r.W t = θ + Real.sqrt q * B t + q * μ * t - ρ * cotInt G t / 2 := by
    have h4 := (hat t).2.2.2
    have hs : (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t) = ρ * cotInt G t := by
      change (∑ i : Fin 1, a.ρ i * cotInt (r.gap a i) t) = _
      rw [Fin.sum_univ_one]
      rfl
    rw [hs] at h4
    exact h4
  have h0 (Y : Angle) : cotInt Y 0 = 0 := by
    unfold cotInt
    rw [NNReal.coe_zero, intervalIntegral.integral_same]
  have hW0 : r.W 0 = θ := by
    rw [hW 0, hB0, h0]
    simp
  have hV0 : r.V 0 0 = θ - χ := by
    rw [hV 0, h0, add_zero]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  refine ⟨hW0, hV0, fun t => ?_, ?_, ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · unfold radNoise
    rw [hW0, hV0, hW t, hV t, div_eq_iff hsq.ne']
    ring
  · exact hc.1.sub (hc.2 0)
  · change r.W 0 - r.V 0 0 ∈ Icc 0 (2 * π)
    have h1 : (CircleWord.reciprocal (r.W 0) (r.V 0 0) ρ).gap (0 : Fin 1) ∈
        Icc (0 : ℝ) (2 * π) := (hat 0).1.2 i0
    have h2 : (CircleWord.reciprocal (r.W 0) (r.V 0 0) ρ).gap (0 : Fin 1) = G 0 := by
      rw [hG]
      change r.V 0 0 + 2 * π * ((1 : ℤ) : ℝ) - r.W 0 = _
      push_cast
      ring
    have h3 : G 0 ∈ Icc (0 : ℝ) (2 * π) := h2 ▸ h1
    have h4 := hXG 0
    simp only [X] at h4
    rw [h4]
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · have h1 : (CircleWord.reciprocal (r.W t) (r.V 0 t) ρ).gap (0 : Fin 1) ∈
        Icc (0 : ℝ) (2 * π) := (hat t).1.2 i0
    have h2 : (CircleWord.reciprocal (r.W t) (r.V 0 t) ρ).gap (0 : Fin 1) = G t := by
      rw [hG]
      change r.V 0 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _
      push_cast
      ring
    have h3 : G t ∈ Icc (0 : ℝ) (2 * π) := h2 ▸ h1
    change X t ∈ _
    rw [hXG]
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · have hn : noCollisionTime G t := ((hat t).2.2.1 i0).1
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hn.1] with u hu
      change X u.toNNReal ∈ _
      rw [hXG]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · refine hn.2.2.congr fun u _ => ?_
      change (2 * π - G u.toNNReal)⁻¹ = (X u.toNNReal)⁻¹
      rw [hXG]
    · refine hn.2.1.congr fun u _ => ?_
      change (G u.toNNReal)⁻¹ = (2 * π - X u.toNNReal)⁻¹
      rw [hXG, sub_sub_cancel]
  · change X t = X 0 + Real.sqrt q * B t - q * -μ * t + (ρ + 2) / 2 * cotInt X t
    rw [hcot]
    simp only [X]
    rw [hW t, hV t, hW0, hV0]
    ring

/-- What the radial law knows about its noise and gap. -/
def GapFacts (q ρ μ θ χ : ℝ) (r : Radial) : Prop :=
  (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = θ ∧ r.V 0 0 = θ - χ ∧
    (χ, noisePath q ρ (μ) r) ∈ canonicalGapEvent q ρ (-μ) ∧
    ∀ t : ℝ≥0, r.W t - r.V 0 t = gapPath q ρ (-μ) χ canonBM0 (noisePath q ρ μ r) t

theorem radial_gap_facts {q ρ μ θ χ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hχ : χ ∈ Icc (0 : ℝ) (2 * π)) :
    IsProbabilityMeasure (radial q μ (CircleWord.reciprocal θ (θ - χ) ρ)) ∧
    IsPreBrownianReal (fun t (f : CPath) => f.1 t)
      ((radial q μ (CircleWord.reciprocal θ (θ - χ) ρ)).map (noisePath q ρ μ)) ∧
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal θ (θ - χ) ρ), GapFacts q ρ μ θ χ r := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq
    (ordered_recip (θ := θ) (ρ := ρ) hχ) (not_killed_recip hρ)
  letI : IsProbabilityMeasure P := hP
  have hXm : Measurable X := hX.2.1
  have hB : IsBrownianReal codeNoise P := hX.2.2.1.1
  let H (c : InteractingSLE.Sec2.Assembly.PCode) : CPath :=
    ⟨fun t => -codeNoise t c, (continuous_codeNoise c).neg⟩
  have hH : Measurable H := Measurable.subtype_mk (Measurable.of_eval fun t =>
    (measurable_codeNoise t).neg)
  have hcanon (t : ℝ≥0) (c) : canonBM0 t (H c) = -codeNoise t c := by
    change -codeNoise t c - -codeNoise 0 c = _
    rw [codeNoise_zero]
    ring
  have hbm : IsBrownianReal canonBM0 (P.map H) := by
    have hneg := hB.neg
    constructor
    · constructor
      intro I
      have hm : Measurable fun f : CPath => I.restrict (canonBM0 · f) :=
        Measurable.of_eval fun i => RadTransfer.measurable_canonBM0 i.val
      refine ⟨hm.aemeasurable, ?_⟩
      rw [Measure.map_map hm hH]
      have he : (fun f : CPath => I.restrict (canonBM0 · f)) ∘ H =
          fun c => I.restrict ((-codeNoise) · c) := by
        funext c i
        exact hcanon _ c
      rw [he]
      exact (hneg.hasLaw I).map_eq
    · exact ae_of_all _ fun f => RadTransfer.continuous_canonBM0 f
  have hev : ∀ᵐ c ∂P, (χ, H c) ∈ canonicalGapEvent q ρ (-μ) :=
    ae_canonicalGapEvent_indep hq hρ measurable_const hH (indepFun_const_left _ _)
      (ae_of_all _ fun _ => hχ) hbm
  have hfacts : ∀ᵐ c ∂P, GapFacts q ρ μ θ χ (X c) ∧
      ∀ t, (noisePath q ρ μ (X c)).1 t = (H c).1 t := by
    filter_upwards [hX.2.2.2.2, hev] with c hc hcev
    obtain ⟨hW0, hV0, hnoise, hgap⟩ := gapEq_of_solves hq hρ (codeNoise_zero c) (hXc c) hc
    have hpath : noisePath q ρ μ (X c) = H c := by
      refine Subtype.ext (funext fun t => ?_)
      rw [noisePath_of_continuous q ρ μ (hXc c), hnoise]
    have hgood := goodGap_of_canonicalGapEvent hρ hcev
    have h2 := OneRad.gapEq_of_goodGap hgood (by rw [hcanon, codeNoise_zero, neg_zero])
    have h3 : (fun t => -canonBM0 t (H c)) = fun t => codeNoise t c := by
      funext t
      rw [hcanon, neg_neg]
    rw [h3] at h2
    have h4 := OneRad.goodGap_zero hgood (by rw [hcanon, codeNoise_zero, neg_zero])
    refine ⟨⟨hXc c, hW0, hV0, ?_, fun t => ?_⟩, fun t => by rw [hpath]⟩
    · rw [hpath]
      exact hcev
    · rw [hpath]
      have h5 := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ hgap h2 0 t zero_le
      have h6 : (X c).W 0 - (X c).V 0 0 - gapPath q ρ (-μ) χ canonBM0 (H c) 0 = 0 := by
        rw [h4, hW0, hV0]
        ring
      rw [h6, abs_zero, mul_zero] at h5
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
  have hp : IsProbabilityMeasure (radial q μ (CircleWord.reciprocal θ (θ - χ) ρ)) := by
    rw [← hL]
    exact (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  refine ⟨hp, ?_, ?_⟩
  · have he : (radial q μ (CircleWord.reciprocal θ (θ - χ) ρ)).map (noisePath q ρ μ) =
        P.map H := by
      rw [← hL, Measure.map_map (measurable_noisePath q ρ μ) hXm]
      exact Measure.map_congr (hfacts.mono fun c hc => Subtype.ext (funext hc.2))
    rw [he]
    constructor
    intro I
    have hm : Measurable fun f : CPath => I.restrict (fun t => f.1 t) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_subtype_coe
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hH]
    exact (hB.neg.hasLaw I).map_eq
  · rw [← hL]
    exact ae_radial_of_experiment hXm hXc (hfacts.mono fun c hc => hc.1)

attribute [local irreducible] IGBlueprint.Lib.OneLaw.gapPath in
theorem measurable_gapPath_read {Z : Type} [MeasurableSpace Z] {q ρ : ℝ} (hq : 0 < q)
    (hρ : -2 < ρ) (μ : ℝ) {g : Z → ℝ} {N : Z → CPath} (hg : Measurable g) (hN : Measurable N)
    (s : ℝ≥0) : Measurable fun z => gapPath q ρ μ (g z) canonBM0 (N z) s := by
  have h : Measurable fun p : ℝ × CPath => gapPath q ρ μ p.1 canonBM0 p.2 s :=
    RMk.measurable_gapPath2 RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0 hq hρ s
  exact Measurable.comp (g := fun p : ℝ × CPath => gapPath q ρ μ p.1 canonBM0 p.2 s)
    (f := fun z => (g z, N z)) h (hg.prodMk hN)

set_option maxHeartbeats 1000000 in
/-- The noise of a process whose conditional law is radial is a Brownian motion independent of
the conditioning variable, and the angle gap solves the gap equation driven by it. -/
theorem given_radial_gap {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {F : Ω → Z} {R : Ω → Radial}
    {θ χ : Z → ℝ} (hθ : Measurable θ) (hχ : Measurable χ)
    (h : Given P F R (fun z => radial q μ (CircleWord.reciprocal (θ z) (θ z - χ z) ρ)))
    (hz : ∀ᵐ x ∂P, χ (F x) ∈ Icc (0 : ℝ) (2 * π)) :
    IndepFun F (fun x => noisePath q ρ μ (R x)) P ∧
    IsPreBrownianReal (fun t x => (noisePath q ρ μ (R x)).1 t) P ∧
    ∀ᵐ x ∂P, (R x).W 0 = θ (F x) ∧ (R x).V 0 0 = θ (F x) - χ (F x) ∧
      (∀ t, (noisePath q ρ μ (R x)).1 t = -radNoise q ρ μ (R x) t) ∧
      Continuous (R x).W ∧ Continuous ((R x).V 0) ∧
      GapEq q ρ (-μ) (radNoise q ρ μ (R x)) (fun t => (R x).W t - (R x).V 0 t) := by
  haveI : Nonempty Radial := ⟨⟨0, 0, 0⟩⟩
  have hF := h.1
  have hR := h.2.1
  have hN := measurable_noisePath q ρ μ
  have hH : AEMeasurable (fun x => noisePath q ρ μ (R x)) P := hN.comp_aemeasurable hR
  have hev (t : ℝ≥0) : Measurable fun f : CPath => f.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hW (t : ℝ≥0) : Measurable fun r : Radial => r.W t := RadTransfer.measurable_W t
  have hV (t : ℝ≥0) : Measurable fun r : Radial => r.V 0 t := RadTransfer.measurable_V 0 t
  let E : Set (Z × Radial) := {p | (χ p.1, noisePath q ρ μ p.2) ∈ canonicalGapEvent q ρ (-μ) ∧
    (∀ t : ℚ, p.2.W (t : ℝ).toNNReal - p.2.V 0 (t : ℝ).toNNReal =
      gapPath q ρ (-μ) (χ p.1) canonBM0 (noisePath q ρ μ p.2) (t : ℝ).toNNReal) ∧
    p.2 ∈ RadTransfer.Cont ∧ p.2.W 0 = θ p.1 ∧ p.2.V 0 0 = θ p.1 - χ p.1}
  have hpair : Measurable fun p : Z × Radial => (χ p.1, noisePath q ρ μ p.2) :=
    (hχ.comp measurable_fst).prodMk (hN.comp measurable_snd)
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {p : Z × Radial |
        (χ p.1, noisePath q ρ μ p.2) ∈ canonicalGapEvent q ρ (-μ)} :=
      hpair (measurableSet_canonicalGapEvent hq hρ)
    have h2 : MeasurableSet {p : Z × Radial | ∀ t : ℚ,
        p.2.W (t : ℝ).toNNReal - p.2.V 0 (t : ℝ).toNNReal =
          gapPath q ρ (-μ) (χ p.1) canonBM0 (noisePath q ρ μ p.2) (t : ℝ).toNNReal} := by
      rw [show {p : Z × Radial | ∀ t : ℚ, p.2.W (t : ℝ).toNNReal - p.2.V 0 (t : ℝ).toNNReal =
          gapPath q ρ (-μ) (χ p.1) canonBM0 (noisePath q ρ μ p.2) (t : ℝ).toNNReal} =
          ⋂ t : ℚ, {p | p.2.W (t : ℝ).toNNReal - p.2.V 0 (t : ℝ).toNNReal =
          gapPath q ρ (-μ) (χ p.1) canonBM0 (noisePath q ρ μ p.2) (t : ℝ).toNNReal} by
        ext p
        simp]
      refine MeasurableSet.iInter fun t => measurableSet_eq_fun
        (((hW _).comp measurable_snd).sub ((hV _).comp measurable_snd)) ?_
      exact measurable_gapPath_read hq hρ (-μ) (hχ.comp measurable_fst)
        (hN.comp measurable_snd) (t : ℝ).toNNReal
    have h3 : MeasurableSet {p : Z × Radial | p.2 ∈ RadTransfer.Cont} :=
      measurable_snd RadTransfer.measurableSet_cont
    have h4 : MeasurableSet {p : Z × Radial | p.2.W 0 = θ p.1} :=
      measurableSet_eq_fun ((hW 0).comp measurable_snd) (hθ.comp measurable_fst)
    have h5 : MeasurableSet {p : Z × Radial | p.2.V 0 0 = θ p.1 - χ p.1} :=
      measurableSet_eq_fun ((hV 0).comp measurable_snd)
        ((hθ.comp measurable_fst).sub (hχ.comp measurable_fst))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hzmap : ∀ᵐ z ∂P.map F, χ z ∈ Icc (0 : ℝ) (2 * π) :=
    (ae_map_iff hF (hχ measurableSet_Icc)).2 hz
  have hae : ∀ᵐ x ∂P, (F x, R x) ∈ E := by
    refine IGBlueprint.Lib.N1_1.ae_of_given h hE ?_
    filter_upwards [hzmap] with z hz'
    filter_upwards [(radial_gap_facts (μ := μ) (θ := θ z) hq hρ hz').2.2] with r hr
    exact ⟨hr.2.2.2.1, fun t => hr.2.2.2.2 _, hr.1, hr.2.1, hr.2.2.1⟩
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, B₀, hB₀, hB₀m, hB₀c, -⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P₀ := hP₀
  let J (ω : Ω₀) : CPath := ⟨fun t => B₀ t ω, hB₀c ω⟩
  have hJ : Measurable J := Measurable.subtype_mk (Measurable.of_eval hB₀m)
  let W : Measure CPath := P₀.map J
  have hWbm : IsPreBrownianReal (fun t (f : CPath) => f.1 t) W := by
    constructor
    intro I
    have hm : Measurable fun f : CPath => I.restrict (fun t => f.1 t) :=
      Measurable.of_eval fun i => hev i.val
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hJ]
    exact (hB₀.hasLaw I).map_eq
  have hrect (A : Set Z) (hA : MeasurableSet A) (C : Set CPath) (hC : MeasurableSet C) :
      P (F ⁻¹' A ∩ (fun x => noisePath q ρ μ (R x)) ⁻¹' C) = P (F ⁻¹' A) * W C := by
    have h1 := h.2.2.2.2 A (noisePath q ρ μ ⁻¹' C) hA (hN hC)
    have h2 : ∀ᵐ x ∂P, radial q μ (CircleWord.reciprocal (θ (F x)) (θ (F x) - χ (F x)) ρ)
        (noisePath q ρ μ ⁻¹' C) = W C := by
      filter_upwards [hz] with x hx
      have hf := radial_gap_facts (μ := μ) (θ := θ (F x)) hq hρ hx
      rw [← Measure.map_apply hN hC, cpath_brownian_unique hf.2.1 hWbm]
    change P {x | F x ∈ A ∧ R x ∈ noisePath q ρ μ ⁻¹' C} = _
    rw [h1, lintegral_congr_ae (ae_restrict_of_ae h2), setLIntegral_const, mul_comm]
  have hlaw : P.map (fun x => noisePath q ρ μ (R x)) = W := by
    refine Measure.ext fun C hC => ?_
    have h1 := hrect univ MeasurableSet.univ C hC
    rw [preimage_univ, univ_inter, measure_univ, one_mul] at h1
    rw [Measure.map_apply_of_aemeasurable hH hC, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A C hA hC
    rw [hrect A hA C hC, ← hlaw, Measure.map_apply_of_aemeasurable hH hC]
  · constructor
    intro I
    have hm : Measurable fun f : CPath => I.restrict (fun t => f.1 t) :=
      Measurable.of_eval fun i => hev i.val
    refine ⟨(hm.comp_aemeasurable hH), ?_⟩
    change P.map ((fun f : CPath => I.restrict (fun t => f.1 t)) ∘
      fun x => noisePath q ρ μ (R x)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hH, hlaw]
    exact (hWbm.hasLaw I).map_eq
  · filter_upwards [hae] with x hx
    obtain ⟨hmem, hrat, hcont, hW0, hV0⟩ := hx
    have hgood := goodGap_of_canonicalGapEvent hρ hmem
    have hnoise (t : ℝ≥0) := noisePath_of_continuous q ρ μ hcont t
    have h0 : radNoise q ρ μ (R x) 0 = 0 := by simp [radNoise]
    have hc0 (t : ℝ≥0) : canonBM0 t (noisePath q ρ μ (R x)) = -radNoise q ρ μ (R x) t := by
      change (noisePath q ρ μ (R x)).1 t - (noisePath q ρ μ (R x)).1 0 = _
      rw [hnoise, hnoise, h0]
      ring
    have h2 := OneRad.gapEq_of_goodGap hgood (by rw [hc0, h0, neg_zero])
    have h3 : (fun t => -canonBM0 t (noisePath q ρ μ (R x))) = radNoise q ρ μ (R x) := by
      funext t
      rw [hc0, neg_neg]
    rw [h3] at h2
    have heq : (fun t => (R x).W t - (R x).V 0 t) =
        gapPath q ρ (-μ) (χ (F x)) canonBM0 (noisePath q ρ μ (R x)) := by
      have hd : DenseRange fun t : ℚ => (t : ℝ).toNNReal :=
        DenseRange.comp (g := Real.toNNReal) (f := ((↑) : ℚ → ℝ))
          (Function.Surjective.denseRange fun y => ⟨y, Real.toNNReal_coe⟩)
          Rat.denseRange_cast continuous_real_toNNReal
      exact hd.equalizer (hcont.1.sub (hcont.2 0)) h2.1 (funext hrat)
    refine ⟨hW0, hV0, hnoise, hcont.1, hcont.2 0, ?_⟩
    rw [heq]
    exact h2

end IGBlueprint.Lib.N34_2
