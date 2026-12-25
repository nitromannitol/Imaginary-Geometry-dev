import IGBlueprint.Lib.PrintedR4AQDrive
import InteractingSLE.Spec.Exist.Param12Conv

/-!
# The characteristic functional as a function of the stopped state path

`canonVal` writes `exp(i θ (mean, ψ) - θ² energy / 2)` of the singular line at time `r` as an
explicit measurable function of the path of the state (driving function and force points) and `r`.
It is used to move identities between the two sides of the change of law.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Impl InteractingSLE.Coupling QuantumZipper ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real ComplexConjugate Classical

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ} {κ α β θ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ}

/-- The driving function of a state path, centred and frozen at time `r`. -/
def drvC (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) (t : ℝ) : ℝ :=
  (f (min t.toNNReal r)).1 - (f 0).1

theorem continuous_drvC (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) : Continuous (drvC f r) :=
  (continuous_fst.comp (f.continuous.comp
    (continuous_real_toNNReal.min continuous_const))).sub continuous_const

theorem drvC_zero (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) : drvC f r 0 = 0 := by
  simp [drvC]

/-- The harmonic extension of the flow line data of a state. -/
def stateExt (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : DState nL nR) (w : ℂ) : ℝ :=
  Exist.Param12.wordExt κ ((fun i => p.2.1 i - p.1, fun i => p.2.2 i - p.1), (ρL, ρR)) w

/-- `∫₀^r 2 / (f_s w f_s z) ds`. -/
def quotInt (W : ℝ → ℝ) (r : ℝ) (z w : ℂ) : ℂ :=
  ∫ s in Ioc (0 : ℝ) r, 2 / (fwdMap W (max s 0) w * fwdMap W (max s 0) z)

/-- The mean of the regular field at time `r`, from the state path. -/
def canonMean (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ)
    (p : C(ℝ≥0, DState nL nR) × ℝ≥0) (w : ℂ) : ℝ :=
  stateExt κ ρL ρR (p.1 p.2) (fwdMap (drvC p.1 p.2) p.2 w)
    - chiC κ * (-quotInt (drvC p.1 p.2) p.2 w w).im
    - α * (-quotInt (drvC p.1 p.2) p.2 z w).im - β * (-quotInt (drvC p.1 p.2) p.2 z w).re
    - α * (fwdMap (drvC p.1 p.2) p.2 w - conj (fwdMap (drvC p.1 p.2) p.2 z)).arg
    + β * Real.log ‖fwdMap (drvC p.1 p.2) p.2 w - conj (fwdMap (drvC p.1 p.2) p.2 z)‖

/-- The energy at time `r`, from the state path. -/
def canonEnergy (p : C(ℝ≥0, DState nL nR) × ℝ≥0) (ψ : ℂ → ℝ) : ℝ :=
  ∫ y, ∫ w, ψ y * greenH (fwdMap (drvC p.1 p.2) p.2 y) (fwdMap (drvC p.1 p.2) p.2 w) * ψ w

/-- The characteristic functional at time `r`, from the state path. -/
def canonVal (κ α β θ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (ψ : ℂ → ℝ)
    (p : C(ℝ≥0, DState nL nR) × ℝ≥0) : ℂ :=
  Complex.exp (Complex.I * θ * ((∫ w, canonMean κ α β ρL ρR z p w * ψ w : ℝ) : ℂ) -
    θ ^ 2 * ((canonEnergy p ψ : ℝ) : ℂ) / 2)

/-! ### Measurability -/

section Meas

variable {A : Type*} [MeasurableSpace A] {F : A → C(ℝ≥0, DState nL nR)} {r : A → ℝ≥0}

theorem measurable_stateAt (hF : Measurable F) (hr : Measurable r) :
    Measurable fun a => F a (r a) := by
  have h : Measurable fun p : ℝ≥0 × A => F p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t a => F a t)
      (fun a => (F a).continuous)
      (fun t => (continuous_eval_const t).measurable.comp hF)
  exact h.comp (hr.prodMk measurable_id)

theorem measurable_flowC (hF : Measurable F) (hr : Measurable r) {τ : A → ℝ} (hτ : Measurable τ)
    (hτ0 : ∀ a, 0 ≤ τ a) {y : A → ℂ} (hy : Measurable y) :
    Measurable fun a => fwdMap (drvC (F a) (r a)) (τ a) (y a) := by
  refine (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := fun a => drvC (F a) (r a))
    (fun a => continuous_drvC _ _) (fun t => ?_) (fun a => drvC_zero _ _) hτ hτ0 hy).1
  exact (measurable_fst.comp (measurable_stateAt hF (measurable_const.min hr))).sub
    (measurable_fst.comp ((continuous_eval_const (0 : ℝ≥0)).measurable.comp hF))

theorem measurable_quotInt (hF : Measurable F) (hr : Measurable r) {y y' : A → ℂ}
    (hy : Measurable y) (hy' : Measurable y') :
    Measurable fun a => quotInt (drvC (F a) (r a)) (r a) (y' a) (y a) := by
  have hflow : ∀ {x : A → ℂ}, Measurable x → Measurable fun q : A × ℝ =>
      fwdMap (drvC (F q.1) (r q.1)) (max q.2 0) (x q.1) := fun hx =>
    measurable_flowC (hF.comp measurable_fst) (hr.comp measurable_fst)
      (measurable_snd.max measurable_const) (fun _ => le_max_right _ _) (hx.comp measurable_fst)
  have hS : MeasurableSet {q : A × ℝ | q.2 ∈ Ioc (0 : ℝ) (r q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp (hr.comp measurable_fst)))
  have hg : Measurable fun q : A × ℝ => if q.2 ∈ Ioc (0 : ℝ) (r q.1) then
      2 / (fwdMap (drvC (F q.1) (r q.1)) (max q.2 0) (y q.1) *
        fwdMap (drvC (F q.1) (r q.1)) (max q.2 0) (y' q.1)) else 0 :=
    Measurable.ite hS (measurable_const.div ((hflow hy).mul (hflow hy'))) measurable_const
  have h := hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert h.measurable using 1
  funext a
  rw [quotInt, ← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (ae_of_all _ fun s => by simp only [indicator_apply])

attribute [local irreducible] InteractingSLE.Exist.Param12.wordExt in
theorem measurable_stateExt {p : A → DState nL nR} (hp : Measurable p) {w : A → ℂ}
    (hw : Measurable w) : Measurable fun a => stateExt κ ρL ρR (p a) (w a) := by
  have h1 : Measurable fun a => (p a).1 := measurable_fst.comp hp
  have hL : Measurable fun a => fun i => (p a).2.1 i - (p a).1 := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hp))).sub h1
  have hR : Measurable fun a => fun i => (p a).2.2 i - (p a).1 := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp hp))).sub h1
  have hρ : Measurable fun _ : A => (ρL, ρR) := measurable_const
  have hq : Measurable fun a => ((((fun i => (p a).2.1 i - (p a).1, fun i => (p a).2.2 i - (p a).1),
      (ρL, ρR)) : ((Fin nL → ℝ) × (Fin nR → ℝ)) × ((Fin nL → ℝ) × (Fin nR → ℝ))), w a) := ((hL.prodMk hR).prodMk hρ).prodMk hw
  unfold stateExt
  exact Measurable.comp (g := fun q : (((Fin nL → ℝ) × (Fin nR → ℝ)) × ((Fin nL → ℝ) × (Fin nR → ℝ))) × ℂ =>
    Exist.Param12.wordExt κ q.1 q.2) (Exist.Param12.measurable_wordExt κ) hq

theorem measurable_canonMean (hF : Measurable F) (hr : Measurable r) {w : A → ℂ}
    (hw : Measurable w) : Measurable fun a => canonMean κ α β ρL ρR z (F a, r a) (w a) := by
  have hr' : Measurable fun a => (r a : ℝ) := measurable_coe_nnreal_real.comp hr
  have hfw : Measurable fun a => fwdMap (drvC (F a) (r a)) (r a) (w a) :=
    measurable_flowC hF hr hr' (fun a => (r a).coe_nonneg) hw
  have hfz : Measurable fun a => fwdMap (drvC (F a) (r a)) (r a) z :=
    measurable_flowC hF hr hr' (fun a => (r a).coe_nonneg) measurable_const
  have hd : Measurable fun a => fwdMap (drvC (F a) (r a)) (r a) (w a)
      - conj (fwdMap (drvC (F a) (r a)) (r a) z) :=
    hfw.sub (Complex.continuous_conj.measurable.comp hfz)
  have hq1 := (measurable_quotInt hF hr hw hw).neg
  have hq2 := (measurable_quotInt hF hr hw (y' := fun _ => z) measurable_const).neg
  have h1 := measurable_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) (measurable_stateAt hF hr) hfw
  unfold canonMean
  exact ((((h1.sub (measurable_const.mul (Complex.measurable_im.comp hq1))).sub
    (measurable_const.mul (Complex.measurable_im.comp hq2))).sub
    (measurable_const.mul (Complex.measurable_re.comp hq2))).sub
    (measurable_const.mul (Complex.measurable_arg.comp hd))).add
    (measurable_const.mul (Real.measurable_log.comp hd.norm))

theorem measurable_canonVal (hF : Measurable F) (hr : Measurable r) {ψ : ℂ → ℝ}
    (hψ : Measurable ψ) :
    Measurable fun a => canonVal κ α β θ ρL ρR z ψ (F a, r a) := by
  have hm : Measurable fun a => ∫ w, canonMean κ α β ρL ρR z (F a, r a) w * ψ w := by
    have h : Measurable fun q : A × ℂ =>
        canonMean κ α β ρL ρR z (F q.1, r q.1) q.2 * ψ q.2 :=
      (measurable_canonMean (hF.comp measurable_fst) (hr.comp measurable_fst)
        measurable_snd).mul (hψ.comp measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  have he : Measurable fun a => canonEnergy (F a, r a) ψ := by
    have h : Measurable fun q : (A × ℂ) × ℂ =>
        ψ q.1.2 * greenH (fwdMap (drvC (F q.1.1) (r q.1.1)) (r q.1.1) q.1.2)
          (fwdMap (drvC (F q.1.1) (r q.1.1)) (r q.1.1) q.2) * ψ q.2 := by
      have hF' : Measurable fun q : (A × ℂ) × ℂ => F q.1.1 :=
        hF.comp (measurable_fst.comp measurable_fst)
      have hr' : Measurable fun q : (A × ℂ) × ℂ => r q.1.1 :=
        hr.comp (measurable_fst.comp measurable_fst)
      have hf : ∀ {x : (A × ℂ) × ℂ → ℂ}, Measurable x → Measurable fun q : (A × ℂ) × ℂ =>
          fwdMap (drvC (F q.1.1) (r q.1.1)) (r q.1.1) (x q) := fun hx =>
        measurable_flowC hF' hr' (measurable_coe_nnreal_real.comp hr')
          (fun q => (r q.1.1).coe_nonneg) hx
      have hx1 : Measurable fun q : (A × ℂ) × ℂ => q.1.2 := measurable_snd.comp measurable_fst
      have hg : Measurable fun p : ℂ × ℂ => greenH p.1 p.2 := by
        unfold greenH
        exact (Real.measurable_log.comp (measurable_fst.sub
          (Complex.continuous_conj.measurable.comp measurable_snd)).norm).sub
          (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm)
      exact ((hψ.comp hx1).mul (hg.comp ((hf hx1).prodMk (hf measurable_snd)))).mul
        (hψ.comp measurable_snd)
    have h2 := (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  unfold canonVal
  exact Complex.measurable_exp.comp
    (((measurable_const.mul (Complex.measurable_ofReal.comp hm)).sub
      ((measurable_const.mul (Complex.measurable_ofReal.comp he)).div_const _)))

end Meas

/-! ### It is the characteristic functional -/

theorem quotInt_eq (W : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (z w : ℂ) :
    quotInt W r z w = ∫ s in (0 : ℝ)..r, 2 / (fwdMap W s w * fwdMap W s z) := by
  rw [quotInt, intervalIntegral.integral_of_le hr]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only [max_eq_left hs.1.le]

/-- On a state path whose supports are alive at `r`, `canonVal` is `cfAt` of any process which agrees
with the path up to time `r`. -/
theorem cfAt_eq_canonVal {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ}
    {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0} {ω : Ω} {ψ : ℂ → ℝ}
    (hW : ∀ t ≤ r, W t ω = (f t).1) (hf0 : (f 0).1 = 0)
    (hu : ∀ w ∈ tsupport ψ, u ω r (fwdMap (drvC f r) r w)
      = stateExt κ ρL ρR (f r) (fwdMap (drvC f r) r w) + flowShift α β (drvC f r) r z w
        + mirrorPart α β z w)
    (hz : z ∈ H \ fwdHull (drvC f r) r) (hψ : tsupport ψ ⊆ H \ fwdHull (drvC f r) r) :
    cfAt κ W u ψ θ (fun _ => r) ω = canonVal κ α β θ ρL ρR z ψ (f, r) := by
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hcont := continuous_drvC f r
  have h0 := drvC_zero f r
  have heq : EqOn (fun s : ℝ => W s.toNNReal ω) (drvC f r) (Icc 0 (r : ℝ)) := by
    intro s hs
    have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [drvC, hf0, sub_zero, min_eq_left hsr]
    exact hW _ hsr
  have hfm : ∀ x, fwdMap (fun s : ℝ => W s.toNNReal ω) r x = fwdMap (drvC f r) r x := fun x =>
    InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := drvC f r) heq
  have hld : ∀ x, logDerivFwd (fun s : ℝ => W s.toNNReal ω) r x = logDerivFwd (drvC f r) r x :=
    fun x => congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr fun s hs => heq hs) x
  have he : loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω) r ψ = canonEnergy (f, r) ψ := by
    simp only [loewnerGreenEnergy, canonEnergy, hfm]
  have hm : (∫ w, couplingMean κ (fun s : ℝ => W s.toNNReal ω) r (u ω r) w * ψ w)
      = ∫ w, canonMean κ α β ρL ρR z (f, r) w * ψ w := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ tsupport ψ
    swap
    · simp only [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hwa := hψ hw
    have hld' : logDerivFwd (drvC f r) r w = -quotInt (drvC f r) r w w := by
      rw [quotInt_eq _ hr, logDerivFwd]
      simp only [sq]
    have hq : quotLog (drvC f r) r z w = -quotInt (drvC f r) r z w := by
      rw [quotInt_eq _ hr, quotLog_eq hcont h0 hr hz hwa]
    refine congrArg (· * ψ w) ?_
    simp only [couplingMean, hfm, hld, hu w hw, flowShift, mirrorPart, canonMean, hq, hld']
    ring
  simp only [cfAt, canonVal, hm, he]

/-- `singU` of a driver, at the image of a point off the hull. -/
theorem singU_fwdMap {W V : ℝ → ℝ} {r : ℝ} (hV : Continuous V) (hV0 : V 0 = 0) (hr : 0 ≤ r)
    (hinv : fwdMapInv W r = fwdMapInv V r) (hf : fwdMap W r = fwdMap V r)
    (hK : fwdHull W r = fwdHull V r) {w : ℂ} (hw : w ∈ H \ fwdHull V r) (z : ℂ) (u : ℂ → ℝ) :
    singU α β W r z u (fwdMap V r w)
      = u (fwdMap V r w) + flowShift α β V r z w + mirrorPart α β z w := by
  have hq : quotLog W r z = quotLog V r z := by
    unfold quotLog
    rw [hf, hK]
  have hfs : flowShift α β W r z w = flowShift α β V r z w := by
    simp only [flowShift, hq, hf]
  rw [singU, hinv, QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hr hw, hfs]
  ring

end IGBlueprint.PrintedIV.R4A
