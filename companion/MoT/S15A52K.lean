import MoT.S15A22
import MoT.S15A52G
import MoT.S08ID
import MoT.S11TA
import MoT.S16C2LB
import MoT.S08S1D

/-!
# 15.A52, part K: the contact and the arm are random variables

`ℓ` is measurable at each time only, up to null sets. `exists_pair`: the contact `x_s` and the path up to the contact are, up to a null set of
`(s, a)`, Borel functions of `(s, a)`. `exists_joint`: with 15.A22 and 15.A3 the contact and the reversed arm in the chart `1 - x/z` are
independent; the contact has the density `C x^{-p}` on `(0,1)`, the arm has the law `lam γ w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {γ w x : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

theorem prob_fwd (hγ : γ ∈ Ioo 0 2) (w : ℝ) : IsProbabilityMeasure (fwdLaw γ w) :=
  Lib.StageLaw.isProbabilityMeasure_stageLaw (gsq_pos hγ) (S08I.ordered_one _)

instance : SFinite Lev.leb := by unfold Lev.leb; infer_instance

/-- The right inverse of a clock is seen on rational times. -/
theorem invR_rat {g : ℝ≥0 → ℝ≥0} (hm : Monotone g) (ht : Tendsto g atTop atTop) (s : ℝ≥0) :
    ((Lev.invR g s : ℝ≥0) : ℝ≥0∞) = ⨅ q : ℚ, if s < g (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤ := by
  refine le_antisymm (le_iInf fun q => ?_) (le_of_forall_gt fun c hc => ?_)
  · split_ifs with h
    · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)
    · exact le_top
  · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    have hne : {t | s < g t}.Nonempty := (ht.eventually_gt_atTop s).exists
    obtain ⟨t, h3, h4⟩ := exists_lt_of_csInf_lt hne (ENNReal.coe_lt_coe.1 h1)
    refine (iInf_le _ q).trans_lt ?_
    rw [ite_eq_left (lt_of_lt_of_le h3 (hm h4.le))]
    exact h2

/-- The path, made continuous. -/
def et (a : Stage) (t : ℝ≥0) : ℂ := if Continuous a.η then a.η t else 0

theorem et_cont (a : Stage) : Continuous (et a) := by
  unfold et; split_ifs with h
  · exact h
  · exact continuous_const

theorem et_meas : Measurable fun p : ℝ≥0 × Stage => et p.2 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (a : Stage) => et a t) et_cont fun t =>
    Measurable.ite MoT.S11T.meas_contTrace (MoT.S11T.stE t) measurable_const

/-- The contact and the path up to the contact. -/
def XX (ℓ : Stage → ℝ≥0 → ℝ≥0) (q : ℝ≥0 × Stage) : ℝ × Curve := (cX ℓ q.2 q.1, q.2.segment (cT ℓ q.2 q.1))

/-- **The contact and the path up to it are Borel**, up to a null set. -/
theorem aem_XX (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) : AEMeasurable (XX ℓ) (Lev.leb.prod (fwdLaw γ w)) := by
  have := prob_fwd hγ w
  let g : ℚ → Stage → ℝ≥0 := fun q => (hℓ.meas (Real.toNNReal q)).mk _
  have hg : ∀ q, Measurable (g q) := fun q => (hℓ.meas _).measurable_mk
  let T : ℝ≥0 × Stage → ℝ≥0 := fun p => (⨅ q : ℚ, if p.1 < g q p.2 then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal
  have hT : Measurable T := (Measurable.iInf fun q =>
    Measurable.ite (measurableSet_lt measurable_fst ((hg q).comp measurable_snd)) measurable_const measurable_const).ennreal_toNNReal
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  let F : ℝ≥0 × Stage → ℝ × Curve := fun p => ((et p.2 (T p)).re, Curve.ofFun fun u => pt (et p.2 ((T p : ℝ) * u).toNNReal))
  have hF : Measurable F := by
    refine (Complex.measurable_re.comp (et_meas.comp (hT.prodMk measurable_snd))).prodMk (MoT.S16C2L.meas_ofFun (fun p => ?_) fun u _ => ?_)
    · exact (OnePoint.continuous_coe.comp ((et_cont p.2).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    · exact hpt.comp (et_meas.comp ((((measurable_coe_nnreal_real.comp hT).mul_const u).real_toNNReal).prodMk measurable_snd))
  refine ⟨F, hF, ?_⟩
  have h1 : ∀ᵐ a ∂fwdLaw γ w, ∀ q : ℚ, ℓ a (Real.toNNReal q) = g q a := ae_all_iff.2 fun q => (hℓ.meas _).ae_eq_mk
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h2 : ∀ᵐ a ∂fwdLaw γ w, Continuous a.η := (S08I.ae_good (gsq_pos hγ) hk4 hw).mono fun a ha => ha.ch.cont
  have h3 : ∀ᵐ a ∂fwdLaw γ w, ∀ s, XX ℓ (s, a) = F (s, a) := by
    filter_upwards [h1, h2, hℓ.clock] with a a1 a2 a3 s
    have e1 : T (s, a) = cT ℓ a s := by
      have h := invR_rat a3.1.mono a3.1.top s
      simp only [a1] at h
      show ENNReal.toNNReal _ = Lev.invR (ℓ a) s
      rw [← h, ENNReal.toNNReal_coe]
    have e2 : et a = a.η := by funext t; simp only [et, ite_eq_left a2]
    show (_, _) = ((et a (T (s, a))).re, Curve.ofFun fun u => pt (et a ((T (s, a) : ℝ) * u).toNNReal))
    rw [e1, e2]; rfl
  exact (Measure.quasiMeasurePreserving_snd.ae h3).mono fun p hp => hp p.1

/-! ## The arm at a random contact -/

/-- A positive number. -/
def ps (x : ℝ) : ℝ := if 0 < x then x else 1

theorem ps_pos (x : ℝ) : 0 < ps x := by unfold ps; split_ifs with h; exacts [h, one_pos]
theorem ps_eq (hx : 0 < x) : ps x = x := ite_eq_left hx
theorem ps_meas : Measurable ps := Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem toContact_meas : Measurable fun p : ℝ × Sph => toContact (ps p.1) p.2 := by
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  have hs : MeasurableSet {p : ℝ × Sph | p.2 = pole} := measurable_snd (measurableSet_singleton _)
  have hcor : Measurable value := Lib.N34_4.OfChordMeas.measurable_value
  have hc : Measurable fun p : ℝ × Sph => value p.2 := hcor.comp measurable_snd
  have hp : Measurable fun p : ℝ × Sph => ((ps p.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ps_meas.comp measurable_fst)
  have h : Measurable fun p : ℝ × Sph => if p.2 = pole then realPt (-1) else if value p.2 = ((ps p.1 : ℝ) : ℂ) then pole else
      pt (value p.2 / (((ps p.1 : ℝ) : ℂ) - value p.2)) :=
    Measurable.ite hs measurable_const (Measurable.ite (measurableSet_eq_fun hc hp) measurable_const (hpt.comp (hc.div (hp.sub hc))))
  convert h using 1
  funext ⟨x, q⟩
  cases q using OnePoint.rec with
  | infty => exact (ite_eq_left (rfl : (OnePoint.infty : Sph) = pole)).symm
  | coe z => exact (ite_eq_right (OnePoint.coe_ne_infty z : (z : Sph) ≠ pole)).symm

/-- The arm in the chart of the contact, for every value of the contact. -/
def AA (p : ℝ × Curve) : ℝ × Curve := (p.1, armOf (ps p.1) p.2)

theorem AA_meas : Measurable AA := by
  refine measurable_fst.prodMk (Lib.N16_1Fin.measurable_changeEnds.comp (MoT.S16C2L.meas_ofFun (Ω := ℝ × Curve)
    (f := fun p t => toContact (ps p.1) (p.2.run t)) (fun p => ?_) fun t _ => ?_))
  · exact ((S15A21.continuous_toContact (ps_pos p.1)).comp (Lib.N17_2Window.continuous_run p.2)).continuousOn
  · exact toContact_meas.comp (measurable_fst.prodMk ((Lib.N1_1.measurable_run t).comp measurable_snd))

/-- The law of the contact below `1`. -/
def DD (γ w K : ℝ) : Measure ℝ := (volume.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (K * x ^ (-(2 * w / γ ^ 2)))

theorem dens_meas (γ w K : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (K * x ^ (-(2 * w / γ ^ 2))) :=
  ((measurable_id.pow_const _).const_mul K).ennreal_ofReal

theorem DD_ae (γ w K : ℝ) : ∀ᵐ x ∂DD γ w K, x ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem DD_fin (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (K : ℝ) : IsFiniteMeasure (DD γ w K) := by
  have hk := gsq_pos hγ
  have hp : -1 < -(2 * w / γ ^ 2) := by
    have : 2 * w / γ ^ 2 < 1 := (div_lt_one hk).2 (by linarith)
    linarith
  have h1 : IntegrableOn (fun x : ℝ => K * x ^ (-(2 * w / γ ^ 2))) (Ioo 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul K)
  refine ⟨?_⟩
  unfold DD
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h1.2
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **The contact and the reversed arm are independent.** -/
theorem exists_joint (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ K : ℝ, ∀ ℓ, ContactClock γ w ℓ → AEMeasurable (fun q => AA (XX ℓ q)) (contactLaw γ w ℓ) ∧
      (contactLaw γ w ℓ).map (fun q => AA (XX ℓ q)) = (DD γ w K).prod (lam γ w) := by
  obtain ⟨K, hK, h22⟩ := S15A22.n15_A22 hγ hw hw'
  refine ⟨K, fun ℓ hℓ => ?_⟩
  have := prob_fwd hγ w
  have := prob_lam hγ hw hw'
  have hX := aem_XX hγ hw hℓ
  have hX' : AEMeasurable (XX ℓ) (contactLaw γ w ℓ) := hX.mono_measure Measure.restrict_le_self
  have hA : AEMeasurable (fun q => AA (XX ℓ q)) (contactLaw γ w ℓ) := AA_meas.comp_aemeasurable hX'
  refine ⟨hA, Measure.ext fun A hAm => ?_⟩
  have hB : MeasurableSet {p : ℝ × Curve | p.1 < 1 ∧ AA p ∈ A} := (measurableSet_lt measurable_fst measurable_const).inter (AA_meas hAm)
  set B : Set (ℝ × Curve) := {p | p.1 < 1 ∧ AA p ∈ A}
  have hBn : NullMeasurableSet (XX ℓ ⁻¹' B) (Lev.leb.prod (fwdLaw γ w)) := hX.nullMeasurable hB
  have e1 : (contactLaw γ w ℓ).map (fun q => AA (XX ℓ q)) A = (Lev.leb.prod (fwdLaw γ w)) (XX ℓ ⁻¹' B) := by
    rw [Measure.map_apply_of_aemeasurable hA hAm]
    have h1 : NullMeasurableSet {q | cX ℓ q.2 q.1 < 1} (Lev.leb.prod (fwdLaw γ w)) :=
      hX.nullMeasurable (measurableSet_lt measurable_fst measurable_const : MeasurableSet {p : ℝ × Curve | p.1 < 1})
    unfold contactLaw
    rw [Measure.restrict_apply₀' h1]
    congr 1
    ext q
    exact and_comm
  have hF : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB
  have e2 : (Lev.leb.prod (fwdLaw γ w)) (XX ℓ ⁻¹' B) = ∫⁻ a, ∫⁻ s, B.indicator (fun _ => 1) (XX ℓ (s, a)) ∂Lev.leb ∂fwdLaw γ w := by
    rw [← lintegral_indicator_one₀ hBn]
    exact lintegral_prod_symm _ (hF.comp_aemeasurable hX)
  have e3 := h22 ℓ hℓ _ hF
  rw [e1, e2]
  refine e3.trans ?_
  have e4 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (K * x ^ (-(2 * w / γ ^ 2))) *
      ∫⁻ c, B.indicator (fun _ => 1) (x, c) ∂chordal (γ ^ 2) (pointWord w x) =
      (Iio 1).indicator (fun x => ENNReal.ofReal (K * x ^ (-(2 * w / γ ^ 2))) * lam γ w (Prod.mk x ⁻¹' A)) x := fun x hx => by
    have hx0 : 0 < x := hx
    have h1 : (∫⁻ c, B.indicator (fun _ => 1) (x, c) ∂chordal (γ ^ 2) (pointWord w x)) = chordal (γ ^ 2) (pointWord w x) (Prod.mk x ⁻¹' B) := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hB)]; rfl
    rw [h1]
    by_cases hx1 : x < 1
    · rw [indicator_of_mem (show x ∈ Iio (1 : ℝ) from hx1), ← arm_law hγ hw hw' hx0, Measure.map_apply (measurable_armOf hx0) (measurable_prodMk_left hAm)]
      congr 2
      ext c
      show (x < 1 ∧ (x, armOf (ps x) c) ∈ A) ↔ (x, armOf x c) ∈ A
      rw [ps_eq hx0]; exact and_iff_right hx1
    · rw [indicator_of_notMem (show x ∉ Iio (1 : ℝ) from hx1)]
      have : Prod.mk x ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun c hc => hx1 hc.1
      rw [this, measure_empty, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e4, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Measure.prod_apply hAm]
  unfold DD
  rw [lintegral_withDensity_eq_lintegral_mul _ (dens_meas γ w K) (measurable_measure_prodMk_left hAm), inter_comm]
  rfl

end MoT.S15A52
