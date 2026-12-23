import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.N43_1FinRepM
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.CondKernelAe

/-!
# Node 43.1: preparations for the cut of a chord

`Claim`: the statement that one stretch of a stage is represented, as a Borel property of the stage and
the field (`measurableSet_claim`). `ae_ae_eq`: an observation of the past is almost surely constant on
the fibres of the past. `Rst.lift`, `Rst.congr`: the chart of a cut and its argument are read from the
Loewner chart of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.PathMeasurable (raw)
open QuantumZipper (fwdMapInv fwdHull logDerivFwd)

local notation "I" => unitInterval

attribute [-instance] curveTopology in
theorem measurable_ofRaw_part (x y : ℝ) : Measurable fun p : RawCurve => Curve.ofRaw (partOf p x y) := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  borelize RawCurve
  have h1 : Continuous fun p : RawCurve => partOf p x y :=
    continuous_partOf.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  exact (CurveBorel.continuous_ofRaw.comp h1).measurable

/-- The stretch of the path of a stage between two times. -/
def cut (a : Stage) (r v : ℝ≥0) : Curve := Curve.ofRaw (partOf (raw a) (r / (1 + r)) (v / (1 + v)))

theorem measurable_cut (r v : ℝ≥0) : Measurable fun a : Stage => cut a r v :=
  (measurable_ofRaw_part _ _).comp PathMeasurable.measurable_raw

/-- One stretch of a stage is represented by a code. -/
def Claim (k : ℝ) {ι : Type} (q : ℕ → ℂ) (w : ι → Window × Window) (T r v : ℝ≥0) (n : ℕ) (O : Set ℂ)
    (p : Stage × HField) : Prop :=
  (v : ℝ≥0∞) < p.1.life → (∀ s : ℚ, (s : ℝ) ∈ Icc (T : ℝ) v → 1 / ((n : ℝ) + 1) ≤ (tr p.1 s).im) →
    p.1.η r ∈ O → Hits RepW (.flow k 0 0) 0 q w p.2 O (points hWin) (cut p.1 r v)

theorem measurableSet_claim {k : ℝ} (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) {ι : Type}
    [Countable ι] (q : ℕ → ℂ) {w : ι → Window × Window} (hw : Basis (points hWin) w) (T r v : ℝ≥0) (n : ℕ)
    {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {p | Claim k q w T r v n O p} := by
  have hη : ∀ t : ℝ≥0, Measurable fun p : Stage × HField => p.1.η t := fun t =>
    (PathMeasurable.measurable_eta_at t).comp measurable_fst
  have m1 : MeasurableSet {p : Stage × HField | (v : ℝ≥0∞) < p.1.life} :=
    measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)
  have m2 : MeasurableSet {p : Stage × HField | ∀ s : ℚ, (s : ℝ) ∈ Icc (T : ℝ) v →
      1 / ((n : ℝ) + 1) ≤ (tr p.1 s).im} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun s => ?_
    by_cases hs : (s : ℝ) ∈ Icc (T : ℝ) v
    · simp only [hs, true_imp_iff]
      exact measurableSet_le measurable_const (Complex.measurable_im.comp (hη _))
    · simp only [hs, false_imp_iff]; exact MeasurableSet.univ
  have m3 : MeasurableSet {p : Stage × HField | p.1.η r ∈ O} := hO.measurableSet.preimage (hη r)
  have m4 : MeasurableSet {p : Stage × HField | Hits RepW (.flow k 0 0) 0 q w p.2 O (points hWin) (cut p.1 r v)} := by
    have e : {p : Stage × HField | Hits RepW (.flow k 0 0) 0 q w p.2 O (points hWin) (cut p.1 r v)} =
        ⋃ j, ⋃ l, {p | q j ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ points hWin ∧
          RepW (pt '' O) (cut p.1 r v) (codeO (.flow k 0 0) (q j) 0 (w l).1 (w l).2 (restrictField (w l).2 p.2))} := by
      ext p; simp only [Hits, mem_iUnion]; rfl
    rw [e]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun l => ?_
    by_cases h1 : q j ∈ points (w l).1
    · by_cases h2 : closure (points (w l).2) ⊆ points hWin
      · simp only [h1, h2, true_and]
        have h3 := (hw.pair l).ins
        have h4 : (w l).2 ≤ hWin := subset_closure.trans h2
        exact (measurableSet_repW ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap O hO)).preimage
          (((measurable_cut r v).comp measurable_fst).prodMk
            ((measurable_codeO (N26_1Fin.flow_good k hk) hF h1 h3 0).comp
              ((N25_2.measurable_restrictField h4).comp measurable_snd)))
      · simp only [h2, false_and, and_false]; exact MeasurableSet.empty
    · simp only [h1, false_and]; exact MeasurableSet.empty
  have e : {p | Claim k q w T r v n O p} = {p : Stage × HField | (v : ℝ≥0∞) < p.1.life}ᶜ ∪
      ({p : Stage × HField | ∀ s : ℚ, (s : ℝ) ∈ Icc (T : ℝ) v → 1 / ((n : ℝ) + 1) ≤ (tr p.1 s).im}ᶜ ∪
      ({p : Stage × HField | p.1.η r ∈ O}ᶜ ∪
        {p : Stage × HField | Hits RepW (.flow k 0 0) 0 q w p.2 O (points hWin) (cut p.1 r v)})) := by
    ext p; simp only [Claim, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [e]
  exact m1.compl.union (m2.compl.union (m3.compl.union m4))

/-- **An observation of the past is constant on almost every fibre.** -/
theorem ae_ae_eq {Ω X : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace X] [StandardBorelSpace X] {K : Ω → X}
    (hKm : Measurable[m] K) (hle : m ≤ mΩ) : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P m ω₀, K ω = K ω₀ := by
  set g : X → ℝ := embeddingReal X with hg
  have hgm := measurableEmbedding_embeddingReal X
  have h1 : ∀ c : ℚ, ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P m ω₀,
      (ω ∈ (fun ω => g (K ω)) ⁻¹' Iio (c : ℝ) ↔ ω₀ ∈ (fun ω => g (K ω)) ⁻¹' Iio (c : ℝ)) := fun c =>
    have h2 : MeasurableSet[m] ((fun ω => g (K ω)) ⁻¹' Iio (c : ℝ)) :=
      (hgm.measurable.comp hKm) measurableSet_Iio
    CondKernelAe.ae_ae_mem_iff h2 (hle _ h2)
  filter_upwards [ae_all_iff.2 h1] with ω₀ h2
  filter_upwards [ae_all_iff.2 h2] with ω h3
  refine hgm.injective ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h4 | h4
  · obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h4
    exact lt_irrefl _ (hc2.trans ((h3 c).1 hc1))
  · obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h4
    exact lt_irrefl _ (hc2.trans ((h3 c).2 hc1))

/-- The marks of a word have a gap at the opening. -/
theorem exists_gap (u : Word) : ∃ D : ℝ, 0 < D ∧ ∀ s, ∀ x ∈ u.sites s, |x| ≤ D / 2 → x = 0 := by
  have hf : ∀ s : Side, (u.sites s).Finite := fun s => by
    refine ((u.atSide s).map Prod.fst).toFinset.finite_toSet.subset ?_
    rintro x ⟨b, hb⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_map.2 ⟨_, hb, rfl⟩
  have key : ∀ s : Side, ∃ D : ℝ, 0 < D ∧ ∀ x ∈ u.sites s, |x| ≤ D / 2 → x = 0 := fun s => by
    have h1 : IsClosed (u.sites s \ {0}) := ((hf s).subset sdiff_subset).isClosed
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl 0 (fun h => h.2 rfl)
    refine ⟨ε, hε, fun x hx hx' => ?_⟩
    by_contra h3
    refine h2 (show x ∈ ball (0 : ℝ) ε from ?_) ⟨hx, h3⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  obtain ⟨D₁, h1, h2⟩ := key .left
  obtain ⟨D₂, h3, h4⟩ := key .right
  refine ⟨min D₁ D₂, lt_min h1 h3, fun s x hx hx' => ?_⟩
  cases s
  · exact h2 x hx (hx'.trans (by linarith [min_le_left D₁ D₂]))
  · exact h4 x hx (hx'.trans (by linarith [min_le_right D₁ D₂]))

namespace Rst

variable {a b : Stage} {T : ℝ≥0} (R : Rst a b T)
include R

/-- The argument of the derivative of the chart of the cut. -/
theorem lift : ContinuousOn (fun z => -N37_3.logTerm a.toDrive.realDriver T z) H ∧
    ∀ z ∈ H, ArgOf (-N37_3.logTerm a.toDrive.realDriver T z) (deriv (a.unzip T) z) := by
  obtain ⟨hW, hW0⟩ := R.drv
  have ht : (0 : ℝ) ≤ T := T.coe_nonneg
  refine ⟨(N37_3.continuousOn_logTerm hW hW0 ht).neg, fun z hz => ?_⟩
  have hd : fwdMapInv a.toDrive.realDriver T z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver T := by
    have h1 : a.unzip T z ∈ a.unzip T '' H := ⟨z, hz, rfl⟩
    rw [R.unzip_image] at h1; exact h1
  set L := logDerivFwd a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z) with hL
  have h1 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht hd
  have h2 : DifferentiableAt ℂ (fwdMapInv a.toDrive.realDriver T) z :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have h3 := h1.comp z h2.hasDerivAt
  have h4 : HasDerivAt (QuantumZipper.fwdMap a.toDrive.realDriver T ∘ fwdMapInv a.toDrive.realDriver T) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw
  have h5 := h3.unique h4
  have h6 : deriv (a.unzip T) z = Complex.exp (-L) := by
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right h5
  rw [h6]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h7 : N37_3.logTerm a.toDrive.realDriver T z = L.im := rfl
  rw [h7, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- **The chart of the cut is a conformal chart of the half-plane.** -/
theorem conf : ∃ V : Window, V ≤ hWin ∧ Conf hWin V (a.unzip T) (Function.invFunOn (a.unzip T) (points hWin))
    fun z => -N37_3.logTerm a.toDrive.realDriver T z := by
  obtain ⟨h1, h2⟩ := conf_of half_sc R.unzip_diff R.unzip_inj R.lift.1 R.lift.2
  refine ⟨_, ?_, h2⟩
  show points _ ⊆ points hWin
  rw [h1]
  exact R.unzip_image.subset.trans sdiff_subset

end Rst

/-- **Equal charts of the past give equal charts of the cut and equal active fields.** -/
theorem active_of_chart {a a₀ : Stage} {T : ℝ≥0}
    (h : N37_3.lchart a.toDrive.realDriver T = N37_3.lchart a₀.toDrive.realDriver T) (k : ℝ) (g : HField) :
    a.unzip T = a₀.unzip T ∧ a.active k g T =
      pullAdd hWin (a₀.unzip T) (fun z => -chi k * -N37_3.logTerm a₀.toDrive.realDriver T z) g := by
  have h1 : a.unzip T = a₀.unzip T := congrArg (fun c : InteractingSLE.Chart => c.2.1) h
  have h2 : N37_3.logTerm a.toDrive.realDriver T = N37_3.logTerm a₀.toDrive.realDriver T := by
    funext w
    rw [← N37_3.lift_lchart, ← N37_3.lift_lchart, h]
  refine ⟨h1, ?_⟩
  show pullAdd hWin (a.unzip T) (fun z => chi k * N37_3.logTerm a.toDrive.realDriver T z) g = _
  rw [h1, h2]
  congr 1
  funext z; ring

end IGBlueprint.Lib.N43_1Fin
