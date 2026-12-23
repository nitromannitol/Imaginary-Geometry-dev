import IGBlueprint.Lib.N79_1StyPts
import IGBlueprint.Lib.N79_1FedSnfRdr

/-!
# Second line of node 79.1: the common space of the reference and the edge

`coupledS`, `of_codeS`: `N79_1FedPsd.coupled` and `N79_1FedPsd.of_code` for the word and the constant of the line `s₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1FedRwd (Const)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

attribute [local instance] N22_1Fin.fldStd

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut} {L : CircleWord → Measure DiskPair}

theorem stepsAt_valid (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : (stepsAt s₀ p I c ε).valid :=
  N43_3Fin.valid_height (N79_1PosSta.edgeSteps_spec p I c ε).1 _

theorem stepsAt_const {c ε : ℝ} (h : Const (I.edgeSteps p c ε)) : Const (stepsAt s₀ p I c ε) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v + pathAngle p s₀ * chi p.q, fun x hx => congrArg (· + pathAngle p s₀ * chi p.q) (hv x hx)⟩

theorem readAt_meas {c ε : ℚ} (hI : I.marked) (ht : TipRead I) (hε : 2 * (ε : ℝ) < min π I.modulus) : Measurable (readAt s₀ p I c ε) :=
  Measurable.comp (g := fun g : Fld (halfDisc c ε) => shift g (pathAngle p s₀ * chi p.q)) (N79_1FedSnf.meas_shift _) (readHalf_meas hI ht hε)

/-- The disk field and the half-plane field in the half disc, plus the constant. -/
theorem equivAt (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {c ε : ℚ} (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) :
    (refLaw p I).map (readAt s₀ p I c ε) ≪ (stepsAt s₀ p I c ε).law.map (restrictField (halfDisc c ε)) := by
  have h1 := (half_equiv (c := (c : ℝ)) hp hI hs ht (by exact_mod_cast h0) hε).1
  have hS := N79_1FedSnf.meas_shift (U := halfDisc (c : ℝ) ε) (pathAngle p s₀ * chi p.q)
  have hS' := N79_1FedSnf.meas_shift (U := hWin) (pathAngle p s₀ * chi p.q)
  have hR := N79Transfer.measurable_restrict (N79_1FedCon.disc_le (c : ℝ) ε)
  have h2 := h1.map hS
  rw [Measure.map_map hS (readHalf_meas hI ht hε), Measure.map_map hS hR] at h2
  unfold stepsAt
  rw [← N63_3Fin.law_shift (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1, Measure.map_map hR hS']
  have e : (restrictField (halfDisc (c : ℝ) ε) ∘ fun g : HField => shift g (pathAngle p s₀ * chi p.q)) =
      (fun g : Fld (halfDisc (c : ℝ) ε) => shift g (pathAngle p s₀ * chi p.q)) ∘ restrictField (halfDisc (c : ℝ) ε) := funext fun g =>
    N14_1.restrictField_shift_H (N79_1FedCon.disc_le (c : ℝ) ε) g _
  rw [e]; exact h2

/-- The radial paths of the kernel are continuous. -/
theorem cset_aeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWordAt p I s₀), y.1 ∈ N21_3.Cset := by
  have ha := refWordAt_ordered p I hp hI hs ht s₀
  refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha

/-- **The common space.** -/
theorem coupledS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    {c ε : ℚ} (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) : ∃ P : Measure (Cod × HField), IsFiniteMeasure P ∧ CoupledAt s₀ p I L c ε P := by
  have h1 : IsProbabilityMeasure (L (refWordAt p I s₀)) := hL.1.2 _ (refWordAt_ordered p I hp hI hs ht s₀)
  have h2 := snd_law p I hp hI hs ht hL s₀
  have h0' : (0 : ℝ) < ε := by exact_mod_cast h0
  have := HalfDiscLine.prob_steps (stepsAt_valid s₀ p I (c : ℝ) ε)
  have s1 : StandardBorelSpace (Fld (halfDisc (c : ℝ) ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm := readAt_meas (s₀ := s₀) (p := p) (c := c) hI ht hε
  have hF : Measurable fun z : Cod => readAt s₀ p I c ε (pd z).2 := hm.comp (measurable_snd.comp measurable_pd)
  have e : ((L (refWordAt p I s₀)).map pc).map (fun z : Cod => readAt s₀ p I c ε (pd z).2) = (refLaw p I).map (readAt s₀ p I c ε) := by
    rw [Measure.map_map hF measurable_pc, ← h2, Measure.map_map hm measurable_snd]
    rfl
  obtain ⟨P, hP, a, b, d⟩ := exists_coupling hF (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε))
    (e ▸ (equivAt (c := c) hp hI hs ht h0 hε))
  exact ⟨P, hP, a, b, d⟩

/-- An almost sure property of the codes is one of the pairs. -/
theorem of_codeS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    {c ε : ℚ} {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hP : CoupledAt s₀ p I L c ε P) {Q : DiskPair → Prop} (h : ∀ᵐ ω ∂P, Q (pd ω.1)) : ∀ᵐ y ∂L (refWordAt p I s₀), Q y := by
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := N79_1Image.ae_map_of_standard (P := fun z : Cod => Q (pd z)) measurable_fst.aemeasurable h
  rw [hP.fst] at h1
  filter_upwards [cset_aeS hp hI hs ht hL, ae_of_ae_map measurable_pc.aemeasurable h1] with y h2 h3
  rwa [pd_pc h2] at h3

end IGBlueprint.Lib.N79_1Sty
