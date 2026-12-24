import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N21_2FinStopJt

/-!
# Node 72.3: the path after the collision in its own frame

`giv_out`: an event which holds in the fibres of a disintegration holds. `nor c f`: the path of the single force, turned so that it starts at the angle `0`.
`nor_law`: for a fused word of total weight `c` the law of the turned path is the radial law of one force `c` at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (cl_of_given exists_kernel_of_given)
open IGBlueprint.Lib.N21_1Pair (exists_radialCode_experiment ae_radial_of_experiment codeNoise_zero radial_initial_state)
open IGBlueprint.Lib.N21_2Fin (turnR measurable_turnR measurable_turnR_joint continuous_turnR_iff radialLaw_turnR turnR_Vi turnR_V0)
open IGBlueprint.Lib.N35_2Fin (fus fusR fusV fus_eq fusV_idx fusV_zero fus_mem measurable_fus radial_ow_map ow one_legal exists_cls sib_atCut sib_refl)
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

/-- **From the fibres to the sample.** `R`: any set of observations. -/
theorem giv_out {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {N : Set (X × Y)} (hN : MeasurableSet N) {R : Set X}
    (h0 : ∀ x ∈ R, ∀ᵐ y ∂K x, (x, y) ∉ N) : ∀ᵐ ω ∂P, F ω ∈ R → (F ω, G ω) ∉ N := by
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  let Z : Set X := {x | L x (Prod.mk x ⁻¹' N) = 0}
  have hZ : MeasurableSet Z := Kernel.measurable_kernel_prodMk_left hN (measurableSet_singleton 0)
  have hN' : MeasurableSet (N ∩ Prod.fst ⁻¹' Z) := hN.inter (measurable_fst hZ)
  have hc := (cl_of_given h hKL').test ((N ∩ Prod.fst ⁻¹' Z).indicator 1) (measurable_one.indicator hN')
  have h1 : ∫⁻ ω, ∫⁻ y, (N ∩ Prod.fst ⁻¹' Z).indicator 1 (F ω, y) ∂L (F ω) ∂P = 0 := by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    by_cases hz : F ω ∈ Z
    · have e : ∀ y, (N ∩ Prod.fst ⁻¹' Z).indicator (1 : X × Y → ℝ≥0∞) (F ω, y) = (Prod.mk (F ω) ⁻¹' N).indicator 1 y := fun y => by
        by_cases hy : (F ω, y) ∈ N
        · rw [indicator_of_mem (show (F ω, y) ∈ N ∩ Prod.fst ⁻¹' Z from ⟨hy, hz⟩), indicator_of_mem (show y ∈ Prod.mk (F ω) ⁻¹' N from hy)]; rfl
        · rw [indicator_of_notMem (fun h => hy h.1), indicator_of_notMem (show y ∉ Prod.mk (F ω) ⁻¹' N from hy)]
      simp only [e]
      rw [lintegral_indicator_one (measurable_prodMk_left hN)]
      exact hz
    · have e : ∀ y, (N ∩ Prod.fst ⁻¹' Z).indicator (1 : X × Y → ℝ≥0∞) (F ω, y) = 0 := fun y => indicator_of_notMem (fun h => hz h.2) _
      simp only [e, lintegral_zero]
  rw [h1] at hc
  have hm : AEMeasurable (fun ω => (N ∩ Prod.fst ⁻¹' Z).indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω)) P :=
    (measurable_one.indicator hN').comp_aemeasurable (h.1.prodMk h.2.1)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 hc, hKL'] with ω h2 h3 h4 h5
  have h6 : F ω ∈ Z := by
    have h7 := ae_iff.1 (h0 _ h4)
    rw [h3] at h7
    simp only [not_not] at h7
    exact h7
  have h8 : (N ∩ Prod.fst ⁻¹' Z).indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω) = 0 := h2
  rw [indicator_of_mem (show (F ω, G ω) ∈ N ∩ Prod.fst ⁻¹' Z from ⟨h5, h6⟩)] at h8
  exact one_ne_zero h8

/-- The path of the single force, turned to the angle `0`. -/
def nor (c : ℝ) (f : Radial) : Radial := turnR (-f.W 0) (fus (.one 0 0 c) f)

theorem measurable_nor (c : ℝ) : Measurable (nor c) :=
  measurable_turnR_joint.comp ((N35_2Fin.measurable_W 0).neg.prodMk (measurable_fus _))

theorem nor_W {c : ℝ} {f : Radial} (hf : f ∈ Cset) : (nor c f).W = fun t => -f.W 0 + f.W t := by
  funext t
  unfold nor
  rw [fus_eq _ hf]
  show f.W t + -f.W 0 = _; ring

/-- The start of the path of one force. -/
theorem one_start {K c μ : ℝ} (hK : 0 < K) (hc : -2 < c) : ∀ᵐ f ∂radial K μ (.one 0 0 c), f ∈ Cset ∧ f.W 0 = 0 ∧ ∀ i, 1 ≤ i → f.V i = fun _ => 0 := by
  have hl : (CircleWord.one 0 0 c).legal := by
    have := one_legal (w := 0) (x := 0) (ρ := c) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
    rwa [add_zero] at this
  obtain ⟨e, he, hcl⟩ := exists_cls hl
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hK hcl.ord (hcl.not_killed he)
  rw [← hL]
  refine ae_radial_of_experiment hX.2.1 hXc ?_
  filter_upwards [hX.2.2.2.2] with a ha
  exact ⟨⟨ha.1.1, ha.1.2.1⟩, (radial_initial_state ha (codeNoise_zero a)).1, fun i hi => ha.1.2.2.1 i hi⟩

/-- A word whose marks all are at the driver, with total weight `c`. -/
structure Fsd (c : ℝ) (d : CircleWord) : Prop where
  ord : d.ordered
  gap : ∀ i, d.gap i = 0
  total : d.total = c
  pos : 0 < d.data.length
  first : d.offset ⟨0, pos⟩ = 0

theorem nor_fus {c w : ℝ} {d : CircleWord} (hd : Fsd c d) {f : Radial} (hf : f ∈ Cset) (h0 : f.W 0 = 0) (hV : ∀ i, 1 ≤ i → f.V i = fun _ => 0) :
    nor c (fus d (turnR w f)) = f := by
  have h1 : turnR w f ∈ Cset := (continuous_turnR_iff w f).2 hf
  have h2 := fus_mem d (turnR w f)
  unfold nor
  rw [fus_eq _ h2, fus_eq _ h1]
  have e1 : (fusR d (turnR w f)).W 0 = w := by show f.W 0 + w = w; rw [h0, zero_add]
  rw [e1]
  have e2 : ∀ t, (fusR d (turnR w f)).V 0 t = f.V 0 t + w := fun t => by
    show fusV d ((turnR w f).V 0) 0 t = _
    have := fusV_idx d ((turnR w f).V 0) ⟨0, hd.pos⟩ t
    rw [hd.first, sub_zero, turnR_V0] at this
    exact this
  obtain ⟨W, V, l⟩ := f
  show Radial.mk _ _ _ = Radial.mk _ _ _
  congr 1
  · funext t; show (W t + w) + -w = W t; ring
  · funext i
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl]
      funext t
      have h3 := fusV_idx (.one 0 0 c) ((fusR d (turnR w ⟨W, V, l⟩)).V 0) ⟨0, Nat.zero_lt_one⟩ t
      have h4 : (CircleWord.one 0 0 c).offset ⟨0, Nat.zero_lt_one⟩ = 0 := by unfold CircleWord.offset CircleWord.turns; simp [CircleWord.one]
      rw [h4, sub_zero, e2 t] at h3
      refine (congrArg (fun x : ℝ => x + -w) h3).trans ?_
      show V 0 t + w + -w = _; ring
    · rw [ite_eq_right hi]
      have h3 : (CircleWord.one 0 0 c).data.length ≤ i := Nat.one_le_iff_ne_zero.2 hi
      exact (fusV_zero _ _ h3).trans (hV i (Nat.one_le_iff_ne_zero.2 hi)).symm

/-- **A sure property of the path of one force holds for the turned path of a fused word.** -/
theorem nor_ae {K c μ : ℝ} (hK : 0 < K) (hc : -2 < c) {d : CircleWord} (hd : Fsd c d) {S : Set Radial} (hS : MeasurableSet S)
    (h : ∀ᵐ f ∂radial K μ (.one 0 0 c), f ∈ S) : ∀ᵐ f ∂radial K μ d, nor c f ∈ S := by
  have hc' : -2 < d.total := by rw [hd.total]; exact hc
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hsq : K * (μ * √K) / K = μ * √K := by field_simp
  have e1 : radial K μ d = (radial K μ (ow d)).map (fus d) := by
    have := radial_ow_map (b := μ * √K) hK hd.ord hd.gap hc'
    rwa [mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hK).ne'] at this
  have e2 : radial K μ (ow d) = (radial K μ (.one 0 0 c)).map (turnR d.w) := by
    have h1 : RadialLaw K μ (.one 0 (0 + 0) c) (radial K μ (.one 0 (0 + 0) c)) := OneUnique.radialLaw_radial hc h0
    rw [add_zero] at h1
    have h2 : RadialLaw K μ (.one (0 + d.w) (0 + d.w) c) _ := radialLaw_turnR d.w h1
    have h3 : RadialLaw K μ (.one d.w (d.w + 0) c) (radial K μ (.one d.w (d.w + 0) c)) := OneUnique.radialLaw_radial hc h0
    have h4 : RadialLaw K μ (.one d.w (d.w + 0) c) ((radial K μ (.one 0 0 c)).map (turnR d.w)) := by
      rw [zero_add] at h2; rw [add_zero]; exact h2
    have h5 := OneUnique.radialLaw_unique hc h0 h3 h4
    rw [add_zero] at h5
    show radial K μ (.one d.w d.w d.total) = _
    rw [hd.total]; exact h5
  rw [e1, e2, Measure.map_map (measurable_fus d) (measurable_turnR _)]
  refine (ae_map_iff ((measurable_fus d).comp (measurable_turnR _)).aemeasurable (measurable_nor c hS)).2 ?_
  filter_upwards [h, one_start hK hc] with f h1 ⟨h2, h3, h4⟩
  show nor c (fus d (turnR d.w f)) ∈ S
  rw [nor_fus hd h2 h3 h4]; exact h1

end IGBlueprint.Lib.N72_3Fin
