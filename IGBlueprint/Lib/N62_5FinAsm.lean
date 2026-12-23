import IGBlueprint.Lib.N62_5FinDefs
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N62_7FinChd
import IGBlueprint.Lib.N62_7FinGod
import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N44_1Fin
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N43_3FinRsmBnk

/-!
# Node 62.5: the assembly

`known_ae`: at almost every regular landing 62.1 and the seam give `Known`. `goal_of`: 62.5 from 62.1 and the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Open62_5 pieces chord completed layer viewed nearLen)

/-- The coupled law is the law of the graph. -/
theorem paired_eq {K : ℝ} {w : Word} (hK : 0 < K) (hw : w.legal) {G : HGraph} (h : FieldGraph K w G) :
    paired K w = (w.field K).map fun h => (G h, h) := by
  have h1 : Measurable fun h => (G h, h) := h.1.prodMk measurable_id
  rw [← N37_3.paired_snd hK hw.1, Measure.map_map h1 measurable_snd]
  refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
  exact h.2.mono fun p hp => Prod.ext hp.symm rfl

/-- Almost every ray is read by plane rays. -/
theorem ae_pl {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, N62_2Fin.Pl z (halfRay k θ b z h) := by
  filter_upwards [N43_3Fin.Rsm.ae_plane (θ := θ) hk hb hz, N43_3Fin.Rsm.ae_rg (θ := θ) hk hb hz,
    N43_2Fin.ae_fine_half (θ := θ) hk hb hz] with h h1 h2 hf q hq
  obtain ⟨e, he, hc⟩ := h1 q hq
  exact ⟨e, he, N27_1Fin.reads_of_clock h2 hf hq hc⟩

/-- The chart of a landed ray, from the corners. -/
theorem hyd_of {k θ : ℝ} {b : Steps} {z : ℂ} {h : HField} {q : Sph} (hz : z ∈ H)
    (hw : N62_2Fin.Wlk z (halfRay k θ b z h) (halfPath k θ b z h) q) (hreg : (⟨k,θ,b,z,h⟩ : Arrival).regularHit) {l r : ℝ}
    (hc : (⟨k,θ,b,z,h⟩ : Arrival).atCorners l r) :
    N62_2Fin.Hyd z (halfRay k θ b z h) (halfPath k θ b z h) (⟨k,θ,b,z,h⟩ : Arrival).x l r := by
  have h1 : q = realPt (⟨k,θ,b,z,h⟩ : Arrival).x := hw.finish.symm.trans hreg.1.2.2
  subst h1
  exact ⟨hz, hw, hc.2.1, hc.1, hc.2.2.1⟩

/-- **What holds at almost every regular landing.** -/
theorem known_ae (h1 : Open62_1) (hS : SeamStep) {K θ : ℝ} (hK : narrow K) {b : Steps} (hb : b.valid) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, (⟨dual K,θ,b,z,h⟩ : Arrival).regularHit → Known ⟨dual K,θ,b,z,h⟩ := by
  have hk := N56_9Fin.flowing_dual hK.1
  filter_upwards [(h1 K hK).2 b hb z hz θ, N62_2Fin.ae_wlk (θ := θ) hk hb hz, ae_pl (θ := θ) hk hb hz] with h a1 ⟨q, a2⟩ a3 hreg
  have hj := a1 hreg
  obtain ⟨p, hp, -, -⟩ := hS _ _ _ _ _ _ (hyd_of hz a2 hreg hj.1.2.1) a3
  have hs : (⟨dual K,θ,b,z,h⟩ : Arrival).atSeam (⟨dual K,θ,b,z,h⟩ : Arrival).seam := Classical.epsilon_spec ⟨p, hp⟩
  exact ⟨hj, hs, N62_7Fin.slitStep _ hz hreg hj hs⟩

/-- The path of the joint graph. -/
theorem pathOf_joint {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {J : Measure HField} {f : HField → HField}
    (hf : HasLawOn J f (w.field k)) : PathOf k w J f fun g => N47_2Fin.jointGraph ((k,w),f g) := by
  obtain ⟨m1, m2⟩ := N47_2Fin.Wal.jointGraph_spec
  have hG := m2 k w hk hw.1
  have hm : Measurable fun h : HField => (N47_2Fin.jointGraph ((k,w),h),h) := hG.1.prodMk measurable_id
  refine ⟨hm.comp_aemeasurable hf.1, ?_⟩
  rw [show (fun g => (N47_2Fin.jointGraph ((k,w),f g),f g)) = (fun h : HField => (N47_2Fin.jointGraph ((k,w),h),h)) ∘ f from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hf.1, hf.2, paired_eq hk hw hG]

/-! ### Conditional laws -/

theorem map_restrict_null {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {f : Ω → Ω'} (hf : Measurable f)
    {E : Set Ω'} (hE : NullMeasurableSet E (μ.map f)) : (μ.restrict (f ⁻¹' E)).map f = (μ.map f).restrict E := by
  obtain ⟨E', h1, h2, h3⟩ := hE.exists_measurable_superset_ae_eq
  have h4 : f ⁻¹' E' =ᵐ[μ] f ⁻¹' E := by
    have h5 := ae_of_ae_map hf.aemeasurable h3
    filter_upwards [h5] with x hx using hx
  rw [← Measure.restrict_congr_set h4, ← Measure.restrict_congr_set h3, ← Measure.restrict_map hf h2]

/-- A conditional law of the sample exists. -/
theorem exists_id {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {F : HField → X} (hF : AEMeasurable F P) :
    ∃ κ, Given P F id κ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact ⟨condDistrib id F P, (N21_2Fin.givenL_of_map_eq hF aemeasurable_id (compProd_map_condDistrib hF aemeasurable_id).symm).given⟩

/-- The record is constant under the conditional law. -/
theorem const_ae {X : Type} [MeasurableSpace X] [MeasurableEq X] {P : Measure HField} [IsFiniteMeasure P] {F : HField → X}
    {κ : X → Measure HField} (hG : Given P F id κ) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (F g), F g' = F g := by
  have hE : MeasurableSet {p : X × HField | hG.1.mk _ p.2 = p.1} :=
    measurableSet_eq_fun (hG.1.measurable_mk.comp measurable_snd) measurable_fst
  have h1 := ae_of_ae_map hG.1 (N5_2Fin.ae_kernel_of_ae hG hE (hG.1.ae_eq_mk.mono fun x hx => hx.symm))
  have h2 := ae_of_ae_map hG.1 (N43_1Fin.given_all hG hG.1.ae_eq_mk)
  filter_upwards [h1, h2] with g a b
  filter_upwards [a, b] with g' a' b' using b'.trans a'

/-- The law of a function under the conditional law. -/
theorem law_ae {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {F : HField → X} {G : HField → HField}
    {κ Q : X → Measure HField} (hG : Given P F id κ) (hQ : Given P F G Q) : ∀ᵐ g ∂P, HasLawOn (κ (F g)) G (Q (F g)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := N73_1Fin.given_map_right hG hQ.2.1.measurable_mk
  have h2 : Given P F (hQ.2.1.mk G) Q := RMk.given_congr hQ (ae_eq_refl _) hQ.2.1.ae_eq_mk
  have h3 := N27_1Fin.given_unique h1 h2 (N26_1Fin.stdAe_std _)
  filter_upwards [h3, ae_of_ae_map hG.1 (N43_1Fin.given_all hG hQ.2.1.ae_eq_mk)] with g a b
  exact ⟨hQ.2.1.measurable_mk.aemeasurable.congr (EventuallyEq.symm b), (Measure.map_congr b).trans a⟩

end IGBlueprint.Lib.N62_5Fin
