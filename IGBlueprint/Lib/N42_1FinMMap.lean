import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N5_2FinU

/-!
# Node 42.1: measurability of random charts

For random maps `F ω`, almost surely continuous on a set `K` and almost everywhere measurable at each
point of `K`: there is a version measurable at every point and continuous for every sample
(`exists_version`), the value at a random point (`aemeasurable_at`) and the image of a random curve
(`aemeasurable_mapCurve`) are almost everywhere measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E β : Type*} [TopologicalSpace E]
  [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
  {K : Set E} {F : Ω → E → β}

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_version (hne : K.Nonempty) (hc : ∀ᵐ ω ∂P, ContinuousOn (F ω) K)
    (hF : ∀ p ∈ K, AEMeasurable (fun ω => F ω p) P) :
    ∃ G : Ω → K → β, (∀ ω, Continuous (G ω)) ∧ (∀ p, Measurable fun ω => G ω p) ∧
      ∀ᵐ ω ∂P, ∀ p : K, G ω p = F ω p := by
  have : Nonempty K := hne.to_subtype
  have hb : Nonempty (Ω → β) := ⟨fun ω => F ω hne.some⟩
  let d : ℕ → K := TopologicalSpace.denseSeq K
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq K
  have h1 : ∀ᵐ ω ∂P, ContinuousOn (F ω) K ∧ ∀ n, F ω (d n) = (hF (d n) (d n).2).mk _ ω :=
    hc.and (ae_all_iff.2 fun n => (hF (d n) (d n).2).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN'⟩ := h1.exists_measurable_mem
  rcases isEmpty_or_nonempty Ω with h0 | ⟨⟨ω₀⟩⟩
  · exact ⟨fun ω => isEmptyElim ω, fun ω => isEmptyElim ω, fun _ => measurable_of_empty _,
      Eventually.of_forall fun ω => isEmptyElim ω⟩
  let b0 : β := F ω₀ hne.some
  refine ⟨fun ω p => if ω ∈ N then F ω p else b0, fun ω => ?_, fun p => ?_, ?_⟩
  · by_cases h : ω ∈ N
    · simp only [ite_eq_left h]
      exact continuousOn_iff_continuous_domRestrict.1 (hN' ω h).1
    · simp only [ite_eq_right h]
      exact continuous_const
  · obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (hd p)
    choose j hj using hx
    refine measurable_of_tendsto_metrizable (f := fun i ω => if ω ∈ N then F ω (d (j i)) else b0)
      (fun i => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · have h2 : (fun ω => if ω ∈ N then F ω (d (j i)) else b0) =
          fun ω => if ω ∈ N then (hF (d (j i)) (d (j i)).2).mk _ ω else b0 := by
        funext ω
        by_cases h : ω ∈ N
        · rw [ite_eq_left h, ite_eq_left h, (hN' ω h).2]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [h2]
      exact Measurable.ite hNm (AEMeasurable.measurable_mk _) measurable_const
    · by_cases h : ω ∈ N
      · simp only [ite_eq_left h]
        have h3 := (continuousOn_iff_continuous_domRestrict.1 (hN' ω h).1).tendsto p
        exact h3.comp (by simpa only [hj] using hlim)
      · simp only [ite_eq_right h]
        exact tendsto_const_nhds
  · filter_upwards [hN] with ω hω p
    exact ite_eq_left hω

/-- **The value of a random map at a random point.** -/
theorem aemeasurable_at (hK : MeasurableSet K) (hc : ∀ᵐ ω ∂P, ContinuousOn (F ω) K)
    (hF : ∀ p ∈ K, AEMeasurable (fun ω => F ω p) P) {X : Ω → E} (hX : AEMeasurable X P)
    (hXK : ∀ᵐ ω ∂P, X ω ∈ K) : AEMeasurable (fun ω => F ω (X ω)) P := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have h0 : P = 0 := by
      rw [← ae_eq_bot]
      exact Filter.eventually_false_iff_eq_bot.1 hXK
    rw [h0]
    exact aemeasurable_zero_measure
  obtain ⟨G, hG, hGm, he⟩ := exists_version hne hc hF
  obtain ⟨Y, hY, hYK, hYe⟩ := hX.exists_ae_eq_range_subset hXK hne
  have hu : Measurable (Function.uncurry fun (p : K) (ω : Ω) => G ω p) :=
    measurable_uncurry_of_continuous_of_measurable hG hGm
  refine ⟨fun ω => G ω ⟨Y ω, hYK ⟨ω, rfl⟩⟩, hu.comp (hY.subtype_mk.prodMk measurable_id), ?_⟩
  filter_upwards [he, hYe] with ω h1 h2
  rw [h1, h2]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The values at the closure. -/
theorem aemeasurable_closure {D : Set E} (hc : ∀ᵐ ω ∂P, ContinuousOn (F ω) (closure D))
    (hF : ∀ p ∈ D, AEMeasurable (fun ω => F ω p) P) {p : E} (hp : p ∈ closure D) :
    AEMeasurable (fun ω => F ω p) P := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun i ω => F ω (x i)) (fun i => hF _ (hx i)) ?_
  filter_upwards [hc] with ω h
  exact (h p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun i => subset_closure (hx i)⟩)

end General

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → SphereMap}

theorem measurable_ofRaw : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable

/-- **The image of a random curve by a random chart.** -/
theorem aemeasurable_mapCurve (hc : ∀ᵐ ω ∂P, ContinuousOn (F ω) (closure half))
    (hF : ∀ p ∈ closure half, AEMeasurable (fun ω => F ω p) P) {c : Ω → Curve} (hcm : AEMeasurable c P)
    (hcK : ∀ᵐ ω ∂P, (c ω).trace ⊆ closure half) : AEMeasurable (fun ω => (c ω).map (F ω)) P := by
  have hcl : IsClosed (closure half) := isClosed_closure
  have hne : (closure half).Nonempty := ⟨pole, N1_1.pole_mem_closure_half⟩
  obtain ⟨G, hG, hGm, he⟩ := exists_version hne hc hF
  obtain ⟨c', hc', hcK', hce⟩ := hcm.exists_ae_eq_range_subset (t := {c : Curve | c.trace ⊆ closure half})
    hcK ⟨Curve.const pole, by
      show (Curve.const pole).trace ⊆ _
      rintro _ ⟨t, ht, rfl⟩
      rw [show (Curve.const pole).run t = pole from N5_2Fin.run_const (q := pole) (F := fun _ => pole) (fun _ => rfl) t ht]
      exact N1_1.pole_mem_closure_half⟩
  have hin : ∀ ω u, (c' ω).rep u ∈ closure half := fun ω u =>
    hcK' ⟨ω, rfl⟩ (N17_2Chart.rep_mem_trace (c' ω) u)
  let R : Ω → RawCurve := fun ω => ⟨fun u => G ω ⟨(c' ω).rep u, hin ω u⟩,
    (hG ω).comp ((c' ω).rep.continuous.subtype_mk _)⟩
  have hR : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have hu : Measurable (Function.uncurry fun (p : closure half) (ω : Ω) => G ω p) :=
      measurable_uncurry_of_continuous_of_measurable hG hGm
    have h1 : Measurable fun ω => (c' ω).rep u :=
      ((continuous_eval_const u).measurable.comp CurveRepMeasurable.measurable_rep).comp hc'
    exact hu.comp ((h1.subtype_mk (h := fun ω => hin ω u)).prodMk measurable_id)
  refine ⟨fun ω => Curve.ofRaw (R ω), measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [hc, he, hce, hcK] with ω h1 h2 h3 h4
  rw [N17_2Chart.map_eq hcl.isCompact h4 h1]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  show F ω ((c ω).rep u) = G ω ⟨(c' ω).rep u, hin ω u⟩
  rw [h2]
  show F ω ((c ω).rep u) = F ω ((c' ω).rep u)
  rw [h3]

end Curves

end IGBlueprint.Lib.N42_1Fin
