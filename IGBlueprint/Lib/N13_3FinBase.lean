import IGBlueprint.Lib.N13_1Fin
import IGBlueprint.Lib.N13_3FinWk

/-!
# Node 13.3: the reference law is continuous

`base_lim`: the reference law of a channel converges weakly along converging channels and end segments of converging
middle paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N31_6 (finish_join)
open IGBlueprint.Lib.N17_2Chart (aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The reference law is weakly continuous.** -/
theorem base_lim {k n : ℝ} (hk : ordinary k) {G : Channel} {U : ℕ → Channel} (hG : G.good) (hU : ∀ i, (U i).good)
    (hA : G.approaches U) {y : ℕ → Curve} {x : Curve} (hy : ∀ i, Middle (y i)) (hx : Middle x)
    (hyU : ∀ i, (y i).openTrace ⊆ (U i).region) (hxG : x.openTrace ⊆ G.region) (hl : Tendsto y atTop (𝓝 x))
    {E : ℕ → StubPair} {e : StubPair} (hE : ∀ i, (E i).inside (U i).region n) (he : e.inside G.region n)
    (le : Tendsto E atTop (𝓝 e)) {g : Curve → ℝ} (hg : LipT g) :
    Tendsto (fun i => ∫ c, g c ∂(U i).base k (E i)) atTop (𝓝 (∫ c, g c ∂G.base k e)) := by
  obtain ⟨c, hc, -, hC⟩ := fr_lim hG hU hA hy hx hyU hxG hl
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T⟩ := exists_two hG he
  have hs := fr_spec hG
  have fs := fun i => frame_scaled (hU i) (hc i)
  have l1 : Tendsto (fun i => (E i).1) atTop (𝓝 e.1) := (continuous_fst.tendsto e).comp le
  have l2 : Tendsto (fun i => (E i).2) atTop (𝓝 e.2) := (continuous_snd.tendsto e).comp le
  obtain ⟨An, Bn, hT, -, cB⟩ := two_lim T (Fn := fun i => fr (U i) ∘ aff (c i) 0) (fun i => (fs i).1) (fun i => (fs i).2.1)
    hC (fun i => ins_of (fs i).2.2 (hE i)) l1 l2
  choose an bn g₁ g₂ ρ₁ ρ₂ Tn using hT
  obtain ⟨⟨K, hK⟩, C, hgC⟩ := hg
  have m0 := (T.aem_xi (bare_mid hk)).2.2
  have mn := fun i => ((Tn i).aem_xi (bare_mid hk)).2.2
  have hP : IsProbabilityMeasure (chordal k .bare) := StageLaw.isProbabilityMeasure_chordal hk.1 N1_3.ordered_bare
  have e0 : ∫ c, g c ∂G.base k e = ∫ C, g (e.attach (C.map (G.chartB e))) ∂chordal k .bare := by
    rw [T.base_eq hG he hs.img hk]
    exact integral_map m0 hK.continuous.measurable.aestronglyMeasurable
  have en : ∀ i, ∫ c, g c ∂(U i).base k (E i) = ∫ C, g ((E i).attach (C.map (Bn i))) ∂chordal k .bare := fun i => by
    rw [(Tn i).base_eq (hU i) (hE i) (fs i).2.2 hk]
    exact integral_map (mn i) hK.continuous.measurable.aestronglyMeasurable
  rw [e0]
  simp only [en]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun i => (hK.continuous.measurable.comp_aemeasurable (mn i)).aestronglyMeasurable) (integrable_const C)
    (fun i => .of_forall fun _ => hgC _) ?_
  filter_upwards [bare_mid hk] with C' hC'
  have m : Tendsto (fun i => C'.map (Bn i)) atTop (𝓝 (C'.map (G.chartB e))) :=
    cB.map (fun i => (Tn i).fB.cont) T.fB.cont tendsto_const_nhds (fun _ => hC'.1.2.2) hC'.1.2.2
  have hr : Continuous fun c : Curve => c.rev := N17_2Rev.continuous_rev
  have mr := (hr.tendsto _).comp m
  refine (hK.continuous.tendsto _).comp ?_
  refine N8_1Fin.tendsto_join (N8_1Fin.tendsto_join l1 mr (fun i => ((Tn i).finB hC').1) (T.finB hC').1)
    ((hr.tendsto _).comp l2) (fun i => ?_) ?_
  · exact (finish_join ((Tn i).finB hC').1).trans ((Tn i).finB hC').2
  · exact (finish_join (T.finB hC').1).trans (T.finB hC').2

end IGBlueprint.Lib.N13_3Fin
