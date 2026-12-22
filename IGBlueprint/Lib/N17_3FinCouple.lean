import IGBlueprint.Lib.N17_3FinStep

/-!
# Node 17.3: the coupling for fixed arms

`arms_couple`: given the arms, the reading of the reversed reflected path and the reading of the path in a chamber
are coupled at level `m + 1`, if the reversed law and the law are coupled at level `m` in every chamber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CoupledOn
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK pre measurableSet_pre)
open IGBlueprint.Lib.N17_2Mix (piRel coupledOn_map coupledOn_of_indep)
open IGBlueprint.Lib.N17_1Fin (measurable_piece)

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology

theorem E32_meas (ε : ℝ) (m : ℕ) : MeasurableSet (N17_2Raw.E32 ε m) :=
  (N17_2Raw.isClosed_E32 ε m).measurableSet

/-- The pieces, moved, are independent. -/
theorem moved_indep {κ : Measure Curve} [IsProbabilityMeasure κ] {G : Set Chamber} {K : Chamber → Measure Curve}
    (h : independentPieces κ G K) {N : Set ℕ} {E : ℕ → Chamber} (hE : Enum N E G) (r : Bool) (T : Sph ≃ₜ Sph) :
    iIndepFun (fun i : N => fun c : Curve => (turn r ((E i.1).piece c)).map T) κ := by
  have h1 := pieces_indep h
  have hm : ∀ i : N, E i.1 ∈ G := fun i => hE.2 ▸ mem_image_of_mem E i.2
  have h2 : iIndepFun (fun i : N => (E i.1).piece) κ :=
    h1.precomp (g := fun i : N => (⟨E i.1, hm i⟩ : G)) fun i j he =>
      Subtype.ext (hE.1 i.2 j.2 (congrArg Subtype.val he))
  exact h2.comp (fun _ c => (turn r c).map T) fun _ => measurable_moved T r

/-- **The coupling for fixed arms.** -/
theorem arms_couple {P Q : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : Scaled P)
    (hQ : Scaled Q) {T : Sph ≃ₜ Sph} (hT : MapsTo T (closure half) (closure half)) (h0 : T pole = pt 0)
    (h1 : T (realPt (-1)) = pole) (c1 : Carry P Q (smH.trans T) true) (c2 : Carry P P T false)
    {ε : ℝ} {m : ℕ} (ih : ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart Q) (inChart C.chart P))
    {C : Chamber} (hC : C.marked) (hCh : C.U ⊆ half) (hz0 : ε / 32 ≤ sdist (C.chart (T (pt 0))) C.enter)
    (hz1 : ε / 32 ≤ sdist (C.chart (T (pt 0))) C.leave)
    {a a' : Arms} (hF : mateS '' allGaps a = allGaps a') {κ κ' : Measure Curve} [IsProbabilityMeasure κ]
    [IsProbabilityMeasure κ'] (hi' : independentPieces κ' (allGaps a') fun C => inChart C.chart P)
    (hi : independentPieces κ (allGaps a) fun C => inChart C.chart P) (hp' : ∀ᵐ c ∂κ', Passes a' c)
    (hp : ∀ᵐ c ∂κ, Passes a c) :
    CoupledOn (N17_2Raw.E32 ε (m + 1)) (κ'.map fun c => mapK C.chart ((turn true c).map (smH.trans T)))
      (κ.map fun c => mapK C.chart (c.map T)) := by
  have hCc := chart_spec hC
  have hf := hCc.1.1.2
  have mK := measurable_mapK hf
  obtain ⟨c₀, hc₀⟩ := hp.exists
  obtain ⟨N, E, hE⟩ := exists_enum hc₀.count
  replace hE : Enum N E (allGaps a) := hE
  have hE' := mateS_enum hE hF
  have hm : ∀ i ∈ N, E i ∈ allGaps a := fun i hi => hE.2 ▸ mem_image_of_mem E hi
  have hm' : ∀ i ∈ N, mateS (E i) ∈ allGaps a' := fun i hi => hE'.2 ▸ mem_image_of_mem (fun i => mateS (E i)) hi
  obtain ⟨c₁, hc₁⟩ := hp'.exists
  have m1 : ∀ i, Measurable fun c : Curve => (turn true ((mateS (E i)).piece c)).map (smH.trans T) := fun i =>
    (measurable_moved _ true).comp (measurable_piece _)
  have m2 : ∀ i, Measurable fun c : Curve => (turn false ((E i).piece c)).map T := fun i =>
    (measurable_moved _ false).comp (measurable_piece _)
  have hcp : CoupledOn (piRel fun _ : N => pre (mapK C.chart) (N17_2Raw.E32 ε m))
      (κ'.map fun c (i : N) => (turn true ((mateS (E i.1)).piece c)).map (smH.trans T))
      (κ.map fun c (i : N) => (turn false ((E i.1).piece c)).map T) := by
    refine coupledOn_of_indep (Y₁ := fun i c => (turn true ((mateS (E i)).piece c)).map (smH.trans T))
      (Y₂ := fun i c => (turn false ((E i).piece c)).map T) (fun i _ => (m1 i).aemeasurable)
      (fun i _ => (m2 i).aemeasurable) (moved_indep hi' hE' true _) (moved_indep hi hE false _)
      (measurableSet_pre mK (E32_meas ε m)) fun i hiN => ?_
    obtain ⟨g1, g2, -⟩ := hc₀.good _ (hm i hiN)
    obtain ⟨g1', g2', -⟩ := hc₁.good _ (hm' i hiN)
    obtain ⟨j1, j2⟩ := c1.law _ g1' g2'
    obtain ⟨j3, j4⟩ := c2.law _ g1 g2
    have e1 : κ'.map (fun c => (turn true ((mateS (E i)).piece c)).map (smH.trans T)) =
        inChart ((E i).image T).chart Q := by
      have e : (turnC true (mateS (E i))).image (smH.trans T) = (E i).image T := by
        show (((E i).flip.image stripMirror).flip).image (T ∘ stripMirror) = _
        have := congrArg (fun D : Chamber => D.image T) (mateS_mateS (E i))
        rw [← this]
        show _ = ((((E i).flip.image stripMirror).flip).image stripMirror).image T
        rw [image_image']
      have e' : κ'.map (mateS (E i)).piece = inChart (mateS (E i)).chart P := (hi'.1 _ (hm' i hiN)).2
      rw [← e, ← j2, ← e', Measure.map_map (measurable_moved _ true) (measurable_piece _)]
      rfl
    have e2 : κ.map (fun c => (turn false ((E i).piece c)).map T) = inChart ((E i).image T).chart P := by
      have e : (turnC false (E i)).image T = (E i).image T := rfl
      have e' : κ.map (E i).piece = inChart (E i).chart P := (hi.1 _ (hm i hiN)).2
      rw [← e, ← j4, ← e', Measure.map_map (measurable_moved _ false) (measurable_piece _)]
      rfl
    rw [e1, e2]
    exact N17_2Cut.marg_couple hQ.dil hP.dil hQ.trace hP.trace ih hC hCh j3 (by
      show T '' _ ⊆ _
      rintro _ ⟨z, hz, rfl⟩; exact c2.maps (g2 hz))
  obtain ⟨G₁, hG₁m, hG₁0, hG₁p⟩ := N17_2Big.exists_good hp'
  obtain ⟨G₂, hG₂m, hG₂0, hG₂p⟩ := N17_2Big.exists_good hp
  have : Nonempty Curve := ⟨c₀⟩
  have z1 : Measurable fun c : Curve => mapK C.chart ((turn true c).map (smH.trans T)) :=
    mK.comp (measurable_moved _ true)
  have z2 : Measurable fun c : Curve => mapK C.chart (c.map T) := mK.comp (measurable_moved T false)
  have hEm : MeasurableSet (N17_2Raw.E32 ε (m + 1)) := E32_meas ε (m + 1)
  have hΦ : Measurable fun x : Curve × Curve =>
      (mapK C.chart ((turn true x.1).map (smH.trans T)), mapK C.chart (x.2.map T)) :=
    (z1.comp measurable_fst).prodMk (z2.comp measurable_snd)
  have hglue := N17_2Root.coupledOn_glue κ' κ _ _
    (measurable_pi_iff.2 fun i : N => m1 i.1) (measurable_pi_iff.2 fun i : N => m2 i.1)
    (F := {x | (mapK C.chart ((turn true x.1).map (smH.trans T)), mapK C.chart (x.2.map T)) ∈ N17_2Raw.E32 ε (m + 1)})
    (R := piRel fun _ : N => pre (mapK C.chart) (N17_2Raw.E32 ε m)) (hΦ hEm) hG₁m hG₂m hG₁0 hG₂0
    (fun c hc c' hc' h => passes_glue hF (hG₁p c hc) (hG₂p c' hc') hE hT h0 h1 hC hz0 hz1 fun i hi => h ⟨i, hi⟩) hcp
  obtain ⟨π, ⟨h3, h4⟩, h5⟩ := hglue
  refine ⟨π.map fun x => (mapK C.chart ((turn true x.1).map (smH.trans T)), mapK C.chart (x.2.map T)), ⟨?_, ?_⟩, ?_⟩
  · rw [← h3, Measure.map_map measurable_fst hΦ,
      Measure.map_map z1 measurable_fst]
    rfl
  · rw [← h4, Measure.map_map measurable_snd hΦ,
      Measure.map_map z2 measurable_snd]
    rfl
  · rw [Measure.map_apply hΦ hEm.compl]
    exact h5

end IGBlueprint.Lib.N17_3Fin
