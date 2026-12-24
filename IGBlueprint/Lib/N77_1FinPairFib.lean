import IGBlueprint.Lib.N77_1FinPairGeo
import IGBlueprint.Lib.N77_1FinPairMea
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N29_8FinCnd

/-!
# Node 77.1, one parameter: one fibre

`comp_of`: if the law of the second ray and of the field over the ray `e` is as in 29.8, then the law of the second curve over the
curve of `e` is as in `pairComponents'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_8Geo (Pair)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {s : Seed} {θ φ : ℝ} {e : PlaneRay} {p : PairParameters}

/-- **One fibre.** -/
theorem comp_of (hk : 0 < p.q) (hq : s.q = p.q) (hw : coneWord s ((φ-θ)*s.σ) = p.word) (he : Fine e)
    {J : Measure (Ray × PlaneField)} [IsProbabilityMeasure J] (hJ : StdAe J) {C : Ray × PlaneField → Curve} (hC : Measurable C)
    (hr : ∀ᵐ y ∂J, ∃ e₂ : PlaneRay, y.1 = e₂.sequence ∧ Pair s θ φ e e₂ ∧ C y = e₂.path)
    (hL : LensGraphs s θ φ e.sequence J) : pairComponents' p e.path (J.map C) := by
  have hprob : IsProbabilityMeasure (J.map C) := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 inferInstance
  obtain ⟨y₀,e₀,-,hP₀,-⟩ := hr.exists
  obtain ⟨n,hn⟩ := part_eq he s θ
  have la := lifts_ray he s θ
  -- the order of a sample
  have hord : ∀ e₂ : PlaneRay, Pair s θ φ e e₂ → ∃ b, orderedLifts (heldLift' e.path) b (e.path,e₂.path) := fun e₂ hP => by
    obtain ⟨hH,m,o,hm⟩ := held_spec la
    have lb := lifts_ray hP.new s φ
    refine ⟨(sheets s φ e₂.sequence 0).translate m,ordered_of_core hH (trans_lifts lb m) ?_⟩
    rw [hm,sheet_zero he s θ]
    show Core _ (deck m ∘ (sheets s φ e₂.sequence 0).pos)
    rw [sheet_zero hP.new s φ]
    exact ((pair_core hP).trans m).time o (OrderIso.refl ℝ)
  -- the based lens
  have hb : ∀ l : Lens, l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) ∧ l.scaled →
      ∃ l' : Lens, (l'.based s θ e.sequence ∧ l'.scaled) ∧ points l'.dom = deck (-n) '' points l.dom ∧
        (fun y : Ray × PlaneField => (l'.transit s φ y.1,l'.field s φ y.2).1) =ᵐ[J]
          fun y => l.traversal (relativeLift (heldLift' e.path) (C y)).packedLine := fun l hl => by
    obtain ⟨h1,h2⟩ := hn l hl.1
    obtain ⟨m,hm⟩ := exists_based he s θ hP₀.part h1
    refine ⟨turnBy (N36_2Fin.dl l (-n)) m,⟨hm,N36_2Fin.scaled_dl.2 hl.2⟩,rfl,?_⟩
    filter_upwards [hr] with y ⟨e₂,h3,h4,h5⟩
    show (N36_2Fin.dl l (-n)).transit s φ y.1 = _
    rw [h3,h2 φ e₂ h4,h5]
  obtain ⟨b₀,hb₀⟩ := hord e₀ hP₀
  obtain ⟨g1,-,g3⟩ := hL
  rw [hq,hw] at g1
  have hfst : (paired p.q p.word).map Prod.fst = chordal p.q p.word := N15_6.paired_fst hk (N3_2.ordered_adj _ _)
  have law : ∀ l : Lens, l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) ∧ l.scaled →
      HasLawOn J (fun y => l.traversal (relativeLift (heldLift' e.path) (C y)).packedLine) (chordal p.q p.word) := fun l hl => by
    obtain ⟨l',h1,-,h3⟩ := hb l hl
    obtain ⟨h4,h5⟩ := g1 l' h1
    refine ⟨(measurable_fst.comp_aemeasurable h4).congr h3,?_⟩
    rw [←Measure.map_congr h3,←hfst,←h5,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h4]
    rfl
  refine ⟨(clauses hb₀).1,fun l hl => ?_,fun m l hl hi => ?_,?_⟩
  · exact law_of_comp hJ hC.aemeasurable (g := fun B => l.traversal (relativeLift (heldLift' e.path) B).packedLine) (law l hl)
  · refine indep_of_comp hJ hC.aemeasurable (g := fun i B => (l i).traversal (relativeLift (heldLift' e.path) B).packedLine)
      (fun i => (law (l i) (hl i)).1) ?_
    choose l' h1 h2 h3 using fun i => hb (l i) (hl i)
    have h4 := g3 m l' h1 fun i j hij => hi (TopologicalSpace.Opens.ext (by
      have h5 : points (l' i).dom = points (l' j).dom := congrArg points hij
      rw [h2,h2] at h5
      exact (N36_2Fin.dH (-n)).injective.image_injective h5))
    exact (h4.comp (fun _ => Prod.fst) fun _ => measurable_fst).congr h3
  · refine N26_1Fin.ae_push hJ hC.aemeasurable (q := fun B => let b := relativeLift (heldLift' e.path) B
      orderedLifts (heldLift' e.path) b (e.path,B) ∧ (∀ l ∈ {l : Lens | l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) ∧ l.scaled}, l.crosses b.packedLine) ∧
      ∀ l j, l ∈ {l : Lens | l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) ∧ l.scaled} →
        j ∈ {l : Lens | l.incident (heldLift' e.path) ((heldLift' e.path).translate 1) ∧ l.scaled} →
        (heldLift' e.path).packedLine.precedes l.exit j.entry → b.packedLine.precedes l.exit j.entry) ?_
    filter_upwards [hr] with y ⟨e₂,_,h4,h5⟩
    rw [h5]
    obtain ⟨b,hb'⟩ := hord e₂ h4
    obtain ⟨-,k1,k2,k3⟩ := clauses hb'
    exact ⟨k1,fun l hl => k2 l hl.1,fun l j hl hj => k3 l j hl.1 hj.1⟩

end IGBlueprint.Lib.N77_1Fin
