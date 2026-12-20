import IGBlueprint.Lib.N21_2SequenceFieldRead

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Every physical restriction in the compatible cut sequence has
the whole-plane GFF marginal. -/
theorem sequence_field_wp_marginals (p : Seed) (hp : p.good)
    {P : Measure EntranceSequence} [IsProbabilityMeasure P]
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hQ : ∀ n,(P.map (sequenceCut n)).map Prod.fst=p.rayLaw)
    (hG : ∀ n,Given (P.map (sequenceCut n)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
        (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2))
    {F : EntranceSequence→∀ n,Fld (entranceWindow n)} (hF : Measurable F)
    (hEq : ∀ᵐ x∂P,∀ n,F x n=sequenceField p n x)
    (hComp : ∀ᵐ x∂P,∀ n,restrictField (entranceWindow n) (F x (n+1))=F x n) :
    ∀ n,P.map (fun x=>F x n)=
      (wpField p.r).map (fun g=>anchorLift (seed_r_pos hp) (mass_entranceAnchorAt n) (g.part (entranceWindow n))) := by
  intro n
  have hr := seed_r_pos hp
  let A := anchorLift hr (mass_entranceAnchorAt n)
  let Q (m : ℕ) := P.map (sequenceCut (m+n))
  let ν := P.map (fun x=>reduceField p.r (F x n))
  have hred : Measurable (reduceField (U:=entranceWindow n) p.r) := fun _ h=>h
  have hF_n : Measurable (fun x=>F x n) := (measurable_pi_apply n).comp hF
  haveI (m : ℕ) : IsProbabilityMeasure (Q m) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sequenceCut _).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hred.comp hF_n).aemeasurable).2 inferInstance
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hgen (m : ℕ) : ∀ᵐ x∂P,(sequenceCut m x).1.generated := by
    have h := ae_of_ae_map measurable_fst.aemeasurable ((hQ m).symm ▸ hPL.2.1)
    exact ae_of_ae_map (measurable_sequenceCut m).aemeasurable (h.mono fun _ h=>h.1)
  have hLaw (m : ℕ) : (Q m).map (fun x=>reduceField p.r (physicalAt p (-((m+n):ℝ)) (entranceWindow n) x))=ν := by
    have hV (e : PlaneRay) (he : e.generated) : points (entranceWindow n)⊆e.exterior (-((m+n):ℝ)) := by
      intro z hz
      simpa [Nat.cast_add] using entranceWindow_subset_exterior he (m+n) (entranceWindow_mono (Nat.le_add_left n m) hz)
    have hM := hred.comp_aemeasurable (aemeasurable_exterior_pull hp (hQ (m+n)) (-((m+n):ℝ)) (entranceWindow n) hV)
    change (P.map (sequenceCut (m+n))).map (reduceField p.r ∘ fun x=>pullAdd (entranceWindow n) (x.1.jCoord (-((m+n):ℝ))) (x.1.chartTerm p (-((m+n):ℝ))) x.2)=ν
    rw [AEMeasurable.map_map_of_aemeasurable hM (measurable_sequenceCut _).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hEq,hComp,hgen (m+n)] with x hx hc hg
    have hnm : n ≤ m+n := Nat.le_add_left _ _
    have he : restrictField (entranceWindow n) (F x (m+n))=F x n := entrance_sequence_restrict hc n (m+n) hnm
    change reduceField p.r (physicalAt p (-((m+n):ℝ)) (entranceWindow n) (sequenceCut (m+n) x))=reduceField p.r (F x n)
    rw [← he,hx (m+n)]
    unfold sequenceField
    rw [restrict_anchor_entrance_le p hp hnm]
    have hV' := entranceWindow_subset_exterior hg (m+n)
    rw [physicalAt_restrict (entranceWindow_mono hnm) hg hV']
    rw [← anchorLift_reduce hr (mass_entranceAnchorAt n),reduce_anchorLift hr (mass_entranceAnchorAt n)]
    simp only [Nat.cast_add]
  have hν := entrance_window_marginal p hp n hL Q (fun m=>hQ (m+n)) (fun m=>by simpa only [Nat.cast_add] using hG (m+n)) ν hLaw
  have h := congrArg (fun μ : Measure (ModField (entranceWindow n) p.r)=>μ.map A) hν
  have hA : Measurable A := measurable_anchorLift hr (mass_entranceAnchorAt n)
  have hPart : Measurable (fun x : WPField p.r=>x.part (entranceWindow n)) :=
    hred.comp ((N2_3R.measurable_restrictField le_top).comp
      (measurable_rep_window hr (mass_asTest (U:=⊤) le_top entranceAnchor ▸ mass_entranceAnchor)))
  change (P.map (fun x=>reduceField p.r (F x n))).map A=((wpField p.r).map (fun x=>x.part (entranceWindow n))).map A at h
  have hEqA : A ∘ (fun x=>reduceField p.r (F x n))=ᵐ[P] (fun x=>F x n) := by
    filter_upwards [hEq] with x hx
    change A (reduceField p.r (F x n))=F x n
    dsimp [A]
    rw [hx,anchorLift_reduce hr (mass_entranceAnchorAt n)]
    unfold sequenceField
    apply anchorField_unique hr (mass_entranceAnchorAt n)
    · exact (fieldCongr_equivalence_window p.r).symm ⟨_,rfl⟩
    · exact anchorField_mem hr (mass_entranceAnchorAt n) _
    · exact anchorField_mem hr (mass_entranceAnchorAt n) _
  have hfm : Measurable (fun x=>reduceField p.r (F x n)) := hred.comp hF_n
  rw [Measure.map_map hA hfm,Measure.map_map hA hPart,Measure.map_congr hEqA] at h
  exact h

end IGBlueprint.Lib.N21_2
