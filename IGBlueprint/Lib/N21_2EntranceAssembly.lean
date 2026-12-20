import IGBlueprint.Lib.N21_2SequenceMarginal

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

def entrancePlaneAnchor : PlaneTest := asTest ⊤ entranceAnchor

theorem mass_entrancePlaneAnchor : mass entrancePlaneAnchor=1 := by
  unfold entrancePlaneAnchor
  rw [mass_asTest le_top,mass_entranceAnchor]

theorem entrancePlaneAnchor_eq (n : ℕ) : asTest ⊤ (entranceAnchorAt n)=entrancePlaneAnchor := by
  ext z
  rw [asTest_apply_of_le le_top,entrancePlaneAnchor,entranceAnchorAt,
    asTest_apply_of_le (entranceWindow_mono (Nat.zero_le n)),asTest_apply_of_le le_top]

/-- The anchored reference whole-plane field restricts to each
anchored exterior marginal using the very same physical test. -/
theorem entrance_reference_restrict (p : Seed) (hp : p.good) (n : ℕ) (g : WPField p.r) :
    restrictField (entranceWindow n) (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor g)=
      anchorLift (seed_r_pos hp) (mass_entranceAnchorAt n) (g.part (entranceWindow n)) := by
  obtain ⟨h,rfl⟩ := Quot.exists_rep g
  change restrictField (entranceWindow n) (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor (reduceField p.r h))=
    anchorLift (seed_r_pos hp) (mass_entranceAnchorAt n) ((reduceField p.r h).part (entranceWindow n))
  rw [anchorLift_reduce (seed_r_pos hp) mass_entrancePlaneAnchor,
    part_reduce (seed_r_pos hp) le_top mass_entrancePlaneAnchor,
    anchorLift_reduce (seed_r_pos hp) (mass_entranceAnchorAt n),← entrancePlaneAnchor_eq n,
    anchorField_restrict le_top]

/-- A full whole-plane field with the correct marginal and an entire
compatible family of its absolute disk cuts can be realized together. -/
theorem exists_entrance_assembly (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L) :
    ∃ Q : Measure (EntranceSequence×PlaneField),IsProbabilityMeasure Q ∧
      Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor) ∧
      (∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw) ∧
      (∀ n,Given (Q.map (sequenceCut n ∘ Prod.fst)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
        (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2)) ∧
      (∀ᵐ x∂Q,∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) ∧
      (∀ᵐ x∂Q,∀ n,restrictField (entranceWindow n) x.2=sequenceField p n x.1) := by
  obtain ⟨P,hP,hQ,hG,hTrans⟩ := exists_entrance_cut_sequence p hp hL
  letI := hP
  obtain ⟨F,hF,hEq,hCompat⟩ := exists_sequence_field_read p hp hQ hTrans
  have hMarg := sequence_field_wp_marginals p hp hL hQ hG hF hEq hCompat
  let A := anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor
  let ν := (wpField p.r).map A
  have hA : Measurable A := measurable_anchorLift _ _
  letI : IsProbabilityMeasure (wpField p.r) := (wpField_isWP p hp).1
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hLaw (n : ℕ) : P.map (fun x=>F x n)=ν.map (restrictField (entranceWindow n)) := by
    rw [hMarg n,Measure.map_map (N2_3R.measurable_restrictField le_top) hA]
    congr 1
    funext g
    exact (entrance_reference_restrict p hp n g).symm
  obtain ⟨Q,hQp,hQf,hQs,hFq⟩ := lift_entrance_field (ν:=ν) hF hCompat hLaw
  have hMap (n : ℕ) : Q.map (sequenceCut n ∘ Prod.fst)=P.map (sequenceCut n) := by
    rw [← Measure.map_map (measurable_sequenceCut n) measurable_fst,hQf]
  have hTrans' := ae_of_ae_map measurable_fst.aemeasurable (hQf.symm ▸ hTrans)
  have hEq' := ae_of_ae_map measurable_fst.aemeasurable (hQf.symm ▸ hEq)
  refine ⟨Q,hQp,hQs,fun n=>by rw [hMap n];exact hQ n,fun n=>by rw [hMap n];exact hG n,hTrans',?_⟩
  filter_upwards [hFq,hEq'] with x hx hy
  intro n
  exact (hx n).trans (hy n)

end IGBlueprint.Lib.N21_2
