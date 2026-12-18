import IGBlueprint.Lib.N29_1MoveField
import IGBlueprint.Lib.N28_3ReplicaIndep

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

set_option maxHeartbeats 800000 in
/-- The background law of the whole-plane height quotient is the law of its
canonical representative. -/
theorem plane_background_law {p : Seed} (hp : p.good) :
    (Background.plane p.r).law = (wpField p.r).map ModField.rep := by
  classical
  have hr := N21_2.seed_r_pos hp
  unfold Background.law
  change (if (⊤ : Window) = ⊤ then (Gauge.turns p.r).planeLaw ⊤ else
    gffLaw ⊤ (fun _ => 0)) = (wpField p.r).map ModField.rep
  rw [if_pos rfl]
  unfold Gauge.planeLaw
  change (wpField p.r).map (fun y => (Gauge.turns p.r).localize ⊤ y.rep) = _
  unfold Gauge.localize Gauge.pin
  change (wpField p.r).map (fun y => (reduceField p.r (restrictField ⊤ y.rep)).rep) = _
  apply congrArg (fun f : WPField p.r → PlaneField => (wpField p.r).map f)
  funext y
  have he : restrictField ⊤ y.rep = y.rep := by
    refine N21_2.field_ext fun φ => ?_
    rw [N25_2.restrictField_eq le_rfl,InteractingSLE.GFF.restrictDist_apply]
    have hφ : InteractingSLE.GFF.testIncl ⊤ ⊤ φ = φ := by
      ext z
      exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
    rw [hφ]
  rw [he,N21_2.reduce_rep hr]

/-- Given simultaneous real bank alignment on the actual entrance law,
the literal pair of conditional replicas produces the equal-angle
RayFamily needed for the local contact theorem. -/
theorem exists_replica_family {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _))
    (hAlign : ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep) :
    ∃ S : PlanePair p → Ray, Measurable S ∧
      (∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence) ∧
      RayFamily (.plane p.r) p (replicaLaw p Q) (fun _ : Fin 2 => 0) (fun _ => 0)
        (fun z => z.1.rep) (replicaSequences S) := by
  haveI := N24_5.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.map_snd_entrance hp]; infer_instance
  haveI : IsProbabilityMeasure (replicaLaw p Q) := inferInstanceAs (IsProbabilityMeasure (wpField p.r ⊗ₘ (Q ×ₖ Q)))
  have hr := N21_2.seed_r_pos hp
  have hreg : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => e.generated ∧ Continuous e.X) measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => ⟨he.1,he.2.1⟩
  have hH : Measurable (fun x : PlanePair p => x.2.rep) := (N21_2.measurable_rep hr).comp measurable_snd
  obtain ⟨S,hS,hsel⟩ := IGBlueprint.Lib.N29_2.exists_measurable_alignedSequence hp Prod.fst
    (fun x : PlanePair p => x.2.rep) measurable_fst hH hreg
  have hs : ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence := by
    filter_upwards [hsel,hAlign] with x hx ⟨j,hj⟩
    exact ⟨j,hj,hx j hj⟩
  refine ⟨S,hS,hs,?_⟩
  let P := replicaLaw p Q
  let h := fun z : ReplicaSpace p => z.1.rep
  let γ := replicaSequences S
  have hh : Measurable h := (N21_2.measurable_rep hr).comp measurable_fst
  have hγ : Measurable γ := measurable_replicaSequences hS
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl,rfl,hr⟩,?_,fun _ => rfl⟩
    change IsConnected (points (⊤ : Window))
    rw [points_top]
    exact isConnected_univ
  have hlaw : HasLawOn P h (Background.plane p.r).law := by
    refine ⟨hh.aemeasurable,?_⟩
    rw [plane_background_law hp]
    change P.map (ModField.rep ∘ Prod.fst) = _
    rw [← Measure.map_map (N21_2.measurable_rep hr) measurable_fst,replicaLaw_field hp Q]
  refine ⟨hfits,inferInstance,hlaw,?_,independentOver_replicaSequences hp Q S hS⟩
  obtain ⟨hl,hR⟩ := replicaLaw_pair hp Q hQ
  have hSample (i : Fin 2) (E : ReplicaSpace p → PlaneRay) (hE : Measurable E)
      (hPair : P.map (fun z => (E z,z.1)) = entrance p)
      (hEq : ∀ z, γ z i = S (E z,z.1)) :
      RaySample (.plane p.r) p P 0 0 h (fun z => γ z i) := by
    refine ⟨by change (0 : ℂ) ∈ points (⊤ : Window); rw [points_top]; exact mem_univ _,
      ((measurable_pi_apply i).comp hγ).aemeasurable,?_⟩
    simp only [show (Background.plane p.r).U = ⊤ from rfl,ite_true,zero_mul]
    change ∃ e : ReplicaSpace p → PlaneRay,
      HasLawOn P (fun z => (e z,reduceField p.r (moveField (U := ⊤) ⊤ 0 0 (h z)))) (entrance p) ∧
      ∀ᵐ z ∂P, ∃ j : ℤ, ((e z).addIndex j).aligned p (moveField (U := ⊤) ⊤ 0 0 (h z)) ∧
        γ z i = ((e z).addIndex j).sequence
    simp only [moveField_plane_zero,N25_2Pin.shift_zero]
    have hreduce (z : ReplicaSpace p) : reduceField p.r (h z) = z.1 := N21_2.reduce_rep hr _
    simp_rw [hreduce]
    have hae : ∀ᵐ z ∂P, ∃ j : ℤ, ((E z).addIndex j).aligned p (h z) ∧ S (E z,z.1) = ((E z).addIndex j).sequence := by
      refine ae_of_ae_map (f := fun z => (E z,z.1)) (p := fun x : PlanePair p =>
        ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence)
          (hE.prodMk measurable_fst).aemeasurable ?_
      rwa [hPair]
    refine ⟨E,⟨(hE.prodMk measurable_fst).aemeasurable,hPair⟩,?_⟩
    filter_upwards [hae] with z ⟨j,hj,he⟩
    exact ⟨j,hj,(hEq z).trans he⟩
  intro i
  fin_cases i
  · exact hSample 0 (fun z => z.2.1) (measurable_fst.comp measurable_snd) hl (fun _ => rfl)
  · exact hSample 1 (fun z => z.2.2) (measurable_snd.comp measurable_snd) hR (fun _ => rfl)

end IGBlueprint.Lib.N28_3
