import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N27_1ExitPassive

/-! Node 27.3: **the frozen proper exit law is a candidate law** (`CandidateRep`). The construction of
`N22_1.exists_proper_exit_full_witness` gives a law with `ExitPrescription` whose ray marginal is
absolutely continuous with respect to the lifted entrance rays; uniqueness (22.1) identifies it with
`exitJoint`, and disintegration over the ray gives the candidate form. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N27_1

/-- Composition-product over a pushed-forward source. -/
theorem compProd_map_left {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] {a : X → Y} (ha : Measurable a)
    (κ : Kernel Y Z) [IsMarkovKernel κ] [SFinite (μ.map a)] :
    (μ.map a) ⊗ₘ κ = (μ ⊗ₘ κ.comap a ha).map (Prod.map a id) := by
  have hm : Measurable (Prod.map a (id : Z → Z)) := ha.prodMap measurable_id
  ext B hB
  rw [Measure.map_apply hm hB, Measure.compProd_apply hB, Measure.compProd_apply (hm hB),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) ha]
  rfl

theorem candidateRep_exit {p : Seed} (hp : p.good) {U V : Window}
    {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ExitPassive.CandidateRep p m V U := by
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, hLaw, hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  let A := N21_2.EntranceSample × ℤ
  letI : StandardBorelSpace A := StandardBorelSpace.prod
  let T : Measure A := Q.prod Measure.count
  let S := ENNReal.ofReal p.r • T
  let e (x : A) := (absoluteSampler p F x).1
  let r (x : A) := (e x).exitRay V
  have he : Measurable e := measurable_fst.comp (measurable_absoluteSampler p hF)
  have hc (x : A) : e x ∈ planeCont := liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hrc (x : A) : r x ∈ planeCont :=
    ⟨⟨(hc x).1.1.comp (continuous_const.min continuous_id),
      (hc x).1.2.comp (continuous_const.min continuous_id)⟩,
      (hc x).2.comp (continuous_const.min continuous_id)⟩
  have hr : Measurable r := by
    have hm := (measurable_exitRay_version V).comp he
    convert hm using 1
    funext x
    simp [r, planeContinuous, hc x]
  let I (x : A) := (r x, (absoluteSampler p F x).2)
  have hI : Measurable I := hr.prodMk (measurable_snd.comp (measurable_absoluteSampler p hF))
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  obtain ⟨J, hJ, hAC, _⟩ := forward_absolute_exit_graph_ac hh hU hV G hLaw hMarg
  have hExit : exitJoint p m V U = J :=
    N23_1.exitJoint_eq_of_unique (local_exit_unique p hp hU hV) hJ
  have hSray : (S.map I).map Prod.fst = S.map r := Measure.map_map measurable_fst hI
  have hACr : J.map Prod.fst ≪ S.map r := hSray ▸ hAC
  haveI : IsProbabilityMeasure J := hJ.1.1
  let B := PlaneCode × Fld U
  letI : StandardBorelSpace B := StandardBorelSpace.prod
  let E (z : ExitPair U) : B := (encodePlane z.1, z.2)
  let D (z : B) : ExitPair U := (decodePlane z.1, z.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let Jc := J.map E
  haveI : IsProbabilityMeasure Jc :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  haveI : Nonempty (Fld U) := by
    obtain ⟨z⟩ : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
    exact ⟨z.2⟩
  have hJD : Jc.map D = J := by
    rw [Measure.map_map hD hE]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [exit_continuous hJ] with x hx
    exact Prod.ext (decodePlane_encode hx) rfl
  let a := encodePlane ∘ r
  have ha : Measurable a := measurable_encodePlane.comp hr
  have hJR : Jc.fst = (J.map Prod.fst).map encodePlane := by
    rw [Measure.fst, Measure.map_map measurable_fst hE,
      Measure.map_map measurable_encodePlane measurable_fst]
    rfl
  have hA : Jc.fst ≪ S.toFinite.map a := by
    rw [hJR, show S.toFinite.map a = (S.toFinite.map r).map encodePlane from
      (Measure.map_map measurable_encodePlane hr).symm]
    exact ((hACr.trans ((absolutelyContinuous_toFinite S).map hr)).map measurable_encodePlane)
  haveI : IsProbabilityMeasure Jc.fst := by
    rw [Measure.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨hL, hLmap, hLAC⟩ := tilt_to_observation ha hA
  let L := S.toFinite.withDensity (Jc.fst.rnDeriv (S.toFinite.map a) ∘ a)
  letI : IsProbabilityMeasure L := hL
  have hLmap' : L.map a = Jc.fst := hLmap
  have hJoinRay : Q.map (fun x => (entranceJoin p x).1) = p.rayLaw := by
    change Q.map (Prod.fst ∘ entranceJoin p) = _
    rw [← Measure.map_map measurable_fst (measurable_entranceJoin p), hJoin]
    exact (Classical.epsilon_spec (n21_2 p hp).2 : IsEntrance p (entrance p)).1.1
  have hLQ : L ≪ Q.prod (Measure.count : Measure ℤ) :=
    hLAC.trans ((toFinite_absolutelyContinuous S).trans Measure.smul_absolutelyContinuous)
  let κ : Kernel A (Fld U) := Jc.condKernel.comap a ha
  refine ⟨Q, hQ, L, hL, κ, inferInstance, hJoinRay, hLQ, ?_⟩
  have h1 : (L ⊗ₘ κ).map (Prod.map a id) = Jc := by
    haveI : SFinite (L.map a) := by rw [hLmap']; infer_instance
    rw [← compProd_map_left L ha Jc.condKernel, hLmap']
    exact Jc.disintegrate Jc.condKernel
  have h2 : D ∘ Prod.map a id = ExitPassive.candMap p V U := by
    funext x
    exact Prod.ext (decodePlane_encode (hrc x.1)) rfl
  rw [hExit, ← hJD, ← h1, Measure.map_map hD (ha.prodMap measurable_id), h2]

end IGBlueprint.Lib.N27_3
