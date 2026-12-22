import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N26_3_PlanePaths
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1MarkedRecord

/-! 26.3: the marked record at a fixed time is a reading of the plane exit paths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem plane_read {p : Seed} (hp : p.good) (t : ℝ) :
    let Z := fun x : PlanePair p => fun n => x.1.exitPath (exhauster ⊤ n)
    Recovers (entrance p) Z (fun x => x.1.record p.ρ t) := by
  intro Z
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  haveI := hE.2.1.1
  have hr := N21_2.seed_r_pos hp
  have hadm : ∀ᵐ x ∂entrance p, x.1.admissible := hE.2.1.2.2.1
  have hcan : ∀ᵐ x ∂entrance p, x.1.canonical := hE.2.2.1
  have hc : ∀ᵐ x ∂entrance p, x.1 ∈ N20_0.planeCont :=
    hadm.mono fun x hx => N21_3.admissible_cont hx
  let enc : PlanePair p → N21_2.PlaneCode × PlaneField := fun x => (N21_2.encodePlane x.1, x.2.rep)
  let dec : N21_2.PlaneCode × PlaneField → PlanePair p :=
    fun z => (N21_2.decodePlane z.1, reduceField p.r z.2)
  have henc : Measurable enc := (N21_2.measurable_encodePlane.comp measurable_fst).prodMk
    ((N21_2.measurable_rep hr).comp measurable_snd)
  have hdec : Measurable dec := (N21_2.measurable_decodePlane.comp measurable_fst).prodMk
    ((N21_2.measurable_reduce p.r).comp measurable_snd)
  let P : Measure (N21_2.PlaneCode × PlaneField) := (entrance p).map enc
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hPdec : P.map dec = entrance p := by
    rw [Measure.map_map hdec henc]
    have hid : dec ∘ enc =ᵐ[entrance p] id := hc.mono fun x hx =>
      Prod.ext (N21_2.decodePlane_encode hx) (N21_2.reduce_rep hr x.2)
    rw [Measure.map_congr hid, Measure.map_id]
  let A : N21_2.PlaneCode × PlaneField → (ℕ → Curve) := fun z n => N22_1.prefixRead
    ((N20_0.planeContinuous (N21_2.decodePlane z.1)).exitTime (exhauster ⊤ n),
      N21_2.decodePlane z.1)
  let X : N21_2.PlaneCode × PlaneField → N21_2.PlaneCode :=
    fun z => N21_2.encodePlane ((N21_2.decodePlane z.1).noLift t)
  have hD : Measurable fun z : N21_2.PlaneCode × PlaneField => N21_2.decodePlane z.1 :=
    N21_2.measurable_decodePlane.comp measurable_fst
  have hA : Measurable A := measurable_pi_iff.2 fun n =>
    N22_1.measurable_prefixRead.comp
      (((N22_1.measurable_exitTime_version (exhauster ⊤ n)).comp hD).prodMk hD)
  have hX : Measurable X := N21_2.measurable_encodePlane.comp
    (N22_1.measurable_noLift_cont hD (fun z => N21_2.decodePlane_cont z.1) measurable_const)
  have hPcan : ∀ᵐ z ∂P, z ∈ {z : N21_2.PlaneCode × PlaneField | (N21_2.decodePlane z.1).canonical} := by
    have h := hcan
    rw [← hPdec] at h
    exact ae_of_ae_map hdec.aemeasurable h
  have hver : ∀ z : N21_2.PlaneCode × PlaneField,
      N20_0.planeContinuous (N21_2.decodePlane z.1) = N21_2.decodePlane z.1 :=
    fun z => if_pos (N21_2.decodePlane_cont z.1)
  have hUnique : ∀ z₁ ∈ {z : N21_2.PlaneCode × PlaneField | (N21_2.decodePlane z.1).canonical},
      ∀ z₂ ∈ {z : N21_2.PlaneCode × PlaneField | (N21_2.decodePlane z.1).canonical},
      A z₁ = A z₂ → X z₁ = X z₂ := by
    intro z₁ hz₁ z₂ hz₂ hAeq
    have hc₁ := N21_2.decodePlane_cont z₁.1
    have hc₂ := N21_2.decodePlane_cont z₂.1
    have hg₁ : (N21_2.decodePlane z₁.1).generated := fun T => (hz₁.2 T).1
    have hg₂ : (N21_2.decodePlane z₂.1).generated := fun T => (hz₂.2 T).1
    obtain ⟨n, hn⟩ := plane_level t
    have h1 := hn _ hg₁ hc₁.1.2
    have h2 := hn _ hg₂ hc₂.1.2
    have hpre := congrFun hAeq n
    dsimp only [A] at hpre
    rw [hver, hver, N22_1.prefixRead_eq (N22_1.prefixRegular_of_cont hc₁ (hg₁ 0).1),
      N22_1.prefixRead_eq (N22_1.prefixRegular_of_cont hc₂ (hg₂ 0).1)] at hpre
    obtain ⟨-, hnl⟩ := N26_1.prefixTo_inj_noLift hc₁ hc₂ (hg₁ _) (hg₂ _)
      (hz₁.2 _).2 (hz₂.2 _).2 hpre
    have e₁ := plane_prefix hc₁ hg₁ t n h1
    have e₂ := plane_prefix hc₂ hg₂ t n h2
    dsimp only [X]
    rw [← e₁, ← e₂, hnl]
  letI : StandardBorelSpace (N21_2.PlaneCode × PlaneField) := StandardBorelSpace.prod
  letI : Nonempty (N21_2.PlaneCode × PlaneField) := ⟨(default, 0)⟩
  letI : Nonempty N21_2.PlaneCode := ⟨default⟩
  haveI : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  obtain ⟨-, g, hgm, hg⟩ := N22_1.recovers_of_conull_fiber_unique hA hX hPcan hUnique
  have hZ : Z =ᵐ[entrance p] A ∘ enc := by
    filter_upwards [hc, hadm] with x hcx hax
    funext n
    have h0 : Tendsto x.1.η atBot (𝓝 0) := (hax.2 0).1.1
    show x.1.prefixTo (x.1.exitTime (exhauster ⊤ n)) = N22_1.prefixRead
      ((N20_0.planeContinuous (N21_2.decodePlane (N21_2.encodePlane x.1))).exitTime
        (exhauster ⊤ n), N21_2.decodePlane (N21_2.encodePlane x.1))
    rw [N21_2.decodePlane_encode hcx, N21_3.planeContinuous_eq_of_admissible hax,
      N22_1.prefixRead_eq (N22_1.prefixRegular_of_cont hcx h0)]
  refine ⟨(hA.comp henc).aemeasurable.congr hZ.symm,
    fun c => (N21_2.decodePlane (g c)).record p.ρ t,
    N20_0.measurable_record_of_cont (N21_2.measurable_decodePlane.comp hgm)
      (fun _ => N21_2.decodePlane_cont _) measurable_const p.ρ, ?_⟩
  have hgJ : ∀ᵐ x ∂entrance p, g (A (enc x)) = X (enc x) :=
    ae_of_ae_map henc.aemeasurable hg
  filter_upwards [hc, hZ, hgJ] with x hcx hZx hgx
  show (N21_2.decodePlane (g (Z x))).record p.ρ t = x.1.record p.ρ t
  rw [show Z x = A (enc x) from hZx, hgx]
  dsimp only [X, enc]
  rw [N21_2.decodePlane_encode hcx, N21_2.decodePlane_encode (N22_1.noLift_cont hcx t),
    N26_1.noLift_eq_absolute_addIndex]
  exact (N22_1.liftRay_record p _ _ t).trans (N22_1.absolute_record _ _ _)

end IGBlueprint.Lib.N26_3
