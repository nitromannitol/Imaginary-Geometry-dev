import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N27_1RadStop
import IGBlueprint.Lib.N27_1RayStep

/-! Node 27.1 (board draft, igc-c2): **arbitrary path predicates reach the stop-data law.**

The cap step reads the stop-data law `(exitJoint p m V U).map (y ↦ (stopData τ y, y))`.

* `ae_map_pred_coded`: a predicate holding a.s. along a sample on a standard Borel space holds a.s.
  under the image measure. It needs a measurable code into a space with measurable diagonal,
  inverted on a measurable set that carries the sample a.s. The coded form of Lib
  `N21_2.ae_map_pred_standard`; `RayMarginal.ae_map_ray_pred` and Lib `N22_1.ae_exit_source_pred`
  are instances.
* `ae_stopData_pred`: under `ExitPassive.CandidateRep`, for a stop measurable on `Good`, every
  `exitJoint`-a.s. predicate of `(stopData τ y, y)` holds a.s. under the stop-data law. Both rays
  are coded through Lib `N21_2.encodePlane` (exact on continuous rays). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric N22_1

namespace CodedAE

/-- **Arbitrary predicates descend through a coded image.** -/
theorem ae_map_pred_coded {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → X} (hI : AEMeasurable I P) {E : X → Y} (hE : Measurable E)
    {D : Y → X} {G : Set X} (hG : MeasurableSet G) (hDE : ∀ x ∈ G, D (E x) = x)
    (hc : ∀ᵐ ω ∂P, I ω ∈ G) {p : X → Prop} (hp : ∀ᵐ ω ∂P, p (I ω)) : ∀ᵐ x ∂P.map I, p x := by
  let I' := hI.mk I
  have hI' := hI.measurable_mk
  have hAE : ∀ᵐ ω ∂P, p (D (E (I' ω))) := by
    filter_upwards [hp, hc, hI.ae_eq_mk] with ω hω hcω hi
    change I ω = I' ω at hi
    rw [← hi, hDE _ hcω]
    exact hω
  have hA' : ∀ᵐ c ∂P.map (E ∘ I'), p (D c) :=
    ae_map_pred_standard (P := P) (p := p ∘ D) (hE.comp hI') hAE
  rw [← Measure.map_map hE hI', Measure.map_congr hI.ae_eq_mk.symm] at hA'
  have hC := (ae_map_iff hI hG).2 hc
  filter_upwards [ae_of_ae_map hE.aemeasurable hA', hC] with x hx hcx
  change p (D (E x)) at hx
  rwa [hDE x hcx] at hx

/-- The code of the stop data and the exit pair. -/
def sdCode {U : Window} (z : (ℝ × PlaneRay) × ExitPair U) :
    (ℝ × PlaneCode) × (PlaneCode × Fld U) :=
  ((z.1.1, encodePlane z.1.2), (encodePlane z.2.1, z.2.2))

/-- Its decoding. -/
def sdDecode {U : Window} (c : (ℝ × PlaneCode) × (PlaneCode × Fld U)) :
    (ℝ × PlaneRay) × ExitPair U :=
  ((c.1.1, decodePlane c.1.2), (decodePlane c.2.1, c.2.2))

theorem measurable_sdCode {U : Window} : Measurable (sdCode (U := U)) :=
  (measurable_fst.fst.prodMk (measurable_encodePlane.comp measurable_fst.snd)).prodMk
    ((measurable_encodePlane.comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem sdDecode_sdCode {U : Window} {z : (ℝ × PlaneRay) × ExitPair U}
    (h1 : z.1.2 ∈ planeCont) (h2 : z.2.1 ∈ planeCont) : sdDecode (sdCode z) = z := by
  unfold sdDecode sdCode
  rw [decodePlane_encode h1, decodePlane_encode h2]

theorem cont_absolute {a : PlaneRay} (ha : a ∈ planeCont) (t : ℝ) : a.absolute t ∈ planeCont :=
  ⟨⟨ha.1.1.comp (continuous_const.min continuous_id), ha.1.2.comp (continuous_const.min continuous_id)⟩,
    ha.2.comp (continuous_const.min continuous_id)⟩

/-- The stop, read as `0` off `Good`. -/
def τG (τ : PlaneRay → ℝ) (a : PlaneRay) : ℝ := if a ∈ N24_5.Good then τ a else 0

theorem measurable_τG {τ : PlaneRay → ℝ} (hτ : Measurable fun e : N24_5.Good => τ e.1) :
    Measurable (τG τ) := by
  have h : Measurable fun a : PlaneRay => if h : a ∈ N24_5.Good then τ a else 0 :=
    Measurable.dite (s := N24_5.Good) hτ measurable_const N24_5.measurableSet_good
  show Measurable fun a => τG τ a
  unfold τG
  simpa only [dite_eq_ite] using h

/-- A measurable version of the stop data, exact on continuous rays. -/
def sdMeas (τ : PlaneRay → ℝ) {U : Window} (y : ExitPair U) : (ℝ × PlaneRay) × ExitPair U :=
  ((τG τ y.1, (planeContinuous y.1).absolute (τG τ y.1)), y)

theorem measurable_sdMeas {τ : PlaneRay → ℝ} (hτ : Measurable fun e : N24_5.Good => τ e.1)
    {U : Window} : Measurable (sdMeas τ (U := U)) := by
  have hs : Measurable fun y : ExitPair U => τG τ y.1 := (measurable_τG hτ).comp measurable_fst
  exact (hs.prodMk (measurable_absolute_cont (measurable_planeContinuous.comp measurable_fst)
    (fun y => planeContinuous_cont y.1) hs)).prodMk measurable_id

theorem sdMeas_eq {τ : PlaneRay → ℝ} {U : Window} {y : ExitPair U} (hy : y.1 ∈ planeCont) :
    sdMeas τ y = (stopData τ y, id y) := by
  have hg : y.1 ∈ N24_5.Good := ⟨hy.1.1, hy.1.2, hy.2⟩
  have h1 : τG τ y.1 = τ y.1 := if_pos hg
  have h2 : planeContinuous y.1 = y.1 := if_pos hy
  unfold sdMeas
  rw [h1, h2]
  try rfl

/-- **Path predicates of the stop data and exit pair hold a.s. under the stop-data law.** -/
theorem ae_stopData_pred {p : Seed} {m : ℂ → ℝ} {U V : Window}
    (h : ExitPassive.CandidateRep p m V U) {τ : PlaneRay → ℝ}
    (hτ : Measurable fun e : N24_5.Good => τ e.1) {C : (ℝ × PlaneRay) × ExitPair U → Prop}
    (hC : ∀ᵐ y ∂exitJoint p m V U, C (stopData τ y, y)) :
    ∀ᵐ z ∂(exitJoint p m V U).map (fun y => (stopData τ y, id y)), C z := by
  obtain ⟨Q, hQp, P, hPp, κ, hκ, hQ, hP, hJ⟩ := h
  rw [hJ] at hC ⊢
  let R := P ⊗ₘ κ
  let Ω := (N21_2.EntranceSample × ℤ) × Fld U
  haveI : IsProbabilityMeasure R := inferInstance
  have hI := ExitRead.aemeasurable_candMap p V R
  have hC0 (x : Ω) : liftRay (entranceJoin p x.1.1).1 x.1.2 ∈ planeCont :=
    liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hcont : ∀ x : Ω, (ExitPassive.candMap p V U x).1 ∈ planeCont := fun x =>
    cont_absolute (hC0 x) _
  have hsd : ∀ y : ExitPair U, y.1 ∈ planeCont → sdMeas τ y = (stopData τ y, id y) :=
    fun y hy => sdMeas_eq hy
  have hΦ : AEMeasurable (fun y : ExitPair U => (stopData τ y, id y)) (R.map (ExitPassive.candMap p V U)) := by
    refine (measurable_sdMeas hτ).aemeasurable.congr ?_
    have hS : MeasurableSet {y : ExitPair U | y.1 ∈ planeCont} := measurable_fst measurableSet_planeCont
    exact ((ae_map_iff hI hS).2 (ae_of_all _ hcont)).mono fun y hy => hsd y hy
  rw [AEMeasurable.map_map_of_aemeasurable hΦ hI]
  have hG : MeasurableSet {z : (ℝ × PlaneRay) × ExitPair U | z.1.2 ∈ planeCont ∧ z.2.1 ∈ planeCont} :=
    (measurable_snd.comp measurable_fst measurableSet_planeCont).inter
      (measurable_fst.comp measurable_snd measurableSet_planeCont)
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  refine ae_map_pred_coded (hΦ.comp_aemeasurable hI) measurable_sdCode hG
    (fun z hz => sdDecode_sdCode hz.1 hz.2) (ae_of_all _ fun x => ⟨cont_absolute (hcont x) _, hcont x⟩)
    (ae_of_ae_map hI hC)

/-- **Path predicates of the stop data hold a.s. under the stop-data marginal.** -/
theorem ae_stopData_fst {p : Seed} {m : ℂ → ℝ} {U V : Window}
    (h : ExitPassive.CandidateRep p m V U) {τ : PlaneRay → ℝ}
    (hτ : Measurable fun e : N24_5.Good => τ e.1) {C : ℝ × PlaneRay → Prop}
    (hC : ∀ᵐ y ∂exitJoint p m V U, C (stopData τ y)) :
    ∀ᵐ x ∂(exitJoint p m V U).map (stopData τ), C x := by
  obtain ⟨Q, hQp, P, hPp, κ, hκ, hQ, hP, hJ⟩ := h
  rw [hJ] at hC ⊢
  let R := P ⊗ₘ κ
  let Ω := (N21_2.EntranceSample × ℤ) × Fld U
  haveI : IsProbabilityMeasure R := inferInstance
  have hI := ExitRead.aemeasurable_candMap p V R
  have hC0 (x : Ω) : liftRay (entranceJoin p x.1.1).1 x.1.2 ∈ planeCont :=
    liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hcont : ∀ x : Ω, (ExitPassive.candMap p V U x).1 ∈ planeCont := fun x =>
    cont_absolute (hC0 x) _
  have hsd : ∀ y : ExitPair U, y.1 ∈ planeCont → (sdMeas τ y).1 = stopData τ y :=
    fun y hy => by rw [sdMeas_eq hy]
  have hΦ : AEMeasurable (stopData τ) (R.map (ExitPassive.candMap p V U)) := by
    refine (measurable_sdMeas hτ).fst.aemeasurable.congr ?_
    have hS : MeasurableSet {y : ExitPair U | y.1 ∈ planeCont} := measurable_fst measurableSet_planeCont
    exact ((ae_map_iff hI hS).2 (ae_of_all _ hcont)).mono fun y hy => hsd y hy
  rw [AEMeasurable.map_map_of_aemeasurable hΦ hI]
  have hG : MeasurableSet {x : ℝ × PlaneRay | x.2 ∈ planeCont} :=
    measurable_snd measurableSet_planeCont
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  refine ae_map_pred_coded (hΦ.comp_aemeasurable hI)
    (E := fun x : ℝ × PlaneRay => (x.1, encodePlane x.2))
    (measurable_fst.prodMk (measurable_encodePlane.comp measurable_snd))
    (D := fun c : ℝ × PlaneCode => (c.1, decodePlane c.2)) hG
    (fun x hx => by
      show (x.1, decodePlane (encodePlane x.2)) = x
      rw [decodePlane_encode hx])
    (ae_of_all _ fun x => cont_absolute (hcont x) _) (ae_of_ae_map hI hC)

end CodedAE

end IGBlueprint.Lib.N27_1
