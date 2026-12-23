import IGBlueprint.Lib.N42_4FinCrs
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N42_4FinBak
import IGBlueprint.Lib.N43_4FinJrt
import IGBlueprint.Lib.N48_1FinGiv
import IGBlueprint.Lib.N7_4FinN
import IGBlueprint.Lib.N40_4FinBme

/-!
# Node 42.4: the measurable sets and functions of the last steps

`meas_gchord`: the chord of a gap is a Borel function of the field. `off l`: the points of the plane in the lens `l` which are not
on the chord, a Borel set. `aem_pos`: the points of a line are measurable. `given_all`: from the fibres of a conditional law to
the law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed} {u : StrictPlan} {l : Lens}

theorem meas_gchord (hK : 4 < K) : Measurable (gchord K) := by
  have e : (fun c : Curve => c.map exchange) = N1_1.cmap N6_3.iso_exchange :=
    funext fun c => N1_1.map_eq_cmap N6_3.iso_exchange c
  have hm : Measurable fun c : Curve => c.map exchange := by rw [e]; exact N1_1.measurable_cmap _
  exact hm.comp ((N7_4Fin.meas_graph (by linarith) (crit_legal hK).1).comp ((N48_1Fin.meas_in _).comp (meas_shift _)))

/-- The point of the chart at a point of the plane. -/
def pull (l : Lens) (v : ℂ) : Sph := by
  classical exact if pt (pk v) ∈ closure l.room then InverseOn l.chart (closure half) (pt (pk v)) else pt 0

theorem meas_pull (hv : l.valid) : Measurable (pull l) := by
  classical
  have h1 : Measurable fun z : Sph => if z ∈ closure l.room then InverseOn l.chart (closure half) z else pt 0 :=
    ContinuousOn.measurable_piecewise (s := closure l.room) (N29_8Prop.continuousOn_inverse hv) continuousOn_const isClosed_closure.measurableSet
  exact h1.comp (OnePoint.continuous_coe.comp continuous_pk).measurable

/-- The points in the lens which are not on the chord. -/
def off (K : ℝ) (l : Lens) : Set (ℂ × HField) := {z | pull l z.1 ∉ insert (pt 0) (gchord K z.2).trace}

theorem meas_off (hK : 4 < K) (hv : l.valid) : MeasurableSet (off K l) := by
  have h1 : MeasurableSet {z : ℂ × HField | pull l z.1 = pt 0} :=
    ((meas_pull hv).comp measurable_fst) (measurableSet_singleton _)
  have h2 : MeasurableSet {z : ℂ × HField | pull l z.1 ∈ (gchord K z.2).trace} :=
    (((meas_pull hv).comp measurable_fst).prodMk ((meas_gchord hK).comp measurable_snd)) N43_4Fin.measurableSet_mem_trace
  have e : off K l = ({z : ℂ × HField | pull l z.1 = pt 0} ∪ {z : ℂ × HField | pull l z.1 ∈ (gchord K z.2).trace})ᶜ := by
    ext z; simp [off]
  rw [e]; exact (h1.union h2).compl

theorem pull_lift (hv : l.valid) {w : ℂ} (hw : w ∈ H) : pull l (l.liftMap w) = pt w := by
  classical
  obtain ⟨-, h2⟩ := N29_7Fin.lift_open hv hw
  have h3 : pt w ∈ closure half := subset_closure ⟨w, hw, rfl⟩
  have h4 : pt (pk (l.liftMap w)) ∈ closure l.room := h2 ▸ hv.2.2.2.1.mapsTo h3
  unfold pull
  rw [ite_eq_left h4, ← h2]
  exact N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn h3

/-- A point of the half-plane at a point outside `off` is on the chord. -/
theorem on_chord (hv : l.valid) {w : ℂ} (hw : w ∈ H) {g : HField} (h : (l.liftMap w, g) ∉ off K l) : pt w ∈ (gchord K g).trace := by
  have h1 : pull l (l.liftMap w) ∈ insert (pt 0) (gchord K g).trace := not_not.1 h
  rw [pull_lift hv hw] at h1
  rcases h1 with h1 | h1
  · have : w = 0 := OnePoint.coe_injective h1
    rw [this] at hw; exact absurd (show (0 : ℝ) < (0 : ℂ).im from hw) (by simp)
  · exact h1

/-- **The points of a line are measurable.** -/
theorem aem_pos (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) (s : ℝ) :
    AEMeasurable (fun y => (line u p y).pos s) ((wpField p.r).map (sectorField p)) := by
  have hr : 0 < p.r := r_pos hp
  have hF := N40_2Rep.choice_jointDisk (p := p) hp.2.2.1.1
  obtain ⟨E, A, M, hE, hA, hM, h0⟩ := N40_2Rep.run_read hp hF hu
  obtain ⟨f, hf, hg, hfe⟩ := N40_2Rep.exists_goodray (P := wpField p.r) (r := fun x => (run u p x.rep).e) hE (by
    filter_upwards [h0, N40_2Rep.run_good hp hF hu] with x h1 ⟨_, S, j, θ, y, hs, hy⟩
    exact ⟨h1.1, hy.good hs⟩)
  let R : PlaneField → WPField p.r := reduceField p.r
  have hR : Measurable R := N22_1Fin.measurable_reduceField p.r
  let e : PlaneField → PlaneRay := fun h => (f (R h)).addIndex (N40_4Fin.secIdx p h)
  have he : Measurable e := N40_2Rep.meas_index (y := fun (m : ℤ) h => (f (R h)).addIndex m) (N40_4Fin.measurable_secIdx p) fun m =>
    (PlaneTurn.measurable_planeRay_addIndex m).comp (hf.comp hR)
  refine ⟨fun h => N40_4Fin.tl s (e h), (N40_4Fin.measurable_tl s).comp he, ae_sector hp ?_⟩
  filter_upwards [hfe, N40_4Fin.shiftStep K p u hp hu, N40_4Fin.btw_ae h403 hp hu] with x h1 h5 B
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift p x
  have hRx : R (sectorField p x) = x := reduce_sector hp x
  have hrun : run u p (sectorField p x) = N40_4Fin.turned m (run u p x.rep) := by rw [hm, h5 m]
  have hex : e (sectorField p x) = (run u p (sectorField p x)).e := by
    show (f (R (sectorField p x))).addIndex (N40_4Fin.secIdx p (sectorField p x)) = _
    rw [hRx, hrun, hm, N40_4Fin.secIdx_shift hr, ← h1]; rfl
  show (line u p (sectorField p x)).pos s = N40_4Fin.tl s (e (sectorField p x))
  rw [hex, B.pos]
  exact ((Classical.choose_spec (N29_2.exists_measurable_tipLog_at s)).2 _ B.gen (B.ne s)).symm

/-- **From the law to the fibres.** -/
theorem given_fib {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {J : Measure Y} {F : Y → X} {κ : X → Measure Y}
    (h : Given J F id κ) {q : Y → Prop} (hq : ∀ᵐ y ∂J, q y) : ∀ᵐ y ∂J, ∀ᵐ z ∂κ (F y), q z := by
  set N := toMeasurable J {y | ¬ q y} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : J N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hq
  have h1 := h.2.2.2.2 univ N MeasurableSet.univ hNm
  rw [preimage_univ, Measure.restrict_univ] at h1
  have h2 : ∫⁻ y, κ (F y) N ∂J = 0 := by rw [← h1]; simpa using hN0
  have hm : AEMeasurable (fun y => κ (F y) N) J :=
    ((Measure.measurable_coe hNm).comp_aemeasurable h.2.2.1).comp_aemeasurable h.1
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h2] with y hy
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) hy)

/-- **From the fibres to the law.** -/
theorem given_all {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {J : Measure Y} [IsFiniteMeasure J] {F : Y → X} {κ : X → Measure Y} (h : Given J F id κ) {E : Set Y} (hE : NullMeasurableSet E J)
    (h1 : ∀ᵐ y ∂J, ∀ᵐ z ∂κ (F y), z ∈ E) : ∀ᵐ y ∂J, y ∈ E := by
  obtain ⟨M, hM, hME⟩ := hE
  have h2 : ∀ᵐ y ∂J, ∀ᵐ z ∂κ (F y), z ∈ E ↔ z ∈ M := given_fib h (q := fun z => z ∈ E ↔ z ∈ M) (by
    filter_upwards [hME] with y hy
    exact iff_of_eq hy)
  have h3 : ∀ᵐ y ∂J, F y ∈ {x | ∀ᵐ z ∂κ x, z ∈ M} → (F y, id y) ∈ {z : X × Y | z.2 ∈ M} :=
    N8_1Fin.ae_of_given_on h (measurable_snd hM) fun x hx => hx
  filter_upwards [h2, h1, h3, hME] with y a1 a2 a3 a4
  refine (iff_of_eq a4).2 (a3 ?_)
  show ∀ᵐ z ∂κ (F y), z ∈ M
  filter_upwards [a1, a2] with z b1 b2 using b1.1 b2

end IGBlueprint.Lib.N42_4Fin
