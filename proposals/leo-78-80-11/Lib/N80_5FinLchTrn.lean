import IGBlueprint.Lib.N80_5FinLchCrd
import IGBlueprint.Lib.N80_5FinLchFrc
import IGBlueprint.Lib.N80_5FinGltMrk
import IGBlueprint.Lib.N80_5FinGrwVer
import IGBlueprint.Lib.N80_5FinFixTw
import IGBlueprint.Lib.N80_5FinClk

/-!
# Node 80.5, `LiftChoice`: the turn of the driver is measurable

`turn_meas`: for a random marked cut over a fixed outer record and a random ray through it, the integer of the lift (`OnLift`) is a measurable
function. It is read from the limit of the heights `cutHeight` at points of the strip which go to the driver of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinGlt
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous measurable_planeContinuous measurable_planeEval planeContinuous_cont)

/-- What is used of one cut and of one ray through it. -/
structure Through (p : PairParameters) (M : OuterObservation) (J : AnnularCut) (a : PlaneRay) : Prop where
  good : J.marked ∧ J.separated
  outer : J.outer = M
  cont : a ∈ planeCont
  geo : a.geometricTo J.time
  stub : J.stub = a.prefixTo J.time

variable {p : PairParameters} {M : OuterObservation}

theorem Through.ext {J : AnnularCut} {a : PlaneRay} (h : Through p M J a) {w : ℂ} (hw : w ∈ J.openStrip) :
    value (J.logPoint w) ∈ a.exterior J.time := by
  obtain ⟨g, hg, hs⟩ := N80_5FinStb.marked_ray h.good.1
  obtain ⟨h3, -⟩ := geo_match hg h.geo (hs.symm.trans h.stub)
  have h1 : g.trace J.time = a.trace J.time := by
    unfold PlaneRay.trace
    rw [show g.η '' Iic J.time = a.η '' Iic J.time from image_congr fun t ht => h3 t ht]
  have h2 := read_ext h.good.1 hg hs hw
  unfold PlaneRay.exterior PlaneRay.domain at h2 ⊢
  rwa [h1] at h2

/-- The reading points. -/
def pnt (J : AnnularCut) (j : ℕ) : ℂ := ((J.modulus / ((j : ℝ) + 2) : ℝ) : ℂ) + (J.driver : ℂ) * Complex.I

theorem pnt_mem {J : AnnularCut} (hm : 0 < J.modulus) (j : ℕ) : pnt J j ∈ J.openStrip := by
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  show (pnt J j).re ∈ Ioo 0 J.modulus
  have : (pnt J j).re = J.modulus / ((j : ℝ) + 2) := by
    unfold pnt; rw [Complex.add_re, Complex.ofReal_re]; simp
  rw [this]
  refine ⟨div_pos hm hj, ?_⟩
  rw [div_lt_iff₀ hj]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem pnt_lim {J : AnnularCut} (hm : 0 < J.modulus) : Tendsto (pnt J) atTop (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (pnt_mem hm)⟩
  have h1 : Tendsto (fun j : ℕ => J.modulus / ((j : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).add_const ((J.driver : ℂ) * Complex.I)
  rw [Complex.ofReal_zero, zero_add] at h2
  exact h2

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The heights along the reading points are measurable. -/
theorem height_meas (hM : M.good) (hMm : M.matched p) {J : Ω → AnnularCut} {a : Ω → PlaneRay} (hJ : Measurable J) (ha : Measurable a)
    (h : ∀ ω, Through p M (J ω) (a ω)) (j : ℕ) : Measurable fun ω => cutHeight (J ω) (a ω) (pnt (J ω) j) := by
  obtain ⟨-, L, D, T, hL, hD, -, hLD⟩ := QMeas.strip_maps p (QMeas.turnSpec p) J hJ fun ω =>
    ⟨(h ω).good.1, (h ω).good.2, by rw [(h ω).outer]; exact hMm⟩
  have hm : ∀ ω, 0 < (J ω).modulus := fun ω => (h ω).good.1.2.2.2.1
  have hw : Measurable fun ω => pnt (J ω) j :=
    (Complex.measurable_ofReal.comp ((QMeas.cut_modulus.comp hJ).div_const _)).add ((Complex.measurable_ofReal.comp (QMeas.cut_driver.comp hJ)).mul_const _)
  have hz : Measurable fun ω => value ((J ω).logPoint (pnt (J ω) j)) := by
    refine (congrArg Measurable (funext fun ω => ?_)).mp (N79_1Cross.measurable_value.comp (hL.comp (measurable_id.prodMk hw)))
    exact congrArg value (hLD ω _ (pnt_mem (hm ω) j)).1.symm
  have hl : Measurable fun ω => ((J ω).diskLift (pnt (J ω) j)).im := by
    refine (congrArg Measurable (funext fun ω => ?_)).mp (Complex.measurable_im.comp (hD.comp (measurable_id.prodMk hw)))
    exact congrArg Complex.im (hLD ω _ (pnt_mem (hm ω) j)).2.1.symm
  obtain ⟨-, -, -, -, hG, hGd⟩ := N80_5FinFix.chart_facts hM
  have hc : ContinuousOn (fun z => (rLog M (localCoord (InverseOn M.diskChart disc) z)).im) (pt ⁻¹' M.region) :=
    Complex.continuous_im.comp_continuousOn ((N80_5FinFix.logs_facts hM).1.continuousOn.comp hGd.continuousOn fun z hz => (hG z hz).1)
  have hr : Measurable fun ω => (rLog (J ω).outer ((J ω).diskLog (pnt (J ω) j))).im := by
    have hzR : ∀ ω, value ((J ω).logPoint (pnt (J ω) j)) ∈ pt ⁻¹' M.region := fun ω => by
      have := (pt_Pl (h ω).good.1 (pnt_mem (hm ω) j)).2.1
      rw [(h ω).outer] at this; exact this
    refine (congrArg Measurable (funext fun ω => ?_)).mp
      (N30_4FinSMe.measurable_at_point (g := fun (_ : Ω) z => (rLog M (localCoord (InverseOn M.diskChart disc) z)).im) (fun _ => hc)
        (fun _ _ => measurable_const) hz hzR)
    unfold AnnularCut.diskLog
    rw [(h ω).outer]
  have hq := measurable_qIm ha (fun ω => (h ω).cont) (N80_5FinClk.measurable_time.comp hJ) (fun ω => ⟨(h ω).cont.1.2, (h ω).geo.1⟩)
    (fun ω => ((h ω).geo.2.2.2 _ le_rfl).2.1.1) hz fun ω => (h ω).ext (pnt_mem (hm ω) j)
  exact (hl.add hr).sub hq

/-- **The integer of the lift is measurable**, on a space on which all facts hold everywhere. -/
theorem turn_all (hM : M.good) (hMm : M.matched p) {J : Ω → AnnularCut} {a : Ω → PlaneRay} (hJ : Measurable J) (ha : Measurable a)
    (h : ∀ ω, Through p M (J ω) (a ω)) : ∃ k : Ω → ℤ, Measurable k ∧ ∀ ω, OnLift (J ω) (a ω) (k ω) := by
  have hex : ∀ ω, ∃ k : ℤ, OnLift (J ω) (a ω) k := fun ω => by
    obtain ⟨-, -, -, k, -, -, -, hk⟩ := setup (h ω).good.1 (h ω).geo (h ω).stub
    exact ⟨k, hk⟩
  choose k hk using hex
  refine ⟨k, ?_, hk⟩
  have hU : Measurable fun ω => (a ω).U (J ω).time := (measurable_planeEval ha (fun ω => (h ω).cont) (N80_5FinClk.measurable_time.comp hJ)).1
  have hg : Measurable fun ω => (a ω).U (J ω).time - k ω * fullTurn :=
    measurable_of_tendsto_metrizable (height_meas hM hMm hJ ha h) (tendsto_pi_nhds.2 fun ω => (hk ω).comp (pnt_lim (h ω).good.1.2.2.2.1))
  have hf : (0 : ℝ) < fullTurn := Real.two_pi_pos
  refine (congrArg Measurable (funext fun ω => ?_)).mp (((hU.sub hg).div_const fullTurn).floor)
  show ⌊((a ω).U (J ω).time - ((a ω).U (J ω).time - k ω * fullTurn)) / fullTurn⌋ = k ω
  rw [sub_sub_cancel, mul_div_assoc, div_self hf.ne', mul_one, Int.floor_intCast]

/-- **The integer of the lift is measurable**, for facts which hold almost surely on an event. -/
theorem turn_meas (hM : M.good) (hMm : M.matched p) {P : Measure Ω} {J : Ω → AnnularCut} {a : Ω → PlaneRay} (hJ : Measurable J) (ha : AEMeasurable a P)
    {E : Set Ω} (hE : NullMeasurableSet E P) (h : ∀ᵐ ω ∂P, ω ∈ E → Through p M (J ω) (a ω)) :
    ∃ k : Ω → ℤ, Measurable k ∧ ∀ᵐ ω ∂P, ω ∈ E → OnLift (J ω) (a ω) (k ω) := by
  obtain ⟨E', hE'sub, hE'm, hE'⟩ := hE.exists_measurable_subset_ae_eq
  set N := toMeasurable P {ω | ¬ ((ω ∈ E → Through p M (J ω) (a ω)) ∧ a ω = ha.mk a ω)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 (h.and ha.ae_eq_mk)
  have hNc : ∀ ω ∉ N, (ω ∈ E → Through p M (J ω) (a ω)) ∧ a ω = ha.mk a ω := fun ω hω => by
    by_contra hn; exact hω (subset_toMeasurable _ _ hn)
  set S := E' \ N with hS
  have hSm : MeasurableSet S := hE'm.diff (measurableSet_toMeasurable _ _)
  have := hSm.standardBorel
  obtain ⟨k, hk, hk'⟩ := turn_all (Ω := S) hM hMm (J := fun ω => J ω.1) (a := fun ω => ha.mk a ω.1) (hJ.comp measurable_subtype_coe)
    (ha.measurable_mk.comp measurable_subtype_coe) fun ω => by
      obtain ⟨h1, h2⟩ := hNc ω.1 ω.2.2
      rw [← h2]; exact h1 (hE'sub ω.2.1)
  refine ⟨fun ω => if hω : ω ∈ S then k ⟨ω, hω⟩ else 0, hk.dite measurable_const hSm, ?_⟩
  filter_upwards [hE'.mem_iff, measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2 h3
  have hω : ω ∈ S := ⟨h1.2 h3, h2⟩
  show OnLift _ _ (dite _ _ _)
  rw [dite_eq_left hω]
  have := hk' ⟨ω, hω⟩
  simp only [← (hNc ω h2).2] at this
  exact this

end

end IGBlueprint.Lib.N80_5FinLch
