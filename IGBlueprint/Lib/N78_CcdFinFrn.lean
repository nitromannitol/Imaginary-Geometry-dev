import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N14_1RecordRead

/-!
# `CutCoding` of node 78.1: the first contact with the frontier of the outer region is measurable

`first_meas`: the first time of a zero of a nonnegative function, continuous in the point and measurable in the parameter. `front_time`: the
first time of a path on the frontier of the outer region is a measurable function of the cut and the path, for good outer data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open IGBlueprint.Piece IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing

namespace IGBlueprint.Lib.N78_CcdFin

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

theorem first_meas {A : Ω → Curve} (hA : Measurable A) {F : Ω → Sph → ℝ} (hc : ∀ ω, Continuous (F ω)) (hm : Measurable fun z : Ω × Sph => F z.1 z.2)
    (h0 : ∀ ω p, 0 ≤ F ω p) : Measurable fun ω => (A ω).firstTime {p | F ω p = 0} := by
  refine measurable_of_Iic fun a => ?_
  have hr : ∀ t : unitInterval, Measurable fun ω => (A ω).rep t := fun t =>
    (ContinuousEvalConst.continuous_eval_const t).measurable.comp (CurveRepMeasurable.measurable_rep.comp hA)
  have h1 : MeasurableSet {ω | ∃ t : unitInterval, max ((t : ℝ) - a) 0 + F ω ((A ω).rep t) = 0} := by
    refine measurableSet_exists_zero (g := fun ω (t : unitInterval) => max ((t : ℝ) - a) 0 + F ω ((A ω).rep t)) (fun ω => ?_) (fun t => ?_) fun ω t => ?_
    · exact (by fun_prop : Continuous fun t : unitInterval => max ((t : ℝ) - a) 0).add ((hc ω).comp (A ω).rep.continuous)
    · exact measurable_const.add (hm.comp (measurable_id.prodMk (hr t)))
    · exact add_nonneg (le_max_right _ _) (h0 _ _)
  have e : (fun ω => (A ω).firstTime {p | F ω p = 0}) ⁻¹' Iic a = {_ω : Ω | 1 ≤ a} ∪ {ω | ∃ t : unitInterval, max ((t : ℝ) - a) 0 + F ω ((A ω).rep t) = 0} := by
    ext ω
    refine (N37_3.firstTime_le_iff (isClosed_eq (hc ω) continuous_const) (A ω) a).trans (or_congr Iff.rfl (exists_congr fun t => ?_))
    constructor
    · rintro ⟨h2, h3⟩
      have h3' : F ω ((A ω).rep t) = 0 := h3
      rw [h3', max_eq_right (by linarith), add_zero]
    · intro h2
      have h3 := le_max_right ((t : ℝ) - a) 0
      have h4 := le_max_left ((t : ℝ) - a) 0
      have h5 := h0 ω ((A ω).rep t)
      exact ⟨by linarith, show F ω _ = 0 by linarith⟩
  rw [e]
  exact (MeasurableSet.const _).union h1

/-- The outer region as a set in the plane. -/
def rg (I : AnnularCut) : Set Sph := pt '' connectedComponentIn (flat ga gb I)ᶜ 0

theorem rg_eq {I : AnnularCut} (h : I.outer.good) : rg I = I.outer.region := (region_eq (pole_mem_cut h)).symm

theorem rg_meas (q : Sph) : MeasurableSet {I : AnnularCut | q ∈ rg I} := by
  rcases eq_or_ne q OnePoint.infty with rfl | hq
  · have : {I : AnnularCut | (OnePoint.infty : Sph) ∈ rg I} = ∅ := by
      ext I
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨z, -, hz⟩; exact GACross.pt_ne z hz
    rw [this]; exact .empty
  · have e : {I : AnnularCut | q ∈ rg I} = (fun I => (I, value q)) ⁻¹' {p : AnnularCut × ℂ | p.2 ∈ connectedComponentIn (flat ga gb p.1)ᶜ 0} := by
      ext I
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hz; exact ⟨value q, hz, GACross.pt_value hq⟩
    rw [e]
    exact (measurable_id.prodMk measurable_const) (measurableSet_component (code_flat measurable_ga measurable_gb) 0)

theorem isOpen_rg (I : AnnularCut) : IsOpen (rg I) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (((isClosed_cut (a := ga) (b := gb) I).preimage GACross.continuous_pt).isOpen_compl.connectedComponentIn)

/-- The distance to the outer region. -/
theorem dist_rg_meas (p : Sph) : Measurable fun I : AnnularCut => infDist p (rg I) := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Sph
  refine measurable_of_Iio fun r => ?_
  have hn : MeasurableSet {I : AnnularCut | (rg I).Nonempty} := by
    have e : {I : AnnularCut | (rg I).Nonempty} = ⋃ q ∈ D, {I | q ∈ rg I} := by
      ext I
      simp only [mem_iUnion]
      exact ⟨fun h => by obtain ⟨q, h1, h2⟩ := hd.exists_mem_open (isOpen_rg I) h; exact ⟨q, h1, h2⟩, fun ⟨q, _, h2⟩ => ⟨q, h2⟩⟩
    rw [e]; exact .biUnion hD fun q _ => rg_meas q
  have e : (fun I : AnnularCut => infDist p (rg I)) ⁻¹' Iio r = ({I | (rg I).Nonempty} ∩ ⋃ q ∈ D, {I | q ∈ rg I} ∩ {_I | dist p q < r}) ∪
      ({I | (rg I).Nonempty}ᶜ ∩ {_I | 0 < r}) := by
    ext I
    by_cases h : (rg I).Nonempty
    · have h' : I ∉ ({I | (rg I).Nonempty}ᶜ ∩ {_I | 0 < r} : Set AnnularCut) := fun h1 => h1.1 h
      rw [mem_union, or_iff_left h', mem_inter_iff, and_iff_right (show I ∈ {I | (rg I).Nonempty} from h)]
      simp only [mem_iUnion]
      show infDist p (rg I) < r ↔ _
      rw [infDist_lt_iff h]
      constructor
      · rintro ⟨y, hy, hy'⟩
        obtain ⟨q, h1, h2, h3⟩ := hd.exists_mem_open ((isOpen_rg I).inter (isOpen_ball (x := p) (ε := r))) ⟨y, hy, by rwa [mem_ball, dist_comm]⟩
        exact ⟨q, h1, h2, by rwa [mem_ball, dist_comm] at h3⟩
      · rintro ⟨q, -, h2, h3⟩; exact ⟨q, h2, h3⟩
    · have h' : I ∉ ({I | (rg I).Nonempty} ∩ ⋃ q ∈ D, {I | q ∈ rg I} ∩ {_I | dist p q < r} : Set AnnularCut) := fun h1 => h h1.1
      rw [mem_union, or_iff_right h', mem_inter_iff, and_iff_right (show I ∈ {I | (rg I).Nonempty}ᶜ from h)]
      show infDist p (rg I) < r ↔ 0 < r
      rw [not_nonempty_iff_eq_empty.1 h, infDist_empty]
  rw [e]
  exact (hn.inter (.biUnion hD fun q _ => (rg_meas q).inter (.const _))).union (hn.compl.inter (.const _))

/-- The function which vanishes on the frontier. -/
def fr (I : AnnularCut) (p : Sph) : ℝ := infDist p (rg I) + min (infDist p (ga I).trace) (infDist p (gb I).trace)

theorem fr_cont (I : AnnularCut) : Continuous (fr I) :=
  (continuous_infDist_pt _).add ((continuous_infDist_pt _).min (continuous_infDist_pt _))

theorem fr_nn (I : AnnularCut) (p : Sph) : 0 ≤ fr I p := add_nonneg infDist_nonneg (le_min infDist_nonneg infDist_nonneg)

theorem fr_at (p : Sph) : Measurable fun I : AnnularCut => fr I p := by
  have h1 : Measurable fun I : AnnularCut => infDist p (ga I).trace := measurable_dist_trace (g := fun _ => p) measurable_ga measurable_const
  have h2 : Measurable fun I : AnnularCut => infDist p (gb I).trace := measurable_dist_trace (g := fun _ => p) measurable_gb measurable_const
  exact (dist_rg_meas p).add (h1.min h2)

/-- A function continuous in the point and measurable in the parameter is jointly measurable. -/
theorem jt_meas {X : Type} [MeasurableSpace X] {F : X → Sph → ℝ} (hc : ∀ x, Continuous (F x)) (hm : ∀ p, Measurable fun x => F x p) :
    Measurable fun z : X × Sph => F z.1 z.2 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun p x => F x p) hc fun p => (hm p).stronglyMeasurable).measurable.comp measurable_swap

theorem fr_meas : Measurable fun z : AnnularCut × Sph => fr z.1 z.2 := jt_meas fr_cont fr_at

theorem fr_zero {I : AnnularCut} (h : I.outer.good) : {p | fr I p = 0} = frontier I.outer.region := by
  have hp := pole_mem_cut h
  have hne : (rg I).Nonempty := by
    rw [rg_eq h]
    obtain ⟨-, -, h0, h1, -⟩ := h
    exact ⟨_, h1.1.2.2.1.mapsTo (show pt 0 ∈ disc from ⟨0, by simp [D], rfl⟩)⟩
  have hO := isOpen_rg I
  have c1 := trace_compact (ga I)
  have c2 := trace_compact (gb I)
  ext p
  rw [← rg_eq h, hO.frontier_eq]
  have e1 : p ∈ closure (rg I) ↔ infDist p (rg I) = 0 := mem_closure_iff_infDist_zero hne
  have e2 : p ∈ (ga I).trace ↔ infDist p (ga I).trace = 0 := c1.1.isClosed.mem_iff_infDist_zero c1.2
  have e3 : p ∈ (gb I).trace ↔ infDist p (gb I).trace = 0 := c2.1.isClosed.mem_iff_infDist_zero c2.2
  have n1 : 0 ≤ infDist p (rg I) := infDist_nonneg
  have n2 : 0 ≤ infDist p (ga I).trace := infDist_nonneg
  have n3 : 0 ≤ infDist p (gb I).trace := infDist_nonneg
  have hcut : p ∈ closure (rg I) → p ∉ rg I → p ∈ cut ga gb I := by
    intro h1 h2
    by_contra h3
    have hreg : rg I = connectedComponentIn (cut ga gb I)ᶜ (pt 0) := (region_eq hp).symm
    have ho : IsOpen (connectedComponentIn (cut ga gb I)ᶜ p) := (isClosed_cut I).isOpen_compl.connectedComponentIn
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h1 _ ho (mem_connectedComponentIn h3)
    rw [hreg] at hq' h2
    have e4 := (connectedComponentIn_eq hq).trans (connectedComponentIn_eq hq').symm
    exact h2 (e4 ▸ mem_connectedComponentIn h3)
  constructor
  · intro h1
    have h1' : infDist p (rg I) + min (infDist p (ga I).trace) (infDist p (gb I).trace) = 0 := h1
    have n4 := le_min n2 n3
    refine ⟨e1.2 (by linarith), fun h2 => ?_⟩
    rw [rg_eq h] at h2
    refine connectedComponentIn_subset _ _ h2 ?_
    rcases min_choice (infDist p (ga I).trace) (infDist p (gb I).trace) with h3 | h3
    · exact .inl (e2.2 (by rw [← h3]; linarith))
    · exact .inr (e3.2 (by rw [← h3]; linarith))
  · rintro ⟨h1, h2⟩
    show infDist p (rg I) + min (infDist p (ga I).trace) (infDist p (gb I).trace) = 0
    rw [e1.1 h1, zero_add]
    rcases hcut h1 h2 with h3 | h3
    · rw [e2.1 h3]; exact min_eq_left n3
    · rw [e3.1 h3]; exact min_eq_right n2

/-- **The first contact with the frontier of the outer region.** -/
theorem front_meas {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) :
    Measurable fun ω => (A ω).firstTime {p | fr (I ω) p = 0} := by
  have h1 : Measurable fun z : Ω × Sph => fr (I z.1) z.2 :=
    jt_meas (F := fun ω p => fr (I ω) p) (fun ω => fr_cont (I ω)) fun p => (fr_at p).comp hI
  exact first_meas (F := fun ω p => fr (I ω) p) hA (fun ω => fr_cont (I ω)) h1 fun ω p => fr_nn (I ω) p

end IGBlueprint.Lib.N78_CcdFin
