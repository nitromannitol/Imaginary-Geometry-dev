import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

import IGBlueprint.Lib.N24_2_Run

/-! # 24.2: the slow test is measurable; stopped codes against stopped drivers -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem stopAngleCode_congr {t : ℝ≥0} {c d : RadialCode}
    (h : ∀ u ≤ t, (decodeRadial c).W u = (decodeRadial d).W u) :
    stopAngleCode t c.1 = stopAngleCode t d.1 := by
  unfold stopAngleCode
  congr 1
  funext s
  exact h _ (min_le_left t s)

/-- Equal drivers up to `T` give equal stopped records for two clean runs. -/
theorem hist_eq_of_driver {x y : Run} {a : CircleWord} {q μ : ℝ}
    (hx : clean q μ a (decodeRadial x.1)) (hy : clean q μ a (decodeRadial y.1)) {T : ℝ≥0}
    (hW : ∀ t ≤ T, (decodeRadial x.1).W t = (decodeRadial y.1).W t) : hist T x = hist T y := by
  obtain ⟨-, hlx, -, B, hsx⟩ := hx
  obtain ⟨-, hly, -, B', hsy⟩ := hy
  have hV := radial_force_eq_of_driver_eq hsx hsy (T := T) (by rw [hlx]; exact le_top)
    (by rw [hly]; exact le_top) hW
  have hlx' : x.1.2.2 = ⊤ := hlx
  have hly' : y.1.2.2 = ⊤ := hly
  unfold hist stopRadialCode
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact stopAngleCode_congr hW
  · show (fun i => stopAngleCode T (x.1.2.1 i)) = fun i => stopAngleCode T (y.1.2.1 i)
    funext i
    unfold stopAngleCode
    exact congrArg _ (funext fun s => hV _ (min_le_left T s) i)
  · show (if x.1.2.2 ≤ (T : ℝ≥0∞) then x.1.2.2 else ⊤) =
      (if y.1.2.2 ≤ (T : ℝ≥0∞) then y.1.2.2 else ⊤)
    rw [hlx', hly']

theorem driver_of_stopAngleCode_eq {c d : RadialCode} {T : ℝ≥0}
    (h : stopAngleCode T c.1 = stopAngleCode T d.1) :
    ∀ t ≤ T, (decodeRadial c).W t = (decodeRadial d).W t := by
  intro t ht
  have hc : ∀ c : RadialCode, Continuous fun s => (decodeRadial c).W (min T s) := fun c =>
    (decodeRadial_continuous c).1.comp (continuous_const.min continuous_id)
  have h1 := congrArg decodeAngle h
  unfold stopAngleCode at h1
  rw [decodeAngle_enc (f := fun s => decodeAngle c.1 (min T s)) (hc c),
    decodeAngle_enc (f := fun s => decodeAngle d.1 (min T s)) (hc d)] at h1
  have h2 := congrFun h1 t
  simp only [min_eq_right ht] at h2
  exact h2

theorem driver_of_hist_eq {x y : Run} {T : ℝ≥0} (h : hist T x = hist T y) :
    ∀ t ≤ T, (decodeRadial x.1).W t = (decodeRadial y.1).W t :=
  driver_of_stopAngleCode_eq (congrArg Prod.fst h)

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

/-- A bound for a continuous function on `[0,t]` is tested on a countable set. -/
theorem forall_le_iff_denseSeq {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) (c : ℝ)
    [Nonempty (Iic t)] :
    (∀ u ≤ t, f u ≤ c) ↔ ∀ n, f (TopologicalSpace.denseSeq (Iic t) n : ℝ≥0) ≤ c := by
  refine ⟨fun h n => h _ (TopologicalSpace.denseSeq (Iic t) n).2, fun h u hu => ?_⟩
  have hcl : IsClosed {v : Iic t | f (v : ℝ≥0) ≤ c} :=
    isClosed_le (hf.comp continuous_subtype_val) continuous_const
  have hsub : closure (range (TopologicalSpace.denseSeq (Iic t))) ⊆ {v : Iic t | f (v : ℝ≥0) ≤ c} :=
    closure_minimal (range_subset_iff.2 h) hcl
  rw [(TopologicalSpace.denseRange_denseSeq (Iic t)).closure_range] at hsub
  exact hsub (mem_univ (⟨u, hu⟩ : Iic t))

theorem slow_test (s t : ℝ≥0) :
    MeasurableSet {x : Run | slow (decodeRadial x.1).W s t} := by
  by_cases ht : (t : ℝ) < (1/128 : ℝ)^2/64
  swap
  · have h0 : {x : Run | slow (decodeRadial x.1).W s t} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => ht hx.1
    rw [h0]; exact MeasurableSet.empty
  haveI : Nonempty (Iic t) := ⟨⟨t, le_refl t⟩⟩
  have heq : {x : Run | slow (decodeRadial x.1).W s t} =
      ⋂ n, {x : Run | dist (cis ((decodeRadial x.1).W
          (s + (TopologicalSpace.denseSeq (Iic t) n : ℝ≥0))))
        (cis ((decodeRadial x.1).W s)) ≤ (1/128 : ℝ)/4} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    have hc : Continuous fun u : ℝ≥0 =>
        dist (cis ((decodeRadial x.1).W (s + u))) (cis ((decodeRadial x.1).W s)) :=
      (continuous_cis.comp ((decodeRadial_continuous x.1).1.comp
        (continuous_const.add continuous_id))).dist continuous_const
    unfold slow
    exact (and_iff_right ht).trans (forall_le_iff_denseSeq hc t _)
  rw [heq]
  have hm : ∀ u : ℝ≥0, Measurable fun x : Run => cis ((decodeRadial x.1).W u) := fun u =>
    continuous_cis.measurable.comp
      (measurable_decodeRadial_W.comp (measurable_fst.prodMk measurable_const))
  exact MeasurableSet.iInter fun n => measurableSet_le ((hm _).dist (hm _)) measurable_const

end IGBlueprint.Lib.N24_2
