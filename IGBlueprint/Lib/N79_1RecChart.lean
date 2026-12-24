import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3Cmp
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The exterior chart of a plane ray, read measurably from its record

`PlaneRecord` carries the product σ-algebra on the past of the ray, which sees countably many
times. For a canonical ray the past trace up to capacity one is the limit of its finite samples at
rational times, so the exterior chart at capacity one is a measurable function of the record and of
the point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N79_1RecChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- the finite hull read from the record at the first rational times -/
def recGrid (z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) (n : ℕ) : NonemptyCompacts ℂ :=
  finNC fun i : Fin (n + 1) => (z.2.1 (tq 1 i)).2.2

theorem measurable_recGrid (n : ℕ) : Measurable fun z => recGrid z n := by
  refine (continuous_finNC _).measurable.comp (Measurable.of_eval fun i => ?_)
  exact measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply (tq 1 i)).comp (measurable_fst.comp measurable_snd)))

/-- the grid of mesh `1 / (n + 1)` -/
def gridPt (n : ℕ) (k : ℤ × ℤ) : ℂ := ⟨(k.1 : ℝ) / (n + 1), (k.2 : ℝ) / (n + 1)⟩

def gridIdx (n : ℕ) (u : ℂ) : ℤ × ℤ := (⌊u.re * (n + 1)⌋, ⌊u.im * (n + 1)⌋)

theorem measurable_gridIdx (n : ℕ) : Measurable (gridIdx n) :=
  (Int.measurable_floor.comp (Complex.measurable_re.mul_const _)).prodMk
    (Int.measurable_floor.comp (Complex.measurable_im.mul_const _))

private theorem abs_floor_div_sub_le (x : ℝ) (n : ℕ) :
    |(⌊x * (n + 1)⌋ : ℝ) / (n + 1) - x| ≤ 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := Int.floor_le (x * (n + 1))
  have h2 := Int.lt_floor_add_one (x * (n + 1))
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith

theorem tendsto_gridPt (u : ℂ) : Tendsto (fun n => gridPt n (gridIdx n u)) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) (fun _ => norm_nonneg _)
    (fun n => ?_) ?_
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · exact abs_floor_div_sub_le u.re n
    · exact abs_floor_div_sub_le u.im n
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- a limit along the grids of a family measurable in the parameter is measurable jointly -/
theorem measurable_gridLim {X : Type*} [MeasurableSpace X] (g : ℕ → ℤ × ℤ → X → ℂ)
    (hg : ∀ n k, Measurable (g n k)) :
    Measurable fun p : X × ℂ => limUnder atTop fun n => g n (gridIdx n p.2) p.1 := by
  have hF (n : ℕ) : Measurable fun p : X × ℂ => g n (gridIdx n p.2) p.1 := by
    have h1 : Measurable fun q : X × (ℤ × ℤ) => g n q.2 q.1 :=
      measurable_from_prod_countable_left fun k => hg n k
    exact h1.comp (measurable_fst.prodMk ((measurable_gridIdx n).comp measurable_snd))
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hF n).stronglyMeasurable).measurable

/-- **The exterior chart at capacity one is a measurable function of the record and the point**,
for canonical rays. -/
theorem exists_measurable_recChart :
    ∃ Φ : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) × ℂ → ℂ, Measurable Φ ∧
      ∀ (ρ : ℝ) (a : PlaneRay), a.canonical →
        (fun u => Φ (a.record ρ 1, u)) = (D \ {0}).indicator (localCoord (a.inv 1)) := by
  classical
  have : Nonempty (NonemptyCompacts ℂ) := ⟨finNC (m := 0) Fin.elim0⟩
  have hψ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) := exists_measurable_chartFn 1 hw
  choose ψ hψm hψe using hψ
  let H (z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) : NonemptyCompacts ℂ := limUnder atTop (recGrid z)
  have hH : Measurable H :=
    (StronglyMeasurable.limUnder (l := atTop) fun n => (measurable_recGrid n).stronglyMeasurable).measurable
  let g (n : ℕ) (k : ℤ × ℤ) (z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) : ℂ :=
    if h : gridPt n k ∈ ball (0 : ℂ) 1 then ψ (gridPt n k) h (H z) else 0
  have hg (n : ℕ) (k : ℤ × ℤ) : Measurable (g n k) := by
    by_cases h : gridPt n k ∈ ball (0 : ℂ) 1
    · simp only [g, dite_eq_left h]
      exact (hψm _ h).comp hH
    · simp only [g, dite_eq_right h]
      exact measurable_const
  have hL := measurable_gridLim g hg
  have hS : MeasurableSet {p : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) × ℂ | p.2 ∈ D \ {0}} :=
    (isOpen_ball.measurableSet.diff (measurableSet_singleton 0)).preimage measurable_snd
  refine ⟨fun p => if p.2 ∈ D \ {0} then (limUnder atTop fun n => g n (gridIdx n p.2) p.1)⁻¹ else 0,
    Measurable.ite hS hL.inv measurable_const, fun ρ a ha => ?_⟩
  have hgeo (T : ℝ) := (ha.2 T).1
  have hcont : Continuous a.η := continuous_iff_continuousAt.2 fun x =>
    (hgeo (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one x))
  have hgood : GoodRay a := ⟨hcont, (hgeo 0).1⟩
  have hrd : reciprocalDisk (a.trace 1) 1 (a.inv 1) := (((hgeo 1).2.2.2 1 le_rfl).2.1).1
  have hgrid : recGrid (a.record ρ 1) = gridNC a 1 := by
    funext n
    show finNC (fun i : Fin (n + 1) => a.η (min (tq 1 i) 1)) = finNC (fun i : Fin (n + 1) => a.η (tq 1 i))
    congr 1
    funext i
    rw [min_eq_left (tq_le 1 i)]
  have hHa : H (a.record ρ 1) = hullNC a 1 := by
    show limUnder atTop (recGrid (a.record ρ 1)) = _
    rw [hgrid]
    exact (tendsto_gridNC hgood 1).limUnder_eq
  have hcoe : (hullNC a 1 : Set ℂ) = a.trace 1 := by
    rw [coe_hullNC hgood, (isClosed_trace a 1 (hgeo 1).1 (hgeo 1).2.2.1).closure_eq]
  have hmem : hullNC a 1 ∈ chartSet 1 := by
    refine ⟨?_, ?_⟩
    · rw [hcoe]; exact mem_insert _ _
    · rw [hcoe]; exact hrd
  have hψa (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ψ w hw (hullNC a 1) = recipChart (a.inv 1) w := by
    rw [hψe w hw _ hmem, chartFn, hcoe]
    rfl
  funext u
  by_cases hu : u ∈ D \ {0}
  · have hub : u ∈ ball (0 : ℂ) 1 := hu.1
    have hc : ContinuousAt (recipChart (a.inv 1)) u :=
      (differentiableOn_recipChart hrd (mem_insert _ _)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hub)
    have hlim : Tendsto (fun n => g n (gridIdx n u) (a.record ρ 1)) atTop (𝓝 (recipChart (a.inv 1) u)) := by
      refine (hc.tendsto.comp (tendsto_gridPt u)).congr' ?_
      filter_upwards [(tendsto_gridPt u).eventually (isOpen_ball.mem_nhds hub)] with n hn
      show recipChart (a.inv 1) (gridPt n (gridIdx n u)) = g n (gridIdx n u) (a.record ρ 1)
      have hn' : gridPt n (gridIdx n u) ∈ ball (0 : ℂ) 1 := hn
      simp only [g, dite_eq_left hn', hHa, hψa]
    rw [indicator_of_mem hu]
    show (if u ∈ D \ {0} then _ else _) = _
    rw [ite_eq_left hu, hlim.limUnder_eq, recipChart_eq hrd hu, inv_inv]
    rfl
  · rw [indicator_of_notMem hu]
    exact ite_eq_right hu

end IGBlueprint.Lib.N79_1RecChart
