import IGBlueprint.Lib.N25_2Phase
import IGBlueprint.Lib.N25_2Far

/-!
# Node 25.2, (R5): one harmonic shift

For a fixed distribution `k` on `W` whose restriction to `B` is a smooth compactly supported
`f ∈ C_c^∞(W)` plus a constant, adding `k` to the Dirichlet noise of `W` moves the law of the
phased restriction to `B` by at most `√(exp E(f) − 1)` in variation (`tv_osc_step`): the constant
is absorbed by the uniform phase (`phase_inv`) and `f` by Cameron–Martin (`tv_shift_zb`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF

theorem tv_le_one {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tv μ ν ≤ 1 :=
  tv_le fun A _ => by
    have h1 : (μ A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h2 : (ν A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h3 := (μ A).toReal_nonneg
    have h4 := (ν A).toReal_nonneg
    rw [abs_le]; constructor <;> linarith

theorem add_shift {V : Window} (x y : Fld V) (c : ℝ) : x + shift y c = shift (x + y) c := by
  unfold shift; rw [add_assoc]

/-- **One harmonic shift.** -/
theorem tv_osc_step {W B : Window} (hB : (points B).Nonempty) (hadm : ZBAdmissible W)
    (hne : (points W).Nonempty) {g : Gauge} (hg : g.plane) (k : Fld W)
    (f : MarkovZB.zsSub (W : Set ℂ)) (c : ℝ)
    (hk : restrictDist B k = shift (restrictDist B (regular W f.1)) c) :
    tv (((gffLaw W fun _ => 0).prod unif).map fun p => phased g (restrictDist B (p.1 + k)) p.2)
      (((gffLaw W fun _ => 0).prod unif).map fun p => phased g (restrictDist B p.1) p.2) ≤
      Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1) - 1) := by
  haveI := isProb_unif
  haveI : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
    isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  set μ := gffLaw W fun _ => 0
  set F := regular W f.1
  have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
  have hph := measurable_phased hB hg
  have hH : Measurable fun p : Fld W × ℝ => phased g (restrictDist B p.1) p.2 :=
    hph.comp ((hR.comp measurable_fst).prodMk measurable_snd)
  have e1 : (fun p : Fld W × ℝ => phased g (restrictDist B (p.1 + k)) p.2) =
      fun p => phased g (shift (restrictDist B (p.1 + F)) c) p.2 := by
    funext p
    rw [restrictDist_add, hk, add_shift, ← restrictDist_add]
  have hS : Measurable fun x : Fld W => shift (restrictDist B (x + F)) c :=
    measurable_shiftMap.comp ((hR.comp (measurable_add_fld F)).prodMk measurable_const)
  have h2 : ((μ.prod unif).map fun p => phased g (shift (restrictDist B (p.1 + F)) c) p.2) =
      (μ.prod unif).map fun p => phased g (restrictDist B (p.1 + F)) p.2 :=
    prod_map_congr (G := fun p => phased g (shift (restrictDist B (p.1 + F)) c) p.2)
      (G' := fun p => phased g (restrictDist B (p.1 + F)) p.2)
      (hph.comp ((hS.comp measurable_fst).prodMk measurable_snd))
      (hph.comp (((hR.comp (measurable_add_fld F)).comp measurable_fst).prodMk measurable_snd))
      fun x => phase_inv hB hg (restrictDist B (x + F)) c
  have h3 : ((μ.prod unif).map fun p => phased g (restrictDist B (p.1 + F)) p.2) =
      ((μ.map (· + F)).prod unif).map fun p => phased g (restrictDist B p.1) p.2 := by
    have := Measure.map_prod_map μ unif (measurable_add_fld F) measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map hH ((measurable_add_fld F).prodMap measurable_id)]
    simp only [Function.comp_def, Prod.map, id]
  rw [e1, h2, h3]
  have hZ := isZeroBoundaryGFF_gffLaw_zero hadm
  have hb := tv_shift_zb hadm hne hZ f
  rw [Measure.map_id] at hb
  refine tv_prod_slice hH hH fun t => ?_
  exact (tv_map_le (hH.comp measurable_prodMk_right)).trans hb

/-- `min(1, √(exp(K s²) − 1)) ≤ √(2K) s`. -/
theorem min_sqrt_exp_le {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    min 1 (Real.sqrt (Real.exp (K * s ^ 2) - 1)) ≤ Real.sqrt (2 * K) * s := by
  by_cases h : K * s ^ 2 ≤ 1
  · refine (min_le_right _ _).trans ?_
    rw [show Real.sqrt (2 * K) * s = Real.sqrt (2 * (K * s ^ 2)) by
      rw [show 2 * (K * s ^ 2) = 2 * K * s ^ 2 by ring, Real.sqrt_mul (x := 2 * K) (by positivity),
        Real.sqrt_sq hs]]
    refine Real.sqrt_le_sqrt ?_
    have hx : 0 ≤ K * s ^ 2 := by positivity
    have hb := Real.abs_exp_sub_one_le (x := K * s ^ 2) (by rw [abs_of_nonneg hx]; exact h)
    rw [abs_of_nonneg hx] at hb
    exact (le_abs_self _).trans hb
  · refine (min_le_left _ _).trans ?_
    push Not at h
    have h1 : 1 ≤ Real.sqrt (K * s ^ 2) := by
      rw [Real.one_le_sqrt]; exact h.le
    calc (1 : ℝ) ≤ Real.sqrt (K * s ^ 2) := h1
      _ ≤ Real.sqrt (2 * K * s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      _ = Real.sqrt (2 * K) * s := by
          rw [Real.sqrt_mul (x := 2 * K) (by positivity), Real.sqrt_sq hs]

end IGBlueprint.Lib.N25_2
