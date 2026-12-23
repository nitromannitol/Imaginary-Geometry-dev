import IGBlueprint.Lib.N48_6FinCov
import IGBlueprint.Lib.N42_4FinChd
import Mathlib.Probability.CDF

/-!
# Node 48.6: the argument of a code is read from the law of its field

`shift_fix`: a law of fields which does not change when a constant is added has constant zero. `fld_turn`: another branch of the argument
adds a constant to the field in the coordinate. `Lm`: the limits of the map of a code at the boundary, by countably many points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N29_8Plane (Hs toCode ext0 ext0_eq fld)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

theorem cdf_fix {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s) (h : ν.map (fun x => x + s) = ν) : False := by
  have hF : Function.Periodic (cdf ν) s := fun a => by
    rw [cdf_eq_real, cdf_eq_real]
    conv_lhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x; simp
  have h1 : Tendsto (fun n : ℕ => cdf ν (n * s)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop ν).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  have h2 : Tendsto (fun n : ℕ => cdf ν (n * -s)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot ν).comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))
  have e1 : (fun n : ℕ => cdf ν (n * s)) = fun _ => cdf ν 0 := funext fun n => hF.nat_mul_eq n
  have e2 : (fun n : ℕ => cdf ν (n * -s)) = fun _ => cdf ν 0 := funext fun n => hF.neg.nat_mul_eq n
  rw [e1] at h1; rw [e2] at h2
  exact one_ne_zero ((tendsto_nhds_unique h1 tendsto_const_nhds).trans (tendsto_nhds_unique tendsto_const_nhds h2))

/-- **A law of fields fixes the constant.** -/
theorem shift_fix {m : Measure HField} [IsProbabilityMeasure m] {s : ℝ} (h : m.map (fun f => shift f s) = m) : s = 0 := by
  have hX : Measurable fun f : HField => f (unitTest hWin) := LQGMetric.measurable_distOn_apply _
  have hS : ∀ c : ℝ, Measurable fun f : HField => shift f c := fun c => N42_4Fin.meas_shift c
  have hm : mass (unitTest hWin) = 1 := N25_2Pin.mass_unitTest ⟨Complex.I, N29_8Plane.I_mem⟩
  have key : ∀ c : ℝ, m.map (fun f => shift f c) = m →
      (m.map fun f => f (unitTest hWin)).map (fun x => x + c) = m.map fun f => f (unitTest hWin) := fun c hc => by
    rw [Measure.map_map (by fun_prop) hX]
    conv_rhs => rw [← hc]
    rw [Measure.map_map hX (hS c)]
    congr 1
    funext f
    show _ = shift f c (unitTest hWin)
    rw [N25_2Pin.shift_apply, hm, mul_one]; rfl
  have : IsProbabilityMeasure (m.map fun f => f (unitTest hWin)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  rcases lt_trichotomy s 0 with hs | hs | hs
  · refine (cdf_fix (s := -s) (by linarith) (key _ ?_)).elim
    conv_lhs => rw [← h]
    rw [Measure.map_map (hS _) (hS _)]
    refine (Measure.map_congr (ae_of_all _ fun f => ?_)).trans Measure.map_id
    show shift (shift f s) (-s) = f
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  · exact hs
  · exact (cdf_fix hs (key s h)).elim

variable {p : Seed} {l : Lens} {F : C(Hs, ℂ)}

/-- **Another branch of the argument.** -/
theorem fld_turn (hv : l.valid) (hi : InjOn l.project H) {c : N29_8Plane.Code} (h1 : ∀ z ∈ H, ext0 c.F z = l.liftMap z) {m : ℤ}
    (h2 : ∀ z ∈ H, ext0 c.A z = l.argument z + m * (2 * π)) (g : PlaneField) :
    fld p 0 c g = shift (l.field p 0 g) (-(p.σ * (m * (2 * π)))) := by
  have hd : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp
  have h3 := PlaneTurn.pullAdd_shift (U := ⊤) (V := hWin) hd hi (fun _ _ => mem_univ _)
    (g := fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) (N48_1Fin.corr_cont hv p) 0
    (p.σ * (m * (2 * π))) (g' := fun z => 0 * p.σ - (p.A + p.σ) * (ext0 c.F z).im - p.b * (ext0 c.F z).re - p.σ * ext0 c.A z)
    (fun z hz => by
      show _ = _ - _
      beta_reduce
      rw [h1 z hz, h2 z hz]; ring) g
  rw [N25_2Pin.shift_zero, zero_sub] at h3
  refine Eq.trans ?_ h3
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ?_) (fun z hz => rfl) _
  show Complex.exp (ext0 c.F z) = Complex.exp (l.liftMap z)
  rw [h1 z hz]

/-! ### The boundary values -/

/-- `v` is the limit of the map at the point `b`, along the dense sequence. -/
def Lm (F : C(Hs, ℂ)) (b v : Sph) : Prop := ∀ N : ℕ, ∃ m : ℕ, ∀ i : ℕ, dist (pt (denseSeq Hs i)) b < 1 / ((m:ℝ) + 1) →
  dist (pt (pk (F (denseSeq Hs i)))) v < 1 / ((N:ℝ) + 1)

theorem near_half {b : Sph} (hb : b ∈ closure half) {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, dist (pt (denseSeq Hs i)) b < ε := by
  have h1 : Continuous fun z : Hs => pt (z : ℂ) := OnePoint.continuous_coe.comp continuous_subtype_val
  have h2 : half ⊆ closure ((fun z : Hs => pt (z : ℂ)) '' range (denseSeq Hs)) := by
    rintro _ ⟨z, hz, rfl⟩
    refine image_closure_subset_closure_image h1 ⟨⟨z, hz⟩, ?_, rfl⟩
    rw [(denseRange_denseSeq Hs).closure_eq]; trivial
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (closure_minimal h2 isClosed_closure hb) ε hε
  exact ⟨i, by rw [dist_comm]; exact h⟩

/-- **The boundary values of a lens.** -/
theorem lm_iff (hv : l.valid) (hL : LiftOK l) (hF : ∀ z ∈ H, ext0 F z = l.liftMap z) {b v : Sph} (hb : b ∈ closure half) :
    Lm F b v ↔ v = l.chart b := by
  have hch : ∀ z : Hs, pt (pk (F z)) = l.chart (pt z) := fun z => by
    rw [hL.chart _ (N29_7Fin.H_sub z.2), ← hF z z.2, ext0_eq _ z.2]
  have hc := Metric.continuousWithinAt_iff.1 (hv.2.2.1 b hb)
  have hz : ∀ i, pt (denseSeq Hs i) ∈ closure half := fun i => N42_4Fin.half_cl (denseSeq Hs i).2
  constructor
  · intro h
    refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨m, hm⟩ := h N
    obtain ⟨δ, hδ, h1⟩ := hc (ε / 2) (half_pos hε)
    obtain ⟨i, hi⟩ := near_half hb (lt_min hδ (show (0:ℝ) < 1 / ((m:ℝ) + 1) by positivity))
    have h2 := hm i (hi.trans_le (min_le_right _ _))
    have h3 := h1 (hz i) (hi.trans_le (min_le_left _ _))
    rw [hch] at h2
    have h4 := dist_triangle_left v (l.chart b) (l.chart (pt (denseSeq Hs i)))
    linarith
  · rintro rfl N
    obtain ⟨δ, hδ, h1⟩ := hc (1 / ((N:ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, fun i hi => by rw [hch]; exact h1 (hz i) (hi.trans hm)⟩

end IGBlueprint.Lib.N48_6Fin
