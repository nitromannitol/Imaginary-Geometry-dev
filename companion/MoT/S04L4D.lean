import MoT.S04L4B
import MoT.S04L3

/-!
# L4, part D: the radial path seen from its last zero
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L4

open Anc

variable {v d : ℝ}

/-- The last zero, read off the right half. -/
def lz (f : C(ℝ, ℝ)) : ℝ := (Lev.lastVisit (halves f).1 0 : ℝ)

theorem measurable_lz : Measurable lz :=
  measurable_coe_nnreal_real.comp ((S04L2.measurable_lastVisit 0).comp (measurable_fst.comp measurable_halves))

/-- The path seen from its last zero. -/
def recL (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := shR (lz f, 0, f)

theorem measurable_recL : Measurable recL :=
  continuous_shR.measurable.comp (measurable_lz.prodMk (measurable_const.prodMk measurable_id))

/-- The stopped path, continued by the second path. -/
def join (q : (ℝ≥0 × HalfPath) × HalfPath) : HalfPath := ⟨fun u => q.1.2 u + q.2 (u - q.1.1), by fun_prop⟩

theorem measurable_join : Measurable join := by
  refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  show Continuous fun p : ((ℝ≥0 × HalfPath) × HalfPath) × ℝ≥0 => p.1.1.2 p.2 + p.1.2 (p.2 - p.1.1.1)
  fun_prop

/-- A path is its part before the last zero, continued by its part after it. -/
theorem join_self {p : HalfPath} (h : S04L3.Good p) : join (S04L3.pre 0 p, S04L3.post 0 p) = p := by
  ext u
  show p (min u (Lev.lastVisit p 0)) + (p (Lev.lastVisit p 0 + (u - Lev.lastVisit p 0)) - 0) = p u
  rcases le_total u (Lev.lastVisit p 0) with hu | hu
  · rw [min_eq_left hu, tsub_eq_zero_of_le hu, add_zero, h.apply_zero]; ring
  · rw [min_eq_right hu, add_tsub_cancel_of_le hu, h.apply_zero]; ring

/-- The recentered path in its two halves. -/
theorem recL_two {p r : HalfPath} (h : Gd p r) (hp : S04L3.Good p) :
    recL (two (p, r)) = two (S04L3.post 0 p, join (S04L3.flip (S04L3.pre 0 p), r)) := by
  have hT : lz (two (p, r)) = (Lev.lastVisit p 0 : ℝ) := by unfold lz; rw [halves_two h.p0 h.r0]
  have hL := hp.apply_zero
  set T := Lev.lastVisit p 0 with hTdef
  have hF0 : S04L3.post 0 p 0 = 0 := by
    show p (T + 0) - 0 = 0
    rw [add_zero, hL, sub_zero]
  have hj : ∀ u, join (S04L3.flip (S04L3.pre 0 p), r) u = -p (T - u) + r (u - T) := fun u => by
    show -p (min (T - u) T) + r (u - T) = _
    rw [min_eq_left tsub_le_self]
  have hR0 : join (S04L3.flip (S04L3.pre 0 p), r) 0 = 0 := by
    rw [hj, tsub_zero, hL, tsub_eq_zero_of_le zero_le, h.r0]; ring
  refine ext_two (fun u => ?_) fun u => ?_
  · rw [two_coe hR0]
    show two (p, r) (lz (two (p, r)) + u) - 0 = p (T + u) - 0
    rw [hT, ← NNReal.coe_add, two_coe h.r0]
  · rw [two_neg_coe hF0, hj]
    show two (p, r) (lz (two (p, r)) + -(u : ℝ)) - 0 = _
    rw [hT]
    rcases le_total u T with hu | hu
    · rw [show (T : ℝ) + -(u : ℝ) = ((T - u : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hu]; ring, two_coe h.r0, tsub_eq_zero_of_le hu, h.r0]
      ring
    · rw [show (T : ℝ) + -(u : ℝ) = -((u - T : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hu]; ring, two_neg_coe h.p0, tsub_eq_zero_of_le hu, h.p0]
      ring

theorem mp_pp (hv : 0 < v) (hd : 0 < d) :
    MeasurePreserving (fun p => (S04L3.pre 0 p, S04L3.post 0 p)) (Dl v d) ((Lev.bridgeLaw v d).prod (Cl v d)) :=
  ⟨S04L3.measurable_pre0.prodMk S04L3.measurable_post0, S04L3.map_split hv hd⟩

theorem mp_join (hv : 0 < v) (hd : 0 < d) : MeasurePreserving join ((Lev.bridgeLaw v d).prod (Cl v d)) (Dl v d) := by
  refine ⟨measurable_join, ?_⟩
  have h := mp_pp hv hd
  conv_lhs => rw [← h.map_eq, Measure.map_map measurable_join h.measurable]
  conv_rhs => rw [← Measure.map_id (μ := Dl v d)]
  refine Measure.map_congr ?_
  filter_upwards [S04L3.ae_good' v hd] with p hp
  exact join_self hp

/-- **The radial path seen from its last zero** is the radial path of the last-zero chart. -/
theorem mp_recL (hv : 0 < v) (hd : 0 < d) : MeasurePreserving recL (radF v d) (radZ v d) := by
  refine ⟨measurable_recL, ?_⟩
  have hB := S04L3.bridgeLaw_mass hv hd
  have hf : MeasurePreserving S04L3.flip (Lev.bridgeLaw v d) (Lev.bridgeLaw v d) := ⟨S04L3.measurable_flip, S04L3.map_flip hv hd⟩
  have h1 := (Measure.measurePreserving_swap.comp (mp_pp hv hd)).prod (MeasurePreserving.id (Cl v d))
  have h2 := measurePreserving_prodAssoc (Cl v d) (Lev.bridgeLaw v d) (Cl v d)
  have h3 := (MeasurePreserving.id (Cl v d)).prod ((mp_join hv hd).comp (hf.prod (MeasurePreserving.id (Cl v d))))
  have h4 := (mp_two _ _).comp (h3.comp (h2.comp h1))
  conv_lhs => rw [radF, Measure.map_map measurable_recL measurable_two]
  refine (Measure.map_congr ?_).trans h4.map_eq
  filter_upwards [ae_Gd hv hd.le, Measure.quasiMeasurePreserving_fst.ae (S04L3.ae_good' v hd)] with q hq hg
  exact recL_two hq hg

/-! ## The last-zero chart on the sample space -/

theorem mp_neg : MeasurePreserving (fun w : HalfPath => -w) wiener wiener := by
  have h := S04B1.map_toPath_eq_wiener (B := fun t (w : HalfPath) => -w t) S04B1.isPreBrownianReal_coord.neg
    (fun t => (ContinuousMap.measurable_eval t).neg) (F := fun w => -w) fun _ _ => rfl
  exact ⟨h.1, h.2⟩

/-- The two half-paths of the last-zero chart. -/
def hz (v d : ℝ) (b : TwoSided) : HalfPath × HalfPath := (S04B1.rPath v d b.2.1, S04L1.lin v d 0 (-b.1))

theorem mp_hz (v d : ℝ) : MeasurePreserving (hz v d) twoSided ((Cl v d).prod (Dl v d)) :=
  Measure.measurePreserving_swap.comp ((mp_hp v d).comp (mp_neg.prod (MeasurePreserving.id _)))

theorem lastZero_eq {b : TwoSided} (h : b.1 0 = 0 ∧ condPos v d b.2.1 0 = 0) : Anc.lastZero v d b = two (hz v d b) := by
  have h1 : (hz v d b).2 0 = 0 := by
    show 0 + √v * -b.1 0 + d * ((0 : ℝ≥0) : ℝ) = 0
    rw [h.1]; simp
  funext x
  unfold Anc.lastZero
  split_ifs with hx
  · exact (two_nonneg (p := (hz v d b).1) (r := (hz v d b).2) h1 hx).symm
  · refine Eq.trans ?_ (two_nonpos (p := (hz v d b).1) (r := (hz v d b).2) h.2 (not_le.1 hx).le).symm
    show _ = -(0 + √v * -b.1 (-x).toNNReal + d * ((-x).toNNReal : ℝ))
    rw [Real.coe_toNNReal (-x) (by linarith [not_le.1 hx])]; ring

end MoT.S04L4
