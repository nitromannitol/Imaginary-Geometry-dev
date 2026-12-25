import MoT.S04B4B
import MoT.S04L3
import MoT.S04B1M
import MoT.S04L2

/-!
# B4, part C: the first-hit chart read backwards from its last zero is the motion with drift `-d`

From Lemma L3 (`S04L3.map_split`, `map_flip`): the path before the last zero, reversed and negated, keeps its law; the negative half of the chart is `-R^{v,d}`,
independent, as the path after the last zero is `R^{v,d}`. So `-Y_{L-t}` has the law of `√v w + d t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B4

open S04B1

/-- A path stopped at `T`, continued by `r`. -/
def glue (q : (ℝ≥0 × HalfPath) × HalfPath) : HalfPath := ⟨fun t => q.1.2 t + q.2 (t - q.1.1), by fun_prop⟩

theorem measurable_glue : Measurable glue :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (show Continuous fun q : (ℝ≥0 × HalfPath) × HalfPath => q.1.2 t + q.2 (t - q.1.1) by fun_prop).measurable

variable {v d : ℝ}

theorem glue_split {x : HalfPath} (hx : S04L3.Good x) : glue (S04L3.pre 0 x, S04L3.post 0 x) = x := by
  ext t
  show x (min t (Lev.lastVisit x 0)) + (x (Lev.lastVisit x 0 + (t - Lev.lastVisit x 0)) - 0) = x t
  rcases le_total t (Lev.lastVisit x 0) with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero, hx.apply_zero]; ring
  · rw [min_eq_right h, add_tsub_cancel_of_le h, hx.apply_zero]; ring

theorem map_glue (hv : 0 < v) (hd : 0 < d) : ((Lev.bridgeLaw v d).prod (Lev.condPosLaw v d)).map glue = Lev.driftLaw v d 0 := by
  rw [← S04L3.map_split hv hd, Measure.map_map measurable_glue (S04L3.measurable_pre0.prodMk S04L3.measurable_post0)]
  conv_rhs => rw [← Measure.map_id (μ := Lev.driftLaw v d 0)]
  refine Measure.map_congr ?_
  filter_upwards [S04L3.ae_good' v hd] with x hx
  exact glue_split hx

/-- The two halves of the reversed chart, negated. -/
def halves (v d : ℝ) (b : TwoSided) : (ℝ≥0 × HalfPath) × HalfPath := (S04L3.flip (S04L3.pre 0 (S04L1.lin v d 0 b.1)), rPath v d b.2.1)

theorem measurable_halves (v d : ℝ) : Measurable (halves v d) :=
  ((S04L3.measurable_flip.comp S04L3.measurable_pre0).comp ((S04L1.measurable_lin_right v d 0).comp measurable_fst)).prodMk
    ((measurable_rPath v d).comp measurable_snd.fst)

theorem map_lin (v d : ℝ) : wiener.map (S04L1.lin v d 0) = Lev.driftLaw v d 0 := by rw [S04L1.driftLaw_eq, S04L1.wiener_eq]

theorem map_halves (hv : 0 < v) (hd : 0 < d) : twoSided.map (halves v d) = (Lev.bridgeLaw v d).prod (Lev.condPosLaw v d) := by
  have := isProbabilityMeasure_condPosLaw v d
  have := S04L3.bridgeLaw_mass hv hd
  have h1 : MeasurePreserving (fun w => S04L3.flip (S04L3.pre 0 (S04L1.lin v d 0 w))) wiener (Lev.bridgeLaw v d) := by
    refine ⟨(S04L3.measurable_flip.comp S04L3.measurable_pre0).comp (S04L1.measurable_lin_right v d 0), ?_⟩
    have e : (fun w => S04L3.flip (S04L3.pre 0 (S04L1.lin v d 0 w))) = S04L3.flip ∘ S04L3.pre 0 ∘ S04L1.lin v d 0 := rfl
    rw [e, ← Measure.map_map S04L3.measurable_flip (S04L3.measurable_pre0.comp (S04L1.measurable_lin_right v d 0)),
      ← Measure.map_map S04L3.measurable_pre0 (S04L1.measurable_lin_right v d 0), map_lin, S04L3.map_pre hv hd, S04L3.map_flip hv hd]
  have h2 := (h1.prod (MeasurePreserving.id (Lev.condPosLaw v d))).comp (Measure.measurePreserving_swap.comp (measurePreserving_pair v d))
  exact h2.map_eq

/-- The chart read backwards from its last zero, raised by `x₀`. -/
def revPath (v d x₀ : ℝ) (b : TwoSided) : HalfPath := ⟨fun t => x₀ - glue (halves v d b) t, by fun_prop⟩

/-- `x₀ - √v w - d t`. -/
def downPath (v d x₀ : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => x₀ - S04L1.lin v d 0 w t, by fun_prop⟩

theorem measurable_sub (x₀ : ℝ) : Measurable fun x : HalfPath => (⟨fun t => x₀ - x t, by fun_prop⟩ : HalfPath) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_const.sub (ContinuousMap.measurable_eval t)

theorem measurable_revPath (v d x₀ : ℝ) : Measurable (revPath v d x₀) :=
  (measurable_sub x₀).comp (measurable_glue.comp (measurable_halves v d))

theorem measurable_downPath (v d x₀ : ℝ) : Measurable (downPath v d x₀) := (measurable_sub x₀).comp (S04L1.measurable_lin_right v d 0)

theorem map_revPath (hv : 0 < v) (hd : 0 < d) (x₀ : ℝ) : twoSided.map (revPath v d x₀) = wiener.map (downPath v d x₀) := by
  have e1 : revPath v d x₀ = (fun x : HalfPath => (⟨fun t => x₀ - x t, by fun_prop⟩ : HalfPath)) ∘ glue ∘ halves v d := rfl
  have e2 : downPath v d x₀ = (fun x : HalfPath => (⟨fun t => x₀ - x t, by fun_prop⟩ : HalfPath)) ∘ S04L1.lin v d 0 := rfl
  rw [e1, e2, ← Measure.map_map (measurable_sub x₀) (measurable_glue.comp (measurable_halves v d)),
    ← Measure.map_map measurable_glue (measurable_halves v d), map_halves hv hd, map_glue hv hd,
    ← Measure.map_map (measurable_sub x₀) (S04L1.measurable_lin_right v d 0), map_lin]

theorem ext_downPath (v d x₀ : ℝ) (w : HalfPath) : ext (downPath v d x₀ w) = driftPath v (-d) x₀ fun t => -w t := by
  funext x
  simp only [ext, downPath, ContinuousMap.coe_mk, S04L1.lin, driftPath]
  ring

variable {γ : ℝ}

/-- **The reversed chart**, almost surely. -/
theorem ae_rev (hγ : 0 < γ) (hv : 0 < v) (hd : 0 < d) (x₀ : ℝ) :
    ∀ᵐ b ∂twoSided, ∃ L : ℝ, Rev γ v (firstHit v d b) L x₀ (revPath v d x₀ b) := by
  have hG : ∀ᵐ b ∂twoSided, S04L3.Good (S04L1.lin v d 0 b.1) := by
    have h : ∀ᵐ w ∂wiener, S04L3.Good (S04L1.lin v d 0 w) := by
      refine ae_of_ae_map (S04L1.measurable_lin_right v d 0).aemeasurable ?_
      rw [map_lin]; exact S04L3.ae_good' v hd
    exact measurePreserving_fst₁.quasiMeasurePreserving.ae h
  filter_upwards [hG, ae_zero v d, ae_twoGood (γ := γ) (fun _ hm => S04L2.last_passage hv hd.le hm) hγ hv hd.le] with b hb h0 hT
  set x := S04L1.lin v d 0 b.1 with hx
  set l := Lev.lastVisit x 0 with hl
  have hY : ∀ t : ℝ≥0, firstHit v d b t = x t := fun t => by
    rw [firstHit_of_nonneg b t.coe_nonneg, driftPath, Real.toNNReal_coe, hx]; simp only [S04L1.lin, ContinuousMap.coe_mk]
  refine ⟨l, hT, ?_, fun y hy => ?_, fun t => ?_⟩
  · rw [hY, hb.apply_zero]
  · rcases le_total y 0 with h | h
    · exact h.trans l.coe_nonneg
    · have h1 := hY ⟨y, h⟩
      exact le_csSup (hb.bdd 0) (h1.symm.trans hy)
  · show x₀ - (-x (min (l - t) l) + rPath v d b.2.1 (t - l)) = _
    rcases le_total t l with h | h
    · rw [← NNReal.coe_sub h, hY, tsub_eq_zero_of_le h, min_eq_left tsub_le_self, show rPath v d b.2.1 0 = 0 from h0.2]; ring
    · have h1 : (l : ℝ) - t ≤ 0 := sub_nonpos.2 (by exact_mod_cast h)
      rw [firstHit_of_nonpos h0 h1, tsub_eq_zero_of_le h, zero_min, hb.zero, neg_sub, ← NNReal.coe_sub h, Real.toNNReal_coe]
      show x₀ - (-0 + condPos v d b.2.1 (t - l)) = _
      ring

end MoT.S04B4
