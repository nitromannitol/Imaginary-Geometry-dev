import MoT.S09B2BJ

/-!
# Piece 9b2b, part K: the samples of the coupling satisfy `Close` (`12-inward.tex` lines 50 to 85)

`Nice`: what holds for almost every sample, for all levels `b` at once. `cof` is the sequence in the correction beyond the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Anc6 S03F3 S03F5 S09D2 S03S2

variable {γ d : ℝ}

/-- The wedge field of the sample. -/
def wf (γ d : ℝ) (β : TwoSided) (Y : HField) : HField := radField γ (firstHit 2 d β) Y

/-- The good samples: `a` the modes at the cut, `β` the radial sample, `Y` the lateral field with modes `y`. -/
structure Nice (γ d : ℝ) (q : Smp) (Y : HField) : Prop where
  cont : Continuous (firstHit 2 d q.1.2)
  shifted : ∀ m b : ℝ, m < b → ∀ u : ℝ≥0, S09B1.shifted 2 d m b q.1.2 u = b + firstHit 2 d q.1.2 ((u : ℝ) - S04B1.hitT 2 d (b - m) q.1.2)
  far : ∀ m : ℝ, Tendsto (fun b => S04B1.hitT 2 d (b - m) q.1.2) atTop atTop
  chart : ∀ T a : ℝ, chg γ hWin (mulChart (Real.exp T)) (shift (radField γ (firstHit 2 d q.1.2) Y) (-a)) =
    radField γ (seenFrom (firstHit 2 d q.1.2) Y T a).1 (seenFrom (firstHit 2 d q.1.2) Y T a).2
  modes : CosSeries q.2 Y
  cut : Gr fun m => q.1.1 (m + 1)
  good : Sk03.AreaGood γ (wf γ d q.1.2 Y)
  grows : Sk04.Grows fun x => qArea γ (wf γ d q.1.2 Y) (Metric.ball 0 x)

/-- The modes at the cut less those of the wedge at the same place. -/
def cof (d b : ℝ) (q : Smp) : ℕ → ℝ := (fun m => q.1.1 (m + 1)) - fun n => movY (-tim d b q.1) q.2 n 0

/-- The correction beyond the cut. -/
def cor (d b : ℝ) (q : Smp) (z : ℂ) : ℝ := dcyM (cof d b q) (Complex.log z)

theorem cor_cont (d b : ℝ) (q : Smp) : ContinuousOn (cor d b q) (points outH) := (dcyM_right _).comp conf_out.diff.continuousOn conf_out.maps

theorem cor_bd (d b : ℝ) (q : Smp) {z : ℂ} (hz : Real.exp 1 ≤ ‖z‖) : |cor d b q z| ≤ (size (cof d b q)).toReal * (Real.exp 1 / ‖z‖) := by
  have h0 : 0 < ‖z‖ := (Real.exp_pos 1).trans_le hz
  have h1 : 1 ≤ (Complex.log z).re := by rw [Complex.log_re]; exact (Real.le_log_iff_exp_le h0).2 hz
  refine (dcyM_bound _ h1).trans (le_of_eq ?_)
  rw [Complex.log_re, neg_sub, Real.exp_sub, Real.exp_log h0]

/-- The field beyond the cut, for one level. -/
theorem Nice.glue_eq {q : Smp} {Y : HField} (N : Nice γ d q Y) (b : ℝ) {G : Fld rightStrip} (hG : HalfSeries (paths d b q).2.1 (paths d b q).2.2 G) :
    glue γ d q.1.1 G = restrictField outH (dl γ (Real.exp (-tim d b q.1)) (wf γ d q.1.2 Y)) + regular outH fun z => lvl b q.1.1 + cor d b q z := by
  refine ident (L := lvl b q.1.1) hG N.modes N.cont N.cut (fun u => ?_) N.chart
  show S09B1.shifted 2 d (q.1.1 0) (lvl b q.1.1) q.1.2 u - q.1.1 0 - d * u = _
  rw [N.shifted _ _ (lvl_gt b q.1.1)]
  rfl

theorem Nice.growK {q : Smp} {Y : HField} (N : Nice γ d q Y) (hγ : γ ∈ Ioo 0 2) {b : ℝ} {k : HField} (G : GoodK γ k)
    (e : restrictField outH k = restrictField outH (dl γ (Real.exp (-tim d b q.1)) (wf γ d q.1.2 Y)) + regular outH fun z => lvl b q.1.1 + cor d b q z) :
    GrowK γ k := by
  refine grow_of hγ G N.good N.grows (M := |lvl b q.1.1| + (size (cof d b q)).toReal) (continuousOn_const.add (cor_cont d b q)) (fun z _ hz => ?_) e
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((cor_bd d b q hz).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg ?_)))
  exact (div_le_one ((Real.exp_pos 1).trans_le hz)).2 hz

theorem lvl_eq {a : ℕ → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) : ∀ᶠ j in atTop, lvl (b j) a = b j :=
  (hb.eventually_ge_atTop (a 0 + 1)).mono fun _ h => max_eq_left h

theorem Nice.tim_far {q : Smp} {Y : HField} (N : Nice γ d q Y) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) : Tendsto (fun j => tim d (b j) q.1) atTop atTop := by
  have h := NNReal.tendsto_coe_atTop.2 ((N.far (q.1.1 0)).comp hb)
  refine h.congr' ((lvl_eq (a := q.1.1) hb).mono fun j hj => ?_)
  show ((S04B1.hitT 2 d (b j - q.1.1 0) q.1.2 : ℝ≥0) : ℝ) = ((S04B1.hitT 2 d (lvl (b j) q.1.1 - q.1.1 0) q.1.2 : ℝ≥0) : ℝ)
  rw [hj]

/-- **The glued fields are close to the wedge.** -/
theorem Nice.close {q : Smp} {Y : HField} (N : Nice γ d q Y) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {k : ℕ → HField} (G : ∀ j, GoodK γ (k j))
    (e : ∀ j, restrictField outH (k j) = restrictField outH (dl γ (Real.exp (-tim d (b j) q.1)) (wf γ d q.1.2 Y)) +
      regular outH fun z => lvl (b j) q.1.1 + cor d (b j) q z)
    (small : Tendsto (fun j => qArea γ (k j) (Metric.closedBall 0 (Real.exp 1)) * ENNReal.ofReal (Real.exp (γ * -b j))) atTop (𝓝 0))
    (mid : Tendsto (fun j => ENNReal.ofReal (Real.exp (γ * (size (cof d (b j) q)).toReal)) *
      qArea γ (wf γ d q.1.2 Y) (Metric.ball 0 (Real.exp (-tim d (b j) q.1 / 2)))) atTop (𝓝 0))
    (tail : Tendsto (fun j => ENNReal.ofReal (size (cof d (b j) q)).toReal * ENNReal.ofReal (Real.exp (-tim d (b j) q.1 / 2))) atTop (𝓝 0)) :
    Close γ (wf γ d q.1.2 Y) (fun j => shift (k j) (-b j)) (fun j => tim d (b j) q.1) (fun j => (size (cof d (b j) q)).toReal) fun j => cor d (b j) q where
  good := N.good
  grows := N.grows
  lim j := (area_shift_any (G j).lim _).1
  far := N.tim_far hb
  nonneg _ := ENNReal.toReal_nonneg
  cont j := cor_cont d (b j) q
  bd j z _ hz := cor_bd d (b j) q hz
  agree := by
    filter_upwards [lvl_eq (a := q.1.1) hb] with j hj
    have c1 : LocallyIntegrableOn (fun _ : ℂ => -b j) (points hWin) := loc_cont continuousOn_const
    have c2 : LocallyIntegrableOn (fun _ : ℂ => -b j) (points outH) := loc_cont continuousOn_const
    have c3 : LocallyIntegrableOn (fun z => lvl (b j) q.1.1 + cor d (b j) q z) (points outH) := loc_cont (continuousOn_const.add (cor_cont d (b j) q))
    show restrictField outH (k j + regular hWin fun _ => -b j) = _
    rw [rest_add out_le, rest_reg out_le c1, e j, add_assoc, ← reg_add c3 c2]
    congr 1
    refine reg_congr fun z _ => ?_
    show lvl (b j) q.1.1 + cor d (b j) q z + -b j = _
    rw [hj]; ring
  small := by
    refine small.congr fun j => ?_
    rw [(area_shift_any (G j).lim _).2, Measure.smul_apply, smul_eq_mul, mul_comm]
  mid := mid
  tail := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail
    refine h.congr fun j => ?_
    show (ENNReal.ofReal _ * ENNReal.ofReal _).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end MoT.S09B2B
