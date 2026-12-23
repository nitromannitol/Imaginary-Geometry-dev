import IGBlueprint.Lib.N49_2FinCvw
import IGBlueprint.Lib.N49_2FinLwS
import IGBlueprint.Lib.N49_2FinPrj
import IGBlueprint.Lib.N59_2FinCover
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 49.2, step `CovStep`: the disk of the target does not depend on the chart at the root

`chart_turn`: the chart of the disk at `bk x v`, turned by its start angle and moved back to the half-plane, is the chart at `v`. `norm_field`:
so the turned field in the disk does not depend on `x`. `rule_norm`, `curve_norm`: the rule and the curve of the branch through the turned path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh dh_mem one_sub_ne injOn_dh diskToHalf_pt sub_star_ne points_dWin)
open IGBlueprint.Lib.N49_1Fin (dtf_eq dh_diff lift1)
open IGBlueprint.Lib.N36_2Fin (pth)
open IGBlueprint.Lib.N36_2Fin.Rad (rot bij_turn turn_mem cis_add cis_mul_neg cis_neg_mul dom_turn)

variable {K x : ℝ} {s : Side} {v w ζ : ℂ} {r r' : Radial}

theorem star_ne_H (hv : v ∈ H) : star v ≠ 0 := star_ne_zero.2 (ne_zero_H hv)

theorem cis_start (hv : v ∈ H) : cis (2 * v.arg) = v / star v := by rw [eq_div_iff (star_ne_H hv)]; exact N59_2Fin.star_mul_cis v

theorem bk_star (x : ℝ) (v : ℂ) : star (bk x v) = bk x (star v) := by
  unfold bk
  rw [star_neg, star_inv₀, star_sub]
  congr 3
  exact Complex.conj_ofReal x

/-- **The chart at the target, turned.** -/
theorem chart_turn (x : ℝ) (hv : v ∈ H) (hζ : ζ ∈ D) : rtc x (dh (bk x v) (cis (2 * (bk x v).arg) * ζ)) = dh v ζ := by
  have hq := bk_mem hv x
  have h1 := one_sub_ne (turn_mem (2 * (bk x v).arg) hζ)
  have h2 := one_sub_ne hζ
  have a1 : v - x ≠ 0 := ne_zero_H (sub_real_H hv x)
  have a2 : star v - x ≠ 0 := by
    have := star_ne_zero.2 a1
    rwa [star_sub, show star (x:ℂ) = x from Complex.conj_ofReal x] at this
  have h3 : dh (bk x v) (cis (2 * (bk x v).arg) * ζ) ≠ 0 := ne_zero_H (dh_mem hq (turn_mem _ hζ))
  rw [cis_start hq, bk_star] at h1
  unfold rtc dh at *
  rw [cis_start hq, bk_star] at h3 ⊢
  unfold bk at *
  have e1 : (-(v - (x:ℂ))⁻¹) / (-(star v - (x:ℂ))⁻¹) = (star v - x) / (v - x) := by field_simp
  rw [e1] at h1 h3 ⊢
  have b1 : v - x - (star v - x) * ζ ≠ 0 := by
    intro h; apply h1
    field_simp; linear_combination h
  have e2 : (-(v - (x:ℂ))⁻¹ - (star v - x) / (v - x) * ζ * -(star v - (x:ℂ))⁻¹) / (1 - (star v - x) / (v - x) * ζ) =
      -(1 - ζ) / (v - x - (star v - x) * ζ) := by
    field_simp
    ring
  rw [e2, inv_div]
  field_simp
  ring

theorem root_dh {z : ℂ} (hz : z ∈ H) : rootMap x (pt z) = pt (rtc x z) := by
  rw [rootMap_pt x hz]; unfold rtc; congr 1; ring

theorem cont_rootMap (x : ℝ) : Continuous (rootMap x) := (cont_translate _).comp cont_exchange

/-- The same on the closed disk. -/
theorem chart_clos (x : ℝ) (hv : v ∈ H) (hζ : ζ ∈ closure D) :
    rootMap x (diskToHalf (bk x v) (pt (cis (2 * (bk x v).arg) * ζ))) = diskToHalf v (pt ζ) := by
  have hq := bk_mem hv x
  have h1 : Continuous fun ζ : ℂ => rootMap x (diskToHalf (bk x v) (pt (cis (2 * (bk x v).arg) * ζ))) :=
    (cont_rootMap x).comp ((N59_2Fin.continuous_diskToHalf _ hq).comp (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)))
  have h2 : Continuous fun ζ : ℂ => diskToHalf v (pt ζ) := (N59_2Fin.continuous_diskToHalf _ hv).comp OnePoint.continuous_coe
  refine (Set.EqOn.closure (s := D) (fun ζ hζ => ?_) h1 h2) hζ
  have n1 : ∀ {z : ℂ}, z ∈ D → z ≠ 1 := fun hz e => one_sub_ne hz (by rw [e, sub_self])
  show rootMap x (diskToHalf (bk x v) (pt (cis (2 * (bk x v).arg) * ζ))) = diskToHalf v (pt ζ)
  rw [diskToHalf_pt (n1 (turn_mem _ hζ)), diskToHalf_pt (n1 hζ), root_dh (dh_mem hq (turn_mem _ hζ)), chart_turn x hv hζ]

/-! ### The field -/

/-- The argument of the chart. -/
theorem arg_chart {q : ℂ} (hq : q ∈ H) (hζ : ζ ∈ D) :
    (dh q (cis (2 * q.arg) * ζ)).arg = q.arg + (1 - ζ).arg - (1 - cis (2 * q.arg) * ζ).arg := by
  have h1 := one_sub_ne (turn_mem (2 * q.arg) hζ)
  have h2 := one_sub_ne hζ
  have hm := dh_mem hq (turn_mem (2 * q.arg) hζ)
  have e : dh q (cis (2 * q.arg) * ζ) = q * (1 - ζ) / (1 - cis (2 * q.arg) * ζ) := by
    unfold dh
    congr 1
    have := N59_2Fin.star_mul_cis q
    linear_combination (-ζ) * this
  have a1 := N27_1Fin.argOf_div' (N27_2.arg_mul (N27_3Fin.argOf_arg (ne_zero_H hq)) (N27_3Fin.argOf_arg h2)) (N27_3Fin.argOf_arg h1)
  rw [← e] at a1
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff a1 (N27_3Fin.argOf_arg (ne_zero_H hm))
  have b : ∀ {z : ℂ}, z ∈ D → |(1 - z).arg| < π/2 := fun {z} hz => by
    refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    have := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    show 0 < 1 - z.re
    linarith [(abs_lt.1 this).2]
  have b1 := abs_lt.1 (b hζ)
  have b2 := abs_lt.1 (b (turn_mem (2 * q.arg) hζ))
  have c : ∀ {z : ℂ}, z ∈ H → z.arg ∈ Ioo 0 π := fun {z} hz => N49_1Fin.arg_mem hz
  have b3 := c hq
  have b4 := c hm
  have hp := Real.pi_pos
  unfold fullTurn at hn
  have h0 : n = 0 := by
    have k1 : (n:ℝ) * (2*π) < 1 * (2 * π) := by linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    have k2 : (-1) * (2*π) < (n:ℝ) * (2 * π) := by linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    have k3 := lt_of_mul_lt_mul_right k1 (by positivity)
    have k4 := lt_of_mul_lt_mul_right k2 (by positivity)
    have k5 : n < 1 := by exact_mod_cast k3
    have k6 : -1 < n := by exact_mod_cast k4
    omega
  rw [h0] at hn
  push_cast at hn
  linarith

/-- The turned field in the disk. -/
def nd (K x : ℝ) (v : ℂ) (h : HField) : DiskField :=
  rot (2 * (bk x v).arg) (chi K * -(2 * (bk x v).arg)) (diskTargetField K (bk x v) (rootSigned K x h))

theorem nd_eq (hK : 0 < K) (x : ℝ) (hv : v ∈ H) (h : HField) :
    nd K x v h = -pullAdd dWin (dh v) (fun z => -(2 * chi K * (1 - z).arg) - period (dual K) + chi K * (π / 2)) h := by
  have hq := bk_mem hv x
  set q := bk x v with hqd
  have hc : chi (dual K) = -chi K := by linarith [N72_10Fin.chi_neg_dual hK]
  have d1 : DifferentiableOn ℂ (dh q) (points dWin) := points_dWin ▸ dh_diff
  have d2 : InjOn (dh q) (points dWin) := points_dWin ▸ injOn_dh hq
  have d3 : MapsTo (dh q) (points dWin) (points hWin) := points_dWin ▸ fun z hz => dh_mem hq hz
  have l1 : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) (points dWin) := points_dWin ▸ lift1 K
  have l1' : ContinuousOn (fun z : ℂ => -(-chi K * (π/2 - 2 * (1 - z).arg))) (points dWin) := l1.neg
  have t := bij_turn (2 * q.arg)
  have e1 : diskTargetField K q (rootSigned K x h) =
      -pullAdd dWin (rtc x ∘ dh q) (fun z => rta K (dh q z) + -(-chi K * (π/2 - 2 * (1 - z).arg))) h := by
    rw [dtf_eq, rs_eq, N34_5FinDsk.pull_neg d1 d2 d3 l1]
    rw [N4_6FieldCompose.pullAdd_comp (rtc_bij x).1 (rtc_bij x).2.injOn (rtc_bij x).2.mapsTo (rta_cont K) d1 d2 d3 l1']
  have f1 : DifferentiableOn ℂ (rtc x ∘ dh q) (points dWin) := (rtc_bij x).1.comp d1 d3
  have f2 : InjOn (rtc x ∘ dh q) (points dWin) := (rtc_bij x).2.injOn.comp d2 d3
  have f3 : MapsTo (rtc x ∘ dh q) (points dWin) (points hWin) := (rtc_bij x).2.mapsTo.comp d3
  have f4 : ContinuousOn (fun z => rta K (dh q z) + -(-chi K * (π/2 - 2 * (1 - z).arg))) (points dWin) :=
    ((rta_cont K).comp d1.continuousOn d3).add l1'
  have l2 : ContinuousOn (fun _ : ℂ => chi K * -(2 * q.arg)) (points dWin) := continuousOn_const
  have l3 : ContinuousOn (fun _ : ℂ => -(chi K * -(2 * q.arg))) (points dWin) := continuousOn_const
  unfold nd rot
  rw [← hqd, e1, N34_5FinDsk.pull_neg t.1 t.2.injOn t.2.mapsTo l2, N4_6FieldCompose.pullAdd_comp f1 f2 f3 f4 t.1 t.2.injOn t.2.mapsTo l3]
  refine congrArg Neg.neg (N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h)
  · rw [points_dWin] at hz; exact chart_turn x hv hz
  · rw [points_dWin] at hz
    show rta K (dh q (cis (2 * q.arg) * z)) + -(-chi K * (π/2 - 2 * (1 - cis (2 * q.arg) * z).arg)) + -(chi K * -(2 * q.arg)) = _
    unfold rta
    rw [arg_chart hq hz, hc]
    ring

/-! ### The rule and the curve -/

/-- The path `r'` is the path `r`, turned by the start angles. -/
structure Tn (i : ℕ) (a a' : ℝ) (r r' : Radial) : Prop where
  W : ∀ t, r.W t - a = r'.W t - a'
  V : ∀ t, r.V i t - a = r'.V i t - a'

variable {a a' : ℝ} {i : ℕ}

theorem Tn.dom (h : Tn i a a' r r') (t : ℝ≥0) : cis a * ζ ∈ r.dom t ↔ cis a' * ζ ∈ r'.dom t := by
  have e : r.W = fun t => r'.W t + (a - a') := funext fun t => by linarith [h.W t]
  show cis a * ζ ∈ radialDomain r.W t ↔ _
  rw [e, dom_turn, ← mul_assoc, ← cis_add, show -(a - a') + a = a' by ring]
  rfl

theorem Tn.tip (h : Tn i a a' r r') (hc : Continuous r'.W) (g : ∀ t, diskGenerated r.W t) (g' : ∀ t, diskGenerated r'.W t) (t : ℝ≥0) :
    cis (-a) * r.tip t = cis (-a') * r'.tip t := by
  have e : r.W = fun t => (a - a') + r'.W t := funext fun t => by linarith [h.W t]
  have h1 := N20_1.radialTip_rotate hc (g' t) (a - a') (by rw [← e]; exact g t)
  rw [← e] at h1
  show cis (-a) * radialTip r.W t = _
  rw [h1, ← mul_assoc, ← cis_add, show -a + (a - a') = -a' by ring]
  rfl

theorem turn_clos (c : ℝ) {z : ℂ} (hz : z ∈ closure D) : cis c * z ∈ closure D := by
  rw [closD] at *
  rw [mem_closedBall_zero_iff] at *
  rw [norm_mul, N36_2Fin.Rad.norm_cis, one_mul]; exact hz

theorem rule_norm (x : ℝ) (hv : v ∈ H) (hw : w ∈ H) (g : HField) : RuleR K s (bk x v) (bk x w) g ↔ ∃ ζ ∈ D, diskToHalf v (pt ζ) = pt w ∧
    (∃ t, cis (2 * (bk x v).arg) * ζ ∉ (RR K s (bk x v) g).dom t) ∧
    (RR K s (bk x v) g).V (ix s) (sInf {t | cis (2 * (bk x v).arg) * ζ ∉ (RR K s (bk x v) g).dom t}) -
      (RR K s (bk x v) g).W (sInf {t | cis (2 * (bk x v).arg) * ζ ∉ (RR K s (bk x v) g).dom t}) ∈ Ioo 0 (2*π) := by
  have key : ∀ ζ ∈ D, diskToHalf (bk x v) (pt (cis (2 * (bk x v).arg) * ζ)) = pt (bk x w) ↔ diskToHalf v (pt ζ) = pt w := fun ζ hζ => by
    rw [← chart_clos x hv (subset_closure hζ), ← rootBack_pt x hw]
    constructor
    · intro h; rw [h, rootMap_rootBack]
    · intro h; rw [← h, rootBack_rootMap]
  constructor
  · rintro ⟨ζ, h1, h2, h3, h4⟩
    have e : cis (2 * (bk x v).arg) * (cis (-(2 * (bk x v).arg)) * ζ) = ζ := by rw [← mul_assoc, cis_mul_neg, one_mul]
    refine ⟨cis (-(2 * (bk x v).arg)) * ζ, turn_mem _ h1, (key _ (turn_mem _ h1)).1 (by rw [e]; exact h2), ?_⟩
    rw [e]; exact ⟨h3, h4⟩
  · rintro ⟨ζ, h1, h2, h3, h4⟩
    exact ⟨_, turn_mem _ h1, (key _ h1).2 h2, h3, h4⟩

/-- **The rule does not see the turn.** -/
theorem rule_turn {x x' : ℝ} (hv : v ∈ H) (hw : w ∈ H) {g g' : HField}
    (h : Tn (ix s) (2 * (bk x v).arg) (2 * (bk x' v).arg) (RR K s (bk x v) g) (RR K s (bk x' v) g')) :
    RuleR K s (bk x v) (bk x w) g ↔ RuleR K s (bk x' v) (bk x' w) g' := by
  rw [rule_norm x hv hw, rule_norm x' hv hw]
  simp only [h.dom]
  have e : ∀ t, (RR K s (bk x v) g).V (ix s) t - (RR K s (bk x v) g).W t = (RR K s (bk x' v) g').V (ix s) t - (RR K s (bk x' v) g').W t :=
    fun t => by linarith [h.W t, h.V t]
  simp only [e]

theorem curve_norm (x : ℝ) (hv : v ∈ H) {g : HField} (F : FineR s (bk x v) (RR K s (bk x v) g)) :
    (TR K s (bk x v) g).map (rootMap x) = Curve.ofFun fun u => if u < 1 then
      diskToHalf v (pt (cis (-(2 * (bk x v).arg)) * (RR K s (bk x v) g).tip (u/(1-u)).toNNReal)) else diskToHalf v (pt 0) := by
  have hq := bk_mem hv x
  have hG : N36_2Fin.Good (RR K s (bk x v) g) := ⟨F.life, F.valid, F.tends, F.cW⟩
  rw [show TR K s (bk x v) g = _ from branch_int hq g, N61_1.map_comp_curve (N59_2Fin.continuous_diskToHalf _ hq) (cont_rootMap x)]
  have e : (RR K s (bk x v) g).path = Curve.ofFun (pth (RR K s (bk x v) g)) := rfl
  rw [e, N5_2.map_ofFun hG.cont ((cont_rootMap x).comp (N59_2Fin.continuous_diskToHalf _ hq))]
  congr 1
  funext u
  have key : ∀ z ∈ closure D, rootMap x (diskToHalf (bk x v) (pt z)) = diskToHalf v (pt (cis (-(2 * (bk x v).arg)) * z)) := fun z hz => by
    rw [← chart_clos x hv (turn_clos _ hz), ← mul_assoc, cis_mul_neg, one_mul]
  show rootMap x (diskToHalf (bk x v) (if u < 1 then _ else _)) = _
  split_ifs with h
  · exact key _ (N23_1Fin.tip_mem_closure F.cW (hG.gen _))
  · rw [key _ (subset_closure (Metric.mem_ball_self one_pos)), mul_zero]

/-- **The curve does not see the turn.** -/
theorem curve_turn {x x' : ℝ} (hv : v ∈ H) {g g' : HField} (F : FineR s (bk x v) (RR K s (bk x v) g)) (F' : FineR s (bk x' v) (RR K s (bk x' v) g'))
    (h : Tn (ix s) (2 * (bk x v).arg) (2 * (bk x' v).arg) (RR K s (bk x v) g) (RR K s (bk x' v) g')) :
    (TR K s (bk x v) g).map (rootMap x) = (TR K s (bk x' v) g').map (rootMap x') := by
  rw [curve_norm x hv F, curve_norm x' hv F']
  simp only [h.tip F'.cW F.gen F'.gen]

end IGBlueprint.Lib.N49_2Fin
