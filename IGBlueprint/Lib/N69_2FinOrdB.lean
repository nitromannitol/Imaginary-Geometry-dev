import IGBlueprint.Lib.N69_2FinOrdA
import IGBlueprint.Lib.N69_2FinLog

/-!
# Node 69.2: the order of the double points of a landed ray

`A` is a landed curve with a simple logarithm `T`, which does not cross its past (`CurveFree`). The curve is continued below its landing point by a vertical
half-line. The logarithm `ln` of the longer path is a proper line, and `N69_2FinOrdA` gives **`turn_order`**: the pairs of times at which `T` differs by one
turn are in the same order in both entries.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_11Fin (prj)
open IGBlueprint.Lib.N62_7Fin (Slit LogLift bb bb_pt bb_inj sub_star_ne)

/-- The curve does not cross its past, before its end. -/
def CurveFree (A : Curve) (z : ℂ) : Prop := ∀ a b : ℝ, 0 < a → a < b → b < 1 → let y := fun r => value (A.run r)
  ¬ y '' Icc a b ⊆ insert z (y '' Ioc 0 a) ∧ ∀ (G : ℂ ≃ₜ ℂ) (ε : ℝ), (∀ w, G w ∈ ball (0 : ℂ) ε → (G w).im = 0 → w ∈ insert z (y '' Ioc 0 a)) →
    (∀ u ∈ Icc a b, G (y u) ∈ ball (0 : ℂ) ε) → (∀ u ∈ Icc a b, 0 ≤ (G (y u)).im) ∨ ∀ u ∈ Icc a b, (G (y u)).im ≤ 0

section Line

variable (A : Curve) (z : ℂ) (x : ℝ) (T : ℝ → ℂ)

/-- The logarithm seen from `z`. -/
def lgz (r : ℝ) : ℂ := T r + Complex.log (value (A.run r) - star z)

/-- The logarithm of the curve and of the half-line below its end. -/
def ln (u : ℝ) : ℂ := lgz A z T (Real.exp (min u 0)) + (Complex.log (x - (max u 0 : ℝ) * Complex.I - z) - Complex.log (x - z))

end Line

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

theorem exp_mem {u : ℝ} (h : u ≤ 0) : Real.exp u ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2 h⟩

theorem below_ne (hz : z ∈ H) {v : ℝ} (hv : 0 ≤ v) : (x : ℂ) - (v : ℝ) * Complex.I - z ∈ Complex.slitPlane := by
  right
  have h1 : (0 : ℝ) < z.im := hz
  have h2 : ((x : ℂ) - (v : ℝ) * Complex.I - z).im = -v - z.im := by simp
  rw [h2]; linarith

section Slit

variable (S : Slit A z x e p) (hT : LogLift z A T)
include S

theorem crv_pt {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : A.run r = pt (value (A.run r)) ∧ 0 ≤ (value (A.run r)).im := by
  obtain ⟨w, hw, e1⟩ := S.run_pt ⟨hr.1.le, hr.2⟩
  rw [e1]; exact ⟨rfl, hw⟩

theorem crv_half {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < (value (A.run r)).im := by
  obtain ⟨w, hw, e1⟩ := S.run_half ⟨hr.1.le, hr.2⟩
  rw [← e1]; exact hw

theorem crv_one : value (A.run 1) = x := by rw [S.run_one]; rfl

include hT

theorem exp_lgz {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : Complex.exp (lgz A z T r) = value (A.run r) - z := by
  obtain ⟨h1, h2⟩ := crv_pt S hr
  have h3 := sub_star_ne S.seed h2
  unfold lgz
  rw [Complex.exp_add, hT.exp r hr, Complex.exp_log h3, h1, bb_pt]
  exact div_mul_cancel₀ _ h3

theorem prj_neg {u : ℝ} (hu : u ≤ 0) : prj z (ln A z x T) u = value (A.run (Real.exp u)) := by
  show Complex.exp (ln A z x T u) + z = _
  unfold ln
  rw [min_eq_left hu, max_eq_right hu]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, sub_self, add_zero]
  rw [exp_lgz S hT (exp_mem hu)]; ring

theorem prj_pos {u : ℝ} (hu : 0 ≤ u) : prj z (ln A z x T) u = x - (u : ℝ) * Complex.I := by
  show Complex.exp (ln A z x T u) + z = _
  unfold ln
  have h1 := Complex.slitPlane_ne_zero (below_ne (x := x) S.seed hu)
  have h2 : (x : ℂ) - z ≠ 0 := by simpa using Complex.slitPlane_ne_zero (below_ne (x := x) S.seed le_rfl)
  rw [min_eq_right hu, max_eq_left hu, Real.exp_zero, Complex.exp_add, Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2,
    exp_lgz S hT ⟨one_pos, le_rfl⟩, crv_one S, mul_div_cancel₀ _ h2]
  ring

theorem ln_line : ProperLine (ln A z x T) := by
  have hz : (0 : ℝ) < z.im := S.seed
  have hval : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousAt (fun r => value (A.run r)) r := fun r hr => by
    obtain ⟨w, -, e1⟩ := S.run_pt hr
    exact ContinuousAt.comp (g := value) (_root_.IGBlueprint.Lib.WindSwap.continuousAt_value (by rw [e1]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run A).continuousAt
  have hc1 : ContinuousOn (lgz A z T) (Ioc 0 1) := by
    refine hT.cont.add (ContinuousOn.clog ((continuousOn_of_forall_continuousAt fun r hr => hval r ⟨hr.1.le, hr.2⟩).sub continuousOn_const) fun r hr => ?_)
    right
    have h2 := (crv_pt S hr).2
    have h3 : (value (A.run r) - star z).im = (value (A.run r)).im + z.im := by simp
    rw [h3]; linarith
  have re_eq : ∀ u, (ln A z x T u).re = Real.log ‖prj z (ln A z x T) u - z‖ := fun u => by
    show _ = Real.log ‖Complex.exp (ln A z x T u) + z - z‖
    rw [add_sub_cancel_right, Complex.norm_exp, Real.log_exp]
  refine ⟨?_, fun u v h => ?_, ?_, ?_⟩
  · refine (hc1.comp_continuous (Real.continuous_exp.comp (continuous_id.min continuous_const)) fun u => exp_mem (min_le_right _ _)).add
      (Continuous.sub ?_ continuous_const)
    exact Continuous.clog (by fun_prop) fun u => below_ne S.seed (le_max_right _ _)
  · have h1 : prj z (ln A z x T) u = prj z (ln A z x T) v := congrArg (fun w => Complex.exp w + z) h
    have mix : ∀ {a b : ℝ}, a ≤ 0 → 0 < b → prj z (ln A z x T) a ≠ prj z (ln A z x T) b := fun {a b} ha hb h2 => by
      rw [prj_neg S hT ha, prj_pos S hT hb.le] at h2
      have h3 := (crv_pt S (exp_mem ha)).2
      rw [h2] at h3; simp at h3; linarith
    rcases le_or_gt u 0 with hu | hu <;> rcases le_or_gt v 0 with hv | hv
    · have h2 := h1
      rw [prj_neg S hT hu, prj_neg S hT hv] at h2
      unfold ln at h
      rw [min_eq_left hu, min_eq_left hv, max_eq_right hu, max_eq_right hv] at h
      have h3 := add_right_cancel h
      unfold lgz at h3
      rw [h2] at h3
      exact Real.exp_injective (hT.inj (exp_mem hu) (exp_mem hv) (add_right_cancel h3))
    · exact absurd h1 (mix hu hv)
    · exact absurd h1.symm (mix hv hu)
    · rw [prj_pos S hT hu.le, prj_pos S hT hv.le] at h1
      have := congrArg Complex.im h1; simpa using this
  · have h1 : Tendsto (fun u => value (A.run (Real.exp u)) - z) atBot (𝓝 0) := by
      have h2 := (hval 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp Real.tendsto_exp_atBot
      rw [show A.run 0 = pt z from S.start] at h2
      have h3 := h2.sub_const z
      rwa [show value (pt z) = z from rfl, sub_self] at h3
    have h2 : Tendsto (fun u => ‖value (A.run (Real.exp u)) - z‖) atBot (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.norm, ?_⟩
      filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
      rw [mem_Ioi, ← exp_lgz S hT (exp_mem hu)]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
    refine (Real.tendsto_log_nhdsGT_zero.comp h2).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    show Real.log ‖_‖ = (ln A z x T u).re
    rw [re_eq, prj_neg S hT hu]
  · refine tendsto_atTop_mono' _ ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    show _ ≤ (ln A z x T u).re
    rw [re_eq, prj_pos S hT hu.le]
    refine Real.log_le_log hu ?_
    have h2 := Complex.abs_im_le_norm ((x : ℂ) - (u : ℝ) * Complex.I - z)
    have h3 : ((x : ℂ) - (u : ℝ) * Complex.I - z).im = -(u + z.im) := by simp; ring
    rw [h3, abs_neg, abs_of_pos (by linarith)] at h2; linarith

theorem ln_past (hF : CurveFree A z) : Past (ln A z x T) z := by
  refine ⟨ln_line S hT, fun a b hab hb => ?_, fun s t h hne => ?_⟩
  · have hexp : ∀ {c d : ℝ}, d ≤ 0 → prj z (ln A z x T) '' Icc c d = (fun r => value (A.run r)) '' Icc (Real.exp c) (Real.exp d) := fun {c d} hd => by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Real.exp u, ⟨Real.exp_le_exp.2 hu.1, Real.exp_le_exp.2 hu.2⟩, (prj_neg S hT (hu.2.trans hd)).symm⟩
      · rintro ⟨r, hr, rfl⟩
        have h0 : 0 < r := (Real.exp_pos _).trans_le hr.1
        have h1 : Real.log r ≤ d := (Real.log_le_iff_le_exp h0).2 hr.2
        exact ⟨Real.log r, ⟨(Real.le_log_iff_exp_le h0).2 hr.1, h1⟩, by rw [prj_neg S hT (h1.trans hd), Real.exp_log h0]⟩
    have hp : pastOf (prj z (ln A z x T)) z a = insert z ((fun r => value (A.run r)) '' Ioc 0 (Real.exp a)) := by
      unfold pastOf
      congr 1
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Real.exp u, ⟨Real.exp_pos _, Real.exp_le_exp.2 hu⟩, (prj_neg S hT ((mem_Iic.1 hu).trans (hab.trans hb).le)).symm⟩
      · rintro ⟨r, hr, rfl⟩
        have h1 : Real.log r ≤ a := (Real.log_le_iff_le_exp hr.1).2 hr.2
        exact ⟨Real.log r, h1, by rw [prj_neg S hT (h1.trans (hab.trans hb).le), Real.exp_log hr.1]⟩
    obtain ⟨h1, h2⟩ := hF (Real.exp a) (Real.exp b) (Real.exp_pos _) (Real.exp_lt_exp.2 hab) (Real.exp_lt_one_iff.2 hb)
    refine ⟨by rw [hexp hb.le, hp]; exact h1, fun G ε g1 g2 => ?_⟩
    rw [hp] at g1
    have mem : ∀ r ∈ Icc (Real.exp a) (Real.exp b), ∃ u ∈ Icc a b, prj z (ln A z x T) u = value (A.run r) := fun r hr => by
      have : value (A.run r) ∈ prj z (ln A z x T) '' Icc a b := by rw [hexp hb.le]; exact ⟨r, hr, rfl⟩
      exact this
    refine (h2 G ε g1 fun r hr => ?_).imp (fun h3 u hu => ?_) fun h3 u hu => ?_
    · obtain ⟨u, hu, e1⟩ := mem r hr
      show G (value (A.run r)) ∈ _
      rw [← e1]; exact g2 u hu
    all_goals
      rw [prj_neg S hT (hu.2.trans hb.le)]
      exact h3 _ ⟨Real.exp_le_exp.2 hu.1, Real.exp_le_exp.2 hu.2⟩
  · have key : ∀ {s t : ℝ}, prj z (ln A z x T) s = prj z (ln A z x T) t → s ≠ t → s < 0 := fun {s t} h hne => by
      by_contra hs
      rw [prj_pos S hT (not_lt.1 hs)] at h
      rcases lt_or_ge t 0 with ht | ht
      · rw [prj_neg S hT ht.le] at h
        have h1 := crv_half S ⟨Real.exp_pos t, Real.exp_lt_one_iff.2 ht⟩
        rw [← h] at h1; simp at h1; linarith [not_lt.1 hs]
      · rw [prj_pos S hT ht] at h
        exact hne (by have := congrArg Complex.im h; simpa using this)
    exact ⟨key h hne, key h.symm hne.symm⟩

/-- **The double points of one turn are in the same order at both visits.** -/
theorem turn_order (hF : CurveFree A z) {r r' s s' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Ioc (0 : ℝ) 1) (h1 : T r = T r' + 2 * π * Complex.I) (h2 : T s = T s' + 2 * π * Complex.I) : r < s ↔ r' < s' := by
  have hl : ∀ {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 → Real.log r ≤ 0 := fun hr => Real.log_nonpos hr.1.le hr.2
  have key : ∀ {r r' : ℝ}, r ∈ Ioc (0 : ℝ) 1 → r' ∈ Ioc (0 : ℝ) 1 → T r = T r' + 2 * π * Complex.I →
      ln A z x T (Real.log r) = deck 1 (ln A z x T (Real.log r')) := fun {r r'} hr hr' h => by
    obtain ⟨a1, a2⟩ := crv_pt S hr
    obtain ⟨b1, b2⟩ := crv_pt S hr'
    have h3 : A.run r = A.run r' := by
      refine bb_inj S.seed ?_ ?_ ?_
      · rw [a1]; exact N59_2Fin.pt_mem_closure a2
      · rw [b1]; exact N59_2Fin.pt_mem_closure b2
      · rw [← hT.exp r hr, ← hT.exp r' hr', h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    unfold ln lgz deck
    rw [min_eq_left (hl hr), min_eq_left (hl hr'), max_eq_right (hl hr), max_eq_right (hl hr'), Real.exp_log hr.1, Real.exp_log hr'.1, h3, h]
    unfold fullTurn; push_cast; ring
  have h3 := (ln_past S hT hF).contact (key hr hr' h1) (key hs hs' h2)
  rwa [Real.log_lt_log_iff hr.1 hs.1, Real.log_lt_log_iff hr'.1 hs'.1] at h3

end Slit

end IGBlueprint.Lib.N69_2Fin
