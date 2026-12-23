import IGBlueprint.Lib.N11_1FinClo
import IGBlueprint.Lib.N11_1WidArg

/-! # Node 11.1 for wider gates: closeness of the derivative arguments -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {P P' : ℂ → ℂ} {a a' : ℂ → ℝ}

/-- The rail map is increasing on the bottom rail. -/
theorem Rail.mono (h : Rail P) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    (P x).re < (P y).re := by
  have hO := isOpen_box isOpen_J (-Hh) Hh
  have hd : ∀ t ∈ J, HasDerivAt (fun s : ℝ => (rf P (s : ℂ)).re) (deriv (rf P) t).re t := fun t ht => by
    have h1 : HasDerivAt (rf P) (deriv (rf P) t) (t : ℂ) :=
      (h.rdiff.differentiableAt (hO.mem_nhds (real_box ht))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1.comp_ofReal
  have h1 : StrictMonoOn (fun s : ℝ => (rf P (s : ℂ)).re) J := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' : t ∈ J := interior_subset ht
    rw [(hd t ht').deriv]
    exact (h.dpos ht').1
  have h2 : (rf P (x : ℂ)).re < (rf P (y : ℂ)).re := h1 hx hy hxy
  rwa [show rf P (x : ℂ) = P x from rf_up (by simp), show rf P (y : ℂ) = P y from rf_up (by simp)]
    at h2

/-- A lift of the argument of the derivative, vanishing at the bottom rail. -/
structure Lft (P : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  cont : ContinuousOn a (box J 0 Hh)
  arg : ∀ z ∈ box J 0 Hh, IsArg (a z) (deriv P z)
  rail : ∀ x ∈ J, Tendsto a (𝓝[box J 0 Hh] (x : ℂ)) (𝓝 0)

theorem rail_ne {A : Set ℝ} {x : ℝ} (_hA : IsOpen A) (hx : x ∈ A) : (𝓝[box A 0 Hh] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : box A 0 Hh = A ×ℂ Ioo 0 Hh := by
    ext w
    rw [Complex.mem_reProdIm]
    rfl
  rw [h1, Complex.closure_reProdIm]
  refine ⟨subset_closure (by simpa using hx), ?_⟩
  rw [closure_Ioo Hh_pos.ne]
  simp

theorem Lft.low (hP : Rail P) (h : Lft P a) {c z : ℂ} (hc : c ∈ box J 0 Hh) (hz : z ∈ box J 0 Hh)
    (hcx : |c.re| ≤ 18 / 5) (hcy : c.im ≤ Hh / 2) (hx : |z.re| ≤ 18 / 5) (hy : z.im ≤ Hh / 2) :
    |a z - a c| ≤ KW / 2 := by
  have hs := seg_in (convex_box (convex_Ioo _ _) 0 Hh) hc hz
  have e1 : |c.im| ≤ Hh / 2 := by rwa [abs_of_pos hc.2.1]
  have e2 : |z.im| ≤ Hh / 2 := by rwa [abs_of_pos hz.2.1]
  have h1 := lift_seg (c := c) (v := z - c) (a := a) (isOpen_box isOpen_J (-Hh) Hh) hP.rdiff hP.rinj
    (by norm_num : (0 : ℝ) < 2 / 5) (seg_low hcx e1 hx e2)
    (h.cont.comp (by fun_prop) hs) fun t ht => by
      rw [Rail.deriv_up (hs t ht).2.1]
      exact h.arg _ (hs t ht)
  rw [add_sub_cancel] at h1
  exact h1.trans (norm_seg hcx e1 hx e2)

/-- **The lift is bounded.** -/
theorem Lft.le (hP : Rail P) (h : Lft P a) {z : ℂ} (hz : z ∈ box J 0 Hh) (hx : |z.re| ≤ 18 / 5) :
    |a z| ≤ KW := by
  have hK := KW_pos
  -- the lower half
  have hlow : ∀ w ∈ box J 0 Hh, |w.re| ≤ 18 / 5 → w.im ≤ Hh / 2 → |a w| ≤ KW / 2 := fun w hw hwx hwy => by
    have := rail_ne isOpen_J box_J_ne
    have h1 : Tendsto (fun c => |a w - a c|) (𝓝[box J 0 Hh] ((0 : ℝ) : ℂ)) (𝓝 |a w - 0|) :=
      (tendsto_const_nhds.sub (h.rail 0 box_J_ne)).abs
    rw [sub_zero] at h1
    refine le_of_tendsto h1 ?_
    have h2 : ball (((0 : ℝ) : ℂ)) (1 / 2) ∈ 𝓝[box J 0 Hh] ((0 : ℝ) : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds _ (by norm_num))
    filter_upwards [h2, self_mem_nhdsWithin] with c hc hcb
    rw [mem_ball, dist_eq_norm, Complex.ofReal_zero, sub_zero] at hc
    refine h.low hP hcb hw ?_ ?_ hwx hwy
    · linarith [Complex.abs_re_le_norm c]
    · linarith [Complex.abs_im_le_norm c, le_abs_self c.im, one_le_Hh]
  rcases le_or_gt z.im (Hh / 2) with hy | hy
  · exact (hlow z hz hx hy).trans (by linarith)
  · set m : ℂ := ⟨z.re, Hh / 2⟩ with hm
    have hmb : m ∈ box J 0 Hh := ⟨hz.1, half_pos Hh_pos, half_lt_self Hh_pos⟩
    have hs := seg_in (convex_box (convex_Ioo _ _) 0 Hh) (turn_box hmb) (turn_box hz)
    have e1 : |(turn m).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e2 : (turn m).im = Hh / 2 := by rw [turn_im]; simp only [hm]; ring
    have e3 : |(turn z).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e4 : (turn z).im = Hh - z.im := turn_im z
    have e5 : |(turn m).im| ≤ Hh / 2 := by rw [e2, abs_of_pos (by linarith [Hh_pos])]
    have e6 : |(turn z).im| ≤ Hh / 2 := by
      rw [e4, abs_of_pos (by linarith [hz.2.2])]
      linarith
    have h1 := lift_seg (c := turn m) (v := turn z - turn m) (a := fun w => a (turn w) + Real.pi)
      (isOpen_box isOpen_J (-Hh) Hh) hP.flip.rdiff hP.flip.rinj
      (by norm_num : (0 : ℝ) < 2 / 5) (seg_low e1 e5 e3 e6)
      ((h.cont.comp (turn_diff.continuous.comp (by fun_prop)).continuousOn
        fun t ht => turn_box (hs t ht)).add continuousOn_const) fun t ht => by
        rw [Rail.deriv_up (hs t ht).2.1, deriv_turn, neg_eq_neg_one_mul, mul_comm (-1 : ℂ)]
        refine (h.arg _ (turn_box (hs t ht))).mul (w := (-1 : ℂ)) (y := Real.pi) ⟨by norm_num, ?_⟩
        rw [Complex.exp_pi_mul_I]
        norm_num
    rw [add_sub_cancel] at h1
    have h2 := h1.trans (norm_seg e1 e5 e3 e6)
    rw [turn_turn, turn_turn, add_sub_add_right_eq_sub] at h2
    have h3 := hlow m hmb hx (by simp [hm])
    have := abs_sub_abs_le_abs_sub (a z) (a m)
    linarith

theorem up_mem (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 Hh) : 0 < (P z - P q).im := by
  rw [Complex.sub_im, h.real0 q (by simpa [q] using q_mem) (by simp [q]), sub_zero]
  exact h.up z hz

end IGBlueprint.Lib.Wid.N11_1FinRail
