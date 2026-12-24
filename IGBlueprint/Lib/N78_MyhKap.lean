import IGBlueprint.Lib.N78_MyhTrn
import IGBlueprint.Lib.N78_MygRem
import IGBlueprint.Lib.N78_MvpTie
import IGBlueprint.Lib.N65_1FinCut

/-!
# Node 78.1, `MoveSideStep`: a map onto a half disc, and the inverse Loewner map

`hm` (`N78_MygRem`) on the real line: `hR`, with inverse `gR`. `zip_nearId`: the inverse Loewner map of a stage is near the identity. `zip_diag`: the argument of its
divided differences is on the diagonal minus the argument of the derivative of the Loewner map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N78_Myg
open IGBlueprint.Lib.N78_Mva (bar)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate zip_lift)
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N78_Mvp (drv_c drv_z)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

/-- `hm` on the real line. -/
def hR (x : ℝ) : ℝ := 1 - 2 / (√(1 + x) + 1)

theorem rt_real {x : ℝ} (hx : -1 < x) : rt (x : ℂ) = ((√(1 + x) : ℝ) : ℂ) := by
  have h0 : 0 < x + 1 := by linarith
  unfold rt
  rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log h0.le,
    show ((Real.log (x + 1) : ℝ) : ℂ) / 2 = ((Real.log (x + 1) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, add_comm 1 x, Real.rpow_def_of_pos h0]; congr 1; ring

theorem hm_real {x : ℝ} (hx : -1 < x) : hm (x : ℂ) = ((hR x : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < √(1 + x) + 1 := by positivity
  have h1 : ((√(1 + x) : ℝ) : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  unfold hm hR
  rw [rt_real hx]
  push_cast
  field_simp
  ring

theorem hR_mono : StrictMonoOn hR (Ioi (-1)) := fun x hx y hy h => by
  have hx : -1 < x := hx
  have h1 : √(1 + x) < √(1 + y) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h2 : 0 ≤ √(1 + x) := Real.sqrt_nonneg _
  unfold hR
  have : 2 / (√(1 + y) + 1) < 2 / (√(1 + x) + 1) := by gcongr
  linarith

theorem hR_mem {x : ℝ} (hx : -1 < x) : hR x ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  unfold hR
  constructor
  · have : 2 / (√(1 + x) + 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  · have : 0 < 2 / (√(1 + x) + 1) := by positivity
    linarith

theorem hm_cont : ContinuousOn hm (H ∪ bar (-1) 1) := by
  intro z hz
  have h1 : z + 1 ∈ Complex.slitPlane ∧ rt z + 1 ≠ 0 := by
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr (im_shift hz).ne'), rt_ne hz⟩
    · refine ⟨Complex.mem_slitPlane_iff.2 (Or.inl ?_), ?_⟩
      · show 0 < ((x : ℂ) + 1).re
        have := hx.1
        simp; linarith
      · show rt (x : ℂ) + 1 ≠ 0
        rw [rt_real hx.1]
        have h0 : (0 : ℝ) < √(1 + x) + 1 := by positivity
        exact_mod_cast h0.ne'
  have h2 : ContinuousAt rt z := by
    unfold rt
    exact (((differentiableAt_id.add_const 1).clog h1.1).div_const 2).cexp.continuousAt
  exact ((h2.sub continuousAt_const).div (h2.add continuousAt_const) h1.2).continuousWithinAt

theorem hR_cont : ContinuousOn hR (Ioo (-1) 1) := fun x _ => by
  unfold hR
  have h0 : √(1 + x) + 1 ≠ 0 := by positivity
  exact (continuousAt_const.sub (continuousAt_const.div (((continuous_const.add continuous_id).sqrt.continuousAt).add continuousAt_const) h0)).continuousWithinAt

/-- The inverse on the real line. -/
def gR (x : ℝ) : ℝ := ((1 + x) / (1 - x)) ^ 2 - 1

theorem gm_real (x : ℝ) : gm (x : ℂ) = ((gR x : ℝ) : ℂ) := by unfold gm gR; push_cast; rfl

theorem gR_facts {x : ℝ} (hx : |x| ≤ 1 / 20) : gR x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ hR (gR x) = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have d0 : 0 < 1 - x := by linarith
  set q := (1 + x) / (1 - x) with hq
  have q1 : 19 / 21 ≤ q := by rw [hq, le_div_iff₀ d0]; linarith
  have q2 : q ≤ 21 / 19 := by rw [hq, div_le_iff₀ d0]; linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show _ < q ^ 2 - 1; nlinarith
  · show q ^ 2 - 1 < _; nlinarith
  · unfold hR
    have : 1 + gR x = q ^ 2 := by show 1 + (q ^ 2 - 1) = _; ring
    rw [this, Real.sqrt_sq (by linarith)]
    have h3 : q + 1 = 2 / (1 - x) := by rw [hq]; field_simp; ring
    rw [h3]; field_simp; ring

theorem gR_mono {x y : ℝ} (hx : |x| ≤ 1 / 20) (hy : |y| ≤ 1 / 20) (h : x < y) : gR x < gR y := by
  obtain ⟨a, b⟩ := gR_facts hx
  obtain ⟨a', b'⟩ := gR_facts hy
  by_contra h1
  have := hR_mono.monotoneOn (show gR y ∈ Ioi (-1 : ℝ) by have := a'.1; show -1 < gR y; linarith) (show gR x ∈ Ioi (-1 : ℝ) by have := a.1; show -1 < gR x; linarith)
    (not_lt.1 h1)
  rw [b, b'] at this; linarith

theorem gm_cont {w : ℂ} (h : ‖w‖ < 1) : ContinuousAt gm w := by
  unfold gm
  refine (((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) fun h1 => ?_).pow 2).sub continuousAt_const
  have h2 : w = 1 := (sub_eq_zero.1 h1).symm
  rw [h2] at h; simp at h

variable {w : Word} {a : Stage} {T : ℝ≥0}

/-- **The inverse Loewner map is near the identity.** -/
theorem zip_nearId (h : Reg w a) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) : NearId (zipMap a T) := by
  have hp := zip_plate h h0 hT
  obtain ⟨C, hC0, hC⟩ := InteractingSLE.WangWu.exists_norm_fwdMap_sub_le (drv_c h) (drv_z h) T.coe_nonneg
  refine ⟨hp.hol, hp.inj, hp.cont, C + 1, by linarith, fun z hz => ?_⟩
  have h1 : ∀ v ∈ H, ‖zipMap a T v - v‖ ≤ C + 1 := fun v hv => by
    have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_c h) (drv_z h) T.coe_nonneg hv
    have h3 := hC _ h2
    rw [QuantumZipper.RS.fwdMap_fwdMapInv (drv_c h) (drv_z h) T.coe_nonneg hv, norm_sub_rev] at h3
    rw [zip_eq h hT hv]
    exact (show ‖fwdMapInv (drv a) T v - v‖ ≤ C from h3).trans (by linarith)
  have h2 : z ∈ closure H := N29_7Fin.H_mem_closure hz
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h3 : Tendsto (zipMap a T) (𝓝[H] z) (𝓝 (zipMap a T z)) := (hp.cont z hz).mono fun v hv => le_of_lt (show 0 < v.im from hv)
  exact le_of_tendsto ((h3.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm) (by filter_upwards [self_mem_nhdsWithin] with v hv using h1 v hv)

/-- **The diagonal.** -/
theorem zip_diag (h : Reg w a) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg (zipMap a T) Λ) {y : ℂ} (hy : y ∈ H) :
    Λ (y, y) = zipArg a T y := by
  have hl := zip_lift h hT
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (S := H) N29_7Fin.convex_H.isPreconnected (x := fun y => Λ (y, y)) (y := zipArg a T)
    (hΛ.cont.comp (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hl.1 (z := fun y => deriv (zipMap a T) y)
    (fun y hy => by have := hΛ.arg (y, y) (Or.inl ⟨hy, hy⟩); simp only [dslope_same] at this; exact this) hl.2
  obtain ⟨R, hR, hh⟩ := hΛ.high
  obtain ⟨C, hC0, hC⟩ := (zip_nearId h h0 hT).near
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (drv_c h).continuousOn
  have hM' : ∀ s ∈ Icc (0 : ℝ) T, |drv a s| ≤ M := fun s hs => hM s hs
  -- far up both are small
  obtain ⟨q, q1, q2, q3⟩ : ∃ q : ℝ, R ≤ q ∧ 2 * (24 * M + 8 * √T) + C ≤ q ∧ 8 * T + 1 + C ≤ q :=
    ⟨max R (max (2 * (24 * M + 8 * √T) + C) (8 * T + 1 + C)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hq : 0 < q := hR.trans_le q1
  set v : ℂ := (q : ℂ) * Complex.I with hv
  have vi : v.im = q := by simp [hv]
  have hvH : v ∈ H := by show 0 < v.im; rw [vi]; exact hq
  have h4 := hh v v (by rw [vi]; exact q1) (by rw [vi]; exact q1)
  have h5 : |zipArg a T v| ≤ 1 := by
    set u := fwdMapInv (drv a) T v with hu
    have h6 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_c h) (drv_z h) T.coe_nonneg hvH
    have h7 : ‖u - v‖ ≤ C := by have := hC v (by rw [vi]; exact hq.le); rwa [zip_eq h hT hvH] at this
    have h8 : q - C ≤ ‖u‖ := by
      have h9 : ‖v‖ = q := by rw [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.le]
      have := norm_sub_norm_le v u
      rw [norm_sub_rev] at this; linarith
    have h9 := N6_3Arg.norm_logDerivFwd_le_far (drv_c h) (drv_z h) (NNReal.coe_pos.2 h0) hM' h6 (by linarith)
    have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 h0
    have h10 : 8 * (T : ℝ) + 1 ≤ ‖u‖ := by linarith
    have h11 : 8 * (T : ℝ) / ‖u‖ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (by linarith) 2)]; nlinarith
    show |-(logDerivFwd (drv a) T u).im| ≤ 1
    rw [abs_neg]
    exact (Complex.abs_im_le_norm _).trans (h9.trans h11)
  have h6 := hj v hvH
  have h7 : j = 0 := by
    have hp := Real.pi_gt_three
    have a1 := abs_lt.1 h4
    have a2 := abs_le.1 h5
    have b1 : (j : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [a1.2, a2.1]
    have b2 : (-1 : ℝ) * (2 * π) < j * (2 * π) := by linarith [a1.1, a2.2]
    have c1 : (j : ℝ) < 1 := lt_of_mul_lt_mul_right b1 (by positivity)
    have c2 : (-1 : ℝ) < j := lt_of_mul_lt_mul_right b2 (by positivity)
    have c1 : j < 1 := by exact_mod_cast c1
    have c2 : -1 < j := by exact_mod_cast c2
    omega
  have h8 := hj y hy
  rw [h7] at h8
  simpa using h8

end IGBlueprint.Lib.N78_Myh
