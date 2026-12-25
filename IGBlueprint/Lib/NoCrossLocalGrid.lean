import IGBlueprint.Lib.NoCrossDefs
import IGBlueprint.Lib.NoCrossGrid
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N27_1Q13Side

/-!
# Local facts at one meeting: the grid, and helpers on arguments
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P g : ℝ} {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e e' : Side} {D D' : ℤ}

/-- A small box without a common arc which ends in it stays connected without the meetings, however they accumulate. -/
theorem grid (hs : 0 < s) (ht : 0 < t) (ha : Sec a Sa s) (hb : Sec b Sb t) (hO : Obeys P a b Sa Sb g) (_h : a s = b t)
    (J : Set ℝ) (_hJ : J = Iic t ∨ J = univ)
    (hw : ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| ≤ w → |v - t| ≤ w → v ∈ J → a u = b v → ¬Bef a b u v) :
    ∃ w : ℝ, 0 < w ∧ Grid a b s t w J := by
  obtain ⟨wa, hwa, hac, hai, -, -⟩ := ha
  obtain ⟨wb, hwb, hbc, hbi, -, -⟩ := hb
  obtain ⟨w0, hw0, hnb⟩ := hw
  set w := min (min w0 (min wa wb)) (min (s / 2) (t / 2)) with hwdef
  have hwpos : 0 < w :=
    lt_min (lt_min hw0 (lt_min hwa hwb)) (lt_min (by linarith) (by linarith))
  have h_w0 : w ≤ w0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_wa : w ≤ wa := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h_wb : w ≤ wb := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h_s : w ≤ s / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_t : w ≤ t / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨w, hwpos, fun s1 s2 t1 t2 hs1 hs1' hs2 hs2' hs12 ht1 ht1' ht2 ht2' ht12 hJsub => ?_⟩
  have hIa : Icc s1 s2 ⊆ Icc (s - wa) (s + wa) := Icc_subset_Icc (by linarith) (by linarith)
  have hIb : Icc t1 t2 ⊆ Icc (t - wb) (t + wb) := Icc_subset_Icc (by linarith) (by linarith)
  have hrule : ∀ u ∈ Icc s1 s2, ∀ v ∈ Icc t1 t2, a u = b v →
      MeetRule P a b Sa Sb g u v ∧ MeetRule P b a Sb Sa (-g) v u := by
    intro u hu v hv huv
    have hu0 : 0 < u := by linarith [hu.1]
    have hv0 : 0 < v := by linarith [hv.1]
    refine (hO u v hu0 hv0 huv).2 (hnb u v ?_ ?_ (hJsub hv) huv)
    · rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    · rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have key : ∀ (c d : ℝ → ℂ) (Sc Sd : ℝ → ℝ → ℝ) (g' p q l r : ℝ), MeetRule P c d Sc Sd g' p q →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ u ∈ Ioo (q - w) q, ∀ x ∈ Icc l r, |x - p| < ε → c x ≠ d u := by
    intro c d Sc Sd g' p q l r hR
    obtain ⟨e, D, f, hstr, -, hpos, -⟩ := hR.ex
    obtain ⟨-, -, N, hN, -, him⟩ := hstr
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨ε, hε, fun w hw => ?_⟩
    obtain ⟨u, hu, hu'⟩ := (hpos.and_eventually (Ioo_mem_nhdsLT (show q - w < q by linarith))).exists
    refine ⟨u, hu', fun x _ hx hxu => ?_⟩
    have h0 := him x (hball (by simpa [Real.dist_eq] using hx))
    rw [hxu] at h0
    simp [NoCross.ht, h0] at hu
  exact GridLight.grid_light hs12 ht12 (hac.mono hIa) (hai.mono hIa) (hbc.mono hIb) (hbi.mono hIb)
    (fun u hu v hv huv => key a b Sa Sb g u v s1 s2 (hrule u hu v (Ioo_subset_Icc_self hv) huv).1)
    (fun v hv u hu huv => key b a Sb Sa (-g) v u t1 t2 (hrule u (Ioo_subset_Icc_self hu) v hv huv).2)

theorem grid_mono {w w' : ℝ} {J : Set ℝ} (h : Grid a b s t w J) (hw : w' ≤ w) : Grid a b s t w' J :=
  fun s1 s2 t1 t2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hJ =>
    h s1 s2 t1 t2 (by linarith) h2 h3 (by linarith) h5 (by linarith) h7 h8 (by linarith) h10 hJ

/-- A continuous function with values in whole turns is constant on a connected set. -/
theorem const_turns {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {F : X → ℝ}
    (hF : ContinuousOn F S) (hZ : ∀ x ∈ S, ∃ k : ℤ, F x = fullTurn * k) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    F x = F y := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬F x < F y := by
    intro x hx y hy hlt
    obtain ⟨k, hk⟩ := hZ x hx
    obtain ⟨l, hl⟩ := hZ y hy
    have hkl : k < l := by
      rw [hk, hl] at hlt
      exact_mod_cast lt_of_mul_lt_mul_left hlt hft.le
    have hle : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    have hmem : fullTurn * k + fullTurn / 2 ∈ Icc (F x) (F y) := by
      rw [hk, hl]
      constructor
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hle hft.le]
    obtain ⟨z, hz, hzc⟩ := hS.intermediate_value hx hy hF hmem
    obtain ⟨j, hj⟩ := hZ z hz
    have h2 : fullTurn * ((2 * j : ℤ) : ℝ) = fullTurn * ((2 * k + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have h3 : (2 * j : ℤ) = 2 * k + 1 := by exact_mod_cast mul_left_cancel₀ hft.ne' h2
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

theorem argOf_sub_arg {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x - y) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have hc : cis (x - y) = cis x / cis y := by
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast; ring
  conv_lhs => rw [hz.2, hw.2]
  rw [norm_div, hc]
  push_cast
  rw [mul_div_mul_comm]

theorem argOf_turns {x : ℝ} {z : ℂ} (h : ArgOf x z) (m : ℤ) : ArgOf (x + fullTurn * m) z := by
  refine ⟨h.1, ?_⟩
  have hc : cis (x + fullTurn * m) = cis x := by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    unfold fullTurn
    push_cast; ring
  rw [hc]; exact h.2

theorem argOf_two {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) : ∃ k : ℤ, x - y = fullTurn * k := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.2 hx.1)
  have h : cis x = cis y := mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  unfold cis at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  unfold fullTurn
  linarith

theorem argOf_ofReal_pos {x : ℝ} {r : ℝ} (hr : 0 < r) (h : ArgOf x (r : ℂ)) : ∃ k : ℤ, x = fullTurn * k := by
  have h0 : ArgOf 0 (r : ℂ) := by
    refine ⟨by exact_mod_cast hr.ne', ?_⟩
    simp [cis, abs_of_pos hr]
  simpa using argOf_two h h0

theorem halfArg_pos (e : Side) {r : ℝ} (hr : 0 < r) : Flattening.halfArg e (r : ℂ) = 0 := by
  cases e <;> simp [Flattening.halfArg, Side.select, Complex.arg_ofReal_of_nonneg hr.le]

theorem halfArg_neg (e : Side) {r : ℝ} (hr : r < 0) : Flattening.halfArg e (r : ℂ) = e.sign * π := by
  cases e <;> simp [Flattening.halfArg, Side.select, Side.sign, Complex.arg_ofReal_of_neg hr]

end IGBlueprint.NoCross
