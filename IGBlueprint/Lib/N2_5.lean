import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.Monotone
import IGBlueprint.Chordal
import QuantumZipper.Proofs.RS.RealAlive

/-!
# Deterministic steps of node 2.5 (a vertex at first swallowing)

Two deterministic ingredients of the printed proof of 2.5 (IG.tex lines 955-1001):

* the summation by parts behind `2 w_1 + ∑ r_i w_i ≥ ε w_1` for decreasing offsets
  `w_1 ≥ ⋯ ≥ w_m = 0` when every nearer partial sum exceeds `-2` (`abel_identity`,
  `abel_lower`, `exists_abel_eps`);
* the barrier for the exposed flow `Z = g_t(y) - V_x` in the clock `dτ = dt/Y²`:
  `d log Z/dτ = -2/(1+Z/Y)`; if `inf Y e^{eτ} ≥ m > 0` with `e(1+h) ≤ 2` and `Z(0) < h m`,
  then `Z e^{eτ} < h m` forever, so `Z → 0` (`barrier`, `barrier_tendsto`).
-/

set_option autoImplicit false

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N2_5

/-- Summation by parts with the partial sums `R j = r 0 + ⋯ + r j`. -/
theorem abel_identity (r w R : ℕ → ℝ) (hR0 : R 0 = r 0)
    (hR : ∀ j, R (j + 1) = R j + r (j + 1)) (k : ℕ) :
    2 * w 0 + ∑ i ∈ range (k + 1), r i * w i =
      (R k + 2) * w k + ∑ j ∈ range k, (R j + 2) * (w j - w (j + 1)) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, hR0]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i => r i * w i) (k + 1), ← add_assoc, ih,
      Finset.sum_range_succ (fun j => (R j + 2) * (w j - w (j + 1))) k, hR]
    ring

/-- The telescoped lower bound: for decreasing offsets ending at zero, every strict drop
`w (j+1) < w j` is weighted by `R j + 2 ≥ ε`. -/
theorem abel_lower (r w R : ℕ → ℝ) (hR0 : R 0 = r 0)
    (hR : ∀ j, R (j + 1) = R j + r (j + 1)) (n : ℕ) (ε : ℝ)
    (hw : ∀ j < n, w (j + 1) ≤ w j) (hwn : w n = 0)
    (hε : ∀ j < n, w (j + 1) < w j → ε ≤ R j + 2) :
    ε * w 0 ≤ 2 * w 0 + ∑ i ∈ range (n + 1), r i * w i := by
  rw [abel_identity r w R hR0 hR n, hwn, mul_zero, zero_add]
  calc ε * w 0 = ε * ∑ j ∈ range n, (w j - w (j + 1)) := by
        rw [Finset.sum_range_sub', hwn, sub_zero]
    _ = ∑ j ∈ range n, ε * (w j - w (j + 1)) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ range n, (R j + 2) * (w j - w (j + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        rcases (hw j hjn).lt_or_eq with hlt | heq
        · exact mul_le_mul_of_nonneg_right (hε j hjn hlt) (sub_nonneg.mpr (hw j hjn))
        · rw [heq, sub_self, mul_zero, mul_zero]

/-- A uniform positive margin over the finitely many partial sums exceeding `-2`. -/
theorem exists_abel_eps (R : ℕ → ℝ) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j < n, -2 < R j → ε ≤ R j + 2 := by
  induction n with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨ε, hε, hle⟩ := ih
    by_cases hn : -2 < R n
    · refine ⟨min ε (R n + 2), lt_min hε (by linarith), fun j hj hRj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact (min_le_left _ _).trans (hle j hj' hRj)
      · exact min_le_right _ _
    · refine ⟨ε, hε, fun j hj hRj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hle j hj' hRj
      · exact absurd hRj hn

/-- The combined summation-by-parts bound of the printed proof: if every partial sum at a
strict drop of the offsets exceeds `-2`, then `2 w 0 + ∑ r i w i ≥ ε w 0` for some `ε > 0`
depending only on the weights. -/
theorem abel_pos (r R : ℕ → ℝ) (hR0 : R 0 = r 0)
    (hR : ∀ j, R (j + 1) = R j + r (j + 1)) (n : ℕ)
    (hnear : ∀ j < n, -2 < R j ∨ ∀ w : ℕ → ℝ, (∀ i < n, w (i + 1) ≤ w i) → w n = 0 →
      w (j + 1) = w j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℕ → ℝ, (∀ j < n, w (j + 1) ≤ w j) → w n = 0 →
      ε * w 0 ≤ 2 * w 0 + ∑ i ∈ range (n + 1), r i * w i := by
  obtain ⟨ε, hε, hle⟩ := exists_abel_eps R n
  refine ⟨ε, hε, fun w hw hwn => abel_lower r w R hR0 hR n ε hw hwn fun j hj hlt => ?_⟩
  rcases hnear j hj with h | h
  · exact hle j hj h
  · exact absurd (h w hw hwn) (ne_of_lt hlt)

/-- The barrier step: in the clock `τ`, `Z' = -2 Z Y/(Y+Z)` (that is
`d log Z/dτ = -2/(1+Z/Y)`). If `Y e^{eτ} ≥ m > 0`, `e (1+h) ≤ 2` and `Z 0 < h m`,
then `Z e^{eτ} < h m` for all `τ ≥ 0`. -/
theorem barrier {Y Z : ℝ → ℝ} {e h m : ℝ} (hh : 0 < h) (heh : e * (1 + h) ≤ 2)
    (hY : ∀ τ, 0 ≤ τ → m ≤ Y τ * Real.exp (e * τ))
    (hm : 0 < m)
    (hZpos : ∀ τ, 0 ≤ τ → 0 < Z τ)
    (hZc : ContinuousOn Z (Ici 0))
    (hZd : ∀ τ, 0 < τ → HasDerivAt Z (-(2 * Z τ * Y τ / (Y τ + Z τ))) τ)
    (h0 : Z 0 < h * m) :
    ∀ τ, 0 ≤ τ → Z τ * Real.exp (e * τ) < h * m := by
  set F : ℝ → ℝ := fun τ => Z τ * Real.exp (e * τ) with hF
  have hFc : ContinuousOn F (Ici 0) :=
    hZc.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hFd : ∀ τ, 0 < τ → HasDerivAt F (-(2 * Z τ * Y τ / (Y τ + Z τ)) * Real.exp (e * τ) +
      Z τ * (Real.exp (e * τ) * e)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => e * τ) e τ := by
      simpa using (hasDerivAt_id τ).const_mul e
    exact (hZd τ hτ).mul h1.exp
  have hneg : ∀ τ, 0 < τ → F τ < h * m →
      -(2 * Z τ * Y τ / (Y τ + Z τ)) * Real.exp (e * τ) + Z τ * (Real.exp (e * τ) * e) ≤ 0 := by
    intro τ hτ hFτ
    have hE := Real.exp_pos (e * τ)
    have hZ := hZpos τ hτ.le
    have hYm := hY τ hτ.le
    have hYpos : 0 < Y τ := by
      by_contra hc
      rw [not_lt] at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc hE.le
      linarith
    have hZY : Z τ < h * Y τ := by
      have h2 : Z τ * Real.exp (e * τ) < h * Y τ * Real.exp (e * τ) := by
        have := mul_le_mul_of_nonneg_left hYm hh.le
        simp only [hF] at hFτ
        nlinarith
      exact lt_of_mul_lt_mul_right h2 hE.le
    have key : e * (Y τ + Z τ) ≤ 2 * Y τ := by
      rcases le_or_gt 0 e with he | he
      · have := mul_le_mul_of_nonneg_left hZY.le he
        nlinarith
      · nlinarith
    have hYZ : 0 < Y τ + Z τ := by linarith
    have hq : e * Z τ ≤ 2 * Z τ * Y τ / (Y τ + Z τ) := by
      rw [le_div_iff₀ hYZ]
      nlinarith [mul_le_mul_of_nonneg_left key hZ.le]
    nlinarith [mul_le_mul_of_nonneg_right hq hE.le]
  intro τ1 hτ1
  by_contra hcon
  rw [not_lt] at hcon
  set S := Icc 0 τ1 ∩ F ⁻¹' (Ici (h * m)) with hS
  have hSc : IsClosed S :=
    (hFc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨τ1, ⟨hτ1, le_rfl⟩, hcon⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hτ0 : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have h2 : h * m ≤ F (sInf S) := hτ0.2
  have hF0 : F 0 = Z 0 := by simp [hF]
  have hτ0pos : 0 < sInf S := by
    rcases hτ0.1.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h2
      linarith
  have hbelow : ∀ τ, 0 ≤ τ → τ < sInf S → F τ < h * m := by
    intro τ hτ hlt
    by_contra hc
    rw [not_lt] at hc
    have hmem : τ ∈ S := ⟨⟨hτ, (hlt.trans_le hτ0.1.2).le⟩, hc⟩
    exact absurd (csInf_le hSb hmem) (not_le.mpr hlt)
  have hanti : AntitoneOn F (Icc 0 (sInf S)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (sInf S)) (hFc.mono Icc_subset_Ici_self)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hFd x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hFd x hx.1).deriv]
      exact hneg x hx.1 (hbelow x hx.1.le hx.2)
  have h3 := hanti ⟨le_rfl, hτ0pos.le⟩ ⟨hτ0pos.le, le_rfl⟩ hτ0pos.le
  linarith

/-- Consequence of the barrier: the exposed offset collapses, `Z → 0`. -/
theorem barrier_tendsto {Y Z : ℝ → ℝ} {e h m : ℝ} (he : 0 < e) (hh : 0 < h)
    (heh : e * (1 + h) ≤ 2)
    (hY : ∀ τ, 0 ≤ τ → m ≤ Y τ * Real.exp (e * τ))
    (hm : 0 < m)
    (hZpos : ∀ τ, 0 ≤ τ → 0 < Z τ)
    (hZc : ContinuousOn Z (Ici 0))
    (hZd : ∀ τ, 0 < τ → HasDerivAt Z (-(2 * Z τ * Y τ / (Y τ + Z τ))) τ)
    (h0 : Z 0 < h * m) :
    Tendsto Z atTop (𝓝 0) := by
  have hb := barrier hh heh hY hm hZpos hZc hZd h0
  have hlim : Tendsto (fun τ => h * m * Real.exp (-(e * τ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun τ : ℝ => e * τ) atTop atTop := tendsto_id.const_mul_atTop he
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (h * m)
    simpa [Function.comp_def] using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 0] with τ hτ using (hZpos τ hτ).le
  · filter_upwards [eventually_ge_atTop 0] with τ hτ
    have hb' := hb τ hτ
    have hE := Real.exp_pos (e * τ)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hE]
    exact hb'.le

/-- Farther marks stay exposed (right side): exposure of a real point beyond the start of the
driver passes to every farther point. -/
theorem exposed_of_lt (a : Drive) (hW : Continuous a.W) {x y : ℝ} (hx : a.W 0 < x)
    (hxy : x < y) {t : NNReal} (h : a.exposed x t) : a.exposed y t := by
  obtain ⟨u, hu⟩ := h
  have hc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.realDriver 0 < x := by
    show a.W (0 : ℝ).toNNReal < x
    rw [Real.toNNReal_zero]
    exact hx
  exact QuantumZipper.RS.exists_isForwardSol_of_lt hc t.coe_nonneg h0 hxy hu

/-- Farther marks stay exposed (left side), by reflection. -/
theorem exposed_of_lt_left (a : Drive) (hW : Continuous a.W) {x y : ℝ} (hx : x < a.W 0)
    (hyx : y < x) {t : NNReal} (h : a.exposed x t) : a.exposed y t := by
  obtain ⟨u, hu⟩ := h
  have hc : Continuous (fun s => -a.realDriver s) := (hW.comp continuous_real_toNNReal).neg
  have hu' := QuantumZipper.RS.isForwardSol_neg hu
  have hu'' : QuantumZipper.IsForwardSol (fun s => -a.realDriver s) (((-x : ℝ)) : ℂ) t
      (fun s => -u s) := by
    rw [Complex.ofReal_neg]
    exact hu'
  have h0 : (fun s => -a.realDriver s) 0 < -x := by
    show -a.W (0 : ℝ).toNNReal < -x
    rw [Real.toNNReal_zero]
    linarith
  obtain ⟨v, hv⟩ := QuantumZipper.RS.exists_isForwardSol_of_lt hc t.coe_nonneg h0
    (by linarith : -x < -y) hu''
  refine ⟨fun s => -v s, ?_⟩
  have hv' := QuantumZipper.RS.isForwardSol_neg hv
  simp only [neg_neg, Complex.ofReal_neg] at hv'
  exact hv'

/-- The farthest swallowed point: if `y` beyond `x` (right side) is swallowed at `t`, then `x`
is no longer exposed at `t`. -/
theorem not_exposed_of_swallows (a : Drive) (hW : Continuous a.W) {x y : ℝ} (hx : a.W 0 < x)
    (hxy : x < y) {t : NNReal} (h : a.swallows y t) : ¬ a.exposed x t :=
  fun hx' => h.2.2.1 (exposed_of_lt a hW hx hxy hx')

/-- Left version of `not_exposed_of_swallows`. -/
theorem not_exposed_of_swallows_left (a : Drive) (hW : Continuous a.W) {x y : ℝ}
    (hx : x < a.W 0) (hyx : y < x) {t : NNReal} (h : a.swallows y t) : ¬ a.exposed x t :=
  fun hx' => h.2.2.1 (exposed_of_lt_left a hW hx hyx hx')

/-- The offset between two exposed real points in capacity time: with `Y = g_t(x) - W_t` and
`Y + Z = g_t(y) - W_t`, `dZ/dt = -2 Z/(Y (Y+Z))` (so `d log Z/dτ = -2/(1+Z/Y)` in the clock
`dτ = dt/Y²`). -/
theorem gap_hasDerivWithinAt {W : ℝ → ℝ} (hW : Continuous W) {x y T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → ℂ} (hu : QuantumZipper.IsForwardSol W (x : ℂ) T u)
    (hv : QuantumZipper.IsForwardSol W (y : ℂ) T v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (v s).re - (u s).re)
      (-(2 * ((v t).re - (u t).re) / ((u t).re * (v t).re))) (Icc 0 T) t := by
  have hdv := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (QuantumZipper.FwdHolo.hasDerivWithinAt_shift hv ht)
  have hdu := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (QuantumZipper.FwdHolo.hasDerivWithinAt_shift hu ht)
  have hd := hdv.sub hdu
  have hiu := QuantumZipper.im_isForwardSol_real hW hT hu t ht
  have hiv := QuantumZipper.im_isForwardSol_real hW hT hv t ht
  have hu0 : (u t).re ≠ 0 := fun h => (hu.2 t ht).1 (Complex.ext h hiu)
  have hv0 : (v t).re ≠ 0 := fun h => (hv.2 t ht).1 (Complex.ext h hiv)
  have ev : v t = ((v t).re : ℂ) := Complex.ext (by simp) (by simp [hiv])
  have eu : u t = ((u t).re : ℂ) := Complex.ext (by simp) (by simp [hiu])
  have hre : ∀ c : ℝ, ((2 : ℂ) / (c : ℂ)).re = 2 / c := fun c => by
    rw [show (2 : ℂ) / (c : ℂ) = ((2 / c : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have e : (fun s => (v s).re - (u s).re) =
      fun s => (v s + (W s : ℂ)).re - (u s + (W s : ℂ)).re := by
    funext s
    simp
  have hd' : HasDerivWithinAt (fun s => (v s).re - (u s).re) ((2 / v t).re - (2 / u t).re)
      (Icc 0 T) t := by
    rw [e]
    exact hd
  have hval : (2 / v t).re - (2 / u t).re =
      -(2 * ((v t).re - (u t).re) / ((u t).re * (v t).re)) := by
    rw [ev, eu, hre, hre]
    simp only [Complex.ofReal_re]
    rw [div_sub_div _ _ hv0 hu0]
    ring
  rw [hval] at hd'
  exact hd'

end IGBlueprint.Lib.N2_5
