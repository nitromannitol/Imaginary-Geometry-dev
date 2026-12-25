import IGBlueprint.Lib.PrintedR4AGauge
import IGBlueprint.Lib.PrintedR4APaste
import InteractingSLE.Spec.Exist.StagedLaw3Lim
import InteractingSLE.Spec.Sec2.MartingaleLaurent
import QuantumZipper.Proofs.Loewner.CaraRZ
import InteractingSLE.Foundations.Loewner.RealPoints

/-!
# The windows of a point

A window is given by a polyline with rational vertices, from the point `z` upwards, and a level
`m`. The hull may occupy the part of the half disc of radius `100 m + 100` which is at distance at
least `1 / m` from the polyline. As long as the points near the polyline keep the fraction
`e^{-m}` of their height, and the drive stays below `m`, the hull is in that region, the test
function of the window stays away from the hull, and the argument of the derivative of the flow is
bounded on its support.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate ContDiff

namespace IGBlueprint.PrintedIV.R4A

open QuantumZipper InteractingSLE IGBlueprint.PrintedIV

/-! ### The polyline and its regions -/

/-- The vertices: `z`, then the points of the list. -/
def polyV (z : ℂ) (l : List (ℚ × ℚ)) : ℕ → ℂ
  | 0 => z
  | k + 1 => (((l.getD k (0, 1)).1 : ℝ) : ℂ) + ((l.getD k (0, 1)).2 : ℝ) * I

/-- The radius of the windows of level `m`. -/
def winR (m : ℕ) : ℝ := 100 * m + 100

/-- The polyline of a window. -/
def winCut (z : ℂ) (l : List (ℚ × ℚ)) : Set ℂ := cutSet (polyV z l) l.length

/-- The points near the polyline, which have to stay off the hull. -/
def winS (z : ℂ) (l : List (ℚ × ℚ)) (m : ℕ) : Set ℂ :=
  {y | y ∈ H ∧ ‖y‖ ≤ winR m ∧ infDist y (winCut z l) ≤ 1 / (m : ℝ)}

/-- The region which the hull may occupy. -/
def winC (z : ℂ) (l : List (ℚ × ℚ)) (m : ℕ) : Set ℂ :=
  {w | 0 ≤ w.im ∧ ‖w‖ ≤ winR m ∧ 1 / (m : ℝ) ≤ infDist w (winCut z l)}

/-- A window whose level is large enough for its vertices. -/
structure WinOK (z : ℂ) (l : List (ℚ × ℚ)) (m : ℕ) : Prop where
  one : 1 ≤ m
  height : ∀ k ≤ l.length, 2 / (m : ℝ) ≤ (polyV z l k).im

/-- The fraction of its height which a point near the polyline keeps. -/
def winc (m : ℕ) : ℝ := Real.exp (-(m : ℝ))

/-- The bound for the argument of the derivative of the flow in a window of level `m`. -/
def winN (m : ℕ) : ℝ := 2 / (winc m / m) ^ 2 * m + 2

variable {z : ℂ} {l : List (ℚ × ℚ)} {m : ℕ}

theorem winc_pos : 0 < winc m := Real.exp_pos _

theorem winc_le_one : winc m ≤ 1 := by
  rw [winc, Real.exp_le_one_iff, neg_nonpos]; positivity

theorem winS_subset : winS z l m ⊆ H := fun _ h => h.1

theorem winCut_nonempty : (winCut z l).Nonempty :=
  ⟨_, Or.inr ⟨0, self_mem_Ici, rfl⟩⟩

theorem winCut_im {h : ℝ} (hh : ∀ k ≤ l.length, h ≤ (polyV z l k).im) :
    ∀ w ∈ winCut z l, h ≤ w.im := by
  rintro w (hw | ⟨s, hs, rfl⟩)
  · obtain ⟨k, hk, hw⟩ := mem_iUnion₂.1 hw
    have hk' := Finset.mem_range.1 hk
    exact (convex_halfSpace_im_ge h).segment_subset (hh k hk'.le)
      (hh (k + 1) (Nat.succ_le_of_lt hk')) hw
  · have : (0 : ℝ) ≤ s := hs
    have h1 := hh _ le_rfl
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith

theorem le_infDist_winCut (hok : WinOK z l m) {w : ℂ} (hw : w.im ≤ 0) :
    1 / (m : ℝ) ≤ infDist w (winCut z l) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hok.one
  refine (le_infDist winCut_nonempty).2 fun v hv => ?_
  have h1 := winCut_im hok.height v hv
  have h2 : v.im - w.im ≤ dist w v := by
    rw [dist_comm, dist_eq_norm]
    exact (le_abs_self _).trans (by simpa using abs_im_le_norm (v - w))
  have h3 : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by gcongr; norm_num
  linarith

/-- The points near the polyline are at a positive height. -/
theorem winS_im (hok : WinOK z l m) {y : ℂ} (hy : y ∈ winS z l m) : 1 / (m : ℝ) ≤ y.im := by
  obtain ⟨v, hv, hd⟩ := isClosed_cutSet.exists_infDist_eq_dist winCut_nonempty y
  have h1 := winCut_im hok.height v hv
  have h2 : v.im - y.im ≤ dist y v := by
    rw [dist_comm, dist_eq_norm]
    exact (le_abs_self _).trans (by simpa using abs_im_le_norm (v - y))
  have h3 : dist y v ≤ 1 / (m : ℝ) := by
    rw [show dist y v = infDist y (winCut z l) from hd.symm]; exact hy.2.2
  have h4 : 2 / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
  linarith

theorem isCompact_winC : IsCompact (winC z l m) := by
  refine (isCompact_closedBall (0 : ℂ) (winR m)).of_isClosed_subset ?_ fun w hw => ?_
  · exact (isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_infDist_pt _)))
  · rw [mem_closedBall, dist_zero_right]; exact hw.2.1

theorem disjoint_winC (hok : WinOK z l m) : Disjoint (winC z l m) (winCut z l) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hok.one
  refine disjoint_left.2 fun w hw hc => ?_
  have h := hw.2.2
  rw [infDist_zero_of_mem hc] at h
  exact absurd h (not_le.2 (by positivity))

theorem ofReal_mem_winC (hok : WinOK z l m) {x : ℝ} (hx : |x| ≤ (m : ℝ)) :
    (x : ℂ) ∈ winC z l m := by
  refine ⟨by simp, ?_, le_infDist_winCut hok (by simp)⟩
  rw [norm_real, Real.norm_eq_abs, winR]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

/-- The window of a point has a test function. -/
theorem exists_winK (α β : ℝ) (hok : WinOK z l m) :
    ∃ K, CutWindow α β z (polyV z l) l.length K (winC z l m) := by
  have hpos : ∀ k ≤ l.length, 0 < (polyV z l k).im := fun k hk => by
    have hm : (0 : ℝ) < m := by exact_mod_cast hok.one
    exact lt_of_lt_of_le (by positivity) (hok.height k hk)
  exact exists_cutWindow α β hpos isCompact_winC (fun w hw => hw.1) (disjoint_winC hok)

/-! ### The hull in a window -/

variable {w : ℝ → ℝ} {r c : ℝ} {S : Set ℂ}

theorem notMem_hull_of_clear (hC : Clear w S c r) (hw : Continuous w) (hS : S ⊆ H) (hr : 0 ≤ r)
    (hc : 0 < c) {y : ℂ} (hy : y ∈ S) : y ∈ H \ fwdHull w r := by
  have hy0 : 0 < y.im := hS hy
  obtain ⟨⟨u, hu⟩, hle⟩ := hC y hy
  have hr' : r ∈ Icc (0 : ℝ) r := ⟨hr, le_rfl⟩
  have h2 : c * y.im ≤ (u r).im := by rwa [fwdMap_eq hw hy0 hu hr'] at hle
  set δ : ℝ := c * y.im / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (mul_pos hc hy0) two_pos
  have hulow : ∀ s ∈ Icc (0 : ℝ) r, 2 * δ ≤ ‖u s‖ := by
    intro s hs
    have h1 := (im_isForwardSol_le hw hy0 hu).1 hs hr' hs.2
    have h3 : 2 * δ = c * y.im := by rw [hδ]; ring
    rw [h3]
    exact (h2.trans h1).trans ((le_abs_self _).trans (abs_im_le_norm _))
  refine ⟨hS hy, InteractingSLE.not_mem_fwdHull_of_isForwardSol hw hu hδ0 hulow hy0 ?_⟩
  simpa using hδ0

theorem hull_subset_ball (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hm : 1 ≤ m) (hb : ∀ s ∈ Icc (0 : ℝ) r, |w s| ≤ m) {y : ℂ} (hy : y ∈ fwdHull w r) :
    ‖y‖ ≤ 4 * (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : Real.sqrt r ≤ m := by
    refine (Real.sqrt_le_sqrt (hrm.trans (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith))).trans ?_
    rw [Real.sqrt_sq (by positivity)]
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    have h1y : ({y} : Set ℂ) ⊆ QuantumZipper.H := Set.singleton_subset_iff.2 hy.1
    have h1 : y ∈ QuantumZipper.H \ fwdHull w 0 :=
      notMem_hull_of_clear (S := {y}) (c := 1) (clear_zero hw0 h1y le_rfl hw) hw h1y le_rfl
        one_pos rfl
    exact absurd hy h1.2
  have h := QuantumZipper.CaraR.fwdHull_subset_closedBall hw h0 (M := (m : ℝ)) hb hy
  rw [mem_closedBall, dist_zero_right] at h
  linarith

theorem hull_subset_winC (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hm : 1 ≤ m) (hb : ∀ s ∈ Icc (0 : ℝ) r, |w s| ≤ m) (hc : 0 < c)
    (hC : Clear w (winS z l m) c r) : fwdHull w r ⊆ winC z l m := by
  intro y hy
  have hn := hull_subset_ball hw hw0 hr hrm hm hb hy
  have hnR : ‖y‖ ≤ winR m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [winR]; linarith
  refine ⟨le_of_lt hy.1, hnR, le_of_lt (not_le.1 fun h => ?_)⟩
  exact (notMem_hull_of_clear hC hw winS_subset hr hc ⟨hy.1, hnR, h⟩).2 hy

/-- The test function of a window stays away from the hull. -/
theorem disjoint_tsupport_hull {α β : ℝ} {K : ℂ → ℝ}
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m)) (h : fwdHull w r ⊆ winC z l m) :
    Disjoint (tsupport (testOf K)) (fwdHull w r) :=
  disjoint_right.2 fun _ hy =>
    notMem_tsupport_iff_eventuallyEq.2 (hK.testOf_eventuallyEq_zero (h hy))

/-- On the support of the test function of a window the argument of the derivative of the flow is
bounded. -/
theorem abs_im_logDerivFwd_window {α β : ℝ} {K : ℂ → ℝ}
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m)) (hok : WinOK z l m)
    (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hb : ∀ s ∈ Icc (0 : ℝ) r, |w s| ≤ m) (hC : Clear w (winS z l m) (winc m) r) {y : ℂ}
    (hy : y ∈ H \ fwdHull w r) (hne : testOf K y ≠ 0) :
    |(logDerivFwd w r y).im| ≤ winN m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hok.one
  have hm0 : (0 : ℝ) < m := by linarith
  have hy0 : 0 < y.im := hy.1
  refine (abs_im_le_norm _).trans ?_
  have hyC : y ∉ winC z l m := fun h => hne (hK.testOf_eventuallyEq_zero h).self_of_nhds
  by_cases hfar : ‖y‖ ≤ winR m
  · have hyS : y ∈ winS z l m := by
      refine ⟨hy.1, hfar, le_of_lt (not_le.1 fun h => hyC ⟨le_of_lt hy0, hfar, h⟩)⟩
    set δ : ℝ := winc m / m with hδ
    have hδ0 : 0 < δ := div_pos winc_pos hm0
    have hlow : ∀ s ∈ Icc 0 r, δ ≤ (fwdMap w s y).im := by
      intro s hs
      have h1 := (hC.anti hw winS_subset hs.1 hs.2 y hyS).2
      have h2 : δ ≤ winc m * y.im := by
        rw [hδ, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (winS_im hok hyS) winc_pos.le
      exact h2.trans h1
    have h := InteractingSLE.Exist.StagedLaw.norm_logDerivFwd_le hδ0 hlow (s := r) ⟨hr, le_rfl⟩
    refine h.trans ?_
    have h3 : 2 / δ ^ 2 * r ≤ 2 / δ ^ 2 * m := mul_le_mul_of_nonneg_left hrm (by positivity)
    rw [winN, ← hδ]; linarith
  · have hfar' : 100 * (m : ℝ) + 100 < ‖y‖ := by
      rw [winR] at hfar; exact not_le.1 hfar
    have hsq : Real.sqrt r ≤ m := by
      refine (Real.sqrt_le_sqrt (hrm.trans (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith))).trans ?_
      rw [Real.sqrt_sq (by positivity)]
    have hD : 2 * (24 * (m : ℝ) + 8 * Real.sqrt r) ≤ ‖y‖ := by linarith
    have h := InteractingSLE.MartChar.norm_logDerivFwd_add_le hw hw0 hr hb hy hD
    have hyn : 0 < ‖y‖ := by linarith
    have hyne : y ≠ 0 := norm_pos_iff.1 hyn
    have h1 : ‖2 * (r : ℂ) / y ^ 2‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_two, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, div_le_one (by positivity)]
      have : 100 * (m : ℝ) ≤ ‖y‖ := by linarith
      nlinarith
    have h2 : 24 * (24 * (m : ℝ) + 8 * Real.sqrt r) * r / ‖y‖ ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 : 24 * (m : ℝ) + 8 * Real.sqrt r ≤ 32 * m := by linarith
      have h4 : 100 * (m : ℝ) ≤ ‖y‖ := by linarith
      have h5 : (100 * (m : ℝ)) ^ 3 ≤ ‖y‖ ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
      have h6 : 24 * (24 * (m : ℝ) + 8 * Real.sqrt r) * r ≤ 24 * (32 * m) * m :=
        mul_le_mul (by linarith) hrm hr (by positivity)
      have h7 : 24 * (32 * (m : ℝ)) * m ≤ (100 * (m : ℝ)) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      exact h6.trans (h7.trans h5)
    have h8 := norm_sub_le (logDerivFwd w r y + 2 * (r : ℂ) / y ^ 2) (2 * (r : ℂ) / y ^ 2)
    rw [add_sub_cancel_right] at h8
    have h9 : 0 ≤ 2 / (winc m / m) ^ 2 * (m : ℝ) := by positivity
    rw [winN]
    linarith

/-! ### Compact sets, for a second test function -/

/-- On a compact set which keeps a fraction of its height, the argument of the derivative is
bounded. -/
theorem abs_im_logDerivFwd_of_clear {δ : ℝ} (hδ : 0 < δ) (hC : Clear w S c r) (hw : Continuous w)
    (hS : S ⊆ H) (hr : 0 ≤ r) (hSδ : ∀ y ∈ S, δ ≤ c * y.im) {y : ℂ} (hy : y ∈ S) :
    |(logDerivFwd w r y).im| ≤ 2 / δ ^ 2 * r := by
  refine (abs_im_le_norm _).trans ?_
  have hlow : ∀ s ∈ Icc 0 r, δ ≤ (fwdMap w s y).im := fun s hs =>
    (hSδ y hy).trans (hC.anti hw hS hs.1 hs.2 y hy).2
  exact InteractingSLE.Exist.StagedLaw.norm_logDerivFwd_le hδ hlow (s := r) ⟨hr, le_rfl⟩

end IGBlueprint.PrintedIV.R4A
