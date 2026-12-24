import IGBlueprint.Lib.N69_2FinBnkGrm
import IGBlueprint.Lib.N62_5FinSea

/-!
# Node 69.2, `BankStep`: the stem as a wall

`stem_clock`: on each open bank of the slit the hydrodynamic chart runs along the ray of the stem, away from the seam.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N62_2Fin (Wlk Hyd)
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_one)

variable {c : Curve} {z : ℂ} {γ : Ray} {x p : ℝ} {e : Side → ℝ}

theorem line_mem {p e m : ℝ} (h : p ≠ e) (hm : m ∈ Ioo (0 : ℝ) 1) : p + m * (e - p) ∈ uIoo p e := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [uIoo_of_lt h]; constructor <;> nlinarith [hm.1, hm.2]
  · rw [uIoo_of_gt h]; constructor <;> nlinarith [hm.1, hm.2]

theorem line_inv {p e y : ℝ} (h : p ≠ e) (hy : y ∈ uIoo p e) : (y - p) / (e - p) ∈ Ioo (0 : ℝ) 1 ∧ p + (y - p) / (e - p) * (e - p) = y := by
  have h0 : e - p ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨?_, by rw [div_mul_cancel₀ _ h0]; ring⟩
  rcases lt_or_gt_of_ne h with h | h
  · rw [uIoo_of_lt h] at hy
    have : 0 < e - p := by linarith
    exact ⟨div_pos (by linarith [hy.1]) this, (div_lt_one this).2 (by linarith [hy.2])⟩
  · rw [uIoo_of_gt h] at hy
    have : e - p < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (by linarith [hy.2]) this, (div_lt_one_of_neg this).2 (by linarith [hy.1])⟩

/-- **The ray of the stem along a bank of the slit.** -/
theorem stem_clock (h : N62_7Fin.Slit c z x e p) (hw : Wlk z γ c (realPt x)) (s : Side) : ∃ b : ℝ → ℝ, ContinuousOn b (uIoo p (e s)) ∧
    StrictMonoOn (fun y => s.sign * b y) (uIoo p (e s)) ∧
      ∀ y ∈ uIoo p (e s), b y ∈ Alive (around hWin z) γ ∧ pt (N43_1Fin.pos hWin z γ (b y)) = c.hydroChart (realPt y) := by
  have hm : e .left < p ∧ p < e .right := h.mid
  have H : Hyd z γ c x (e .left) (e .right) := ⟨h.seed, hw, h.hydro, hm.1.trans hm.2, h.tip⟩
  obtain ⟨φ, E, W⟩ := N62_5Fin.whole_of hw
  obtain ⟨σ, s1, s2, s3, -, s5⟩ := N62_5Fin.suffix_clock H W (h.bank s)
  have hne : p ≠ e s := by cases s; exacts [hm.1.ne', hm.2.ne]
  have hv : ∀ m ∈ Ioo (0 : ℝ) 1, c.hydroChart (realPt (p + m * (e s - p))) = whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (σ m) := fun m hm' =>
    s5 m (Ioo_subset_Icc_self hm')
  have hinj : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ m' ∈ Ioo (0 : ℝ) 1, σ m = σ m' → m = m' := fun m h1 m' h2 he => by
    have h3 := h.inj s ⟨_, line_mem hne h1, rfl⟩ ⟨_, line_mem hne h2, rfl⟩ (by rw [hv m h1, hv m' h2, he])
    have h4 := N7_3Fin.realPt_inj h3
    exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (by linarith)
  have hstr : StrictMonoOn σ (Ioo 0 1) := fun m h1 m' h2 hlt =>
    lt_of_le_of_ne (s1 (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hlt.le) fun e => hlt.ne (hinj m h1 m' h2 e)
  have hin : MapsTo σ (Ioo 0 1) (Ioo 0 1) := fun m h1 => by
    have h2 := s3 (Ioo_subset_Icc_self h1)
    constructor
    · have h3 : m / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.1, h1.2]⟩
      exact (s3 (Ioo_subset_Icc_self h3)).1.trans_lt (hstr h3 h1 (by linarith [h1.1]))
    · have h3 : (m + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.1, h1.2]⟩
      exact (hstr h1 h3 (by linarith [h1.2])).trans_le (s3 (Ioo_subset_Icc_self h3)).2
  set m : ℝ → ℝ := fun y => (y - p) / (e s - p) with hmd
  have hmI : MapsTo m (uIoo p (e s)) (Ioo 0 1) := fun y hy => (line_inv hne hy).1
  have hmc : Continuous m := by fun_prop
  have hms : ∀ y ∈ uIoo p (e s), ∀ y' ∈ uIoo p (e s), y < y' → 0 < s.sign * (m y' - m y) := fun y _ y' _ hlt => by
    have h1 : m y' - m y = (y' - y) / (e s - p) := by simp only [hmd]; rw [← sub_div]; ring
    rw [h1]
    cases s
    · have : e .left - p < 0 := by linarith
      have := div_neg_of_pos_of_neg (sub_pos.2 hlt) this
      show 0 < -1 * _; linarith
    · have := div_pos (sub_pos.2 hlt) (show 0 < e .right - p by linarith)
      show 0 < 1 * _; linarith
  refine ⟨fun y => φ (σ (m y)), W.clk.cont.comp ((s2.mono Ioo_subset_Icc_self).comp hmc.continuousOn hmI) fun y hy => hin (hmI hy), fun y hy y' hy' hlt => ?_,
    fun y hy => ⟨W.clk.maps (hin (hmI hy)), ?_⟩⟩
  · have h1 := hms y hy y' hy' hlt
    have key : ∀ {a b}, a ∈ uIoo p (e s) → b ∈ uIoo p (e s) → m a < m b → φ (σ (m a)) < φ (σ (m b)) := fun {a b} ha hb hab =>
      W.clk.mono (hin (hmI ha)) (hin (hmI hb)) (hstr (hmI ha) (hmI hb) hab)
    show s.sign * φ (σ (m y)) < s.sign * φ (σ (m y'))
    cases s
    · have h2 : m y' < m y := by have : 0 < -1 * (m y' - m y) := h1; linarith
      show -1 * _ < -1 * _; linarith [key hy' hy h2]
    · have h2 : m y < m y' := by have : 0 < 1 * (m y' - m y) := h1; linarith
      show 1 * _ < 1 * _; linarith [key hy hy' h2]
  · rw [← whl_mid (q := realPt x) (z := z) (hin (hmI hy)), ← hv _ (hmI hy)]
    congr 2; exact (line_inv hne hy).2

end IGBlueprint.Lib.N69_2Fin
