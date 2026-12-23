import IGBlueprint.Lib.N64_1FinTop
import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N61_2FinBas

/-!
# Node 64.1: the lifted tip at a landing (`land`), and the turn after a cut (`turn`)

`L = radialCoverTip W` is the lifted tip, `F_t = radialCoverInv W t` the lifted inverse chart.
* `land`: if the path ends on the circle at the angle `θ`, and an accessible circle point is off the arc from the start to `θ`, then
  the lifted tip is `θ`, without a further turn.
* `turn`: common points of the path up to `t` and of an arc of accesses which misses the access of a free point have the same
  differences of `L` and of `F_t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free norm_tip)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec radialCoverTip_exp radialCoverTip_zero radialInv_circle_mem_frontier)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip real_mem_liftSet)
open IGBlueprint.Lib.N60_2Fin (norm_cis)
open IGBlueprint.Lib.N61_2Fin (cis_mem)

theorem cis_I (x : ℝ) : Complex.exp (Complex.I * x) = cis x := by unfold cis; rw [mul_comm]

theorem cis_eq {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, x = y + 2 * π * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : ((x : ℂ) - (y + 2 * π * n)) * Complex.I = 0 := by linear_combination hn
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.1 h2

/-- Two angles at a distance strictly between two whole numbers of turns. -/
theorem cis_ne_of {x y : ℝ} (n : ℤ) (h1 : 2 * π * n < x - y) (h2 : x - y < 2 * π * (n + 1)) : cis x ≠ cis y := fun h => by
  obtain ⟨m, hm⟩ := cis_eq h
  have h3 : x - y = 2 * π * m := by linarith
  rw [h3] at h1 h2
  have h4 := Real.two_pi_pos
  have h5 : (n : ℝ) < m := lt_of_mul_lt_mul_left h1 h4.le
  have h6 : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_left h2 h4.le
  have h7 : n < m := by exact_mod_cast h5
  have h8 : m < n + 1 := by exact_mod_cast h6
  omega

variable {W : Angle} (hA : AllGen W)
include hA

theorem cont_path (t : ℝ≥0) : ContinuousOn (fun s : ℝ => Complex.I * radialCoverTip W s.toNNReal) (Icc 0 (t : ℝ)) :=
  (continuous_const.mul ((continuous_coverTip hA).comp continuous_real_toNNReal)).continuousOn

theorem exp_path (s : ℝ≥0) : Complex.exp (Complex.I * radialCoverTip W s) = radialTip W s := radialCoverTip_exp hA.cont (hA.gen0 s)

theorem path_image (t : ℝ≥0) : (fun s : ℝ => Complex.exp (Complex.I * radialCoverTip W s.toNNReal)) '' Icc 0 (t : ℝ) =
    radialTip W '' Icc 0 t := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, (exp_path hA _).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.2, NNReal.coe_le_coe.2 hs.2⟩, by simp only [Real.toNNReal_coe]; exact exp_path hA _⟩

theorem dom_facts (t : ℝ≥0) : IsPreconnected (radialDomain W t) ∧ radialDomain W t ⊆ D \ radialTip W '' Icc 0 t ∧
    (0 : ℂ) ∈ radialDomain W t := by
  have h := (hA.gen0 t).2.2.2.2.2
  refine ⟨h ▸ isPreconnected_connectedComponentIn, h ▸ connectedComponentIn_subset _ _, ?_⟩
  exact RadGen.zero_mem_radialDomain (RadSew.contW hA.cont t)

/-- **The lifted tip at a landing on the circle.** -/
theorem land {τ : ℝ≥0} {θ x : ℝ} (htip : radialTip W τ = cis θ) (hx : Free W τ x) (hne : ∀ y ∈ uIcc (W 0) θ, cis y ≠ cis x) :
    radialCoverTip W τ = θ := by
  obtain ⟨h1, h2, h3⟩ := dom_facts hA τ
  have e : (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ))) = cis := funext fun y => cis_I y
  have key := logStep (fun s : ℝ => Complex.I * radialCoverTip W s.toNNReal) (fun y : ℝ => Complex.I * (y : ℂ)) τ (min (W 0) θ)
    (max (W 0) θ) x (radialDomain W τ) τ.2 min_le_max (cont_path hA τ) (by fun_prop)
  rw [path_image hA, e] at key
  have h4 := key (by
      rintro z (⟨s, -, rfl⟩ | ⟨y, -, rfl⟩)
      · exact norm_tip hA s
      · exact (norm_cis y).le) h1 (fun z hz => ⟨(h2 hz).1, by
        rintro (h | ⟨y, -, rfl⟩)
        · exact (h2 hz).2 h
        · have := mem_ball_zero_iff.1 (h2 hz).1
          rw [norm_cis] at this; exact lt_irrefl _ this⟩) h3 (by
        rintro (⟨s, hs, h⟩ | ⟨y, hy, h⟩)
        · exact hx.1 s hs.2 h
        · exact hne y hy h) hx.2 0 ⟨le_rfl, τ.2⟩ τ ⟨τ.2, le_rfl⟩ (W 0) ⟨min_le_left _ _, le_max_left _ _⟩ θ ⟨min_le_right _ _, le_max_right _ _⟩
      (by simp only [Real.toNNReal_zero]; rw [radialCoverTip_zero hA.cont (hA.gen0 0)])
      (by simp only [Real.toNNReal_coe]; rw [exp_path hA, htip, cis_I])
  simp only [Real.toNNReal_zero, Real.toNNReal_coe] at h4
  rw [radialCoverTip_zero hA.cont (hA.gen0 0)] at h4
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h4)

theorem exp_inv (t : ℝ≥0) (y : ℝ) : Complex.exp (Complex.I * radialCoverInv W t y) = radialInv W t (cis y) := by
  rw [(radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.1 (y : ℂ) (by simp), cis_I]

/-- The access of a free point is unique. -/
theorem free_access {t : ℝ≥0} {α ξ y : ℝ} (hα : Free W t α) (hξ : radialInv W t (cis ξ) = cis α) (hy : radialInv W t (cis y) = cis α) :
    cis y = cis ξ := by
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq (((exp_inv hA t y).trans hy).trans ((exp_inv hA t ξ).trans hξ).symm)
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (ξ : ℂ) n
  have h2 : N57_2Fin.ph W t ((y - W t : ℝ) : ℂ) = N57_2Fin.ph W t ((ξ + 2 * π * n - W t : ℝ) : ℂ) := by
    unfold N57_2Fin.ph
    push_cast
    rw [sub_add_cancel, sub_add_cancel, hn, h1]
  have h3 := N57_2Fin.inj_real hA h2 (by
    rintro ⟨s, hs, j, h⟩
    refine hα.1 s hs ?_
    have h4 : radialCoverInv W t y = radialCoverTip W s + 2 * π * j := by
      unfold N57_2Fin.ph at h; push_cast at h; rw [sub_add_cancel] at h; linear_combination h
    rw [← hy, ← exp_inv hA, h4, ← exp_path hA, mul_add, Complex.exp_add,
      show Complex.I * (2 * π * j) = (j : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one])
  rw [show y = ξ + n * (2 * π) by linarith]
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- **The turn after a cut.** -/
theorem turn {t : ℝ≥0} {α ξ c e : ℝ} (hce : c ≤ e) (hα : Free W t α) (hξ : radialInv W t (cis ξ) = cis α)
    (hne : ∀ y ∈ Icc c e, cis y ≠ cis ξ) {s s' : ℝ≥0} (hs : s ≤ t) (hs' : s' ≤ t) {y y' : ℝ} (hy : y ∈ Icc c e) (hy' : y' ∈ Icc c e)
    (e1 : radialTip W s = radialInv W t (cis y)) (e2 : radialTip W s' = radialInv W t (cis y')) :
    radialCoverTip W s' - radialCoverTip W s = radialCoverInv W t y' - radialCoverInv W t y := by
  obtain ⟨h1, h2, h3⟩ := dom_facts hA t
  have hinv : ContinuousOn (fun y : ℝ => Complex.I * radialCoverInv W t y) (Icc c e) := by
    refine continuousOn_const.mul ?_
    exact ((radialCoverInv_spec hA.cont (hA.gen0 t)).1.comp Complex.continuous_ofReal.continuousOn fun y _ => by simp)
  have ef : (fun y : ℝ => Complex.exp (Complex.I * radialCoverInv W t y)) = fun y => radialInv W t (cis y) := funext fun y => exp_inv hA t y
  have key := logStep (fun s : ℝ => Complex.I * radialCoverTip W s.toNNReal) (fun y : ℝ => Complex.I * radialCoverInv W t y) t c e α
    (radialDomain W t) t.2 hce (cont_path hA t) hinv
  rw [path_image hA, ef] at key
  have hfr : ∀ y, radialInv W t (cis y) ∈ frontier (radialDomain W t) := fun y =>
    radialInv_circle_mem_frontier hA.cont (hA.gen0 t) (cis_mem y)
  have hop : IsOpen (radialDomain W t) := RadGen.isOpen_radialDomain (RadSew.contW hA.cont t)
  have h4 := key (by
      rintro z (⟨s, -, rfl⟩ | ⟨y, -, rfl⟩)
      · exact norm_tip hA s
      · exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono (fun z hz => (h2 hz).1)
          (frontier_subset_closure (hfr y))))) h1 (fun z hz => ⟨(h2 hz).1, by
        rintro (h | ⟨y, -, rfl⟩)
        · exact (h2 hz).2 h
        · have := hfr y; rw [hop.frontier_eq] at this; exact this.2 hz⟩) h3 (by
        rintro (⟨s, hs, h⟩ | ⟨y, hy, h⟩)
        · exact hα.1 s hs.2 h
        · exact hne y hy (free_access hA hα hξ h)) hα.2 s ⟨s.2, NNReal.coe_le_coe.2 hs⟩ s' ⟨s'.2, NNReal.coe_le_coe.2 hs'⟩ y hy y' hy'
      (by simp only [Real.toNNReal_coe]; rw [exp_path hA, exp_inv hA, e1]) (by simp only [Real.toNNReal_coe]; rw [exp_path hA, exp_inv hA, e2])
  simp only [Real.toNNReal_coe] at h4
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h4)

end IGBlueprint.Lib.N64_1Fin
