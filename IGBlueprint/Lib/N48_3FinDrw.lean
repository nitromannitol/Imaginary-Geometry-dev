import IGBlueprint.Lib.N48_3FinDrm
import IGBlueprint.Lib.N48_3FinDrb
import IGBlueprint.Lib.N48_3FinDrz

/-!
# Node 48.3, `DriveStep`: the marks of two label times are close

`marks_le`: two marks at the times `s ≤ t`, with an obstacle `β` for the values of the path between these times. `marks_unif`: marks at
close times are close. `marks_eq`: marks at times of the same capacity are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped NNReal
open QuantumZipper (isOpen_H)

namespace IGBlueprint.Lib.N48_3Fin

local notation "QH" => QuantumZipper.H
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin

variable {a : HalfPath} {s t : ℝ≥0} {K : ℝ} {g : HField} {z : SeedList}

theorem fi_rate (ha : a.valid) (t : ℝ≥0) : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ w ∈ QH, R ≤ ‖w‖ → ‖w - Fi a t w‖ ≤ C / ‖w‖ := by
  have h := (hydro ha t).2.2
  have h1 := (h.norm).eventually (gt_mem_nhds (lt_add_one ‖(2 * (a.cap t : ℂ))‖))
  rw [eventually_inf_principal] at h1
  obtain ⟨R, hRc, hR⟩ := hasBasis_cocompact.mem_iff.1 h1
  obtain ⟨r, hr⟩ := (hRc : IsCompact R).isBounded.subset_closedBall 0
  refine ⟨‖(2 * (a.cap t : ℂ))‖ + 1, max (r + 1) 1, by positivity, by positivity, fun w hw hn => ?_⟩
  have hw0 : 0 < ‖w‖ := one_pos.trans_le ((le_max_right _ _).trans hn)
  have h2 : w ∉ R := fun h3 => by
    have := hr h3
    rw [mem_closedBall_zero_iff] at this
    linarith [(le_max_left (r + 1) 1).trans hn]
  have h3 := hR h2 hw
  rw [norm_mul] at h3
  rw [le_div_iff₀ hw0, mul_comm]
  exact h3.le

theorem tr_near (ha : a.valid) (hst : s ≤ t) : ∃ C, 0 < C ∧ ∀ w ∈ QH, ‖Tr a s t w - w‖ ≤ C := by
  obtain ⟨C₁, h1, h2⟩ := Fi_near ha s
  obtain ⟨C₂, h3, h4⟩ := Fi_near ha t
  refine ⟨C₁ + C₂, by positivity, fun w hw => ?_⟩
  have h5 := h2 _ (tr_maps ha hst hw)
  rw [fi_tr ha hst hw, norm_sub_rev] at h5
  calc _ = ‖(Tr a s t w - Fi a t w) + (Fi a t w - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h5 (h4 w hw))

theorem tr_rate (ha : a.valid) (hst : s ≤ t) : ∃ C, 0 < C ∧ ∀ᶠ ρ : ℝ in atTop, ‖Tr a s t (ρ * I) - ρ * I‖ ≤ C / ρ := by
  obtain ⟨C, hC, hn⟩ := tr_near ha hst
  obtain ⟨C₁, R₁, h1, h1', h2⟩ := fi_rate ha s
  obtain ⟨C₂, R₂, h3, h3', h4⟩ := fi_rate ha t
  refine ⟨2 * C₁ + C₂, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * C), eventually_ge_atTop (2 * R₁), eventually_ge_atTop R₂, eventually_gt_atTop 0] with ρ e1 e2 e3 e0
  have hw : (ρ * I : ℂ) ∈ QH := by show 0 < (ρ * I : ℂ).im; simpa using e0
  have hnw : ‖(ρ * I : ℂ)‖ = ρ := by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg e0.le]
  have h5 : ρ / 2 ≤ ‖Tr a s t (ρ * I)‖ := by
    have h6 := norm_sub_norm_le (ρ * I : ℂ) (Tr a s t (ρ * I))
    rw [norm_sub_rev, hnw] at h6
    linarith [hn _ hw]
  have h7 := h2 _ (tr_maps ha hst hw) (by linarith)
  rw [fi_tr ha hst hw] at h7
  have h8 := h4 _ hw (by rw [hnw]; exact e3)
  rw [hnw] at h8
  have h9 : C₁ / ‖Tr a s t (ρ * I)‖ ≤ 2 * C₁ / ρ := by
    rw [div_le_div_iff₀ (by linarith) e0]; nlinarith
  calc _ = ‖(Tr a s t (ρ * I) - Fi a t (ρ * I)) - (ρ * I - Fi a t (ρ * I))‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ 2 * C₁ / ρ + C₂ / ρ := (norm_sub_le _ _).trans (add_le_add (h7.trans h9) h8)
    _ = _ := by ring

/-- **Two marks with an obstacle between the times.** -/
theorem marks_le (ha : a.valid) (hst : s ≤ t) (hA : Apart K z g) {V W : ℝ} (cV : ∀ d, Colored K a s V g z d) (cW : ∀ d, Colored K a t W g z d)
    {β : ℂ → ℝ} {ε : ℝ} (hβ : HarmonicOnNhd β QH) (hβ0 : ∀ z ∈ QH, 0 ≤ β z) (hβi : ∀ᶠ ρ : ℝ in atTop, ρ * β (ρ * I) ≤ ε)
    (hb : ∀ x : ℝ, (∀ᶠ z in 𝓝[QH] (x : ℂ), 1 ≤ β z) ∨ ∀ᶠ y : ℝ in 𝓝 x, Fi a t y ∉ QH \ Kf a s) : |W - V| ≤ Real.pi * ε := by
  obtain ⟨C₁, h1, h2⟩ := tr_near ha hst
  obtain ⟨C₂, h3, h4⟩ := tr_rate ha hst
  have key : ∀ d : Side, d.sign * (W - V) ≤ Real.pi * ε := fun d => by
    have hσ : d.sign = 1 ∨ d.sign = -1 := by cases d <;> simp [Side.sign]
    have hσ2 : d.sign * d.sign = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have ho : d.opp.sign = -d.sign := by cases d <;> simp [Side.sign, Side.opp]
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    have h5 := mark_le (u := W - d.sign * (θ / 2)) (v := V + d.sign * (θ / 2)) (C := max C₁ C₂) hσ (by positivity) (tr_diff ha hst)
      (tr_maps ha hst) (fun z hz => (h2 z hz).trans (le_max_left _ _)) (by
        filter_upwards [h4, eventually_gt_atTop 0] with ρ e1 e2
        exact e1.trans (div_le_div_of_nonneg_right (le_max_right _ _) e2.le)) hβ hβ0 hβi fun x => by
      rcases hb x with h6 | h6
      · exact Or.inl h6
      right
      by_cases h7 : 0 < d.sign * (x - (W - d.sign * (θ / 2)))
      · exact Or.inl h7
      right
      push Not at h7
      have h7' : d.sign * (x - W) ≤ -(θ / 2) := by linear_combination h7 - (θ / 2) * hσ2
      obtain ⟨r, hr, h8⟩ := Metric.eventually_nhds_iff_ball.1 h6
      obtain ⟨q, q1, q2, q3⟩ := seam ha hst (x₀ := x) hr fun y hy => h8 y (by
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real] at hy
        rwa [mem_ball, dist_eq_norm])
      have hx : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
      refine ⟨q x, (q3 x hx).1, ?_⟩
      by_contra h9
      push Not at h9
      have h9' : θ / 2 ≤ d.sign * (q x - V) := by linear_combination h9 - (θ / 2) * hσ2
      have c1 : ∀ᶠ y in 𝓝 x, 0 < d.sign * (q y - V) := by
        have : ContinuousAt (fun y => d.sign * (q y - V)) x :=
          continuousAt_const.mul ((q2.continuousAt (Ioo_mem_nhds hx.1 hx.2)).sub continuousAt_const)
        exact this.eventually (lt_mem_nhds (by linarith))
      have c2 : ∀ᶠ y in 𝓝 x, 0 < d.opp.sign * (y - W) := by
        have : ContinuousAt (fun y => d.opp.sign * (y - W)) x := by fun_prop
        exact this.eventually (lt_mem_nhds (by rw [ho]; linarith))
      obtain ⟨e, he, h10⟩ := Metric.eventually_nhds_iff_ball.1 (c1.and (c2.and (Ioo_mem_nhds hx.1 hx.2)))
      have hs : ∀ y ∈ Icc (x - e / 2) (x + e / 2), y ∈ ball x e := fun y hy => by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have hs' : Icc (x - e / 2) (x + e / 2) ⊆ Ioo (x - r) (x + r) := fun y hy => (h10 y (hs y hy)).2.2
      exact clash ha hA (cV d) (cW d.opp) (by linarith : x - e / 2 < x + e / 2) (q1.mono hs') (q2.mono hs') (fun y hy => (q3 y (hs' hy)).2)
        (fun y hy => (h10 y (hs y hy)).2.1) fun y hy => (h10 y (hs y hy)).1
    linear_combination h5 + θ * hσ2
  have k1 := key .left
  have k2 := key .right
  simp only [Side.sign] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Marks at close times are close.** -/
theorem marks_unif (ha : a.valid) (hA : Apart K z g) (S : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s t : ℝ≥0, s ≤ t → t ≤ S → (t : ℝ) - s < δ →
    ∀ V W, (∀ d, Colored K a s V g z d) → (∀ d, Colored K a t W g z d) → |W - V| ≤ ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image ha.1 : IsCompact (a.η '' Icc 0 S)).isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hB⟩ := barrier (ε := ε / Real.pi) (M := max M 0) (by positivity) (le_max_right _ _)
  have huc := (isCompact_Icc : IsCompact (Icc 0 S)).uniformContinuousOn_of_continuous ha.1.continuousOn
  obtain ⟨δ', h1, h2⟩ := Metric.uniformContinuousOn_iff_le.1 huc δ hδ
  refine ⟨δ', h1, fun s t hst htS hd V W cV cW => ?_⟩
  have hη : ∀ u, s ≤ u → u ≤ t → a.η u ∈ closedBall (a.η s) δ := fun u h3 h4 => by
    refine h2 u ⟨zero_le, h4.trans htS⟩ s ⟨zero_le, hst.trans htS⟩ ?_
    have e1 : (s : ℝ) ≤ u := h3
    have e2 : (u : ℝ) ≤ t := h4
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hp : ∀ w ∈ QH, Fi a t w ≠ a.η s := fun w hw h => by
    have h3 := (Fi_conf ha t).2.mapsTo hw
    exact (InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff (N29_3.isCompact_image ha.1 t).isClosed h3).2 ⟨s, ⟨zero_le, hst⟩, h.symm⟩
  have hpM : (a.η s).im ≤ max M 0 := by
    have h3 := hM ⟨s, ⟨zero_le, hst.trans htS⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at h3
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (h3.trans (le_max_left _ _))
  obtain ⟨C, -, hC⟩ := Fi_near ha t
  obtain ⟨β, b1, b2, b3, b4⟩ := hB (a.η s) (ha.2.2.1 s) hpM (Fi a t) (Fi_conf ha t).1 (fun w hw => ((Fi_conf ha t).2.mapsTo hw).1) hp ⟨C, hC⟩
  refine (marks_le ha hst hA cV cW b1 b2 b4 fun x => ?_).trans_eq (mul_div_cancel₀ _ Real.pi_ne_zero)
  by_cases hx : Fi a t x ∈ closedBall (a.η s) δ
  · left
    have h4 : ∀ᶠ w in 𝓝[QH] (x : ℂ), Fi a t w ∈ ball (a.η s) (2 * δ) :=
      (Fi_lim ha t x).eventually (isOpen_ball.mem_nhds (by rw [mem_ball]; rw [mem_closedBall] at hx; linarith))
    filter_upwards [h4, self_mem_nhdsWithin] with w h5 h6
    rw [mem_ball, dist_eq_norm] at h5
    exact b3 w h6 h5.le
  · right
    filter_upwards [(fi_cont ha t).continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
    exact fi_old ha hη hy

/-- **Marks at times of the same capacity are equal.** -/
theorem marks_eq (ha : a.valid) (hA : Apart K z g) (h : a.cap s = a.cap t) {V W : ℝ} (cV : ∀ d, Colored K a s V g z d)
    (cW : ∀ d, Colored K a t W g z d) : V = W := by
  wlog hst : s ≤ t generalizing s t V W
  · exact (this h.symm cW cV (le_of_not_ge hst)).symm
  have hK : Kf a s = Kf a t := N29_3.fillH_eq_of_kappa_eq (κ := a.cap) ha.1 ha.2.1 (fun t hK => N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK) h
  have h1 := marks_le ha hst hA cV cW (β := fun _ => 0) (ε := 0) (fun w _ => by exact harmonicAt_const 0) (fun _ _ => le_rfl)
    (Eventually.of_forall fun ρ => by simp) fun x => Or.inr (Eventually.of_forall fun y => by rw [hK]; exact (Fi_bdry ha y).2.1)
  rw [mul_zero] at h1
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 h1)).symm

end IGBlueprint.Lib.N48_3Fin
