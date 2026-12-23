import IGBlueprint.Lib.N66_2FinCor

/-!
# Node 66.2: no force is read on the right of the local driver, the assembly

`Loc.right_case`, from `Loc.apart` (distances), `exists_rflow` (the first point reaches the local driver) and `Loc.near_tip` (there the
inclusion reads the global driver).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq cis_eq_exp)

section
variable {W L R : ℝ≥0 → ℝ} {w : Angle} {σ : ℝ≥0 → ℝ≥0} {G : ℝ≥0 → ℂ → ℂ} (hL : Loc W L R w σ G)
include hL

/-- **Two points on the right** of a point which reads a force, with their angles. -/
theorem Loc.two_points {T : ℝ≥0} {x₀ q : ℝ} (hx : x₀ ∈ Ioo (L T) (R T)) (he : G T x₀ = cis q) (hq : q < w (σ T) + 2 * π) :
    ∃ x y z θ η : ℝ, x₀ < x ∧ x < y ∧ y < z ∧ z < R T ∧ cis θ = G T x ∧ cis η = G T y ∧ q < θ ∧ θ < η ∧ η < w (σ T) + 2 * π := by
  let ρ := min (x₀ - L T) (R T - x₀)
  have hρ : 0 < ρ := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  have r1 : ρ ≤ x₀ - L T := min_le_left _ _
  have r2 : ρ ≤ R T - x₀ := min_le_right _ _
  obtain ⟨r, hr, hrρ, h, h1, h2, -, h4, -, h6⟩ := exists_lift (x := x₀) hρ (hL.cont T) (hL.diff T) (hL.inD T)
    fun y hy => hL.circ T y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hG : ∀ t ∈ Ioo (x₀ - r) (x₀ + r), G T t = cis (h t).re := fun t ht => by
    rw [← h2 _ (re_ball ht) (by simp), cis_eq_exp]
    congr 2
    exact Complex.ext (by simp) (by simp [h4 _ (re_ball ht) (by simp)])
  have hx0 : x₀ ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (h x₀).re = q + 2 * π * n := by
    have h7 := (hG x₀ hx0).symm.trans he
    unfold cis at h7
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h7
    refine ⟨n, ?_⟩
    have h8 : (((h x₀).re : ℝ) : ℂ) = ((q + 2 * π * n : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
      push_cast; ring
    exact Complex.ofReal_injective h8
  have hc : ContinuousAt (fun t : ℝ => (h t).re) x₀ :=
    Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := h) (f := fun t : ℝ => (t : ℂ))
      (h1.differentiableAt (isOpen_ball.mem_nhds (re_ball hx0))).continuousAt Complex.continuous_ofReal.continuousAt)
  have hev : ∀ᶠ t : ℝ in 𝓝 x₀, (h t).re < w (σ T) + 2 * π + 2 * π * n := hc.eventually_lt_const (by simp only [hn]; linarith)
  obtain ⟨e, he0, h7⟩ := Metric.eventually_nhds_iff.1 hev
  let d := min e r / 4
  have hd : 0 < d := by have := lt_min he0 hr; simp only [d]; linarith
  have d1 : 4 * d ≤ e := by have := min_le_left e r; simp only [d]; linarith
  have d2 : 4 * d ≤ r := by have := min_le_right e r; simp only [d]; linarith
  have i1 : x₀ + d ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have i2 : x₀ + 2 * d ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have m1 := h6 hx0 i1 (by linarith)
  have m2 := h6 i1 i2 (by linarith)
  simp only at m1 m2
  have hcis : ∀ t : ℝ, cis ((h t).re - 2 * π * n) = cis (h t).re := fun t => by
    have := cis_turn ((h t).re) (-n)
    rw [← this]; congr 1; push_cast; ring
  refine ⟨x₀ + d, x₀ + 2 * d, x₀ + 3 * d, (h (x₀ + d : ℝ)).re - 2 * π * n, (h (x₀ + 2 * d : ℝ)).re - 2 * π * n, by linarith, by linarith, by linarith,
    by linarith, by rw [hcis, hG _ i1], by rw [hcis, hG _ i2], by linarith, by linarith, ?_⟩
  have := h7 (y := x₀ + 2 * d) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  linarith

/-- **No force is read on the right of the local driver**, unless it is a full turn away. -/
theorem Loc.right_case {v : Angle} (hv : ForceEq w v) {T : ℝ≥0} {x₀ : ℝ} (hx : x₀ ∈ Ioo (L T) (R T)) (hW : W T ≤ x₀)
    (hvT : v (σ T) < 2 * π) : G T x₀ ≠ cis (w (σ T) + v (σ T)) := by
  intro he
  obtain ⟨x, y, z, θ, η, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hL.two_points hx he (by linarith)
  have hxW : 0 < x - W T := by linarith
  obtain ⟨m, hm, hfar⟩ := cis_far (a := θ - w (σ T) - v (σ T)) (b := η - θ) (by linarith) (by linarith)
  -- at the start of every solution from `x` the inclusion is away from the global driver
  have key : ∀ s ≤ T, ∀ X : ℝ → ℝ, RFlow W s T X → X T = x → m ≤ ‖G s (X s) - cis (w (σ s))‖ := by
    intro s hs X hX hXT
    obtain ⟨Y, hY, hYT⟩ := hX.above hL.driver hs (y := y) (by rw [hXT]; exact h2)
    obtain ⟨Z, hZ, hZT⟩ := hY.above hL.driver hs (y := z) (by rw [hYT]; exact h3)
    have hin : ∀ t : ℝ≥0, s ≤ t → t ≤ T → X t < Y t ∧ Y t < R t ∧ L t < X t := fun t ht1 ht2 => by
      have hr : (t : ℝ) ∈ Icc (s : ℝ) T := ⟨NNReal.coe_le_coe.2 ht1, NNReal.coe_le_coe.2 ht2⟩
      have a1 := hX.sep hL.driver hs hY (by rw [hXT, hYT]; exact h2.le) t hr
      have a2 := hY.sep hL.driver hs hZ (by rw [hYT, hZT]; exact h3.le) t hr
      rw [hXT, hYT] at a1
      rw [hYT, hZT] at a2
      have a3 := hL.right t T ht2 Z (hZ.mono ht1 le_rfl) (by rw [hZT]; exact h4)
      have a4 := (hX t hr).1
      rw [Real.toNNReal_coe] at a4
      exact ⟨by linarith, by linarith, (hL.mid t).1.trans_lt a4⟩
    obtain ⟨f, f1, f2, f3⟩ := hL.apart hv hs hX hY (fun t a b => ⟨(hin t a b).2.2, (hin t a b).1.trans (hin t a b).2.1⟩)
      (fun t a b => ⟨(hin t a b).2.2.trans (hin t a b).1, (hin t a b).2.1⟩) (θ := θ) (η := η) (by rw [h5, hXT]) (by rw [h6, hYT]) h7 h8 h9
    rw [f1]; exact hfar _ _ f2 f3
  -- the solutions come near the local driver
  let S : Set ℝ≥0 := {s | s ≤ T ∧ ∃ X : ℝ → ℝ, RFlow W s T X ∧ X T = x}
  have hSn : S.Nonempty := by
    obtain ⟨s, hs, X, hX, hXT, -⟩ := exists_rflow hL.driver T hxW le_rfl (x := x)
    exact ⟨s, hs, X, hX, hXT⟩
  have hSb : BddBelow S := OrderBot.bddBelow S
  obtain ⟨δ, hδ, hnear⟩ := hL.near_tip (sInf S) hm
  obtain ⟨s, ⟨hsT, X, hX, hXT⟩, hs⟩ := exists_lt_of_csInf_lt hSn (show sInf S < sInf S + ⟨δ, hδ.le⟩ from
    lt_add_of_pos_right _ (NNReal.coe_pos.1 hδ))
  have hsT' : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 hsT
  obtain ⟨r0, hr0, hmin⟩ := (isCompact_Icc (a := (s : ℝ)) (b := T)).exists_isMinOn ⟨s, le_rfl, hsT'⟩
    (hX.contX.sub (cont_real hL.driver).continuousOn)
  set b := X r0 - W r0.toNNReal with hb
  have hb0 : 0 < b := sub_pos.2 (hX r0 hr0).1
  have hmin' : ∀ r ∈ Icc (s : ℝ) T, b ≤ X r - W r.toNNReal := fun r hr => hmin hr
  have hbx := hmin' T ⟨hsT', le_rfl⟩
  rw [Real.toNNReal_coe, hXT] at hbx
  let ε := min (b / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hb0) (half_pos hδ)
  have ε1 : ε ≤ b / 2 := min_le_left _ _
  have ε2 : ε ≤ δ / 2 := min_le_right _ _
  obtain ⟨s', hs', X', hX', hXT', -, hend⟩ := exists_rflow hL.driver T (x := x) hε (by linarith)
  have hs'0 : s' ≠ 0 := by
    rintro rfl
    have a1 := hL.right 0 T hs' X' hX' (by rw [hXT']; linarith)
    have a2 := (hX' (0 : ℝ≥0) ⟨le_rfl, NNReal.coe_le_coe.2 hs'⟩).1
    rw [Real.toNNReal_coe, hL.start.1] at a2
    rw [hL.start.2.2] at a1
    linarith
  have hend' := hend.resolve_left hs'0
  have hle : s' ≤ s := by
    by_contra! hlt
    have hr : (s' : ℝ) ∈ Icc (s' : ℝ) T := ⟨le_rfl, NNReal.coe_le_coe.2 hs'⟩
    have a1 := (hX.mono hlt.le le_rfl).sep hL.driver hs' hX' (by rw [hXT, hXT']) s' hr
    have a2 := hmin' s' ⟨NNReal.coe_le_coe.2 hlt.le, hr.2⟩
    rw [Real.toNNReal_coe] at a2
    rw [hXT, hXT'] at a1
    linarith
  have a1 := hnear s' (csInf_le hSb ⟨hs', X', hX', hXT'⟩) (by
    have : (s : ℝ) < ((sInf S : ℝ≥0) : ℝ) + δ := NNReal.coe_lt_coe.2 hs
    have : (s' : ℝ) ≤ s := NNReal.coe_le_coe.2 hle
    linarith) (X' s') (by rw [hend', abs_of_pos hε]; linarith)
  exact absurd (key s' hs' X' hX' hXT') (not_le.2 a1)

end

end IGBlueprint.Lib.N66_2Fin
