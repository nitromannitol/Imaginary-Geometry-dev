import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4_DiskAtlas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem choose_clear_pole {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin}
    (j : LocalRecSpec p) {V : Set ℂ} {t t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : t ∈ Ico t₁ 1)
    (ha : ContinuousOn (fun v => value ((Ψ w).1.run v)) (Icc 0 1))
    (hb : ContinuousOn (fun v => value ((Ψ w).2.run v)) (Icc 0 1))
    (hv : IsPreconnected V) (hsub : V ⊆ j.D.ball)
    (hmiss : (∀ z ∈ V, z ∉ (fun v => value ((Ψ w).1.run v)) '' Icc 0 1 ∪ (fun v => value ((Ψ w).2.run v)) '' Icc 0 t₁))
    {y : ℂ} (hy : y ∈ closure V) (hr : dist y j.D.center = (j.D.rad : ℝ))
    (hout : y ∉ (fun v => value ((Ψ w).1.run v)) '' Icc 0 1 ∪ (fun v => value ((Ψ w).2.run v)) '' Icc 0 t) :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ (u : PythDir) (q : ℚ) (hv' : ({j.D with δ := q} : SepDisk).valid) (W : Set ℂ),
      let i := repole j u q hv'
      V ⊆ W ∧ IsPreconnected W ∧ W ⊆ i.D.ball ∧ rotPole i.D (pythUnit i.u) ∈ closure W ∧
      (∀ z ∈ W, z ∉ a '' Icc 0 1 ∪ b '' Icc 0 t₁) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, (i.D.δ : ℝ) < dist (a v) (rotPole i.D (pythUnit i.u)) ∧
        (v ≤ t → (i.D.δ : ℝ) < dist (b v) (rotPole i.D (pythUnit i.u)))) := by
  intro a b
  have hrad : 0 < (j.D.rad : ℝ) := j.hDv.1
  set T : Set ℂ := a '' Icc 0 1 ∪ b '' Icc 0 t with hT
  have hTc : IsClosed T := by
    refine (IsCompact.union (isCompact_Icc.image_of_continuousOn ha)
      (isCompact_Icc.image_of_continuousOn (hb.mono ?_))).isClosed
    exact Icc_subset_Icc_right ht.2.le
  obtain ⟨r, hr0, hrT⟩ := Metric.isOpen_iff.1 hTc.isOpen_compl y hout
  have hu1 : ‖(y - j.D.center) / ((j.D.rad : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrad.le, ← dist_eq_norm, hr,
      div_self hrad.ne']
  obtain ⟨u, hu⟩ := exists_pythUnit_near hu1 (div_pos (half_pos hr0) hrad)
  have hmin : (0:ℝ) < min (r/4) ((j.D.rad : ℝ)/4) := lt_min (by linarith) (by linarith)
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hmin
  have hv' : ({j.D with δ := q} : SepDisk).valid :=
    ⟨j.hDv.1, hq0, j.hDv.2.2.1, hq1.trans_le (min_le_right _ _)⟩
  set pole : ℂ := rotPole j.D (pythUnit u) with hpole
  have hpy : dist pole y < r/2 := by
    have h1 : pole - y = ((j.D.rad : ℝ) : ℂ) *
        (pythUnit u - (y - j.D.center) / ((j.D.rad : ℝ) : ℂ)) := by
      have h2 : ((j.D.rad : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrad.ne'
      rw [hpole, rotPole, mul_sub, mul_div_cancel₀ _ h2, Complex.ofReal_ratCast]
      ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad.le]
    have h3 := mul_lt_mul_of_pos_left hu hrad
    rwa [mul_div_cancel₀ _ hrad.ne'] at h3
  have hpball : pole ∈ ball y r := by
    rw [mem_ball]; linarith
  have hpcl : pole ∈ closure j.D.ball := by
    change pole ∈ closure (ball j.D.center (j.D.rad : ℝ))
    rw [closure_ball _ hrad.ne', mem_closedBall, hpole, rotPole, dist_eq_norm,
      add_sub_cancel_left, norm_mul, norm_pythUnit, mul_one, Complex.norm_ratCast,
      abs_of_pos hrad]
  have hTmiss : ∀ z ∈ ball y r, z ∉ a '' Icc 0 1 ∪ b '' Icc 0 t₁ := by
    intro z hz h
    refine hrT hz ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (image_mono (Icc_subset_Icc_right ht.1) h)
  have hmeet : (V ∩ (ball y r ∩ j.D.ball)).Nonempty := by
    obtain ⟨c, hcb, hcV⟩ := mem_closure_iff.1 hy (ball y r) Metric.isOpen_ball (mem_ball_self hr0)
    exact ⟨c, hcV, hcb, hsub hcV⟩
  refine ⟨u, q, hv', V ∪ (ball y r ∩ j.D.ball), subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsPreconnected.union' hmeet hv
      ((convex_ball y r).inter (convex_ball j.D.center (j.D.rad : ℝ))).isPreconnected
  · exact union_subset hsub inter_subset_right
  · change pole ∈ closure (V ∪ (ball y r ∩ j.D.ball))
    exact closure_mono subset_union_right
      (Metric.isOpen_ball.inter_closure ⟨hpball, hpcl⟩)
  · rintro z (hz | hz)
    · exact hmiss z hz
    · exact hTmiss z hz.1
  · intro v hv1
    have hfar : ∀ z ∈ T, (q : ℝ) < dist z pole := by
      intro z hz
      have h1 : r ≤ dist z y := not_lt.1 fun h => hrT (mem_ball.2 h) hz
      have h2 := dist_triangle z pole y
      have h3 : (q : ℝ) < r/4 := hq1.trans_le (min_le_left _ _)
      linarith
    exact ⟨hfar _ (Or.inl ⟨v, hv1, rfl⟩), fun hvt => hfar _ (Or.inr ⟨v, ⟨hv1.1, hvt⟩, rfl⟩)⟩

end IGBlueprint.Lib.N27_4
