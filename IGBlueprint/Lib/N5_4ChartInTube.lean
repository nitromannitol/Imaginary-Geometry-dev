import IGBlueprint.Lib.N5_4CorridorChart

/-! The normalized Jordan corridor within the prescribed fixed tube. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter
open InteractingSLE.WangWu (jordanIn)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

theorem exists_chart_in_tube {w : Word} {J : Set ℝ} {r x : ℝ}
    (hJ : OpenReading w .right J r) (hmarks : Disjoint J w.marks) (hx : x ∈ J)
    {c : Curve} {T : Region} (hc : Crosscut half c) (h0 : c.start = pt 0)
    (h1 : c.finish = realPt x) (hT : IsOpen T) (ht : c.trace ⊆ T) :
    ∃ U Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧ U = jordanIn Γ ∧
      U ⊆ H ∧ pt '' closure U ⊆ T ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure U →
        (t = 0 ∨ t ∉ w.marks) ∧ (|t| < x/3 ∨ t ∈ J ∧ 2*x/3 < t)) ∧
      (∀ u ∈ ({0,x} : Set ℝ), ∃ δ > 0, ball (u : ℂ) δ ∩ H ⊆ U) ∧
      ∃ y ∈ Γ, 0 < y.im ∧ ∃ Ψ : ℂ → ℂ,
        IsConformalBijection Ψ U H ∧
        ContinuousOn Ψ (closure U \ {y}) ∧ InjOn Ψ (closure U \ {y}) ∧
        MapsTo Ψ (closure U \ {y}) QuantumZipper.Hbar ∧
        Ψ 0 = 0 ∧ 0 < (Ψ (x : ℂ)).re ∧ (Ψ (x : ℂ)).im = 0 ∧
        Tendsto (fun z => ‖Ψ z‖) (𝓝[closure U \ {y}] y) atTop := by
  obtain ⟨g,hgc,hgi,hg0,hg1,hgT,hgo,hgH,hgR,hgC,hgj⟩ :=
    exists_markFree_corridor hJ hmarks hx hc h0 h1 hT ht
  let U := g '' ball 0 1
  let Γ := g '' sphere 0 1
  have hΓ : LQGMetric.JordanMap.IsJordanCurve Γ :=
    ⟨g,hgc.mono sphere_subset_closedBall,hgi.mono sphere_subset_closedBall,rfl⟩
  have hcl : closure U = g '' closedBall 0 1 := by
    refine (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hgc).isClosed).antisymm ?_
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact (by rw [closure_ball (0:ℂ) one_ne_zero]; exact hgc :
      ContinuousOn g (closure (ball 0 1))).image_closure
  have hΓcl : Γ ⊆ closure U := by rw [hcl]; exact image_mono sphere_subset_closedBall
  have hΓH : ∀ z ∈ Γ, 0 ≤ z.im := by
    intro z hz
    have h := closure_mono hgH (hΓcl hz)
    change z ∈ closure QuantumZipper.H at h
    rw [InteractingSLE.closure_H] at h
    exact h
  have hxpos : 0 < x := by simpa [Side.ray,Side.sign] using hJ.2.2.1 hx
  have hgap : (↑(x/2) : ℂ) ∉ Γ := by
    intro h
    rcases (hgR (x/2) (hcl ▸ hΓcl h)).2 with h | h
    · rw [abs_of_pos (by linarith : 0 < x/2)] at h
      linarith
    · linarith [h.2]
  have h0Γ : (0:ℂ) ∈ Γ := ⟨-1,by simp,hg0⟩
  have hxΓ : (x:ℂ) ∈ Γ := ⟨1,by simp,hg1⟩
  obtain ⟨y,hy,hyim,Ψ,hΨ⟩ := exists_ordered_jordan_chart hΓ h0Γ hxΓ hxpos hΓH hgap
  refine ⟨U,Γ,hΓ,hgj,hgH,by rw [hcl]; exact hgT,?_,hgC,y,hy,hyim,Ψ,?_⟩
  · intro t ht
    exact hgR t (hcl ▸ ht)
  · change U = jordanIn Γ at hgj
    rw [hgj]
    exact hΨ

end IGBlueprint.Lib.N5_4
