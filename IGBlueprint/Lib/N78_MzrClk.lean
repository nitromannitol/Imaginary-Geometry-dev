import IGBlueprint.Lib.N78_MzlLns
import IGBlueprint.Lib.N78_MzaArr

/-!
# Node 78.1, `JoinBackStep`, 5: the receiver arc in the times of the seed line

`line_clock`: the seed line `L` is a first piece of the observed moving line, with a clock `g`. **`arc_read`**: every point of the arc of the moving line is a point of `L` before its end, since the
end of `L` is on the held path, which misses the arc. `arc_single`: there `L` has no double point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mzl (Lns)

attribute [-instance] IGBlueprint.curveTopology

theorem line_clock {f : SphereMap} {L C T M : Curve} {P Hd : Set Sph} (h : Lns f (L.join C) T M P Hd) (hl : L.finish = C.start) (h0 : L.run 0 ∈ half) (h1 : L.run 1 ∉ half) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧ (∀ v ∈ Icc 0 (g 1), ∃ u ∈ Icc (0:ℝ) 1, g u = v) ∧
      ∀ u ∈ Icc (0:ℝ) 1, f (L.run u) = M.run (g u) := by
  obtain ⟨θ, gA, hθ, a1, a2, a3, a4, -⟩ := h.clock
  obtain ⟨θ₁, hθ₁, e1, -⟩ := N60_4Fin.join_split hl
  have hLne : L.start ≠ L.finish := fun e => h1 (by rw [show L.run 1 = L.run 0 from e.symm]; exact h0)
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht0 : 0 < θ₁ := by
    refine lt_of_le_of_ne hθ₁.1 fun h2 => hLne ?_
    have h3 : ∀ v ∈ Icc (0:ℝ) 1, L.run v = (L.join C).run 0 := fun v hv => by
      have h4 : L.run v ∈ ((L.join C).part 0 θ₁).trace := by rw [e1]; exact ⟨v, hv, rfl⟩
      rw [N47_3Fin.trace_part _ le_rfl hθ₁.1 hθ₁.2, ← h2, Icc_self, image_singleton] at h4
      exact h4
    exact (h3 0 ⟨le_rfl, zero_le_one⟩).trans (h3 1 h01).symm
  have eid : L.map id = (L.join C).part 0 θ₁ := by rw [e1]; exact N62_7Fin.ofFun_run L
  obtain ⟨b, b1, b2, b3, b4⟩ := N78_Mza.exists_time h.move (f := id) continuousOn_id le_rfl ht0 hθ₁.2 eid
  have hs : Icc 0 θ₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hθ₁.2
  have bstr : StrictMonoOn b (Icc 0 1) := fun u hu v hv huv => by
    refine lt_of_le_of_ne (b1 hu hv huv.le) fun he => ?_
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hLne hu.1 huv hv.2
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
    refine hr' ?_
    have := (b4 r hrI).trans ((congrArg (L.join C).run (le_antisymm ((b1 hrI hv hr.2).trans he.ge) (b1 hu hrI hr.1))).trans (b4 u hu).symm)
    exact this
  have bone : b 1 = θ₁ := by
    obtain ⟨u, hu, e⟩ := b3 θ₁ ⟨ht0.le, le_rfl⟩
    exact le_antisymm (b2 h01).2 (e.ge.trans (b1 hu h01 hu.2))
  refine ⟨gA ∘ b, fun u hu v hv huv => a1 (hs (b2 hu)) (hs (b2 hv)) (bstr hu hv huv), fun u hu => ?_, fun v hv => ?_, fun u hu => ?_⟩
  · have := a2 (hs (b2 hu)); exact ⟨this.1, this.2.trans hθ.2⟩
  · obtain ⟨w, hw, e⟩ := a3 v ⟨hv.1, hv.2.trans (a2 (hs (b2 h01))).2⟩
    have h5 : w ≤ θ₁ := le_of_not_gt fun h6 => by
      have := a1 (hs (b2 h01)) hw (by rw [bone]; exact h6)
      rw [e] at this; exact absurd hv.2 (not_le.2 this)
    obtain ⟨u, hu, e'⟩ := b3 w ⟨hw.1, h5⟩
    exact ⟨u, hu, by rw [Function.comp_apply, e', e]⟩
  · rw [Function.comp_apply, ← a4 _ (hs (b2 hu)), ← b4 u hu]; rfl

section Arc
variable {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool}
include hB

/-- The held path misses the arc of the moving line. -/
theorem held_off (δ : Decor) {q : Sph} (hq : q ∈ (pr x j).trace) : q ∉ (line e x γ (!j)).run '' e.arc (!j) := by
  rintro ⟨τ, hτ, e1⟩
  have h7 := hB.2.2.2.2.2.2.1 (!j)
  have hIcc := h7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdis := h7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Bool.not_not] at hdis
  have hon : (line e x γ (!j)).run τ ∈ (line e x γ (!j)).trace := by
    have := hIcc (Ioo_subset_Icc_self hτ); exact ⟨τ, ⟨this.1.le, this.2.le⟩, rfl⟩
  obtain ⟨w, hw, e2⟩ := hq
  rcases lt_or_ge w (arrive e x γ j) with h1 | h1
  · exact N78_Mza.region_off (N78_Mza.before_in (δ := δ) j hB ⟨hw.1, h1⟩) (N78_Mza.lines_of (δ := δ) (!j) (by rw [e2, ← e1]; exact hon))
  · exact disjoint_left.1 hdis ⟨τ, hτ, rfl⟩ (by rw [e1, ← e2]; exact N78_Mza.tail_on j hB ⟨h1, hw.2⟩)

theorem arc_times {τ : ℝ} (hτ : τ ∈ e.arc (!j)) : (line e x γ (!j)).times ((line e x γ (!j)).run τ) = {τ} :=
  (hB.2.2.2.2.2.2.1 (!j)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ

variable {f : SphereMap} {L : Curve} {g : ℝ → ℝ} (g1 : StrictMonoOn g (Icc 0 1)) (g2 : MapsTo g (Icc 0 1) (Icc 0 1))
  (g4 : ∀ u ∈ Icc (0:ℝ) 1, f (L.run u) = (line e x γ (!j)).run (g u))
include g1 g2 g4

/-- **The arc is read on `L` before its end.** -/
theorem arc_read (δ : Decor) (g3 : ∀ v ∈ Icc 0 (g 1), ∃ u ∈ Icc (0:ℝ) 1, g u = v) (h1 : f (L.run 1) ∈ (pr x j).trace) {s₀ : ℝ} (hs : s₀ ∈ Ico (0:ℝ) 1)
    (h0 : (E3.aux e x γ (!j)).finish = f (L.run s₀)) : ∀ τ ∈ e.arc (!j), ∃ s ∈ Ico (0:ℝ) 1, g s = τ := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs' := Ico_subset_Icc_self hs
  have hno : g 1 ∉ e.arc (!j) := fun h => held_off hB δ h1 ⟨g 1, h, (g4 1 h01).symm⟩
  obtain ⟨τ₁, h2, e2⟩ : (E3.aux e x γ (!j)).finish ∈ (line e x γ (!j)).run '' e.arc (!j) := (hB.2.2.2.2.2.2.1 (!j)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 : g s₀ = τ₁ := by
    have : g s₀ ∈ (line e x γ (!j)).times ((line e x γ (!j)).run τ₁) := ⟨g2 hs', by rw [e2, h0, g4 s₀ hs']⟩
    rwa [arc_times hB h2] at this
  have h4 : g s₀ < g 1 := g1 hs' h01 hs.2
  intro τ hτ
  have h5 : τ < g 1 := lt_of_not_ge fun h6 => hno ((show OrdConnected (e.arc (!j)) from ordConnected_Ioo).out h2 hτ ⟨h3 ▸ h4.le, h6⟩)
  have h6 := (hB.2.2.2.2.2.2.1 (!j)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self hτ)
  obtain ⟨s, hs2, e3⟩ := g3 τ ⟨h6.1.le, h5.le⟩
  exact ⟨s, ⟨hs2.1, hs2.2.lt_of_ne fun h7 => by rw [h7] at e3; exact h5.ne e3.symm⟩, e3⟩

theorem arc_single {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h : g s ∈ e.arc (!j)) : L.times (L.run s) = {s} := by
  refine Subset.antisymm (fun v ⟨hv, ev⟩ => ?_) (by rintro _ rfl; exact ⟨hs, rfl⟩)
  have h2 : g v ∈ (line e x γ (!j)).times ((line e x γ (!j)).run (g s)) := ⟨g2 hv, by rw [← g4 v hv, ← g4 s hs, ev]⟩
  rw [arc_times hB h] at h2
  exact g1.injOn hv hs h2

end Arc

end IGBlueprint.Lib.N78_Mzr
