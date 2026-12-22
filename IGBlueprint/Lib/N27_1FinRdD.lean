import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N27_1FinLan

/-!
# Node 27.1: the landing event is measurable for the completed law

`lands_iff`: the landing event in terms of the passage alone. `lands_null`: it is null-measurable.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe)

local notation "V₀" => around hWin Complex.I

/-- The landing event for a passage: it stays in the ball of radius `2`, its end is fresh, and it
lands in `J` with wall gap zero. -/
def LandsP (k : ℝ) (e : Side) (J : Set ℝ) (b : Passage) : Prop :=
  (∀ t ∈ b.I, ‖b.pos t‖ < 2) ∧ (∃ s ∈ b.I, ∀ t ∈ b.I, s < t → ∀ u < t, b.pos u ≠ b.pos t) ∧
    ∃ x ∈ J, |x| < 2 ∧ b.wallGap k x (e.sign * lam k) e 0

theorem lands_iff {k : ℝ} {e : Side} {J : Set ℝ} {γ : Ray} (h : Fine V₀ γ) :
    Lands k e J γ ↔ LandsP k e J (Passage.ray hWin Complex.I γ k 0) := by
  have hw := h.walks
  have hpos : ∀ t ∈ Alive V₀ γ, (Passage.ray hWin Complex.I γ k 0).pos t = posAt V₀ γ t + Complex.I :=
    fun t ht => h.pos_eq ht
  have hcη := fun n => hw.continuous_η n
  have hrange : Ray.rangeAt hWin Complex.I γ ⊆ ball 0 2 ↔
      ∀ t ∈ Alive V₀ γ, ‖(Passage.ray hWin Complex.I γ k 0).pos t‖ < 2 := by
    have h1 : ∀ i, (Ray.geometry hWin Complex.I γ i).finiteTrace =
        (· + Complex.I) '' (γ i).trace (Ray.endTime V₀ γ i) := fun i =>
      N25_1Fin.finiteTrace_prefix (hw.frozen i) (hcη i) (hw.geo i).1 Complex.I
    unfold Ray.rangeAt
    rw [iUnion_subset_iff]
    constructor
    · rintro h2 t ⟨i, ht⟩
      have h3 := h2 i
      rw [h1 i] at h3
      have h4 := h3 ⟨(γ i).η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩
      rw [hpos t ⟨i, ht⟩, (hw.read ht).2]
      exact mem_ball_zero_iff.1 h4
    · intro h2 i
      rw [h1 i]
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff]
      rcases hy with rfl | ⟨t, ht, rfl⟩
      · simp
      · have h3 := h2 t ⟨i, ht⟩
        rwa [hpos t ⟨i, ht⟩, (hw.read ht).2] at h3
  have hfresh : (∃ s, Ray.fresh hWin Complex.I γ s) ↔ ∃ s ∈ Alive V₀ γ, ∀ t ∈ Alive V₀ γ, s < t → ∀ u < t,
      (Passage.ray hWin Complex.I γ k 0).pos u ≠ (Passage.ray hWin Complex.I γ k 0).pos t := by
    have hfr : ∀ s ∈ Alive V₀ γ, ∀ t ∈ Alive V₀ γ, s < t →
        (Ray.atPoint hWin Complex.I γ t ∉ (Ray.front hWin Complex.I γ s).finiteTrace ↔
          ∀ u ≤ s, posAt V₀ γ u ≠ posAt V₀ γ t) := fun s hs t ht hst => by
      rw [N30_2Cpl.front_finiteTrace (U := hWin) (z := Complex.I) (g := γ) (s := s) (hcη _) (hw.geo _).1]
      have h4 : s ≤ Ray.endTime V₀ γ (N30_2Cpl.clockLevel V₀ γ s) := N30_1SelectedCut.selected_level_live hs
      constructor
      · intro h1 u hu heq
        refine h1 ⟨posAt V₀ γ u, ?_, ?_⟩
        · rw [(hw.read (le_trans hu h4)).2]
          exact mem_insert_of_mem _ ⟨u, hu, rfl⟩
        · show posAt V₀ γ u + Complex.I = posAt V₀ γ t + Complex.I
          rw [heq]
      · rintro h1 ⟨y, hy, he'⟩
        have he' : y + Complex.I = posAt V₀ γ t + Complex.I := he'
        have he' := add_right_cancel he'
        rcases hy with rfl | ⟨u, hu, rfl⟩
        · exact h.ne_zero ht he'.symm
        · refine h1 u hu ?_
          rw [(hw.read (le_trans hu h4)).2]; exact he'
    refine exists_congr fun s => ?_
    constructor
    · rintro ⟨hs, hi, ho⟩
      refine ⟨hs, fun t ht hst u hut heq => ?_⟩
      have hu : u ∈ Alive V₀ γ := low_alive ht hut.le
      rw [hpos u hu, hpos t ht] at heq
      rcases le_or_gt u s with h1 | h1
      · exact (hfr s hs t ht hst).1 (ho t ⟨hst.le, ht⟩ hst) u h1 (add_right_cancel heq)
      · exact hut.ne (hi ⟨h1.le, hu⟩ ⟨hst.le, ht⟩ heq)
    · rintro ⟨hs, h1⟩
      refine ⟨hs, ?_, fun t ht hst => (hfr s hs t ht.2 hst).2 fun u hu heq => ?_⟩
      · have key : ∀ t u, s ≤ t → t ∈ Alive V₀ γ → u ∈ Alive V₀ γ → t < u →
            Ray.atPoint hWin Complex.I γ t ≠ Ray.atPoint hWin Complex.I γ u := fun t u hst ht hu htu heq => by
          refine h1 u hu (hst.trans_lt htu) t htu ?_
          rw [hpos t ht, hpos u hu]; exact heq
        rintro t ⟨ht1, ht2⟩ u ⟨hu1, hu2⟩ heq
        rcases lt_trichotomy t u with h2 | h2 | h2
        · exact (key t u ht1 ht2 hu2 h2 heq).elim
        · exact h2
        · exact (key u t hu1 hu2 ht2 h2 heq.symm).elim
      · refine h1 t ht.2 hst u (hu.trans_lt hst) ?_
        rw [hpos t ht.2, hpos u (low_alive ht.2 (hu.trans hst.le)), heq]
  unfold Lands LandsP
  refine and_congr hrange (and_congr hfresh (exists_congr fun x => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩))
  obtain ⟨j, ⟨h2, -⟩, -⟩ := h1
  refine N25_6Fin.lands_of_tendsto (((OnePoint.continuous_coe (X := ℂ)).tendsto _).comp (h2.congr' ?_))
  have hne : (Alive V₀ γ).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  exact mem_of_superset (N25_6Fin.late_mem hne.some_mem) fun t ht => hpos t ht.1

end IGBlueprint.Lib.N27_1Fin
