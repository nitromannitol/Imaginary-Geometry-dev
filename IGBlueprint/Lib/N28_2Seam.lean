import IGBlueprint.Lib.N28_2SeamRetained
import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N27_5ProperSignals
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1Half13

/-!
Node 28.2, the seam: if the whole plane entrance sees every point, then every visit of every
background is seen. Proper domains go through the compact exit laws of the maximal ray.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib N22_1 N25_2 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N27_5

/-- The exit times of a consistent ray from the exhausting windows increase strictly. -/
theorem exitTime_lt_succ_of_consistent {V : ℕ → Window} {γ : Ray}
    (hV : ∀ n, closure (points (V n)) ⊆ points (V (n + 1)))
    (hc : Ray.consistent V γ) (hreg : ∀ n, γ n ∈ PrefixRegular) (n : ℕ) :
    (γ n).exitTime (V n) < (γ (n + 1)).exitTime (V (n + 1)) := by
  have hmono : ∀ m, points (V m) ⊆ points (V (m + 1)) := fun m => subset_closure.trans (hV m)
  refine lt_of_le_of_ne (N27_1.exitTime_mono_of_consistent hc hmono n) fun heq => ?_
  have hcont : Continuous (γ n).η := (hreg n).1.1.2
  have hmem : (γ n).η ((γ n).exitTime (V n)) ∈ closure (points (V n)) :=
    mem_closure_of_tendsto
      (hcont.continuousWithinAt (s := Iio ((γ n).exitTime (V n)))
        (x := (γ n).exitTime (V n))).tendsto
      (eventually_nhdsWithin_of_forall fun s hs => (hc n).1.2.1 s hs)
  refine (hc (n + 1)).1.1 ?_
  rw [← heq, (N27_1.step_of_consistent hc n).2 _ le_rfl]
  exact hV n hmem

/-- The seam of node 28.2. -/
theorem seam {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4) (_hr : Sites p.q R)
    (hall : PlaneAll p R) : AllVisits p R := by
  intro Ω _ b P θ h γ hfit hP _ hray
  unfold RaySample at hray
  dsimp only at hray
  obtain ⟨h0, -, hray⟩ := hray
  by_cases hU : b.U = ⊤
  · rw [if_pos hU] at hray
    obtain ⟨e, hl, hal⟩ := hray
    exact seam_plane hp hall P θ b.U hU h γ e hl hal
  rw [if_neg hU] at hray
  have key : ∀ W : Window, W = b.U →
      HasLawOn P (fun x => (γ x, moveField W 0 (θ * p.σ) (h x)))
        (maximal p W (fun w => b.m (w + 0) + θ * p.σ)) →
      ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U 0) (γ x) s →
        Seen R p (h x) (γ x) θ s := by
    intro W hWU hlaw
    subst hWU
    obtain ⟨hvalid, hconn, -⟩ := hfit
    have hharm : Harmonic (points b.U) b.m := by
      rcases hvalid with h1 | h1
      · exact h1.2.2.1
      · exact absurd h1.1 hU
    have hgreen : Greenian b.U := by
      rcases hvalid with h1 | h1
      · exact h1.1
      · exact absurd h1.1 hU
    set m' : ℂ → ℝ := fun w => b.m (w + 0) + θ * p.σ with hm'
    have hW : properData b.U m' := by
      refine ⟨hgreen, hconn, h0, hU, ?_⟩
      have hm2 : m' = b.m + fun _ => θ * p.σ := by
        funext w
        simp [hm']
      rw [hm2]
      exact InnerProductSpace.HarmonicOnNhd.add hharm
        (InnerProductSpace.harmonicOnNhd_const _)
    have hmove : ∀ H : Fld b.U, moveField b.U 0 (θ * p.σ) H = shift H (θ * p.σ) := by
      intro H
      have h1 := N27_5.moveField_readback (D := b.U) hU le_rfl 0 (θ * p.σ) H
      rw [neg_zero, N27_5.around_zero, N27_5.moveField_zero_window,
        N21_2.restrictField_self] at h1
      exact h1
    obtain ⟨hex, -, hcons, hlawx⟩ := N27_5.maximal_exit_law hp hW
    have hclos : ∀ n, closure (points (exhauster b.U n)) ⊆ points (exhauster b.U (n + 1)) :=
      fun n => (hex.1 n).2.2
    have hmono : ∀ n, points (exhauster b.U n) ⊆ points (exhauster b.U (n + 1)) :=
      fun n => subset_closure.trans (hclos n)
    have hseen : ∀ i, ∀ᵐ y ∂maximal p b.U m',
        ExitSeen R p b.U (exhauster b.U i) y.2
          ((N20_0.planeContinuous (y.1 (i + 1))).exitRay (exhauster b.U i)) := by
      intro i
      have hB : exitWindow (exhauster b.U i) b.U := (hex.1 i).1
      have hL := hlawx (exhauster b.U i) (i + 1) hB (hex.1 i).2
      obtain ⟨hloc, -⟩ := n22_1 p b.U m' hp hW
      have hpres : ExitPrescription p m' (exhauster b.U i)
          (exitJoint p m' (exhauster b.U i) b.U) :=
        Classical.epsilon_spec (hloc _ hB).1.exists
      have hs := exit_seen_ae hp hk hall hW hB hpres
      rw [← hL.2] at hs
      exact ae_of_ae_map hL.1 hs
    have hmax : ∀ᵐ y ∂maximal p b.U m', Ray.consistent (exhauster b.U) y.1 ∧
        (∀ n, y.1 n ∈ PrefixRegular) ∧
        ∀ i, ExitSeen R p b.U (exhauster b.U i) y.2 (y.1 i) := by
      filter_upwards [hcons, ae_all_iff.2 hseen] with y hc hs
      refine ⟨hc.1, fun n => (hc.2 n).1, fun i => ?_⟩
      have h1 : N20_0.planeContinuous (y.1 (i + 1)) = y.1 (i + 1) :=
        if_pos (hc.2 (i + 1)).1.1
      have h2 := hs i
      rw [h1, (hc.1 i).2] at h2
      exact h2
    rw [← hlaw.2] at hmax
    filter_upwards [ae_of_ae_map hlaw.1 hmax] with x hx s hlive
    obtain ⟨hc, hreg, hsee⟩ := hx
    rw [hmove] at hsee
    rw [N27_5.around_zero] at hlive
    obtain ⟨n, hn⟩ := hlive
    have hlt : s < (γ x (n + 1)).exitTime (exhauster b.U (n + 1)) :=
      lt_of_le_of_lt hn (exitTime_lt_succ_of_consistent hclos hc hreg n)
    set i := n + 1 with hi
    have hA : ∀ u ≤ (γ x i).exitTime (exhauster b.U i),
        Ray.atClock b.U (γ x) u = (γ x i).absolute u := by
      intro u hu
      have hne : {m | u ≤ Ray.endTime b.U (γ x) m}.Nonempty := ⟨i, hu⟩
      have hle : sInf {m | u ≤ Ray.endTime b.U (γ x) m} ≤ i := Nat.sInf_le hu
      exact (N27_1.Q025.Half.absolute_of_consistent hc hmono hle (Nat.sInf_mem hne)).symm
    have hη : (Ray.atClock b.U (γ x) s).η s = (γ x i).η s := by
      rw [hA s hlt.le]
      show (γ x i).η (min s s) = _
      rw [min_self]
    have hlog : ∀ u ≤ (γ x i).exitTime (exhauster b.U i),
        Ray.logPath b.U (γ x) u = (γ x i).tipLog u := by
      intro u hu
      unfold Ray.logPath
      rw [hA u hu]
      exact N29_1.tipLog_absolute le_rfl
    have hpt : Ray.atPoint b.U 0 (γ x) s = (γ x i).η s := by
      unfold Ray.atPoint
      rw [N27_5.around_zero, hη, add_zero]
    intro j ε hε
    obtain ⟨D, l, hL, hDU, -, hmem, hball, hz, hov, hmark, hvis⟩ :=
      hsee i (hc i).1 s hlt j ε hε
    refine ⟨D, l, hL, hDU, ?_, ?_, hz, hov, ?_, ?_⟩
    · rw [hpt]
      exact hmem
    · rw [hpt]
      exact hball
    · unfold Sheet.marked
      rw [hz, hpt, N27_5.around_zero, hlog s hlt.le]
      exact hmark
    have hD : D ≤ b.U := fun z hz => hDU.2 (subset_closure hz)
    refine visible_mono (a := exitView (γ x i) (exhauster b.U i) p j)
      (a' := Passage.fromRay b.U 0 (γ x) p θ j) ?_ ?_ ?_ hvis
    · intro u hu
      show Ray.live (around b.U 0) (γ x) u
      rw [N27_5.around_zero]
      exact ⟨i, le_of_lt hu⟩
    · intro u hu
      show _ = Complex.exp (deck j (Ray.logPath (around b.U 0) (γ x) u)) + 0
      rw [N27_5.around_zero, hlog u (le_of_lt hu)]
      rfl
    · rw [sheet_field_shift hD, N25_2Pin.shift_shift]
      congr 1
      show θ * p.σ + -(-(0 : ℝ) * p.σ - j * p.r) = -(-θ * p.σ - j * p.r)
      ring
  exact key (around b.U 0) (N27_5.around_zero b.U) hray

end IGBlueprint.Lib.N28_2
