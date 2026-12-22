import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N27_1Route

/-!
Piece 12n of node 27.1: on a successful wall ray the late tails are short.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

variable {k : ℝ} {e : Side}
variable {U : Window} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ} {a : ℂ → ℝ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray} {b d' : Book}

theorem lateShort (h : capOK U k e z g a L) (hn : nestAt V z (g '' trialDisk))
    (ht : through U z g L V P Q)
    (hd : reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0)) :
    ∀ᵐ w ∂Q, won k e w → ∀ᶠ i in atTop, w ∈ d'.tail i := by
  obtain ⟨hcont, hinj, -, hgI, -⟩ := h
  filter_upwards [hd.2, ht.2.2.1] with w hw hreg
  rintro ⟨T, hR, -, x, hx, -, hland, -⟩
  set c := Passage.ray hWin Complex.I w k 0 with hc
  have hIT : Complex.I ∈ trialDisk := TrialDisk.2.2.1
  have hIc : Complex.I ∈ closure trialDisk := subset_closure hIT
  have hxc : (x:ℂ) ∈ closure trialDisk :=
    (TrialDisk.2.2.2.2 x).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxI : (x:ℂ) ≠ Complex.I := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hgx : g x ≠ g Complex.I := fun h => hxI (hinj hxc hIc h)
  have hmemT : ∀ s ∈ c.I, c.pos s ∈ trialDisk := by
    intro s hs
    have h1 := passage_mem hreg hs
    have h2 := passage_norm_lt hreg hR hs
    refine ⟨h1, ?_⟩
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨ε1, hε1, hs1⟩ := smallTail_of_near hgx
  obtain ⟨ε2, hε2, hs2⟩ := smallTail_of_near hxI
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousWithinAt_iff.1 (hcont x hxc) ε1 hε1
  set η := min (min δ ε2) 1 with hη
  have hη0 : 0 < η := lt_min (lt_min hδ hε2) one_pos
  obtain ⟨n, hland'⟩ := hland (η/3) (by positivity)
  have hnlive : Ray.endTime (around hWin Complex.I) w n ∈ c.I := ⟨n, le_rfl⟩
  obtain ⟨m0, hm0⟩ := exit_cofinal hreg (hcont.mono subset_closure) hIT hn hmemT hnlive
  refine eventually_atTop.2 ⟨m0, fun i hi => ?_⟩
  obtain ⟨hex, -⟩ := hw i
  obtain ⟨t, hmono, hexit, -, hshort⟩ := hex
  rw [hshort]
  have hti : Ray.endTime (around hWin Complex.I) w n < t i :=
    hm0 i hi (t i) (hexit i).1 (hexit i).2.1
  set D := c.pos '' (c.I ∩ Ici (t i) ∩ ⋃ m, Iic (t m)) with hD
  have hDx : ∀ y ∈ D, y ∈ trialDisk ∧ dist y x < η := by
    rintro y ⟨s, ⟨⟨hs, hsi⟩, -⟩, rfl⟩
    have hns : Ray.endTime (around hWin Complex.I) w n < s := hti.trans_le hsi
    have h1 := hland' s hs hns
    rw [← passage_pos hreg (k := k) (θ := 0) hs] at h1
    have h2 := passage_norm_lt hreg hR hs
    have h3 : ‖(x:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hx.1.le, hx.2.le⟩
    have h4 := norm_sub_le_of_sdist h2.le h3
      (by have := min_le_right (min δ ε2) 1; linarith) h1
    refine ⟨hmemT s hs, ?_⟩
    rw [dist_eq_norm]
    linarith
  constructor
  · apply hs1
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hDx y hy
    exact hgδ (subset_closure h1.1)
      (h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · rw [image_id]
    apply hs2
    intro y hy
    exact (hDx y hy).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
