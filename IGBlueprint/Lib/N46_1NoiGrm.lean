import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_6PositiveReal

/-!
# Node 46.1, `arc_noise`: the germ of a map which is real on the reals

`Gm`, `real_germ`: the structure of `Lib/N63_3FinBGrm` and the lemma of `Lib/N53_1FinHBnk`, repeated here to keep the imports small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib

/-- A real conformal germ at `0`. -/
structure Gm (G : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ G (ball 0 R)
  inj : InjOn G (ball 0 R)
  zero : G 0 = 0
  up : MapsTo G (halfDisk R) H
  real : ∀ x : ℝ, |x| < R → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re
  low : ∀ z ∈ ball (0 : ℂ) R, z.im < 0 → (G z).im < 0

/-- **The reflected map**. -/
theorem real_germ {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ (ball 0 r ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ Φ (halfDisk r)) (hi : InjOn Φ (halfDisk r))
    (hu : MapsTo Φ (halfDisk r) H) (hre : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (Φ z).im = 0) (h0 : Φ 0 = 0) :
    ∃ G δ, δ ≤ r ∧ Gm G δ ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → G z = Φ z := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  obtain ⟨G, hGd, hGu, hGl⟩ := N4_1.reflection_conj Φ 0 r hr (by rwa [hz]) (by rw [hz]; exact hd.mono fun z h => ⟨h.2, h.1⟩) (by rwa [hz])
  rw [hz] at hGd hGu hGl
  have hm : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → z ∈ halfDisk r := fun z h h' => ⟨h', h⟩
  have hGr : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (G z).im = 0 := fun z h h' => by rw [hGu z h h'.ge]; exact hre z h h'
  have hup : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → 0 < (Φ z).im := fun z h h' => hu (hm z h h')
  have hlow : ∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (G z).im < 0 := fun z h h' =>
    N4_1.im_neg_of_lower (x := 0) (δ := r) (by rwa [hz]) (by rwa [hz]) (by rwa [hz]) h'
  have key : ∀ x : ℝ, |x| < r → ∃ d : ℝ, 0 < d ∧ deriv G x = d := fun x hx => by
    have hb : ball (x : ℂ) (r - |x|) ⊆ ball 0 r := fun z h => by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at h
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    refine N4_6PositiveReal.reflected_deriv_positive (sub_pos.2 hx) (hGd.mono hb) (fun z h => hGr z (hb h)) (fun z h => ?_) fun z h w h' e => ?_
    · show 0 < (G z).im
      rw [hGu z (hb h.1) (le_of_lt h.2)]; exact hup z (hb h.1) h.2
    · rw [hGu z (hb h.1) (le_of_lt h.2), hGu w (hb h'.1) (le_of_lt h'.2)] at e
      exact hi (hm z (hb h.1) h.2) (hm w (hb h'.1) h'.2) e
  have hdc : ContinuousAt (deriv G) 0 := ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr)
  obtain ⟨d, hd0, hdG⟩ := key 0 (by simpa using hr)
  rw [hz] at hdG
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 ((Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
    show 0 < (deriv G 0).re; rw [hdG]; simpa using hd0)))
  have hs : ball (0 : ℂ) (min r η) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hp : 0 < min r η := lt_min hr hη
  obtain ⟨Ψ, r', ρ, hr', hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hp
    ⟨by rw [hz]; exact hGd.mono hs, fun x h => hGr _ (hs (by rwa [hz] at h)) (by simp)⟩ (by rw [hz]; exact fun z h => hlow z (hs h))
    (by rw [hz]; exact fun z h => hηd z (ball_subset_ball (min_le_right _ _) h))
  have h2 : r' ≤ r := hrδ.trans (min_le_left _ _)
  have h3 := ball_subset_ball (x := (0 : ℂ)) h2
  refine ⟨G, r', h2, ⟨hr', hGd.mono h3, by have := hg.injG; rwa [hz] at this, (hGu 0 (mem_ball_self hr) le_rfl).trans h0, fun z h => ?_, fun x hx => ?_,
    fun z h => hlow z (h3 h)⟩, fun z h => hGu z (h3 h)⟩
  · show 0 < (G z).im
    rw [hGu z (h3 h.2) (le_of_lt h.1)]; exact hup z (h3 h.2) h.1
  · obtain ⟨d, h4, h5⟩ := key x (hx.trans_le h2)
    refine ⟨hGr _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_le h2) (by simp), ?_⟩
    rw [h5]; simpa using h4

end IGBlueprint.Lib.N46_1Noise
