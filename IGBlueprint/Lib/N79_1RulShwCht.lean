import IGBlueprint.Lib.N79_1RulOrdAbv
import IGBlueprint.Lib.N62_8FinDetLft

/-!
# Step 1b of 79.1, `ShowStep`: a chart on the upper side of a proper line

`upper_chart`: near each point of a proper line there is a conformal chart of a half disk, as small as one wants, whose diameter runs along the
line and whose inside lies on the upper side. `exists_apart`: two lines without a common arc: in each time interval the first one has points
off the second one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulShw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Pair Straight exists_global piece_of_range)
open IGBlueprint.Lib.N62_8Fin (base base_mono half_sub_base real_mem_base)

variable {f : ℝ → ℂ}

theorem closed_half {q r : ℝ} (h : q < r) : closure (halfDisk q) ⊆ base r := fun _ hz =>
  let h1 := N27_6Fin.clHalf_sub hz
  ⟨h1.1, h1.2.trans_lt h⟩

/-- **A chart on the upper side of a proper line**, as small as one wants. -/
theorem upper_chart (hf : ProperLine f) (τ : ℝ) {U : Set ℂ} (hU : U ∈ 𝓝 (f τ)) {N : Set ℝ} (hN : N ∈ 𝓝 τ) :
    ∃ (r : ℝ) (Φ : ℂ → ℂ) (ρ : ℝ → ℝ), 0 < r ∧ ContinuousOn Φ (closure (halfDisk r)) ∧ InjOn Φ (closure (halfDisk r)) ∧
      DifferentiableOn ℂ Φ (halfDisk r) ∧ MapsTo Φ (halfDisk r) (U ∩ upSet f) ∧
      (∀ x ∈ Icc (-r) r, ρ x ∈ N ∧ Φ (x : ℝ) = f (ρ x)) ∧ StrictMonoOn ρ (Icc (-r) r) := by
  let c : Passage := ⟨univ, f, logSecants univ f, 0⟩
  have hc : c.localArc τ := N29_1.localArc_of_logSecants (a := c) rfl hf rfl τ
  obtain ⟨r, Φ, L, α, ρ, S, -, hmU, hmN⟩ := N62_8Fin.exists_left hc hU hN
  have hmem : ∀ x ∈ Ioo (-r) r, Φ (x : ℝ) = f (ρ x) := fun x hx => (S.mem x hx).2
  have hmono : StrictMonoOn ρ (Ioo (-r) r) := fun x hx y hy hxy => by
    have h1 : (1 : ℝ) * ρ x < 1 * ρ y := S.mono hx hy hxy
    linarith
  obtain ⟨F, hF⟩ := exists_global hf
  obtain ⟨r1, r2, r3⟩ := N27_3Fin.recentre hF.lift (hF.real τ)
  set G : ℂ ≃ₜ ℂ := F.F.trans (Homeomorph.addRight (-F.F (f τ))) with hG
  have hΦ0 : Φ 0 = f τ := by
    have h1 := hmem 0 ⟨neg_lt_zero.2 S.pos, S.pos⟩
    rw [Complex.ofReal_zero, S.at_] at h1; exact h1
  have hL := N27_3Fin.pairLift_comp S.pair S.cont r1 (mapsTo_univ _ _)
  have h0 : (G ∘ Φ) 0 = 0 := by
    show F.F (Φ 0) + -F.F (f τ) = 0
    rw [hΦ0, add_neg_cancel]
  obtain ⟨_, -, q, hq, hpos⟩ := N62_8Fin.half_turn S.pos hL (G.continuous.comp_continuousOn S.cont) h0
    (fun x hx => by show (G (Φ x)).im = 0; rw [r2, hmem x hx]; exact hF.real _)
    (fun x hx y hy hxy => by
      show (G (Φ x)).re < (G (Φ y)).re
      rw [r3, r3, hmem x hx, hmem y hy]
      exact sub_lt_sub_right (hF.mono (hmono hx hy hxy)) _)
  have hq2 : q / 2 < q := half_lt_self hq.1
  have hb : base q ⊆ base r := base_mono hq.2
  have hsub : closure (halfDisk (q / 2)) ⊆ base r := (closed_half hq2).trans hb
  have hsub' : halfDisk (q / 2) ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball (hq2.le.trans hq.2) hz.2⟩
  have hI : Icc (-(q / 2)) (q / 2) ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1, hq.2], by linarith [hx.2, hq.2]⟩
  refine ⟨q / 2, Φ, ρ, half_pos hq.1, S.cont.mono hsub, S.inj.mono hsub, S.diff.mono hsub', fun z hz => ⟨?_, ?_⟩,
    fun x hx => ⟨hmN (hI hx), hmem x (hI hx)⟩, hmono.mono hI⟩
  · exact hmU (hsub (subset_closure hz))
  · have h1 := (hpos z (closed_half hq2 (subset_closure hz))).1 hz.1
    have h2 : 0 < (G (Φ z)).im := h1
    rw [r2] at h2
    exact (hF.up _).1 h2

variable {k M : ℝ} {x y : Passage} {a b : ℂ}

/-- **In each time interval the lower line of a pair has points off the upper one.** -/
theorem exists_apart (h : Pair k M x y a b) {v t : ℝ} (hvt : v < t) : ∃ w ∈ Icc v t, x.pos w ∉ range y.pos := by
  by_contra hn
  push Not at hn
  have hx := h.fst.line
  have hy := h.snd.line
  set φ : ℝ → ℝ := fun w => Function.invFun y.pos (x.pos w) with hφ
  have hpos : ∀ w ∈ Icc v t, y.pos (φ w) = x.pos w := fun w hw => Function.invFun_eq (hn w hw)
  have hc : ContinuousOn φ (uIcc v t) := by
    rw [uIcc_of_le hvt.le]; exact (N29_1.continuousOn_time hy).comp hx.cont.continuousOn hn
  have hne : φ v ≠ φ t := fun e => hvt.ne (hx.inj (by
    rw [← hpos v ⟨le_rfl, hvt.le⟩, ← hpos t ⟨hvt.le, le_rfl⟩, e]))
  have hr : ∀ w ∈ Icc (min (φ v) (φ t)) (max (φ v) (φ t)), y.pos w ∈ range x.pos := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := intermediate_value_uIcc hc hw
    rw [uIcc_of_le hvt.le] at hp
    exact ⟨p, (hpos p hp).symm⟩
  have hIx : ∀ q, q ∈ x.I := fun q => by rw [h.fst.I]; exact mem_univ q
  have hIy : ∀ q, q ∈ y.I := fun q => by rw [h.snd.I]; exact mem_univ q
  have hlt := min_lt_max.2 hne
  obtain ⟨p, q, -, -, h1⟩ := piece_of_range hx hy hlt hr
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h.not_shared ⟨p, hIx _, q, hIx _, _, hIy _, _, hIy _, h1, hlt.ne, h2⟩
  · exact h.not_shared ⟨q, hIx _, p, hIx _, _, hIy _, _, hIy _, h1, hlt.ne', h2⟩

end IGBlueprint.Lib.N79_1RulShw
