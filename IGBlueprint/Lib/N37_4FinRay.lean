import IGBlueprint.Lib.N37_4FinDec
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.Lib.N37_1Fin
import IGBlueprint.Lib.N29_9FinDet
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 37.4: the almost sure facts, and the step `FaceStep`

`mate_of_twin`: the first ray of a twin, turned to the right level, is a mate. `ae_rays`: almost surely the first ray has all properties of
`Rays`. `faceStep`: the step `FaceStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin

variable {U V : Window} {p : Seed} {θ φ : ℝ} {h : Fld U} {x y : Ray} {e : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ} {T : ℝ}

theorem tipLog_turn (e : PlaneRay) (M : ℤ) : (e.addIndex M).tipLog = deck M ∘ e.tipLog := funext (N29_1.tipLog_addIndex M)

/-- **The first ray of a twin is a mate.** -/
theorem mate_of_twin (w : Twin p θ φ h x y V e B g M) (hT : T ∈ Alive U x) (hV : ∀ u ≤ T, cexp (Ray.logPath U x u) ∈ points V) :
    Mate U x T (e.addIndex M) := by
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  have hc := w.fst T (by rw [h0]; exact hT) (by
    intro u hu; rw [h0]
    show cexp (deck 0 (Ray.logPath U x u)) ∈ _
    rw [N29_5Fin.exp_deck]; exact hV u hu)
  rw [h0] at hc
  have hf := w.fine
  refine ⟨⟨hf.addIndex M, ?_⟩, hT, fun t ht => ?_, fun j s t hst htT => ?_⟩
  · have h1 := N29_9Fin.below_shift hf.line (Ln.line' ⟨hf, w.below⟩) w.below M
    have h2 : deck 1 ∘ (e.addIndex M).tipLog = deck M ∘ (deck 1 ∘ e.tipLog) := by
      rw [tipLog_turn]; funext t; simp only [Function.comp_apply, deck]; push_cast; ring
    rw [h2, tipLog_turn]; exact h1
  · have h1 := (hc 0).pos t ht
    rw [(sheet_line hf p θ 0).2.1] at h1
    have h2 : deck 0 (e.tipLog t) = deck 0 (Ray.logPath U x t) - tn M := h1
    rw [tipLog_turn]
    show _ = deck M (e.tipLog t)
    have h3 : Ray.logPath U x t = e.tipLog t + tn M := by
      simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero] at h2
      rw [h2]; ring
    rw [h3]; unfold deck tn; ring
  · have h1 := (hc j).arg s t hst htT
    rw [(sheet_line hf p θ j).2.2] at h1
    show (Passage.logLine U x p θ j).arg s t = _
    rw [← h1]
    show logSecants univ e.tipLog s t = logSecants univ (e.addIndex M).tipLog s t
    rw [tipLog_turn, N29_1.logSecants_deck]

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Almost surely both rays escape and are fine, and there are twins in all windows.** -/
theorem ae_pairs (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    ∀ᵐ x ∂P, (∀ i, N25_1Fin.Rg p U (d.γ x i) ∧ N28_2Fin.Fine U (d.γ x i) ∧ Ray.escapes U 0 (d.γ x i)) ∧
      ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U →
        ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.γ x 0) (d.γ x 1) (cw a) e B g M := by
  obtain ⟨hp, hk, hU, h0, h01, h1, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have H : N29_8Fin.PlaneGraphs := N29_8Plane.plane_graphs_all @N27_5Closed.n27_5 N28_2Proof.n28_2
  refine Filter.Eventually.and (ae_all_iff.2 fun i => ?_) ?_
  · have hs := hg.2.2.2.1 i
    have hV := N30_2Around.properData_around (z := 0) (d.θ i * p.σ) hU.1 hU.2.2.2.1 hU.2.1 hU.2.2.2.2 hU.2.2.1
    have hm := maximal_of hU.2.2.2.1 hs
    have h3 := N37_1Fin.n37_1 p _ _ hk hp hV
    rw [← hm.2] at h3
    filter_upwards [N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV) hm,
      N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk.2 hg.1 hs, ae_of_ae_map hm.1 h3] with x h1 h2 h4
    have h0 : around U 0 = U := N25_6Fin.around_zero U
    have h2 : N28_2Fin.Fine (around U 0) (d.γ x i) := h2
    rw [h0] at h1 h2 h4
    exact ⟨h1, h2, h4⟩
  · rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
    · exact (ae_twin @N27_5Closed.n27_5 N28_2Proof.n28_2 H hp hk.2 hU hg hdf hc.1 hc.2).mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc

/-- The escape in terms of positions. -/
theorem esc_of (he : Ray.escapes U 0 x) :
    ∀ K ⊆ points U, IsCompact K → ∃ T ∈ Alive U x, ∀ t ∈ Alive U x, T < t → posAt U x t ∉ K := by
  intro K hKU hK
  obtain ⟨i, hi⟩ := he K hKU hK
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  rw [h0] at hi
  refine ⟨_, N25_6Fin.endTime_alive i, fun t ht hit => ?_⟩
  have h1 := hi t ht hit
  have h2 : Ray.atPoint U 0 x t = posAt U x t := by
    show (Ray.atClock (around U 0) x t).η t + 0 = _
    rw [h0, add_zero]; rfl
  rwa [h2] at h1

/-- **The first ray of the sample.** -/
theorem rays_of {μ : ℂ → ℝ} (hU : properData U μ) (hx : N25_1Fin.Rg p U x) (hw : N28_2Fin.Fine U x) (he : Ray.escapes U 0 x)
    (ht : ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U → ∃ e B g M, Twin p θ φ h x y (cw a) e B g M) : Rays U x where
  fine := hw
  zero := hU.2.2.1
  conn := hU.2.1.isPreconnected
  esc := esc_of he
  mate := fun T hT => by
    obtain ⟨K, hKU, hK, h1⟩ := past_compact (θ := 0) hx hw T hT
    obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hx.ex hK hKU
    obtain ⟨e, B, g, M, w⟩ := ht a b hab hb
    refine ⟨_, mate_of_twin w hT fun u hu => hKa ?_⟩
    have h2 := h1 u hu
    have h3 : (Passage.logLine U x p 0 0).pos u = deck 0 (Ray.logPath U x u) := rfl
    rwa [h3, N29_5Fin.exp_deck] at h2

/-- **Almost surely the first ray has the properties `Rays`.** -/
theorem ae_rays (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    ∀ᵐ x ∂P, Rays U (d.first x) :=
  (ae_pairs d m P hd).mono fun _ hx => rays_of hd.2.2.1 (hx.1 0).1 (hx.1 0).2.1 (hx.1 0).2.2 hx.2

/-- **`FaceStep`.** -/
theorem faceStep : FaceStep := by
  intro p U Ω _ d m P hd
  exact (ae_rays d m P hd).mono fun x r => ⟨r.decomposition p, fun d hd hi => r.closes_ne hd hi⟩

end IGBlueprint.Lib.N37_4Fin
