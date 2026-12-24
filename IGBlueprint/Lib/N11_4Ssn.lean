import IGBlueprint.Lib.N11_4SsnMch

/-! # Node 11.4, the middle of a walk: `SeenPartW` from its parts

`seenPartW_of`: `PoseStep`, `AfterStep`, `RimStep`, `RecStep`, `PocketStep` give `SeenPartW`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

theorem ok_mono {A : Scheme} {Φ : Strand A} {D₁ D₂ : ℝ} (h : Φ.OK D₂) (hD : D₁ ≤ D₂) : Φ.OK D₁ := { h with deep := hD.trans h.deep }

theorem deep_le {A : Scheme} {Φ : Strand A} (hL : 0 ≤ Φ.L) (e : End) : Φ.D ≤ Φ.h e :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL)) (le_max_left _ _)

theorem clear_mono {p : Profile} {D D' : ℝ} (h : p.clearEnds D) (hD : D ≤ D') : p.clearEnds D' :=
  ⟨h.1.trans_le hD, fun s i => (h.2 s i).trans_le hD⟩

/-- **`SeenPart` from its parts.** -/
theorem seenPartW_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hP : PoseStep Adm i k p) (hA : AfterStep) (hR : RimStep)
    (hC : RecStep Adm i k p) (hK : PocketStep Adm i k p) : SeenPartW Adm i k p := by
  filter_upwards [hP, hC, hK, eventually_ge_atTop 0] with L p1 p2 p3 hL A hAd J₀ J₁ h₀ h₁ s N₀ B₀ H
  obtain ⟨D1, q1⟩ := p1 A hAd J₀ J₁ h₀ h₁ s
  obtain ⟨D2, Rc, hRc, q2⟩ := p2 A hAd J₀ J₁ h₀ h₁ s
  obtain ⟨D3, q3⟩ := p3 A hAd J₀ J₁ h₀ h₁ s N₀ B₀ H
  refine ⟨max (max D1 D2) (max D3 (H + 1)), ?_, fun r hr => ?_⟩
  · intro C D D₀ D₁ Φ hΦ
    have o1 := ok_mono hΦ ((le_max_left D1 D2).trans (le_max_left _ _))
    have o4 : H + 1 ≤ Φ.D := ((le_max_right D3 (H + 1)).trans (le_max_right _ _)).trans hΦ.deep
    exact carried_of hA hR (fun z hz => q1 C D D₀ D₁ o1 N₀ B₀ z hz) fun e => (lt_add_one H).trans_le (o4.trans (deep_le hL e))
  · filter_upwards [eventually_gt_atTop (H + max r (2 * H + 1) + Rc), eventually_ge_atTop Rc] with R hR1 hR2 C D D₀ D₁ Φ hΦ hc
    have o1 := ok_mono hΦ ((le_max_left D1 D2).trans (le_max_left _ _))
    have o2 := ok_mono hΦ ((le_max_right D1 D2).trans (le_max_left _ _))
    have o3 := ok_mono hΦ ((le_max_left D3 (H + 1)).trans (le_max_right _ _))
    have o4 : H + 1 ≤ Φ.D := ((le_max_right D3 (H + 1)).trans (le_max_right _ _)).trans hΦ.deep
    have hD : ∀ e, Φ.D ≤ Φ.h e := deep_le hL
    have c1 : p.clearEnds (D - 2 * (R - Rc + Rc)) := by rw [sub_add_cancel]; exact hc
    have c2 : p.clearEnds (D - 2 * (R - Rc)) := clear_mono hc (by linarith)
    have c3 : R - Rc ≤ Φ.D / 2 := by have := hc.1; show R - Rc ≤ D / 2; linarith
    intro z z' m m' h h' o o' sm sm' hm hm' hu he hM
    rw [← hu] at o' sm'
    obtain ⟨r1, r2, r3, r4⟩ := q2 C D D₀ D₁ o2 (R - Rc) (sub_nonneg.2 hR2) c1 z.x z'.x z.y z'.y z.u m m' h.around h'.around o o' sm sm' he
      (by rw [sub_add_cancel]; exact hM)
    have K : Recs Φ (R - Rc) z z' m m' := ⟨r1, fun e => (r2 e).1, fun e => hu ▸ (r2 e).2, r3, r4⟩
    rw [hu] at o' sm'
    refine matched_core hA hR h h' (q1 C D D₀ D₁ o1 N₀ B₀ z h) (q1 C D D₀ D₁ o1 N₀ B₀ z' h') o o' sm sm' hm hm' hu hr
      (fun e => (lt_add_one H).trans_le (o4.trans (hD e))) hD c3 (by linarith) K ?_
    intro f f' σ σ' t t' a a' g S S' hb
    exact q3 C D D₀ D₁ o3 z z' m m' h h' o o' sm sm' hu r1 f f' (R - Rc) (sub_nonneg.2 hR2) c2 (K.flank _) (K.path _) σ σ' t t' a a' g S S' r hr hb

end IGBlueprint.Lib.N11_4Ssn
