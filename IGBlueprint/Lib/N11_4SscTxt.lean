import IGBlueprint.Lib.N11_4Ssn

/-! # Node 11.4, `PocketStep`: the corrected text

`PocketStep` says nothing on the part of the path after the first stroke, and without that it is false: the rest of the walk could enter the pocket which the
first stroke shuts off. `PocketStepW` is `PocketStep` for paths which are drawn in strokes (`Ended` of `N11_4SdmPar`, whose ways along the flank go on, `Onward`
of `N11_4SdmDefs`); `seenPart_ofW` is the assembly `seenPartW_of` with it, for `SeenPart` (whose `Matched` has the hypotheses `Ended`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- **What the first strokes shut off beside the gate `0`** is the same for two walks which match in the window: the later parts of the walks lie outside. -/
def PocketStepW (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ z z' m m', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → Over Φ z.y z.u m → Over Φ z'.y z'.u m' → Ended Φ N₀ B₀ z m → Ended Φ N₀ B₀ z' m' →
        (way z.u m).Simple → (way z'.u m').Simple → z.u = z'.u → z.x = z'.x → z.μ = .fresh → z'.μ = .fresh → ∀ R : ℝ, 0 ≤ R → p.clearEnds (D - 2*R) →
        OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (flk Φ z.x z.y Φ.s) (flk Φ z'.x z'.y Φ.s) →
        OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (way z.u m) (way z'.u m') →
        ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
        ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → ∀ r : ℝ, 0 < r → band (level (g rCenter)) r ⊆ Φ.a.near (Φ.h Φ.a - R) →
          seenOf (z.d.region \ σ.trace) (g rCenter) r = seenOf (z'.d.region \ σ'.trace) (g rCenter) r ∧
          OrderedMatch (closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)) σ σ'

/-- **`SeenPart` from its parts, with `PocketStepW`**; the proof of `seenPartW_of` with the hypotheses `Ended` of `Matched` handed on. -/
theorem seenPart_ofW {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hP : PoseStep Adm i k p) (hA : AfterStep) (hR : RimStep)
    (hC : RecStep Adm i k p) (hK : PocketStepW Adm i k p) : SeenPart Adm i k p := by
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
    intro z z' m m' h h' o o' en en' hm hm' hu he hM
    have sm := o.1
    have sm' := o'.1
    rw [← hu] at o' sm'
    obtain ⟨r1, r2, r3, r4⟩ := q2 C D D₀ D₁ o2 (R - Rc) (sub_nonneg.2 hR2) c1 z.x z'.x z.y z'.y z.u m m' h.around h'.around o o' sm sm' he
      (by rw [sub_add_cancel]; exact hM)
    have K : Recs Φ (R - Rc) z z' m m' := ⟨r1, fun e => (r2 e).1, fun e => hu ▸ (r2 e).2, r3, r4⟩
    rw [hu] at o' sm'
    refine matched_core hA hR h h' (q1 C D D₀ D₁ o1 N₀ B₀ z h) (q1 C D D₀ D₁ o1 N₀ B₀ z' h') o o' sm sm' hm hm' hu hr
      (fun e => (lt_add_one H).trans_le (o4.trans (hD e))) hD c3 (by linarith) K ?_
    intro f f' σ σ' t t' a a' g S S' hb
    exact q3 C D D₀ D₁ o3 z z' m m' h h' o o' en en' sm sm' hu r1 f f' (R - Rc) (sub_nonneg.2 hR2) c2 (K.flank _) (K.path _) σ σ' t t' a a' g S S' r hr hb

end IGBlueprint.Lib.N11_4Ssn
