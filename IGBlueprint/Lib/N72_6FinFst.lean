import IGBlueprint.Lib.N72_6FinSea
import IGBlueprint.Lib.N72_6FinJoi
import IGBlueprint.Lib.N72_5Fin
import IGBlueprint.Lib.N72_4FinTop

/-!
# Node 72.6: the first half

`first_of`: the first half of 72.6 from 42.2 and the inputs of 72.3 (`OldStep`, `RootStep`). `first_of_inputs`: from the ground inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit rad T)
open IGBlueprint.Lib.N72_3Fin.Rec4 (Rt)

/-- **The first half of 72.6.** -/
theorem first_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (p : ConeProfile) (hp : Fit p) : First p := by
  intro S hS
  have fa : ∀ q, Fit q → Full (dual q.K) S → ∀ᵐ x ∂markedLaw q, x.1.fullFusion (markedWord q) (T q x.1) → N72_5Fin.Facts q S x := fun q h hS =>
    N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) h hS
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, N72_5Fin.Reflects p x g →
      (reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
        N72_5Fin.Facts (reflected p) S (reverseDriver p x.1, g) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (fa _ hf hS)] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  have hs : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, N72_5Fin.Reflects p x g → shape (reflected p) (reverseDriver p x.1, g) (banks (reflected p) (reverseDriver p x.1, g)) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ ((seamed h42 N72_3Fin.used72 hO hR _ hf).mono fun x hx => hx.1)] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  have hw := N72_3Fin.pairStep p hp _ (N72_3Fin.ae_pth hp)
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, fa p hp hS, hq, hs, hw] with x ⟨h0, h1⟩ h2 h3 h5 h6
  rcases h1 with ⟨a, d, hd, -, hg⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, -, hg⟩
  · have hj := joins_record hd
    have hu : ∀ C, joinsAt p x C → C = d.disk := fun C hC => joins_unique h0 hC hj
    exact ⟨h0, ⟨_, hj, hu⟩, Or.inl ⟨a, d, hd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep (h2 a) hd, hg, hj, hu⟩⟩
  · have hj := joins_record hd
    have hq0 := h5 b1 g hφ
    have hu : ∀ C, joinsAt (reflected p) (reverseDriver p x.1, g) C → C = d.disk := fun C hC => joins_unique hq0 hC hj
    obtain ⟨C, hC⟩ := joins_mirror h6.whole h0 b2 b4 b5 hj
    refine ⟨h0, ⟨C, hC, fun D hD => joins_unique h0 hD hC⟩, Or.inr ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd,
      N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep (h3 b1 g hφ ?_) hd, hg, hj, hu⟩⟩
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    rw [e]; exact b3

/-- **The first half of 72.6** from the ground inputs, those of 72.3. -/
theorem first_of_inputs (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : p.c < avoid p.K) :
    First p := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  exact first_of (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) p ⟨hp, hr, hc⟩

end IGBlueprint.Lib.N72_6Fin
