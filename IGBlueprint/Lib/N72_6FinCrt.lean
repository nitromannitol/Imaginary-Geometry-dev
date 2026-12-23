import IGBlueprint.Lib.N72_6FinPts
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_6FinCrtMir
import IGBlueprint.Lib.N72_6FinCrtNoj

/-!
# Node 72.6: `CritStep`

`crit_of`: a disk after the joining one has no traced interval, from 42.2 and the inputs of 72.3 (`OldStep`, `RootStep`). `critStep`: from the ground inputs of
`first_of_inputs`. `critStep_all`: the same for every good profile with `p.a₀ ≤ p.r`; from `avoid p.K` on it is empty (`no_join`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good T)

/-- The two facts of the path at the increasing collision which are used. -/
theorem good_null (h42 : N72_2Fin.Open42_2L) (q : ConeProfile) (h : Fit q) : ∀ᵐ x ∂markedLaw q, x.1.fullFusion (markedWord q) (T q x.1) →
    Good q x.1 ∧ N72_5Fin.harmonicNullIn (N72_3Fin.chartAt x.1 (T q x.1)) (frontier disc) := by
  filter_upwards [N72_3Fin.pairStep q h _ (N72_3Fin.ae_good N72_3Fin.used72 h), N72_3Fin.pairStep q h _ (N72_5Fin.nullStep h42 q h)] with x h1 h2 hf
  exact ⟨h1 hf, h2 hf⟩

/-- **A disk after the joining one has no traced interval**, from the inputs of 72.3. -/
theorem crit_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) : CritStep := by
  intro p hp
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, N72_5Fin.Reflects p x g →
      (reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
        Good (reflected p) (reverseDriver p x.1) ∧
          N72_5Fin.harmonicNullIn (N72_3Fin.chartAt (reverseDriver p x.1) (T (reflected p) (reverseDriver p x.1))) (frontier disc) := by
    by_cases h : (reflected p).good
    · have hf := N72_5Fin.fit_reflected hp h
      filter_upwards [N72_5Fin.mirrorStep p hp hf _ (good_null h42 _ hf)] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [seamed h42 N72_3Fin.used72 hO hR p hp, good_null h42 p hp, hq, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_pth hp)] with x ⟨h0, h1⟩ h2 h3 hw B hB C hC hpr f hf
  have hoff : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (h0.2.2.1.2.2.2 C hC h)
  rcases h1 with ⟨a, d, hd, hRt, -⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, hRt, -⟩
  · obtain ⟨c1, c2⟩ := h2 a
    rw [joins_unique h0 hB (joins_record hd)] at hpr
    exact crit_record c1 c2 hd hRt hC hpr hf.1
  · have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    obtain ⟨c1, c2⟩ := h3 b1 g hφ (by rw [e]; exact b3)
    obtain ⟨C₀, hC₀, e₀⟩ := joins_image hw.whole h0 b2 b4 b5 (joins_record hd)
    rw [joins_unique h0 hB hC₀] at hpr
    obtain ⟨g1, g2⟩ := prior_image h0 hC₀.1 hC hpr
    have hB' : banks (reflected p) (reverseDriver p x.1, g) = N72_3Fin.flipB (banks p x) := funext b5
    rw [← hB'] at g1
    rw [e₀, ← b4] at g2
    exact strip_image hoff hf.1 fun G hG => crit_record (x := (reverseDriver p x.1, g)) c1 c2 hd hRt g1 g2 hG

/-- **`CritStep`** from the ground inputs, those of the first half (`first_of_inputs`). -/
theorem critStep (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : CritStep := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  exact crit_of (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep)

/-- **The same for every good profile with `p.a₀ ≤ p.r`**, also from the avoiding weight on (for 72.1). -/
theorem critStep_all (h : CritStep) (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) : ∀ᵐ x ∂markedLaw p, ∀ B, joinsAt p x B →
    ∀ C ∈ (banks p x).disks, B.prior C (p.lift x) → ∀ f : RoundCell, (banks p x).fits C f.f → ConeProfile.cellGenuine f = ∅ := by
  by_cases hc : p.c < avoid p.K
  · exact h p ⟨hp, hr, hc⟩
  · filter_upwards [no_join hp (not_lt.1 hc)] with x hx B hB using (hx B hB).elim

end IGBlueprint.Lib.N72_6Fin
