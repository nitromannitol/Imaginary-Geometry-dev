import IGBlueprint.Lib.N29_4MixedChain
import IGBlueprint.Lib.N29_4BracketPatch

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito

/-- A total Stieltjes clock read, with the zero clock on exceptional paths. -/
def continuousClock {Ω : Type} (A : ℝ≥0 → Ω → ℝ) (x : Ω) : StieltjesFunction ℝ≥0 :=
  if h : Continuous (A · x) ∧ Monotone (A · x) then
    ⟨(A · x), h.2,fun _ => h.1.continuousWithinAt⟩
  else ⟨fun _ => 0,monotone_const,fun _ => continuous_const.continuousWithinAt⟩

theorem continuousClock_apply {Ω : Type} {A : ℝ≥0 → Ω → ℝ} {x : Ω}
    (h : Continuous (A · x) ∧ Monotone (A · x)) (t : ℝ≥0) : continuousClock A x t = A t x := by
  simp [continuousClock,h]

/-- Simultaneous conull patch for all the martingale coordinates in the
mixed chain rule, so deterministic bounds and continuity need only hold
almost surely. -/
theorem mixed_chain_bracket_ae {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {U Y A D C θ NU NY NC : ℝ≥0 → Ω → ℝ}
    (hU : Martingale U (usualAugmentation F μ) μ) (hY : Martingale Y (usualAugmentation F μ) μ)
    (hNU : Martingale NU (usualAugmentation F μ) μ) (hNY : Martingale NY (usualAugmentation F μ) μ)
    (hNC : Martingale NC (usualAugmentation F μ) μ)
    (hθ : StronglyAdapted (usualAugmentation F μ) θ)
    {KU KY LA LD LC Kθ VD VC : ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hg : ∀ᵐ x ∂μ, Continuous (U · x) ∧ Continuous (Y · x) ∧ Continuous (A · x) ∧
      Continuous (D · x) ∧ Continuous (C · x) ∧ Continuous (θ · x) ∧ Monotone (A · x) ∧
      PartitionVariationBound (D · x) t (max VD 0) ∧ PartitionVariationBound (C · x) t (max VC 0) ∧
      ∀ v, |U v x| ≤ KU ∧ |Y v x| ≤ KY ∧ |A v x| ≤ LA ∧ |D v x| ≤ LD ∧
        |C v x| ≤ LC ∧ |θ v x| ≤ Kθ ∧
        NU v x = U v x^2-A v x ∧ NY v x = Y v x^2-D v x ∧ NC v x = U v x*Y v x-C v x)
    {P : ℝ≥0 → Ω → ℂ} {B : ℝ≥0 → Ω → ℝ} {c d δ CP CB : ℝ}
    (hcd : c*d = 1) (hδ : 0 < δ) (hCP : 0 ≤ CP) (hCB : 0 ≤ CB)
    (hpath : ∀ᵐ x ∂μ, Continuous (P · x) ∧ PartitionVariationBound (P · x) t CP ∧
      PartitionVariationBound (B · x) t CB ∧
      ∀ u ≤ t, δ ≤ ‖P u x+(d*U u x : ℝ)‖ ∧ 0 < (P u x+(d*U u x : ℝ)).im ∧
        Y u x = B u x-c*(P u x+(d*U u x : ℝ)).arg ∧ θ u x = -((P u x+(d*U u x : ℝ))⁻¹).im) :
    ∀ᵐ x ∂μ, C t x-C s x = ∫ v in Ioc s t, θ v x ∂(continuousClock A x).measure := by
  let good : Set Ω := {x | Continuous (U · x) ∧ Continuous (Y · x) ∧ Continuous (A · x) ∧
      Continuous (D · x) ∧ Continuous (C · x) ∧ Continuous (θ · x) ∧ Monotone (A · x) ∧
      PartitionVariationBound (D · x) t (max VD 0) ∧ PartitionVariationBound (C · x) t (max VC 0) ∧
      ∀ v, |U v x| ≤ KU ∧ |Y v x| ≤ KY ∧ |A v x| ≤ LA ∧ |D v x| ≤ LD ∧
        |C v x| ≤ LC ∧ |θ v x| ≤ Kθ ∧
        NU v x = U v x^2-A v x ∧ NY v x = Y v x^2-D v x ∧ NC v x = U v x*Y v x-C v x}
  let bad := toMeasurable μ goodᶜ
  let G := badᶜ
  have hbad : μ bad = 0 := by dsimp [bad]; rw [measure_toMeasurable]; exact ae_iff.1 hg
  have hbadm := measurableSet_toMeasurable μ goodᶜ
  have hGm : MeasurableSet[usualAugmentation F μ 0] G :=
    (measurableSet_usualAugmentation_of_null hbadm hbad 0).compl
  have hG (x : Ω) (hx : x ∈ G) : x ∈ good := by
    by_contra hn; exact hx (subset_toMeasurable _ _ hn)
  have hGae : ∀ᵐ x ∂μ, x ∈ G := by rw [ae_iff]; simpa [G] using hbad
  let I := fun (f : ℝ≥0 → Ω → ℝ) t => G.indicator (f t)
  have hI (f : ℝ≥0 → Ω → ℝ) (hf : Martingale f (usualAugmentation F μ) μ) :
      Martingale (I f) (usualAugmentation F μ) μ := Sec2.T24Bridge.martingale_indicator_initial hf hGm
  have hIc (f : ℝ≥0 → Ω → ℝ) (h : ∀ x ∈ G, Continuous (f · x)) (x : Ω) :
      Continuous (I f · x) := by
    by_cases hx : x ∈ G
    · simpa [I,hx] using h x hx
    · simpa [I,hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
  have hIb (f : ℝ≥0 → Ω → ℝ) (K : ℝ) (h : ∀ x ∈ G, ∀ t, |f t x| ≤ K) (t : ℝ≥0) (x : Ω) :
      |I f t x| ≤ max K 0 := by
    by_cases hx : x ∈ G
    · simpa [I,hx] using (h x hx t).trans (le_max_left K 0)
    · simp [I,hx]
  have hUA : Martingale (fun t x => I U t x^2-I A t x) (usualAugmentation F μ) μ := by
    convert hI NU hNU using 1
    funext t x
    by_cases hx : x ∈ G
    · simpa [I,hx] using ((hG x hx).2.2.2.2.2.2.2.2.2 t).2.2.2.2.2.2.1.symm
    · simp [I,hx]
  have hYD : Martingale (fun t x => I Y t x^2-I D t x) (usualAugmentation F μ) μ := by
    convert hI NY hNY using 1
    funext t x
    by_cases hx : x ∈ G
    · simpa [I,hx] using ((hG x hx).2.2.2.2.2.2.2.2.2 t).2.2.2.2.2.2.2.1.symm
    · simp [I,hx]
  have hUC : Martingale (fun t x => I U t x*I Y t x-I C t x) (usualAugmentation F μ) μ := by
    convert hI NC hNC using 1
    funext t x
    by_cases hx : x ∈ G
    · simpa [I,hx] using ((hG x hx).2.2.2.2.2.2.2.2.2 t).2.2.2.2.2.2.2.2.symm
    · simp [I,hx]
  have hUa := hI U hU
  have hYa := hI Y hY
  have hU' := hIc U (fun x hx => (hG x hx).1)
  have hY' := hIc Y (fun x hx => (hG x hx).2.1)
  have hA' := hIc A (fun x hx => (hG x hx).2.2.1)
  have hD' := hIc D (fun x hx => (hG x hx).2.2.2.1)
  have hC' := hIc C (fun x hx => (hG x hx).2.2.2.2.1)
  have hθ' := hIc θ (fun x hx => (hG x hx).2.2.2.2.2.1)
  have hAm (x : Ω) : Monotone (I A · x) := by
    by_cases hx : x ∈ G
    · simpa [I,hx] using (hG x hx).2.2.2.2.2.2.1
    · simpa [I,hx] using (monotone_const : Monotone (fun _ : ℝ≥0 => (0:ℝ)))
  have hvarD (x : Ω) : PartitionVariationBound (I D · x) t (max VD 0) := by
    by_cases hx : x ∈ G
    · simpa [I,hx] using (hG x hx).2.2.2.2.2.2.2.1
    · simpa [I,hx] using (PartitionVariationBound.const (T := t) (0:ℝ)).mono (le_max_right VD 0)
  have hvarC (x : Ω) : PartitionVariationBound (I C · x) t (max VC 0) := by
    by_cases hx : x ∈ G
    · simpa [I,hx] using (hG x hx).2.2.2.2.2.2.2.2.1
    · simpa [I,hx] using (PartitionVariationBound.const (T := t) (0:ℝ)).mono (le_max_right VC 0)
  have hθa : StronglyAdapted (usualAugmentation F μ) (I θ) := fun t =>
    (hθ t).indicator ((usualAugmentation F μ).mono zero_le _ hGm)
  have hpath' : ∀ᵐ x ∂μ, Continuous (P · x) ∧ PartitionVariationBound (P · x) t CP ∧
      PartitionVariationBound (B · x) t CB ∧ ∀ u ≤ t,
        δ ≤ ‖P u x+(d*I U u x : ℝ)‖ ∧ 0 < (P u x+(d*I U u x : ℝ)).im ∧
        I Y u x = B u x-c*(P u x+(d*I U u x : ℝ)).arg ∧ I θ u x = -((P u x+(d*I U u x : ℝ))⁻¹).im := by
    filter_upwards [hpath,hGae] with x hx hxG
    simpa [I,hxG] using hx
  have h := mixed_chain_bracket hUa hYa hUA hYD hUC
    (hIb U KU (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).1))
    (hIb Y KY (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).2.1))
    (hIb A LA (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).2.2.1))
    (hIb D LD (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).2.2.2.1))
    (hIb C LC (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).2.2.2.2.1))
    hθa (hIb θ Kθ (fun x hx v => ((hG x hx).2.2.2.2.2.2.2.2.2 v).2.2.2.2.2.1))
    hU' hY' hA' hD' hC' hAm hθ' hst hvarD hvarC hcd hδ hCP hCB hpath'
  filter_upwards [h,hGae] with x hx hxG
  have hclock : continuousClock A x = bracketPath (I A) hAm hA' x := by
    ext v
    rw [continuousClock_apply ⟨(hG x hxG).2.2.1,(hG x hxG).2.2.2.2.2.2.1⟩,bracketPath_apply]
    simp [I,hxG]
  rw [hclock]
  simpa [I,hxG] using hx

end IGBlueprint.Lib.N29_4
