import IGBlueprint.Lib.N38_3FinDefs
import InteractingSLE.Spec.Supplement.LPProbReflect

/-!
# Node 38.3: the chordal process from its steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu (Pth Hs cD cT cDr)

theorem dimH_neg (s : Set ℝ) : dimH ((fun x : ℝ => -x) '' s) = dimH s :=
  (IsometryEquiv.neg ℝ).dimH_image s

theorem seen_reflect (η : ℝ≥0 → ℂ) (T : ℝ≥0) :
    seen η T ∩ Iio 0 = (fun x : ℝ => -x) '' (seen (fun t => LP.reflectC (η t)) T ∩ Ioi 0) := by
  have h : ∀ (t : ℝ≥0) (x : ℝ), LP.reflectC (η t) = (-x : ℝ) ↔ η t = x := fun t x => by
    simp only [LP.reflectC, Complex.ext_iff]
    simp
  ext x
  constructor
  · rintro ⟨⟨t, ht, hx⟩, h0⟩
    exact ⟨-x, ⟨⟨t, ht, (h t x).2 hx⟩, mem_Ioi.2 (neg_pos.2 (mem_Iio.1 h0))⟩, neg_neg x⟩
  · rintro ⟨y, ⟨⟨t, ht, hy⟩, h0⟩, rfl⟩
    refine ⟨⟨t, ht, (h t (-y)).1 (by rw [neg_neg]; exact hy)⟩, mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 h0))⟩

/-- **The chordal process from its steps.** -/
theorem chordStep (own : OwnStep) (full : FullStep) (up : UpCopy) (low : LowCopy) (germ : GermStep)
    (hit : HitStep) (side : SideStep) (dbl : DoubleStep) : ChordStep := by
  intro K ρ hK hr ν hν
  have hK0 : 0 < K := by linarith
  have hr' : K / 2 - 4 < ρ := hr
  have hρ : -2 < ρ := by linarith
  have ha0 : 0 < avoid K := by unfold avoid; linarith
  have hown : ∀ᵐ f ∂ν, ρ < avoid K → dimH (Hs (cDr K ρ f)) ≤ dd K ρ ∧
      ∀ e > 0, dd K ρ ≤ dimH (Hs (cDr K ρ f) ∩ Iio e) := by
    by_cases h : ρ < avoid K
    · filter_upwards [own K ρ hK0 hρ hr h ν hν] with f hf _ using hf
    · exact Eventually.of_forall fun f hf => absurd hf h
  have h0 : K < 8 → Pure K 0 fun w => dimH (Hs w) ≤ dd K 0 ∧ ∀ e > 0, dd K 0 ≤ dimH (Hs w ∩ Iio e) :=
    fun h => own K 0 hK0 (by norm_num) (by unfold crit; linarith) ha0
  have hup : ∀ᵐ f ∂ν, K < 8 → dimH (Hs fun s => -cDr K ρ f s) ≤ dd K 0 := by
    by_cases h : K < 8
    · filter_upwards [up K ρ hK hρ _ (h0 h) ν hν] with f hf _
      obtain ⟨C, E, hC, hsub, hE⟩ := hf
      refine (dimH_mono hsub).trans ?_
      rw [dimH_union, dimH_countable hC, dimH_iUnion]
      refine max_le zero_le (iSup_le fun n => ?_)
      obtain ⟨d, hd, hn⟩ := hE n
      exact hn.trans hd.1
    · exact Eventually.of_forall fun f hf => absurd hf h
  have hlow : ∀ᵐ f ∂ν, K < 8 → ∀ e > 0, dd K 0 ≤ dimH (Hs (fun s => -cDr K ρ f s) ∩ Iio e) := by
    by_cases h : K < 8
    · filter_upwards [low K ρ hK hρ _ (h0 h) ν hν] with f hf _ e he
      obtain ⟨d, hd, r₀, r₁, e', φ, -, -, hre, he', -, hφ, him, hφH⟩ := hf e he
      set S := {x ∈ Ioo r₀ r₁ | φ x ∈ Hs d} with hS
      have h1 : Hs d ∩ Iio e' ⊆ φ '' S := by
        rintro y ⟨hy, hye⟩
        obtain ⟨x, hx, rfl⟩ := him (show y ∈ Ioo 0 e' from ⟨hy.1, hye⟩)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      calc dd K 0 ≤ dimH (Hs d ∩ Iio e') := hd.2 e' he'
        _ ≤ dimH (φ '' S) := dimH_mono h1
        _ ≤ dimH S := (hφ.mono fun x hx => hx.1).dimH_image_le
        _ ≤ dimH (Hs (fun s => -cDr K ρ f s) ∩ Iio e) :=
          dimH_mono fun x hx => ⟨hφH x hx.1 hx.2, hx.1.2.trans_le hre⟩
    · exact Eventually.of_forall fun f hf => absurd hf h
  have hfull : ∀ᵐ f ∂ν, 8 ≤ K → ∀ e > 0, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      Icc a b ⊆ Hs (fun s => -cDr K ρ f s) ∩ Iio e := by
    by_cases h : 8 ≤ K
    · filter_upwards [low K ρ hK hρ _ (full K h) ν hν] with f hf _ e he
      obtain ⟨d, hd, r₀, r₁, e', φ, h1, h2, hre, he', hmono, -, him, hφH⟩ := hf e he
      obtain ⟨x₀, hx₀, hφx⟩ := him (show e' / 2 ∈ Ioo 0 e' from ⟨half_pos he', half_lt_self he'⟩)
      obtain ⟨b, hb1, hb2⟩ := exists_between hx₀.2
      refine ⟨x₀, b, h1.trans_lt hx₀.1, hb1, fun x hx => ?_⟩
      have hx' : x ∈ Ioo r₀ r₁ := ⟨hx₀.1.trans_le hx.1, hx.2.trans_lt hb2⟩
      refine ⟨hφH x hx' (hd ?_), hx'.2.trans_le hre⟩
      have := hmono.monotoneOn hx₀ hx' hx.1
      rw [hφx] at this
      exact (half_pos he').trans_le this
    · exact Eventually.of_forall fun f hf => absurd hf h
  filter_upwards [germ K ρ hK hρ ν hν, hown, hup, hlow, hfull] with f hg h1 h2 h3 h4
  obtain ⟨⟨η, hη⟩, hc, hw0, ⟨V, hV⟩, hgL, hgR⟩ := hg
  have hη' := LP.isGeneratingTrace_reflect hη
  have hc' : Continuous (-cD K ρ f) := hc.neg
  have hw0' : (-cD K ρ f) 0 = 0 := by simp [hw0]
  obtain ⟨hs1, hs2⟩ := hit _ η hc hw0 hη
  obtain ⟨hs3, hs4⟩ := hit _ _ hc' hw0' hη'
  refine ⟨η, hη, hc, fun t ht x hx hfx => side _ _ V η hc hw0 hη hV t ht x hx hfx,
    fun ha => ⟨fun T => ?_, fun T hT => ?_⟩, fun h8 => ⟨fun T => ?_, fun T hT => ?_⟩, fun h8 T hT => ?_⟩
  · refine (dimH_mono ?_).trans (h1 ha).1
    rintro x ⟨⟨t, -, hx⟩, h0⟩
    exact hs1 x t h0 hx
  · obtain ⟨e, he, hd⟩ := hgR ha T hT
    refine ((h1 ha).2 e he).trans (dimH_mono ?_)
    rintro x ⟨hx, hxe⟩
    exact ⟨hs2 x e T hx hxe hd, hx.1⟩
  · rw [seen_reflect, dimH_neg]
    refine (dimH_mono ?_).trans (h2 h8)
    rintro x ⟨⟨t, -, hx⟩, h0⟩
    exact hs3 x t h0 hx
  · obtain ⟨e, he, hd⟩ := hgL T hT
    rw [seen_reflect, dimH_neg]
    refine (h3 h8 e he).trans (dimH_mono ?_)
    rintro x ⟨hx, hxe⟩
    exact ⟨hs4 x e T hx hxe hd, hx.1⟩
  · obtain ⟨e, he, hd⟩ := hgL T hT
    obtain ⟨a, b, ha, hab, hsub⟩ := h4 h8 e he
    have hsub' : Icc (-b) (-a) ⊆ seen η T := fun x hx => by
      have h5 := hsub (⟨by linarith [hx.2], by linarith [hx.1]⟩ : -x ∈ Icc a b)
      have h6 : x ∈ seen η T ∩ Iio 0 := by
        rw [seen_reflect]
        exact ⟨-x, ⟨hs4 (-x) e T h5.1 h5.2 hd, h5.1.1⟩, neg_neg x⟩
      exact h6.1
    exact ⟨-b, -a, neg_lt_neg hab, neg_lt_zero.2 ha, hsub', dbl _ η hc hw0 hη _ _ T (neg_lt_neg hab) hsub'⟩

end IGBlueprint.Lib.N38_3Fin
