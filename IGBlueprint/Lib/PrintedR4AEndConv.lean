import IGBlueprint.Lib.PrintedR4AEndBdd

/-!
# The angle converges at the end

The clock is bounded, so it converges and `M` converges with it. The angle is then pushed away
from `π` up to small errors, so it converges.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen
  IGBlueprint.PrintedIV.EndReal

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- `θ` plus the drift `c ∫ cot (θ/2) ds`, up to a constant. -/
def Hf (a α β : ℝ) (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (H : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt a * Mx a α β z xL xR ρL ρR H W VL VR t ω
    - (∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω t).arg)
    - Real.sqrt a * β * sx z H W t ω

/-- A function which is monotone before `ζ` and bounded there settles down. -/
theorem settles {f : ℝ≥0 → ℝ} {Z : ℝ≥0∞} {R : ℝ} (hZ : 0 < Z)
    (hm : ∀ x y : ℝ≥0, x ≤ y → (y : ℝ≥0∞) < Z → f x ≤ f y)
    (hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → f t ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < Z ∧ ∀ x y : ℝ≥0, t₀ ≤ x → x ≤ y → (y : ℝ≥0∞) < Z →
      f y - f x < δ := by
  set A := f '' {t : ℝ≥0 | (t : ℝ≥0∞) < Z} with hA
  have hne : A.Nonempty := ⟨f 0, 0, by simpa using hZ, rfl⟩
  have hbd : BddAbove A := ⟨R, by
    rintro _ ⟨t, ht, rfl⟩
    exact hb t ht⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup A) hδ)
  refine ⟨t₀, ht₀, fun x y hx hxy hy => ?_⟩
  have h1 : f t₀ ≤ f x :=
    hm _ _ hx (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hxy) hy)
  have h2 : f y ≤ sSup A := le_csSup hbd ⟨y, hy, rfl⟩
  linarith

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

theorem mono_sx {ω : Ω} (hω : ω ∈ H) {x y : ℝ≥0} (hxy : x ≤ y) (hy : (y : ℝ≥0∞) < ζ ω) :
    sx z H W x ω ≤ sx z H W y ω := by
  obtain ⟨n, hn⟩ := exists_sig_ge S h hω hy
  exact (strict_sx S h n ω).monotoneOn (mem_Iic.2 (hxy.trans (hn n le_rfl)))
    (mem_Iic.2 (hn n le_rfl)) hxy

/-- Almost surely the angle, `H` and the clock converge at the end. -/
theorem ae_conv [IsProbabilityMeasure P] (hle : 𝓕 ≤ 𝓖) [𝓖.IsRightContinuous]
    (hB : IsFilteredBrownianReal 𝓖 B P) (hH : ∀ᵐ ω ∂P, ω ∈ H)
    (hα : -((4 - a) / (2 * Real.sqrt a)) < α) :
    ∀ᵐ ω ∂P, ω ∈ H → ∀ ε > 0, ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < ζ ω ∧
      ∀ x y : ℝ≥0, t₀ ≤ x → x ≤ y → (y : ℝ≥0∞) < ζ ω →
        |2 * (flow z W ω y).arg - 2 * (flow z W ω x).arg| ≤ ε ∧
        |Hf a α β z xL xR ρL ρR H W VL VR y ω - Hf a α β z xL xR ρL ρR H W VL VR x ω| ≤ ε ∧
        |sx z H W y ω - sx z H W x ω| ≤ ε := by
  have d := clock_data S h hle hB hH
  have hc := cc_pos S.ha hα
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 S.ha
  have hπ := Real.pi_pos
  filter_upwards [ae_sx_bdd S h hle hB hH hα, d.ae_modulus] with ω hbdd hmod hω
  have hG := h.sub hω
  have hζ := zeta_pos S hG
  obtain ⟨R, hR⟩ := hbdd hω
  have hsset : ∀ δ > 0, ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < ζ ω ∧ ∀ x y : ℝ≥0, t₀ ≤ x → x ≤ y →
      (y : ℝ≥0∞) < ζ ω → sx z H W y ω - sx z H W x ω < δ := fun δ hδ =>
    settles (f := fun t => sx z H W t ω) hζ (fun x y hxy hy => mono_sx S h hω hxy hy) hR hδ
  have hHset : ∀ ε > 0, ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < ζ ω ∧ ∀ x y : ℝ≥0, t₀ ≤ x → x ≤ y →
      (y : ℝ≥0∞) < ζ ω → |Hf a α β z xL xR ρL ρR H W VL VR y ω
        - Hf a α β z xL xR ρL ρR H W VL VR x ω| ≤ ε := by
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δ, hδ, hM⟩ := hmod R (ε / 3 / Real.sqrt a) (div_pos hε3 hsq)
    have hden : 0 < Real.sqrt a * |β| + 1 := by positivity
    obtain ⟨t₁, ht₁, h1⟩ := hsset (min δ (ε / 3 / (Real.sqrt a * |β| + 1)))
      (lt_min hδ (div_pos hε3 hden))
    obtain ⟨t₂, ht₂, h2⟩ := sum_small S h (ρL := ρL) hG hε3
    refine ⟨max t₁ t₂, by rcases max_choice t₁ t₂ with e | e <;> rw [e] <;> assumption,
      fun x y hx hxy hy => ?_⟩
    have hx1 : t₁ ≤ x := (le_max_left _ _).trans hx
    have hx2 : t₂ ≤ x := (le_max_right _ _).trans hx
    have hxζ : (x : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hxy) hy
    have hs := h1 x y hx1 hxy hy
    have hs0 := mono_sx S h hω hxy hy
    have hsabs : |sx z H W y ω - sx z H W x ω| = sx z H W y ω - sx z H W x ω :=
      abs_of_nonneg (by linarith)
    obtain ⟨n, hn⟩ := exists_sig_ge S h hω hy
    have hMxy := hM n y x (hn n le_rfl) (hxy.trans (hn n le_rfl)) (hR y hy) (hR x hxζ)
      (by rw [hsabs]; exact lt_of_lt_of_le hs (min_le_left _ _))
    have hsum := h2 (x : ℝ) (y : ℝ) (NNReal.coe_le_coe.2 hx2) (NNReal.coe_le_coe.2 hxy)
      (by rwa [Real.toNNReal_coe])
    have hMa : |Real.sqrt a * (Mx a α β z xL xR ρL ρR H W VL VR y ω
        - Mx a α β z xL xR ρL ρR H W VL VR x ω)| ≤ ε / 3 := by
      rw [abs_mul, abs_of_pos hsq]
      refine (mul_le_mul_of_nonneg_left hMxy hsq.le).trans_eq ?_
      field_simp
    have hsa : |Real.sqrt a * β * (sx z H W y ω - sx z H W x ω)| ≤ ε / 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hsq, hsabs]
      have h3 : sx z H W y ω - sx z H W x ω ≤ ε / 3 / (Real.sqrt a * |β| + 1) :=
        (lt_of_lt_of_le hs (min_le_right _ _)).le
      rw [le_div_iff₀ hden] at h3
      nlinarith [abs_nonneg β, hs0]
    have e : Hf a α β z xL xR ρL ρR H W VL VR y ω - Hf a α β z xL xR ρL ρR H W VL VR x ω
        = Real.sqrt a * (Mx a α β z xL xR ρL ρR H W VL VR y ω
              - Mx a α β z xL xR ρL ρR H W VL VR x ω)
          - ((∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω y).arg)
              - ∑ i, Sum.elim ρL ρR i * (zf z W VL VR i ω x).arg)
          - Real.sqrt a * β * (sx z H W y ω - sx z H W x ω) := by
      unfold Hf
      ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith
  have hθset : ∀ ε > 0, ∃ t₀ : ℝ≥0, (t₀ : ℝ≥0∞) < ζ ω ∧ ∀ x y : ℝ≥0, t₀ ≤ x → x ≤ y →
      (y : ℝ≥0∞) < ζ ω → |2 * (flow z W ω y).arg - 2 * (flow z W ω x).arg| ≤ ε := by
    intro ε hε
    set D : Set ℝ≥0 := {t | (t : ℝ≥0∞) < ζ ω} with hD
    set θ : ℝ≥0 → ℝ := fun t => 2 * (flow z W ω t).arg with hθ
    have hdown : ∀ t ∈ D, ∀ r ≤ t, r ∈ D := fun t ht r hr =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) ht
    have hθc : ContinuousOn θ D := by
      intro t ht
      refine ContinuousWithinAt.const_mul ?_ 2
      exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inr (im_flow_pos S hG ht).ne'))).comp_continuousWithinAt (contF S hG t ht)
    have h0 : ∀ t ∈ D, 0 < θ t ∧ θ t < 2 * π := fun t ht => by
      have h1 := arg_mem (im_flow_pos S hG ht)
      simp only [hθ]
      constructor <;> linarith [h1.1, h1.2]
    have hq : ∀ δ > 0, ∃ t₀ ∈ D, ∀ x y, t₀ ≤ x → x ≤ y → y ∈ D →
        ((∀ t ∈ Icc x y, θ t ≤ π) → θ y ≤ θ x + δ)
          ∧ ((∀ t ∈ Icc x y, π ≤ θ t) → θ x - δ ≤ θ y) := by
      intro δ hδ
      obtain ⟨t₀, ht₀, hHf⟩ := hHset δ hδ
      refine ⟨t₀, ht₀, fun x y hx hxy hy => ?_⟩
      have hxyr : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.2 hxy
      have hbal := balance S h (α := α) (β := β) hω (x := (x : ℝ)) (y := (y : ℝ))
        (NNReal.coe_nonneg _) hxyr (by rwa [Real.toNNReal_coe])
      simp only [Real.toNNReal_coe] at hbal
      have hκI : ∫ r in (x : ℝ)..y, clk (flow z W ω r.toNNReal)
          = sx z H W y ω - sx z H W x ω := by
        have hi : ∀ t : ℝ≥0, t ≤ y → IntervalIntegrable
            (fun r : ℝ => clk (flow z W ω r.toNNReal)) volume 0 t := fun t ht =>
          ((intg_flow S h clk (fun w hw => cont_clk hw) hG (hdown y hy t ht))
            ).intervalIntegrable_of_Icc (NNReal.coe_nonneg _)
        unfold sx
        rw [if_pos hω, if_pos hω,
          intervalIntegral.integral_interval_sub_left (hi y le_rfl) (hi x hxy)]
      rw [hκI] at hbal
      have hHxy := abs_le.1 (hHf x y hx hxy hy)
      unfold Hf at hHxy
      have hmem : ∀ r ∈ Icc (x : ℝ) (y : ℝ), r.toNNReal ∈ Icc x y := fun r hr =>
        ⟨by simpa using Real.toNNReal_le_toNNReal hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
      have hfl : ∀ r ∈ Icc (x : ℝ) (y : ℝ), 0 < (flow z W ω r.toNNReal).im := fun r hr =>
        im_flow_pos S hG (hdown y hy _ (hmem r hr).2)
      set I := ∫ r in (x : ℝ)..y, Real.cos (flow z W ω r.toNNReal).arg
          / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal) with hI
      have hsin : ∀ r ∈ Icc (x : ℝ) (y : ℝ), 0 ≤ Real.sin (flow z W ω r.toNNReal).arg :=
        fun r hr => (Real.sin_pos_of_pos_of_lt_pi (arg_mem (hfl r hr)).1
          (arg_mem (hfl r hr)).2).le
      constructor
      · intro hlow
        have hI0 : 0 ≤ I := by
          refine intervalIntegral.integral_nonneg hxyr fun r hr => ?_
          have h1 := hlow _ (hmem r hr)
          have h2 := arg_mem (hfl r hr)
          simp only [hθ] at h1
          refine mul_nonneg (div_nonneg (Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [h2.1], by linarith⟩) (hsin r hr)) (clk_pos (hfl r hr)).le
        have h3 := mul_nonneg hc.le hI0
        simp only [hθ]
        linarith [hHxy.2]
      · intro hhigh
        have hI0 : I ≤ 0 := by
          have h4 : 0 ≤ ∫ r in (x : ℝ)..y, -(Real.cos (flow z W ω r.toNNReal).arg
              / Real.sin (flow z W ω r.toNNReal).arg * clk (flow z W ω r.toNNReal)) := by
            refine intervalIntegral.integral_nonneg hxyr fun r hr => ?_
            have h1 := hhigh _ (hmem r hr)
            have h2 := arg_mem (hfl r hr)
            simp only [hθ] at h1
            refine neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
              (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h2.2]))
              (hsin r hr)) (clk_pos (hfl r hr)).le)
          rw [intervalIntegral.integral_neg] at h4
          linarith
        have h3 := mul_nonpos_of_nonneg_of_nonpos hc.le hI0
        simp only [hθ]
        linarith [hHxy.1]
    obtain ⟨t₀, ht₀, hC⟩ := cauchy_of_push hdown hθc h0 hq hε
    exact ⟨t₀, ht₀, fun x y hx hxy hy => hC y hy x (hdown y hy x hxy) (hx.trans hxy) hx⟩
  intro ε hε
  obtain ⟨t₁, ht₁, h1⟩ := hθset ε hε
  obtain ⟨t₂, ht₂, h2⟩ := hHset ε hε
  obtain ⟨t₃, ht₃, h3⟩ := hsset ε hε
  refine ⟨max t₁ (max t₂ t₃), ?_, fun x y hx hxy hy => ?_⟩
  · rcases max_choice t₁ (max t₂ t₃) with e | e
    · rw [e]
      exact ht₁
    rw [e]
    rcases max_choice t₂ t₃ with e' | e' <;> rw [e'] <;> assumption
  have hx1 : t₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : t₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : t₃ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  refine ⟨h1 x y hx1 hxy hy, h2 x y hx2 hxy hy, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 (mono_sx S h hω hxy hy))]
  exact (h3 x y hx3 hxy hy).le

end Paths

end IGBlueprint.PrintedIV.EndMart
