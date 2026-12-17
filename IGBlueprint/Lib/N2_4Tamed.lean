import InteractingSLE.Spec.Sec4.Aux25Ident

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {sk ρ c x y : ℝ}

/-- The compactly tamed one-mark process agrees with the original two gaps as long
as both are above the cutoff and satisfy the untamed integral equations. -/
theorem tamed_agrees {a b : ℝ → ℝ} {T : ℝ≥0}
    (hρ : -2 < ρ) (hc : 0 < c) (hBc : Continuous (B · ω))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hcut : ∀ s ∈ Icc (0 : ℝ) T, c ≤ a s ∧ c ≤ b s)
    (haeq : ∀ s ∈ Icc (0 : ℝ) T,
      a s + sk * B s.toNNReal ω - x = ∫ t in (0 : ℝ)..s, (2 + ρ) / a t)
    (hbeq : ∀ s ∈ Icc (0 : ℝ) T,
      b s + sk * B s.toNNReal ω - y - (ρ / (2 + ρ)) * (a s + sk * B s.toNNReal ω - x) =
        ∫ t in (0 : ℝ)..s, 2 / b t)
    {t : ℝ≥0} (ht : t ≤ T) :
    statePath (tState sk ρ c y (fun _ => x) B) B t ω =
        ((0, fun _ : Fin 1 => a t + sk * B t ω, fun _ : Fin 0 => 0, b t + sk * B t ω), B t ω) := by
  let W (s : ℝ≥0) (v : Ω) := sk * B s v
  let F (s : ℝ) := a s + W s.toNNReal ω - x
  let G (s : ℝ) := b s + W s.toNNReal ω - y - (ρ / (2 + ρ)) * F s
  have hW : Continuous (W · ω) := continuous_const.mul hBc
  have hW' := (hW.comp continuous_real_toNNReal).continuousOn (s := Icc (0 : ℝ) T)
  have hFc : ContinuousOn F (Icc 0 T) := (ha.add hW').sub continuousOn_const
  have hGc : ContinuousOn G (Icc 0 T) :=
    ((hb.add hW').sub continuousOn_const).sub (continuousOn_const.mul hFc)
  have hU1 : ∀ s ∈ Icc (0 : ℝ) T, tU1 sk ρ c (fun _ => x) B s.toNNReal ω = F s := by
    refine markFlow_eq_of_sol (W := fun s v => W s v - x) (lipschitz_regDrift' hρ hc)
      (fun z => Bessel.abs_regDrift_le (by linarith) hc z) (hW.sub continuous_const) hFc
      (fun s hs => ?_)
    rw [show F s = _ from haeq s hs]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hs.1] at hv
    change (2 + ρ) / a v = Bessel.regDrift (2 + ρ) c (F v - (W v.toNNReal ω - x))
    rw [show F v - (W v.toNNReal ω - x) = a v by dsimp [F]; ring,
      Bessel.regDrift_of_le (hcut v ⟨hv.1, hv.2.trans hs.2⟩).1]
  have hU1c := (tU_facts (sk := sk) (y₀ := y) (g₀ := fun _ => x) hρ hc hBc).1
  have hU2 : ∀ s ∈ Icc (0 : ℝ) T, tU2 sk ρ c y (fun _ => x) B s.toNNReal ω = G s := by
    let W' (s : ℝ≥0) (v : Ω) := W s v - y - (ρ / (2 + ρ)) * tU1 sk ρ c (fun _ => x) B s v
    have hW'c : Continuous (W' · ω) :=
      (hW.sub continuous_const).sub (continuous_const.mul hU1c)
    refine markFlow_eq_of_sol (W := W') (Bessel.lipschitzWith_regDrift (c := 2) (by norm_num) hc)
      (fun z => Bessel.abs_regDrift_le (by norm_num) hc z) hW'c hGc (fun s hs => ?_)
    rw [show G s = _ from hbeq s hs]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hs.1] at hv
    have hvT : v ∈ Icc (0 : ℝ) T := ⟨hv.1, hv.2.trans hs.2⟩
    change 2 / b v = Bessel.regDrift 2 c (G v - W' v.toNNReal ω)
    rw [show G v - W' v.toNNReal ω = b v by dsimp [G, W']; rw [hU1 v hvT]; ring,
      Bessel.regDrift_of_le (hcut v hvT).2]
  have ht' : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  have ht1 := hU1 t ht'
  have ht2 := hU2 t ht'
  rw [Real.toNNReal_coe] at ht1 ht2
  refine Prod.ext (stateE01_ext ?_ ?_ ?_) rfl
  · rfl
  · change x + tU1 sk ρ c (fun _ => x) B t ω = a t + sk * B t ω
    rw [ht1]
    dsimp [F, W]
    rw [Real.toNNReal_coe]
    ring
  · change y + tU2 sk ρ c y (fun _ => x) B t ω +
      ρ / (2 + ρ) * tU1 sk ρ c (fun _ => x) B t ω = b t + sk * B t ω
    rw [ht1, ht2]
    dsimp [G, W]
    rw [Real.toNNReal_coe]
    ring

end IGBlueprint.Lib.N2_4
