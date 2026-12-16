import IGBlueprint.Lib.BesselRec
import InteractingSLE.Spec.Sec2.GirsanovDensity

/-!
# Domination of a gap by a Bessel path, and a Girsanov profile

Inputs for (2a) of node 6.2.

* `le_of_local`: a path `G` that solves `G = x + b + ∫ f` on `[0, T]` with `f ≤ c / G` where `G > 0`
  lies below the Bessel path with `(c, x, b)` on `[0, T]` (comparison principle of Leo's Bessel files).
  So every zero of the Bessel path in `[0, T]` is a zero of `G` when `G ≥ 0`.
* `prof`, `theta`: the deterministic drift profile `t ↦ -a (1 - t)⁺`, with the hypotheses of Leo's
  Girsanov theorem.
* `ae_zero_early_girsanov`: under `P`, the Bessel process driven by `-(B + ∫ theta)` vanishes at
  arbitrarily small positive times almost surely (Girsanov to an equivalent measure, then
  `BesselRec.ae_zero_early_final`).
-/

open MeasureTheory ProbabilityTheory Set Filter InteractingSLE InteractingSLE.Bessel
  InteractingSLE.Girsanov
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.BesselDom

/-! ## Pathwise domination -/

theorem le_of_local {c x : ℝ} {b X G : ℝ≥0 → ℝ} {f : ℝ → ℝ} {T : ℝ≥0} (hc : 0 ≤ c)
    (hX : IsBesselPath c x b X)
    (hG : ContinuousOn (fun s : ℝ => G s.toNNReal) (Icc 0 T))
    (hf : IntervalIntegrable f volume 0 T)
    (hfle : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → 0 < G s.toNNReal → f s ≤ c / G s.toNNReal)
    (heq : ∀ t : ℝ≥0, t ≤ T → G t = x + b t + ∫ s in (0 : ℝ)..t, f s) :
    ∀ t : ℝ≥0, t ≤ T → G t ≤ X t := by
  intro t ht
  have key := le_of_sub_eq_integral (T := T) (X := fun s : ℝ => G s.toNNReal)
    (Y := fun s : ℝ => X s.toNNReal) (f := f) (h := fun s => c / X s.toNNReal) hG
    hX.continuous_real.continuousOn hf (hX.intervalIntegrable_div T) ?_ ?_ ?_ t
    ⟨t.coe_nonneg, ht⟩
  · simpa using key
  · show G (0 : ℝ).toNNReal ≤ X (0 : ℝ).toNNReal
    rw [Real.toNNReal_zero, heq 0 bot_le, hX.2.2.2.2 0]
    simp
  · intro s hs
    beta_reduce
    have hs0 : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsT : s.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, hs0]
      exact hs.2
    have hfs : IntervalIntegrable f volume 0 s := hf.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_right hs.2)
    have hint := hX.intervalIntegrable_div (c := c) s.toNNReal
    rw [hs0] at hint
    rw [heq _ hsT, hX.2.2.2.2 s.toNNReal, Real.toNNReal_zero, heq 0 bot_le, hX.2.2.2.2 0, hs0,
      intervalIntegral.integral_sub hfs hint]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    ring
  · filter_upwards [hX.ae_pos, hfle] with s hXp hfs hs hlt
    have hXs := hXp hs.1
    have hGs : 0 < G s.toNNReal := hXs.trans hlt
    exact (hfs hs hGs).trans (div_le_div_of_nonneg_left hc hXs hlt.le)

/-- A zero of the dominating Bessel path is a zero of a nonnegative dominated path. -/
theorem eq_zero_of_local {c x : ℝ} {b X G : ℝ≥0 → ℝ} {f : ℝ → ℝ} {T : ℝ≥0} (hc : 0 ≤ c)
    (hX : IsBesselPath c x b X)
    (hG : ContinuousOn (fun s : ℝ => G s.toNNReal) (Icc 0 T))
    (hf : IntervalIntegrable f volume 0 T)
    (hfle : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → 0 < G s.toNNReal → f s ≤ c / G s.toNNReal)
    (heq : ∀ t : ℝ≥0, t ≤ T → G t = x + b t + ∫ s in (0 : ℝ)..t, f s)
    (hG0 : ∀ t : ℝ≥0, t ≤ T → 0 ≤ G t) {t : ℝ≥0} (ht : t ≤ T) (hXt : X t = 0) : G t = 0 :=
  le_antisymm (hXt ▸ le_of_local hc hX hG hf hfle heq t ht) (hG0 t ht)

/-! ## Marks started at the same point coincide -/

/-- Two right force-point paths `V ≤ V'` started at the same point `x`, with
`V = x + ∫ 2/(V - W)`, `V' = x + ∫ 2/(V' - W)` on `[0, T]` and `V > W` at almost every time,
coincide on `[0, T]` (the flow `y ↦ 2/(y - W)` is decreasing on `(W, ∞)`). -/
theorem eq_of_flow {x : ℝ} {V V' W : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hV : ContinuousOn (fun s : ℝ => V s.toNNReal) (Icc 0 T))
    (hV' : ContinuousOn (fun s : ℝ => V' s.toNNReal) (Icc 0 T))
    (hi : IntervalIntegrable (fun s : ℝ => 2 / (V s.toNNReal - W s.toNNReal)) volume 0 T)
    (hi' : IntervalIntegrable (fun s : ℝ => 2 / (V' s.toNNReal - W s.toNNReal)) volume 0 T)
    (hpos : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → 0 < V s.toNNReal - W s.toNNReal)
    (heq : ∀ t : ℝ≥0, t ≤ T → V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal))
    (heq' : ∀ t : ℝ≥0, t ≤ T → V' t = x + ∫ s in (0 : ℝ)..t, 2 / (V' s.toNNReal - W s.toNNReal))
    (hle : ∀ t : ℝ≥0, t ≤ T → V t ≤ V' t) :
    ∀ t : ℝ≥0, t ≤ T → V' t = V t := by
  intro t ht
  have key := le_of_sub_eq_integral (T := T) (X := fun s : ℝ => V' s.toNNReal)
    (Y := fun s : ℝ => V s.toNNReal) (f := fun s => 2 / (V' s.toNNReal - W s.toNNReal))
    (h := fun s => 2 / (V s.toNNReal - W s.toNNReal)) hV' hV hi' hi ?_ ?_ ?_ t
    ⟨t.coe_nonneg, ht⟩
  · refine le_antisymm ?_ (hle t ht)
    simpa using key
  · show V' (0 : ℝ).toNNReal ≤ V (0 : ℝ).toNNReal
    rw [Real.toNNReal_zero, heq 0 bot_le, heq' 0 bot_le]
    simp
  · intro s hs
    beta_reduce
    have hs0 : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsT : s.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, hs0]
      exact hs.2
    have hsub : uIcc (0 : ℝ) s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_right hs.2
    rw [heq' _ hsT, heq _ hsT, Real.toNNReal_zero, heq 0 bot_le, heq' 0 bot_le, hs0,
      intervalIntegral.integral_sub (hi'.mono_set hsub) (hi.mono_set hsub)]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    ring
  · filter_upwards [hpos] with s hp hs hlt
    have h1 := hp hs
    exact div_le_div_of_nonneg_left zero_le_two h1 (by linarith)

/-! ## A deterministic Girsanov profile -/

/-- The profile `t ↦ -a (1 - t)⁺`. -/
def prof (a : ℝ) (t : ℝ≥0) : ℝ := -a * max (1 - (t : ℝ)) 0

/-- The profile as a process. -/
def theta {Ω : Type*} (a : ℝ) : ℝ≥0 → Ω → ℝ := fun t _ => prof a t

theorem continuous_prof (a : ℝ) : Continuous (prof a) := by
  unfold prof
  fun_prop

theorem abs_prof_le (a : ℝ) (t : ℝ≥0) : |prof a t| ≤ |a| := by
  unfold prof
  rw [abs_mul, abs_neg, abs_of_nonneg (le_max_right (1 - (t : ℝ)) 0)]
  have h1 : max (1 - (t : ℝ)) 0 ≤ 1 := max_le (by linarith [t.coe_nonneg]) zero_le_one
  calc |a| * max (1 - (t : ℝ)) 0 ≤ |a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    _ = |a| := mul_one _

theorem prof_of_le (a : ℝ) {t : ℝ≥0} (ht : 1 ≤ t) : prof a t = 0 := by
  unfold prof
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [max_eq_right (by linarith)]
  ring

/-- On `[0, 1/2]` the profile is at most `-a/2`. -/
theorem prof_le_half {a : ℝ} (ha : 0 ≤ a) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 2) :
    prof a t ≤ -(a / 2) := by
  unfold prof
  rw [max_eq_left (by linarith)]
  nlinarith

section Girsanov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

theorem isStronglyProgressive_theta (a : ℝ) :
    IsStronglyProgressive 𝓕 (theta (Ω := Ω) a) := fun i => by
  have hm : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      fun p : Set.Iic i × Ω => prof a (p.1 : ℝ≥0) :=
    (continuous_prof a).measurable.comp
      (measurable_subtype_coe.comp (@measurable_fst _ _ _ (𝓕 i)))
  exact hm.stronglyMeasurable

theorem isRiemannRegular_theta (a : ℝ) : IsRiemannRegular P (theta (Ω := Ω) a) :=
  ae_of_all _ fun _ => ae_of_all _ fun _ =>
    (continuous_prof a).continuousAt.continuousWithinAt

theorem girsanovProcess_theta (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    girsanovProcess B (theta a) t ω = B t ω + ∫ u in (0 : ℝ)..(t : ℝ), prof a u.toNNReal := rfl

/-- **Zeros at small times after the change of drift.** For a Brownian motion `B` of `𝓕` with
continuous paths and `0 < c < 1/2`, almost surely under `P` the Bessel process of drift `c` from
`0` driven by `-(B + ∫ theta a)` is a Bessel path and vanishes at arbitrarily small positive times. -/
theorem ae_zero_early_girsanov [IsProbabilityMeasure P] (hBF : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (a : ℝ) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) :
    ∀ᵐ ω ∂P, IsBesselPath c 0 (fun t => -girsanovProcess B (theta a) t ω)
        (fun t => besselProc c 0 (-girsanovProcess B (theta a)) t ω) ∧
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
        besselProc c 0 (-girsanovProcess B (theta a)) t ω = 0 := by
  haveI := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  have hθ := isStronglyProgressive_theta (Ω := Ω) (𝓕 := 𝓕) a
  have hθb : ∀ t ω, |theta (Ω := Ω) a t ω| ≤ |a| := fun t _ => abs_prof_le a t
  have hθreg := isRiemannRegular_theta (Ω := Ω) (P := P) a
  have hθT : ∀ t ω, (1 : ℝ≥0) ≤ t → theta (Ω := Ω) a t ω = 0 := fun t _ ht => prof_of_le a ht
  have hQ := isFilteredBrownianReal_girsanov hBF hθ hθb hθreg hθT
  have hE := isEquivProbMeasure_girsanovMeasure (B := B) (P := P) (𝓕 := 𝓕) hθ.stronglyAdapted hθb
    hθreg 1
  have hB' : IsPreBrownianReal (-girsanovProcess B (theta a)) (girsanovMeasure P 𝓕 B (theta a) 1) :=
    hQ.1.toIsPreBrownianReal.neg
  have hBc' : ∀ ω, Continuous ((-girsanovProcess B (theta (Ω := Ω) a)) · ω) := fun ω =>
    ((hBc ω).add (continuous_drift hθ hθb ω)).neg
  have hBm' : ∀ r, Measurable ((-girsanovProcess B (theta (Ω := Ω) a)) r) := fun r => by
    have : (-girsanovProcess B (theta (Ω := Ω) a)) r =
        fun ω => -(B r ω + ∫ u in (0 : ℝ)..(r : ℝ), prof a u.toNNReal) := by
      funext ω
      rfl
    rw [this]
    exact ((hBm r).add measurable_const).neg
  have h1 := ae_isBesselPath hB' hBc' hBm' hc le_rfl
  have h2 := BesselRec.ae_zero_early_final hB' hBc' hBm' hc hc2
  refine hE.ac'.ae_le ?_
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω1, hω2⟩

end Girsanov

end IGBlueprint.Lib.BesselDom
