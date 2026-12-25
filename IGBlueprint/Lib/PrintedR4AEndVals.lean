import IGBlueprint.Lib.PrintedR4AEndState

/-!
# `M` and its bracket

Both are read off the state up to the stopping time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- The constant in `M`, so that `M` starts at zero. -/
def Phi0 (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ :=
  2 * z.arg + ∑ i, Sum.elim ρL ρR i * (z - (xx xL xR i : ℂ)).arg

def mfun {ι : Type*} [Fintype ι] (a Φ : ℝ) (ρ : ι → ℝ) (p : St ι × ℝ) : ℝ :=
  (2 * (xi a p).arg + ∑ i, ρ i * (p.1.2.1 i).arg - Φ + p.1.2.2.1) / Real.sqrt a

theorem expo_eq {ι : Type*} [Fintype ι] (a' a Φ : ℝ) (ρ : ι → ℝ) (p : St ι × ℝ) :
    expo a' a Φ ρ p = a' * mfun a Φ ρ p - a' ^ 2 * p.1.2.2.2 / 2 := by
  unfold expo mfun
  rw [mul_div_assoc]

theorem meas_expo {ι : Type*} [Fintype ι] (a' a Φ : ℝ) (ρ : ι → ℝ) :
    Measurable (expo (ι := ι) a' a Φ ρ) := by
  have h1 : Measurable fun p : St ι × ℝ => (xi a p).arg :=
    Complex.measurable_arg.comp (continuous_xi a).measurable
  have h2 : ∀ i, Measurable fun p : St ι × ℝ => (p.1.2.1 i).arg := fun i =>
    Complex.measurable_arg.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have h3 : Measurable fun p : St ι × ℝ => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have h4 : Measurable fun p : St ι × ℝ => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  unfold expo
  exact ((((((h1.const_mul 2).add (Finset.measurable_sum _ fun i _ => (h2 i).const_mul (ρ i))
    ).sub_const Φ).add h3).const_mul a').div_const _).sub ((h4.const_mul _).div_const 2)

def Mx (a α β : ℝ) (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (H : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ H then
    (2 * (flow z W ω t).arg
      + ∑ i, Sum.elim ρL ρR i * (flow z W ω t + (W t ω : ℂ) - (vv VL VR i t ω : ℂ)).arg
      - Phi0 z xL xR ρL ρR
      + ∫ r in (0 : ℝ)..t, drf a α β (flow z W ω r.toNNReal)) / Real.sqrt a
  else 0

def sx (z : ℂ) (H : Set Ω) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ H then ∫ r in (0 : ℝ)..t, clk (flow z W ω r.toNNReal) else 0

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

theorem state_at (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0}
    (hs : s ≤ sig H T z B W VL VR xL xR n ω) :
    xi a (Lam S H T n s ω, B s ω) = flow z W ω s ∧
    (∀ i, (Lam S H T n s ω).2.1 i = flow z W ω s - (uS H T W VL VR n s ω i : ℂ)) ∧
    Mx a α β z xL xR ρL ρR H W VL VR s ω
      = mfun a (Phi0 z xL xR ρL ρR) (Sum.elim ρL ρR) (Lam S H T n s ω, B s ω) ∧
    sx z H W s ω = (Lam S H T n s ω).2.2.2 := by
  have hsτ : s ≤ tau H T n ω := hs.trans (sig_le_tau n ω)
  have hfl : ∀ r ∈ uIoc (0 : ℝ) s, xiS H T z W n r.toNNReal ω = flow z W ω r.toNNReal := by
    intro r hr
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hr
    have : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [xiS, stp, if_pos hω, min_eq_left (this.trans hsτ)]
  have hxi : xi a (Lam S H T n s ω, B s ω) = flow z W ω s := by
    unfold xi
    rw [Lam_eq S h n hω hs]
    simp only [add_sub_cancel_right]
  have h21 : ∀ i, (Lam S H T n s ω).2.1 i
      = flow z W ω s + (W s ω : ℂ) - (vv VL VR i s ω : ℂ) := fun i => by rw [Lam_eq S h n hω hs]
  have h221 : (Lam S H T n s ω).2.2.1
      = ∫ r in (0 : ℝ)..s, drf a α β (flow z W ω r.toNNReal) := by
    rw [Lam_eq S h n hω hs]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => by rw [hfl r hr])
  have h222 : (Lam S H T n s ω).2.2.2 = ∫ r in (0 : ℝ)..s, clk (flow z W ω r.toNNReal) := by
    rw [Lam_eq S h n hω hs]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => by rw [hfl r hr])
  refine ⟨hxi, fun i => ?_, ?_, ?_⟩
  · rw [h21]
    have : uS H T W VL VR n s ω i = vv VL VR i s ω - W s ω := by
      simp only [uS, vS, wS, stp, if_pos hω, min_eq_left hsτ]
    rw [this]
    push_cast
    ring
  · unfold Mx mfun
    rw [if_pos hω, hxi]
    simp only [h21, h221]
  · unfold sx
    rw [if_pos hω, h222]

theorem le_lev (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0}
    (hs : s ≤ sig H T z B W VL VR xL xR n ω) :
    |B s ω| ≤ lev xL xR z n ∧ ((xiS H T z W n s ω).im)⁻¹ ≤ lev xL xR z n := by
  have hsτ : s ≤ tau H T n ω := hs.trans (sig_le_tau n ω)
  have h0 := size_le S h n hω hs
  unfold size at h0
  have h1 : bS H T B n s ω = B s ω := by simp only [bS, stp, if_pos hω, min_eq_left hsτ]
  rw [h1] at h0
  have h2 : 0 ≤ ((xiS H T z W n s ω).im)⁻¹ := inv_nonneg.2 (im_xiS_pos S h n s ω).le
  have h3 : (0 : ℝ) ≤ ((min s (tau H T n ω) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have h4 : 0 ≤ |wS H T W n s ω| := abs_nonneg _
  have h5 : 0 ≤ ∑ i, |vS H T VL VR n i s ω| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h6 : 0 ≤ ∑ i, jj H T W VL VR n i (min s (tau H T n ω)) ω :=
    Finset.sum_nonneg fun i _ => jj_nonneg n i _ ω
  have h7 : 0 ≤ |B s ω| := abs_nonneg _
  constructor <;> linarith

omit S h in
theorem lev_pos (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (n : ℕ) :
    0 < lev xL xR z n := by
  have h1 : (0 : ℝ) ≤ ∑ i, |xx xL xR i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : (0 : ℝ) ≤ (z.im)⁻¹ := inv_nonneg.2 S.hz.le
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold lev
  linarith

end Paths

end IGBlueprint.PrintedIV.EndMart
