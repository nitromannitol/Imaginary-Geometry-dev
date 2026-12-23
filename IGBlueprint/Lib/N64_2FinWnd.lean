import IGBlueprint.Lib.N64_2FinPst
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N41_1FinWind
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.Koebe

/-!
# Node 64.2: the angle of a curve about the target

`Wound u A M`: `M` is a continuous logarithm of the curve `A`, read in the round chart with target `u`. `clocked_diff`: the change of the
logarithm does not depend on the clock. `disc_log`: a chart from the half-plane into itself, read in the round charts of a target and of its
image, is the coordinate times the exponential of a continuous function on the closed disc; so it keeps the change of the angle of a loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (toD toH toH_toD toD_toH norm_toD toH_mem continuous_toH continuousOn_toD toD_mem_D toH_mem_half toD_inj)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)

local notation "I" => unitInterval

variable {u q : ℂ} {A : Curve}

/-- A continuous logarithm of a curve about `u`. -/
def Wound (u : ℂ) (A : Curve) (M : ℝ → ℂ) : Prop := ContinuousOn M I ∧ ∀ s ∈ I, Complex.exp (Complex.I * M s) = toD u (A.run s)

theorem toH_zero : toH u 0 = pt u := by
  unfold toH
  rw [N33_1Fin.diskToHalf_pt zero_ne_one]
  simp [N33_1Fin.dh]

theorem toD_ne (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) (h : x ≠ pt u) : toD u x ≠ 0 := fun h0 => h (by
  rw [← toH_toD hu hx, h0, toH_zero])

theorem exists_wound (hu : u ∈ H) (hA : A.trace ⊆ closure half) (h : pt u ∉ A.trace) : ∃ M, Wound u A M := by
  have hm : ∀ s : ℝ, A.run (projIcc (0:ℝ) 1 zero_le_one s) ∈ A.trace := fun s =>
    mem_image_of_mem A.run (projIcc (0:ℝ) 1 zero_le_one s).2
  have hc : Continuous fun s : ℝ => toD u (A.run (projIcc (0:ℝ) 1 zero_le_one s)) :=
    (continuousOn_toD hu).comp_continuous ((N59_2Fin.continuous_run A).comp (continuous_subtype_val.comp continuous_projIcc)) fun s => hA (hm s)
  obtain ⟨L, hL, he⟩ := N41_1Fin.exists_log (ψ := fun z : ℂ => toD u (A.run (projIcc (0:ℝ) 1 zero_le_one z.re)))
    (hc.comp Complex.continuous_re).continuousOn fun z _ => toD_ne hu (hA (hm _)) fun e => h (e ▸ hm _)
  refine ⟨fun s => -Complex.I * L s, (continuous_const.mul (hL.comp Complex.continuous_ofReal)).continuousOn, fun s hs => ?_⟩
  have h1 := he (s : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2)
  rw [← mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul, h1, Complex.ofReal_re, projIcc_of_mem _ hs]

/-- Two logarithms of one function change by the same amount. -/
theorem log_diff {f L M : ℝ → ℂ} (hL : ContinuousOn L I) (hM : ContinuousOn M I) (h1 : ∀ s ∈ I, Complex.exp (Complex.I * L s) = f s)
    (h2 : ∀ s ∈ I, Complex.exp (Complex.I * M s) = f s) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) : L s - L s' = M s - M s' := by
  have h := N29_5Fin.const_of_exp_one (S := I) (d := fun s => Complex.I * (L s - M s)) isPreconnected_Icc
    (continuousOn_const.mul (hL.sub hM)) (fun s hs => by
      rw [mul_sub, Complex.exp_sub, h1 s hs, h2 s hs]
      exact div_self (by rw [← h1 s hs]; exact Complex.exp_ne_zero _)) hs hs'
  have h3 := mul_left_cancel₀ Complex.I_ne_zero h
  linear_combination h3

theorem clocked_diff {F : ℝ → Sph} {φ : ℝ → ℝ} {L M : ℝ → ℂ} (hφ : Clocked F φ) (hM : Wound u (Curve.ofFun F) M) (hL : ContinuousOn L I)
    (he : ∀ s ∈ I, Complex.exp (Complex.I * L s) = toD u (F s)) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) :
    L s - L s' = M (φ s) - M (φ s') :=
  log_diff hL (hM.1.comp hφ.cont hφ.maps) he (fun s hs => by
    show Complex.exp (Complex.I * M (φ s)) = _
    rw [hM.2 _ (hφ.maps hs), hφ.run s hs]) hs hs'

/-- A chart of the half-plane into itself, read in the disc. -/
theorem disc_log {F : SphereMap} (hq : q ∈ H) (hu : u ∈ H) (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hF : MapsTo F half half) (hcl : MapsTo F (closure half) (closure half)) (hd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord F) z)
    (hqu : F (pt q) = pt u) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ ∀ z ∈ closedBall (0:ℂ) 1, toD u (F (toH q z)) = z * Complex.exp (Complex.I * g z) := by
  have hqh : pt q ∈ half := ⟨q, hq, rfl⟩
  set φ : ℂ → ℂ := fun z => toD u (F (toH q z)) with hφ
  have hn : ∀ z ∈ closedBall (0:ℂ) 1, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1 hz
  have h0 : φ 0 = 0 := by
    simp only [hφ]; rw [toH_zero, hqu, ← toH_zero, toD_toH hu (by simp)]
  have hφc : ContinuousOn φ (closedBall 0 1) := (continuousOn_toD hu).comp (hc.comp (continuous_toH hq).continuousOn fun z hz => toH_mem hq (hn z hz))
    fun z hz => hcl (toH_mem hq (hn z hz))
  have hφi : InjOn φ (closedBall 0 1) := fun z hz w hw h => by
    have h1 := hi (toH_mem hq (hn z hz)) (toH_mem hq (hn w hw)) (toD_inj hu (hcl (toH_mem hq (hn z hz))) (hcl (toH_mem hq (hn w hw))) h)
    rw [← toD_toH hq (hn z hz), h1, toD_toH hq (hn w hw)]
  -- on the open disc the map is holomorphic
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := fun z hz => by
    have h1 : N33_1Fin.dh q z ∈ H := N33_1Fin.dh_mem hq hz
    have hz1 : z ≠ 1 := fun e => by rw [e] at hz; simp at hz
    have e1 : toH q z = pt (N33_1Fin.dh q z) := N33_1Fin.diskToHalf_pt hz1
    have h2 : localCoord F (N33_1Fin.dh q z) ∈ H ∧ F (pt (N33_1Fin.dh q z)) = pt (localCoord F (N33_1Fin.dh q z)) := by
      obtain ⟨w, hw, e⟩ := hF (⟨_, h1, rfl⟩ : pt (N33_1Fin.dh q z) ∈ half)
      have : localCoord F (N33_1Fin.dh q z) = w := by show value (F (pt _)) = w; rw [← e]; rfl
      rw [this]; exact ⟨hw, e.symm⟩
    have h3 : DifferentiableAt ℂ (fun z => N33_1Fin.hd u (localCoord F (N33_1Fin.dh q z))) z := by
      have a1 : DifferentiableAt ℂ (N33_1Fin.dh q) z := by
        unfold N33_1Fin.dh
        exact ((differentiableAt_const _).sub (differentiableAt_id.mul_const _)).div ((differentiableAt_const _).sub differentiableAt_id)
          (sub_ne_zero.2 hz1.symm)
      have a2 : DifferentiableAt ℂ (N33_1Fin.hd u) (localCoord F (N33_1Fin.dh q z)) := by
        unfold N33_1Fin.hd
        refine (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) fun h => ?_
        have h4 := congrArg Complex.im h
        have p1 : 0 < u.im := hu
        have p2 : 0 < (localCoord F (N33_1Fin.dh q z)).im := h2.1
        simp at h4
        linarith
      exact a2.comp z ((hd _ h1).comp z a1)
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h1 : N33_1Fin.dh q w ∈ H := N33_1Fin.dh_mem hq hw
    have hz1 : w ≠ 1 := fun e => by rw [e] at hw; simp at hw
    obtain ⟨y, hy, e⟩ := hF (⟨_, h1, rfl⟩ : pt (N33_1Fin.dh q w) ∈ half)
    simp only [hφ]
    rw [show toH q w = pt (N33_1Fin.dh q w) from N33_1Fin.diskToHalf_pt hz1, show localCoord F (N33_1Fin.dh q w) = y by
      show value (F (pt _)) = y; rw [← e]; rfl, ← e]
    unfold toD
    rw [N47_2Fin.roundIn_pt hu (show 0 ≤ y.im from le_of_lt hy)]; rfl
  -- the quotient
  have h0b : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hd0 : DifferentiableAt ℂ φ 0 := (hφd 0 h0b).differentiableAt (isOpen_ball.mem_nhds h0b)
  have hne : deriv φ 0 ≠ 0 := Koebe.deriv_ne_zero hφd (hφi.mono ball_subset_closedBall) h0b
  have hGc : ContinuousOn (dslope φ 0) (closedBall 0 1) :=
    (continuousOn_dslope (closedBall_mem_nhds _ one_pos)).2 ⟨hφc, hd0⟩
  have hGn : ∀ z ∈ closedBall (0:ℂ) 1, dslope φ 0 z ≠ 0 := fun z hz => by
    by_cases h : z = 0
    · rw [h, dslope_same]; exact hne
    · rw [dslope_of_ne _ h, slope_def_field, h0, sub_zero, sub_zero]
      refine div_ne_zero (fun e => h (hφi hz (mem_closedBall_self zero_le_one) (e.trans h0.symm))) h
  obtain ⟨L, hL, he⟩ := N41_1Fin.exists_log hGc hGn
  refine ⟨fun z => -Complex.I * L z, (continuous_const.mul hL).continuousOn, fun z hz => ?_⟩
  rw [← mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul, he z hz]
  show φ z = _
  by_cases h : z = 0
  · rw [h, h0, zero_mul]
  · rw [dslope_of_ne _ h, slope_def_field, h0, sub_zero, sub_zero, mul_div_cancel₀ _ h]

end IGBlueprint.Lib.N64_2Fin
