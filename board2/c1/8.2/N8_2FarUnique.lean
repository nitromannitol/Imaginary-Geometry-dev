import InteractingSLE.Spec.Sec2.Assembly2UpTo
import InteractingSLE.Spec.Sec2.Assembly2Pathwise
import InteractingSLE.Spec.Sec2.Assembly2Shift

/-!
# Node 8.2, C1: a full solution against a local one (TiltData 10T.8, hybrid form)

In the far-mark splice the tilted sample `Y` is a full solution of Definition 2.1 for the word
`v = farLeft w x c`, while the `w`-sample with the far image appended is only a *local* solution
(`IsSLEPathUpTo`) up to the end of the window. Leo's `IsIntegratedSLEPath.eq_of_agree_of_separated`
compares two full solutions; these are its local counterparts, proved from the same ingredients:

* `agree_at`: two local solutions agreeing before `σ > 0` agree at `σ`
  (as `agree_at_of_agree_before`);
* `agree_of_agree_before` (U1): two local solutions driven by the same path that agree before
  `σ > 0`, separated at `σ`, agree before both horizons (restart by `IsSLEPathUpTo.shift`, then
  `UpTo.agree_of_lt_min`);
* `not_lifetime_eq` (U2): a full solution does not die at a time where an agreeing local solution
  is alive (as `not_lifetime_eq_of_agree`);
* `not_threshold_of_agree` (U3): a full solution alive at `σ` is not at a threshold state there,
  so a continuous path agreeing with it before `σ` does not reach a threshold state at `σ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarUnique

open InteractingSLE InteractingSLE.Sec2

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w w' : ℝ≥0 → ℝ} {vL vL' : Fin nL → ℝ≥0 → ℝ} {vR vR' : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ τ τ' : ℝ≥0∞}

/-- Two local solutions that agree before `σ > 0` and are both alive at `σ` agree at `σ`. -/
theorem agree_at (h : IsSLEPathUpTo a xL xR ρL ρR w vL vR b τ)
    (h' : IsSLEPathUpTo a xL xR ρL ρR w' vL' vR' b τ') {σ : ℝ≥0} (hσ0 : 0 < σ)
    (hσ : (σ : ℝ≥0∞) < τ) (hσ' : (σ : ℝ≥0∞) < τ')
    (hag : ∀ t < σ, w t = w' t ∧ (∀ i, vL i t = vL' i t) ∧ ∀ j, vR j t = vR' j t) :
    w σ = w' σ ∧ (∀ i, vL i σ = vL' i σ) ∧ ∀ j, vR j σ = vR' j σ := by
  have hsub : ∀ {ξ : ℝ≥0∞}, (σ : ℝ≥0∞) < ξ → Iic σ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ξ} :=
    fun hξ t ht => lt_of_le_of_lt (by exact_mod_cast ht) hξ
  refine ⟨Assembly.eq_of_eqOn_Iio hσ0 (h.continuousOn_w.mono (hsub hσ))
      (h'.continuousOn_w.mono (hsub hσ')) fun s hs => (hag s hs).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hσ0 ((h.continuousOn_vL i).mono (hsub hσ))
      ((h'.continuousOn_vL i).mono (hsub hσ')) fun s hs => (hag s hs).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hσ0 ((h.continuousOn_vR j).mono (hsub hσ))
      ((h'.continuousOn_vR j).mono (hsub hσ')) fun s hs => (hag s hs).2.2 j

/-- **(U1) Agreement of two local solutions after a separated time.** Two local solutions driven
by the same path, agreeing before `σ > 0` and separated at `σ`, agree before both horizons. -/
theorem agree_of_agree_before (h : IsSLEPathUpTo a xL xR ρL ρR w vL vR b τ)
    (h' : IsSLEPathUpTo a xL xR ρL ρR w' vL' vR' b τ') {σ : ℝ≥0} (hσ0 : 0 < σ)
    (hσ : (σ : ℝ≥0∞) < τ) (hσ' : (σ : ℝ≥0∞) < τ')
    (hag : ∀ t < σ, w t = w' t ∧ (∀ i, vL i t = vL' i t) ∧ ∀ j, vR j t = vR' j t)
    (hsep : ∀ i j, vL i σ < vR j σ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < min τ τ') :
    w t = w' t ∧ (∀ i, vL i t = vL' i t) ∧ ∀ j, vR j t = vR' j t := by
  rcases lt_or_ge t σ with hts | hts
  · exact hag t hts
  obtain ⟨e1, e2, e3⟩ := agree_at h h' hσ0 hσ hσ' hag
  have hs := h.shift hσ
  have hs' := h'.shift hσ'
  have hxL : (fun i => vL' i σ - w' σ) = fun i => vL i σ - w σ := by
    funext i; rw [e1, e2 i]
  have hxR : (fun j => vR' j σ - w' σ) = fun j => vR j σ - w σ := by
    funext j; rw [e1, e3 j]
  rw [hxL, hxR] at hs'
  have hsep' : ∀ i j, vL i σ - w σ < vR j σ - w σ := fun i j => by linarith [hsep i j]
  have hlt : ((t - σ : ℝ≥0) : ℝ≥0∞) < min (τ - σ) (τ' - σ) := by
    rw [lt_min_iff] at ht ⊢
    refine ⟨?_, ?_⟩ <;> rw [Assembly2.coe_lt_sub_iff, add_tsub_cancel_of_le hts]
    exacts [ht.1, ht.2]
  have hA := UpTo.agree_of_lt_min hsep' hs hs.driverEq hs' hs'.driverEq hlt
  obtain ⟨f1, f2, f3⟩ := hA
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hts, e1, sub_left_inj] at f1 f2 f3
  exact ⟨f1, f2, f3⟩

/-- **(U2) A full solution does not die while an agreeing local solution lives.** -/
theorem not_lifetime_eq (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (h' : IsSLEPathUpTo a xL xR ρL ρR w' vL' vR' b τ') {σ : ℝ≥0} (hσ0 : 0 < σ)
    (hσ : (σ : ℝ≥0∞) = ζ) (hσ' : (σ : ℝ≥0∞) < τ')
    (hag : ∀ t < σ, w t = w' t ∧ (∀ i, vL i t = vL' i t) ∧ ∀ j, vR j t = vR' j t) : False := by
  have hp := h.isForcePath
  have hopen : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < τ'} := isOpen_lt ENNReal.continuous_coe
    continuous_const
  have hca : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f {t | (t : ℝ≥0∞) < τ'} → ContinuousAt f σ :=
    fun hf => hf.continuousAt (hopen.mem_nhds hσ')
  have hcont : ContinuousAt (fun t => (w' t, fun i => vL' i t, fun j => vR' j t)) σ :=
    (hca h'.continuousOn_w).prodMk ((continuousAt_pi.2 fun i => hca (h'.continuousOn_vL i)).prodMk
      (continuousAt_pi.2 fun j => hca (h'.continuousOn_vR j)))
  have hlim : Tendsto (fun t => (w t, fun i => vL i t, fun j => vR j t)) (𝓝[<] σ)
      (𝓝 (w' σ, fun i => vL' i σ, fun j => vR' j σ)) := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨e1, e2, e3⟩ := hag t ht
    simp only [e1, e2, e3]
  exact h'.not_threshold hσ' (hp.threshold_of_tendsto hσ0 hσ hlim)

/-- **(U3) No threshold state at a time a full solution is alive.** A path that is continuous on
`[0, σ]` and agrees before `σ > 0` with a full solution alive at `σ` is not at a threshold
state at `σ`. -/
theorem not_threshold_of_agree (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ : (σ : ℝ≥0∞) < ζ) (hw' : ContinuousOn w' (Iic σ))
    (hL' : ∀ i, ContinuousOn (vL' i) (Iic σ)) (hR' : ∀ j, ContinuousOn (vR' j) (Iic σ))
    (hag : ∀ t < σ, w t = w' t ∧ (∀ i, vL i t = vL' i t) ∧ ∀ j, vR j t = vR' j t) :
    ¬ ForceWord.ThresholdCondition ρL ρR (w' σ) (fun i => vL' i σ) (fun j => vR' j σ) := by
  have hu := h.isSLEPathUpTo le_rfl
  have hsub : Iic σ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} :=
    fun t ht => lt_of_le_of_lt (by exact_mod_cast ht) hσ
  have e1 : w σ = w' σ :=
    Assembly.eq_of_eqOn_Iio hσ0 (hu.continuousOn_w.mono hsub) hw' fun s hs => (hag s hs).1
  have e2 : (fun i => vL i σ) = fun i => vL' i σ := funext fun i =>
    Assembly.eq_of_eqOn_Iio hσ0 ((hu.continuousOn_vL i).mono hsub) (hL' i)
      fun s hs => (hag s hs).2.1 i
  have e3 : (fun j => vR j σ) = fun j => vR' j σ := funext fun j =>
    Assembly.eq_of_eqOn_Iio hσ0 ((hu.continuousOn_vR j).mono hsub) (hR' j)
      fun s hs => (hag s hs).2.2 j
  have hn := hu.not_threshold hσ
  rw [e1, e2, e3] at hn
  exact hn

end IGBlueprint.Lib.N8_2FarUnique
