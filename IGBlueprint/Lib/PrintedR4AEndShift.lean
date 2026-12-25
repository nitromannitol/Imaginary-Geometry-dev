import IGBlueprint.Lib.PrintedR4A
import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Sec2.Assembly2Shift

/-!
# A singular path restarted at a later time

The paths after a time `τ`, measured from the driving function at `τ`. They solve the equations of
the force points started from the word at `τ`, and that word has its two sides separated.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndShift

/-- A function of nonnegative time, restarted at `τ` and measured from `c`. -/
def sh (τ : ℝ≥0) (c : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun t => f (τ + t) - c

theorem toNNReal_shift (τ : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    ((τ : ℝ) + u).toNNReal = τ + u.toNNReal := by
  rw [Real.toNNReal_add τ.coe_nonneg hu, Real.toNNReal_coe]

/-- An integral over `[0, t]` of the restarted values is the integral over `[τ, τ + t]`. -/
theorem integral_shift (τ t : ℝ≥0) (F : ℝ≥0 → ℝ) :
    ∫ u in (0 : ℝ)..t, F (τ + u.toNNReal) = ∫ s in (τ : ℝ)..((τ + t : ℝ≥0) : ℝ), F s.toNNReal := by
  have h1 : ∫ u in (0 : ℝ)..t, F (τ + u.toNNReal)
      = ∫ u in (0 : ℝ)..t, F ((τ : ℝ) + u).toNNReal := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    exact congrArg F (toNNReal_shift τ hu.1).symm
  rw [h1, intervalIntegral.integral_comp_add_left (fun s : ℝ => F s.toNNReal), add_zero,
    NNReal.coe_add]

theorem integrable_shift {τ t : ℝ≥0} {F : ℝ≥0 → ℝ}
    (hF : IntervalIntegrable (fun s : ℝ => F s.toNNReal) volume 0 ((τ + t : ℝ≥0) : ℝ)) :
    IntervalIntegrable (fun u : ℝ => F (τ + u.toNNReal)) volume 0 t := by
  have h1 : IntervalIntegrable (fun s : ℝ => F s.toNNReal) volume τ ((τ + t : ℝ≥0) : ℝ) := by
    refine hF.mono_set ?_
    rw [uIcc_of_le (NNReal.coe_nonneg _),
      uIcc_of_le (NNReal.coe_le_coe.2 (le_self_add : τ ≤ τ + t))]
    exact Icc_subset_Icc_left τ.coe_nonneg
  have h2 := h1.comp_add_left (τ : ℝ)
  rw [sub_self, NNReal.coe_add, add_sub_cancel_left] at h2
  refine h2.congr fun u hu => ?_
  rw [uIoc_of_le t.coe_nonneg] at hu
  exact congrArg F (toNNReal_shift τ hu.1.le)

/-- A force point stays strictly on its side once time has passed. -/
theorem integral_pos_of_ae {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (h : ∀ᵐ r, r ∈ Ioc 0 T → 0 < f r) : 0 < ∫ r in (0 : ℝ)..T, f r := by
  have h' : ∀ᵐ r ∂volume.restrict (uIoc 0 T), 0 < f r := by
    rw [uIoc_of_le hT.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 h
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (h'.mono fun _ hr => hr.le) hf).2 ⟨hT, ?_⟩
  have e : volume (Function.support f ∩ Ioc 0 T) = volume (Ioc (0 : ℝ) T) := by
    refine measure_congr ?_
    filter_upwards [h] with r hr
    refine propext ⟨fun h => h.2, fun h => ⟨(hr h).ne', h⟩⟩
  rw [e, Real.volume_Ioc, sub_zero]
  exact ENNReal.ofReal_pos.2 hT

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {z : ℂ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {τ : ℝ≥0}

/-- The word at time `τ`, measured from the driving function. -/
def word (w : ℝ≥0 → ℝ) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (τ : ℝ≥0) :
    MWord nL nR := (fun i => vL i τ - w τ, fun j => vR j τ - w τ)

theorem strictL (h : SingularPath xL xR ρL ρR z w vL vR ζ) (hτ0 : 0 < τ) (hτ : (τ : ℝ≥0∞) < ζ)
    (i : Fin nL) : vL i τ < xL i := by
  obtain ⟨-, -, -, -, -, -, hord, hint, hcol, -, -, -, -⟩ := h
  obtain ⟨hi, he⟩ := (hint τ hτ).1 i
  have hpos : 0 < ∫ s in (0 : ℝ)..τ, -(2 / (vL i s.toNNReal - w s.toNNReal)) := by
    refine integral_pos_of_ae (NNReal.coe_pos.2 hτ0) ?_ ?_
    · refine (hi.const_mul 2).congr fun s _ => ?_
      rw [← neg_sub (vL i s.toNNReal) (w s.toNNReal), inv_neg, div_eq_mul_inv]
      ring
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol i)] with s hs hsI
      have hsζ : (s.toNNReal : ℝ≥0∞) < ζ := lt_of_le_of_lt
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hsI.2)) hτ
      have hne : w s.toNNReal ≠ vL i s.toNNReal := fun e => hs ⟨hsI.1.le, hsζ, e⟩
      have hlt : vL i s.toNNReal - w s.toNNReal < 0 :=
        sub_neg.2 (lt_of_le_of_ne ((hord _ hsζ).2.1 i) hne.symm)
      exact neg_pos.2 (div_neg_of_pos_of_neg two_pos hlt)
  rw [intervalIntegral.integral_neg] at hpos
  linarith

theorem strictR (h : SingularPath xL xR ρL ρR z w vL vR ζ) (hτ0 : 0 < τ) (hτ : (τ : ℝ≥0∞) < ζ)
    (j : Fin nR) : xR j < vR j τ := by
  obtain ⟨-, -, -, -, -, -, hord, hint, -, hcol, -, -, -⟩ := h
  obtain ⟨hi, he⟩ := (hint τ hτ).2 j
  have hpos : 0 < ∫ s in (0 : ℝ)..τ, 2 / (vR j s.toNNReal - w s.toNNReal) := by
    refine integral_pos_of_ae (NNReal.coe_pos.2 hτ0) ?_ ?_
    · refine (hi.const_mul (-2)).congr fun s _ => ?_
      rw [← neg_sub (vR j s.toNNReal) (w s.toNNReal), inv_neg, div_eq_mul_inv]
      ring
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol j)] with s hs hsI
      have hsζ : (s.toNNReal : ℝ≥0∞) < ζ := lt_of_le_of_lt
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hsI.2)) hτ
      have hne : w s.toNNReal ≠ vR j s.toNNReal := fun e => hs ⟨hsI.1.le, hsζ, e⟩
      exact div_pos two_pos (sub_pos.2 (lt_of_le_of_ne ((hord _ hsζ).2.2.1 j) hne))
  linarith

/-- **The word after a positive time is good.** -/
theorem good_word (h : SingularPath xL xR ρL ρR z w vL vR ζ) (hF : IsOrderedForceWord xL xR)
    (hτ0 : 0 < τ) (hτ : (τ : ℝ≥0∞) < ζ) : GoodWord ρL ρR (word w vL vR τ) := by
  have hL := strictL h hτ0 hτ
  have hR := strictR h hτ0 hτ
  obtain ⟨-, -, -, -, -, -, hord, -, -, -, hthr, -, -⟩ := h
  obtain ⟨hanti, hle, hge, hmono⟩ := hord τ hτ
  obtain ⟨-, hxL, -, hxR⟩ := hF
  refine ⟨fun i j => ?_, ⟨fun i k hik => sub_le_sub_right (hanti hik) _,
    fun i => sub_nonpos.2 (hle i), fun i k hik => sub_le_sub_right (hmono hik) _,
    fun j => sub_nonneg.2 (hge j)⟩, ?_⟩
  · exact sub_lt_sub_right ((hL i).trans_le ((hxL i).trans (hxR j)) |>.trans (hR j)) _
  · have h' := (ForceWord.thresholdCondition_sub_iff ρL ρR (w τ) (w τ) (fun i => vL i τ)
      (fun j => vR j τ)).not.2 (hthr τ hτ).1
    rwa [sub_self] at h'

/-- What the restarted paths satisfy before a horizon `S` at which `τ + t` is still before `ζ`. -/
structure Shifted (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : MWord nL nR) (w : ℝ≥0 → ℝ)
    (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (S : ℝ≥0∞) : Prop where
  w_zero : w 0 = 0
  vL_zero : ∀ i, vL i 0 = p.1 i
  vR_zero : ∀ i, vR i 0 = p.2 i
  cw : ContinuousOn w {t | (t : ℝ≥0∞) < S}
  cL : ∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < S}
  cR : ∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < S}
  ord : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → (Antitone fun i => vL i t) ∧ (∀ i, vL i t ≤ w t) ∧
    (∀ i, w t ≤ vR i t) ∧ Monotone fun i => vR i t
  eqL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → ∀ i,
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vL i s.toNNReal)⁻¹) volume 0 t ∧
      vL i t = p.1 i + ∫ s in (0 : ℝ)..t, 2 / (vL i s.toNNReal - w s.toNNReal)
  eqR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → ∀ i,
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vR i s.toNNReal)⁻¹) volume 0 t ∧
      vR i t = p.2 i + ∫ s in (0 : ℝ)..t, 2 / (vR i s.toNNReal - w s.toNNReal)
  colL : ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < S ∧ w s.toNNReal = vL i s.toNNReal} = 0
  colR : ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < S ∧ w s.toNNReal = vR i s.toNNReal} = 0
  nthr : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S →
    ¬ ForceWord.ThresholdCondition ρL ρR (w t) (fun i => vL i t) (fun i => vR i t)

theorem eq_shift {w v : ℝ≥0 → ℝ} {x : ℝ} {τ t : ℝ≥0}
    (h1 : IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 (τ : ℝ)
      ∧ v τ = x + ∫ s in (0 : ℝ)..τ, 2 / (v s.toNNReal - w s.toNNReal))
    (h2 : IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0
        ((τ + t : ℝ≥0) : ℝ)
      ∧ v (τ + t) = x + ∫ s in (0 : ℝ)..((τ + t : ℝ≥0) : ℝ),
          2 / (v s.toNNReal - w s.toNNReal)) :
    IntervalIntegrable (fun s : ℝ => (sh τ (w τ) w s.toNNReal - sh τ (w τ) v s.toNNReal)⁻¹)
        volume 0 t
      ∧ sh τ (w τ) v t = (v τ - w τ)
        + ∫ s in (0 : ℝ)..t, 2 / (sh τ (w τ) v s.toNNReal - sh τ (w τ) w s.toNNReal) := by
  have e1 : ∀ r : ℝ≥0, sh τ (w τ) w r - sh τ (w τ) v r = w (τ + r) - v (τ + r) := fun r => by
    unfold sh; ring
  have e2 : ∀ r : ℝ≥0, sh τ (w τ) v r - sh τ (w τ) w r = v (τ + r) - w (τ + r) := fun r => by
    unfold sh; ring
  refine ⟨?_, ?_⟩
  · simp only [e1]
    exact integrable_shift (F := fun r => (w r - v r)⁻¹) h2.1
  · have hi : ∀ T : ℝ, IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 T
        → IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal)) volume 0 T := by
      intro T h
      refine (h.const_mul (-2)).congr fun s _ => ?_
      rw [← neg_sub (v s.toNNReal) (w s.toNNReal), inv_neg, div_eq_mul_inv]
      ring
    simp only [e2]
    rw [integral_shift τ t (fun r => 2 / (v r - w r)),
      ← intervalIntegral.integral_interval_sub_left (hi _ h2.1) (hi _ h1.1)]
    unfold sh
    linarith [h1.2, h2.2]

theorem vol_shift {w v : ℝ≥0 → ℝ} {ζ S : ℝ≥0∞} {τ : ℝ≥0}
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → ((τ + t : ℝ≥0) : ℝ≥0∞) < ζ)
    (h : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal} = 0)
    (c : ℝ) :
    volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < S ∧ sh τ c w s.toNNReal = sh τ c v s.toNNReal}
      = 0 := by
  have h' := (measure_preimage_add volume (τ : ℝ)
    {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal}).trans h
  refine measure_mono_null (fun s hs => ?_) h'
  obtain ⟨h0, h1, h2⟩ := hs
  have e := toNNReal_shift τ h0
  refine ⟨add_nonneg τ.coe_nonneg h0, ?_, ?_⟩
  · rw [e]; exact hS _ h1
  · rw [e]
    exact sub_left_injective h2

theorem shifted (h : SingularPath xL xR ρL ρR z w vL vR ζ) {S : ℝ≥0∞} (hτ : (τ : ℝ≥0∞) < ζ)
    (hS : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → ((τ + t : ℝ≥0) : ℝ≥0∞) < ζ) :
    Shifted ρL ρR (word w vL vR τ) (sh τ (w τ) w) (fun i => sh τ (w τ) (vL i))
      (fun j => sh τ (w τ) (vR j)) S := by
  obtain ⟨-, -, -, hw, hL, hR, hord, hint, hcL, hcR, hthr, -, -⟩ := h
  have hc : ∀ f : ℝ≥0 → ℝ, ContinuousOn f {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} →
      ContinuousOn (sh τ (w τ) f) {t | (t : ℝ≥0∞) < S} := fun f hf =>
    (hf.comp (continuous_const.add continuous_id).continuousOn fun t ht => hS t ht).sub
      continuousOn_const
  have hz : ∀ f : ℝ≥0 → ℝ, sh τ (w τ) f 0 = f τ - w τ := fun f => by
    unfold sh; rw [add_zero]
  refine ⟨(hz w).trans (sub_self _), fun i => hz _, fun i => hz _, hc _ hw, fun i => hc _ (hL i),
    fun i => hc _ (hR i), fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_,
    fun i => vol_shift hS (hcL i) _, fun i => vol_shift hS (hcR i) _, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hord _ (hS t ht)
    exact ⟨fun i k hik => sub_le_sub_right (h1 hik) _, fun i => sub_le_sub_right (h2 i) _,
      fun i => sub_le_sub_right (h3 i) _, fun i k hik => sub_le_sub_right (h4 hik) _⟩
  · exact eq_shift ((hint τ hτ).1 i) ((hint _ (hS t ht)).1 i)
  · exact eq_shift ((hint τ hτ).2 i) ((hint _ (hS t ht)).2 i)
  · exact (ForceWord.thresholdCondition_sub_iff ρL ρR (w (τ + t)) (w τ) (fun i => vL i (τ + t))
      (fun j => vR j (τ + t))).not.2 (hthr _ (hS t ht)).1

end IGBlueprint.PrintedIV.EndShift
