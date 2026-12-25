import MoTWeld.InwardFold
import MoTWeld.StripChart

/-!
# The mean over a semicircle, and the inward averages of a sum on the strip

A strip field with inward averages keeps them after the addition of a function which is continuous up to the real line; the average grows by the
mean of this function over the upper semicircle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Real

namespace MoT.Weld.StripSum

open Lib.N76_1CirclePatch Lib.N76_1Fin

/-- The double strip `|im w| < π`. -/
def dbl : Window := ⟨{w : ℂ | |w.im| < π}, isOpen_lt Complex.continuous_im.abs continuous_const⟩

theorem mem_dbl {w : ℂ} : w ∈ points dbl ↔ |w.im| < π := Iff.rfl

theorem folded_dbl {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z.im < π}) : Folded dbl u where
  maps w hw := by rw [mem_dbl] at hw ⊢; simpa [fold] using hw
  cont := hu.mono fun w hw => ⟨hw.2, (le_abs_self _).trans_lt (mem_dbl.1 hw.1)⟩

theorem ball_dbl (y : ℝ) {ε : ℝ} (hε : ε < 1) : Metric.closedBall (y : ℂ) ε ⊆ points dbl := fun w hw => by
  have h1 := Complex.abs_im_le_norm (w - (y : ℂ))
  have h2 := mem_closedBall_iff_norm.1 hw
  rw [mem_dbl]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  linarith [Real.pi_gt_three]

/-- The mean of `u` over the upper semicircle. -/
def sc (u : ℂ → ℝ) (y ε : ℝ) : ℝ := Real.circleAverage (fun w => u (fold w)) y ε

section
variable {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z.im < π})
include hu

theorem sc_cont : ContinuousOn (fun p : ℝ × ℝ => sc u p.1 p.2) (univ ×ˢ Ioo 0 1) := by
  refine (avg_cont (folded_dbl hu).fold_cont).comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (by fun_prop) ?_
  rintro ⟨y, ε⟩ ⟨-, h1, h2⟩
  exact ⟨h1, ball_dbl y h2⟩

theorem real_cont : Continuous fun y : ℝ => u y :=
  hu.comp_continuous Complex.continuous_ofReal fun y => by simp [Real.pi_pos]

theorem sc_small {K : Set ℝ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ y ∈ K, |sc u y ε - u y| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := avg_small (folded_dbl hu).fold_cont (hK.image Complex.continuous_ofReal)
    (by rintro _ ⟨y, -, rfl⟩; exact ball_dbl y one_half_lt_one (Metric.mem_closedBall_self (by norm_num))) hη
  refine ⟨δ, hδ, fun ε hε y hy => ?_⟩
  have := h ε hε _ (mem_image_of_mem _ hy)
  rwa [fold_real] at this

theorem strip_apply (g : Fld quantumStrip) (φ : Test quantumStrip) :
    (g + regular quantumStrip u) φ = g φ + ∫ w, u w * φ w := by
  rw [← MoT.S03A2.reg_apply (U := quantumStrip) (hu.mono ?_) φ]
  · rfl
  · rw [points_strip]; exact fun z hz => ⟨hz.1.le, hz.2⟩

theorem strip_add {g : Fld quantumStrip} {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (H : InwardConverges g y ε) :
    InwardConverges (g + regular quantumStrip u) y ε ∧
      inwardAverage (g + regular quantumStrip u) y ε = inwardAverage g y ε + sc u y ε :=
  inward_add (folded_dbl hu) hε (ball_dbl y hε.2) (fun φ _ => strip_apply hu g φ) H

theorem patch_add {g : Fld quantumStrip} (H : InwardPatch g) : InwardPatch (g + regular quantumStrip u) := by
  intro K hK
  obtain ⟨δ, hδ, h1, h2⟩ := H K hK
  have hs : ∀ ε ∈ Ioo 0 δ, ε ∈ Ioo (0 : ℝ) 1 := fun ε hε => ⟨hε.1, hε.2.trans_le hδ.2⟩
  refine ⟨δ, hδ, ?_, fun y hy ε hε => (strip_add hu (hs ε hε) (h2 y hy ε hε)).1⟩
  refine (h1.add ((sc_cont hu).mono fun p hp => ⟨mem_univ _, hs _ hp.2⟩)).congr fun p hp => ?_
  exact (strip_add hu (hs _ hp.2) (h2 _ hp.1 _ hp.2)).2

end

end MoT.Weld.StripSum
