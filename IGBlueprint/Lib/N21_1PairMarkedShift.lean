import IGBlueprint.Lib.N21_1PairMarkedPath
import IGBlueprint.Lib.N21_1PairShift
import IGBlueprint.Lib.N21_1PairAppend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Translation of an integrated vector-valued density in the NNReal
clock. -/
theorem vector_integral_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (a : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (a:ℝ)..((a:ℝ)+s), f u.toNNReal) = ∫ u in (0:ℝ)..s, f (a+u.toNNReal) := by
  have h : (∫ u in (0:ℝ)..s, f (u+(a:ℝ)).toNNReal) = ∫ u in (0+(a:ℝ))..(s+(a:ℝ)), f u.toNNReal :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ => f u.toNNReal) (a:ℝ)
  rw [zero_add] at h
  rw [add_comm (a:ℝ) s,← h]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hs] at hu
  have he : (u+(a:ℝ)).toNNReal = a+u.toNNReal := by
    calc
      _ = u.toNNReal+(a:ℝ).toNNReal := Real.toNNReal_add hu.1 a.2
      _ = a+u.toNNReal := by simp [add_comm]
  exact congrArg f he

/-- Split a continuous vector drift primitive at a deterministic cut. -/
theorem continuous_vector_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ≥0 → E} (hf : Continuous f) (a s : ℝ≥0) :
    (∫ u in (0:ℝ)..(a+s:ℝ≥0), f u.toNNReal) =
      (∫ u in (0:ℝ)..a, f u.toNNReal)+∫ u in (0:ℝ)..s, f (a+u.toNNReal) := by
  have hfi := hf.comp continuous_real_toNNReal
  have h1 : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 a := hfi.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume a (a+s:ℝ≥0) := hfi.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  apply congrArg (fun x : E => (∫ u in (0:ℝ)..a, f u.toNNReal)+x)
  change (∫ u in (a:ℝ)..((a+s:ℝ≥0):ℝ), f u.toNNReal) = ∫ u in (0:ℝ)..s, f (a+u.toNNReal)
  rw [NNReal.coe_add]
  exact vector_integral_shift f a (s := (s:ℝ)) (show 0 ≤ (s:ℝ) from s.2)

/-- Changing an extended driving path on times outside its horizon does
not affect the integrated equation. -/
theorem ExtendedPairPath.congr_noise {q μ l r : ℝ} {R : ℝ → ℝ} {B B' X Y W : Angle} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T) (he : ∀ t ≤ T, B t=B' t) :
    ExtendedPairPath q μ l r R B' X Y W T := by
  refine ⟨h.nonneg,h.pos,h.intX,h.intY,?_⟩
  intro t ht
  have hh := h.eq t ht
  rwa [he t ht] at hh

/-- The effective deterministic input used for the two adjacent gaps. -/
def markedEffectiveInput {ι : Type*} [Fintype ι] (q : ℝ) (dr : MarkedPairDrifts ι)
    (B : Angle) (V : ℝ≥0 → MarkedPairState ι) (t : ℝ≥0) : ℝ :=
  B t+(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal))/Real.sqrt q

/-- Reassembling the marked path from the effective deterministic pair
input requires only the regular integrated equations of the extra
coordinates. -/
theorem markedPairPath_of_extended {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r rem (markedEffectiveInput q dr B V)
      (fun t => (V t).1) (fun t => (V t).2.1) (fun t => (V t).2.2.1) T)
    (hZ : ∀ t ≤ T, (V t).2.2.2=(V 0).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) :
    MarkedPairPath q μ l r rem dr B V T := by
  refine ⟨h.nonneg,h.pos,h.intX,h.intY,?_⟩
  intro t ht
  obtain ⟨hx,hy,hw⟩ := h.eq t ht
  have he : Real.sqrt q*markedEffectiveInput q dr B V t =
      Real.sqrt q*B t+(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)) := by
    unfold markedEffectiveInput
    rw [mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne']
  dsimp only at hx hy hw ⊢
  rw [he] at hx hy hw
  exact ⟨by rw [hx]; ring,by rw [hy]; ring,by rw [hw]; ring,hZ t ht⟩

/-- Marked equations restart at any deterministic cut within their
finite horizon. -/
theorem MarkedPairPath.shift {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι}
    {T a s : ℝ≥0} (h : MarkedPairPath q μ l r rem dr B V T) (hs : a+s ≤ T)
    (hV : Continuous V) (hR : Continuous rem) :
    MarkedPairPath q μ l r rem dr (fun t => B (a+t)-B a) (fun t => V (a+t)) s := by
  have hE : ExtendedPairPath q μ l r rem (markedEffectiveInput q dr B V)
      (fun t => (V t).1) (fun t => (V t).2.1) (fun t => (V t).2.2.1) T := h.toExtendedPairPath hq
  have hshift := hE.shift hs hV.fst hV.snd.fst hR
  have he (t : ℝ≥0) (ht : t ≤ s) :
      markedEffectiveInput q dr B V (a+t)-markedEffectiveInput q dr B V a =
        markedEffectiveInput q dr (fun t => B (a+t)-B a) (fun t => V (a+t)) t := by
    unfold markedEffectiveInput
    rw [continuous_vector_integral_split (f := fun u => dr.driver (V u)) (dr.driver_lip.continuous.comp hV) a t]
    ring
  refine markedPairPath_of_extended hq (hshift.congr_noise he) ?_
  intro t ht
  have ht' : a+t ≤ T := (add_le_add (le_refl a) ht).trans hs
  have ha : a ≤ T := (le_self_add : a ≤ a+s).trans hs
  have hZt := (h.eq (a+t) ht').2.2.2
  have hZa := (h.eq a ha).2.2.2
  rw [continuous_vector_integral_split (f := fun u => dr.marks (V u)) (dr.marks_lip.continuous.comp hV) a t] at hZt
  change (V (a+t)).2.2.2=(V (a+0)).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V (a+u.toNNReal))
  rw [add_zero,hZt,hZa]
  abel

/-- Marked solutions on consecutive original-clock intervals concatenate
without any time change. -/
theorem MarkedPairPath.append {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι}
    {a s : ℝ≥0} (h : MarkedPairPath q μ l r rem dr B V a)
    (h' : MarkedPairPath q μ l r rem dr (fun t => B (a+t)-B a) (fun t => V (a+t)) s)
    (hV : Continuous V) (hR : Continuous rem) : MarkedPairPath q μ l r rem dr B V (a+s) := by
  have hE : ExtendedPairPath q μ l r rem (markedEffectiveInput q dr B V)
      (fun t => (V t).1) (fun t => (V t).2.1) (fun t => (V t).2.2.1) a := h.toExtendedPairPath hq
  have hE' : ExtendedPairPath q μ l r rem (markedEffectiveInput q dr (fun t => B (a+t)-B a) (fun t => V (a+t)))
      (fun t => (V (a+t)).1) (fun t => (V (a+t)).2.1) (fun t => (V (a+t)).2.2.1) s := h'.toExtendedPairPath hq
  have he (t : ℝ≥0) (ht : t ≤ s) :
      markedEffectiveInput q dr (fun t => B (a+t)-B a) (fun t => V (a+t)) t =
        markedEffectiveInput q dr B V (a+t)-markedEffectiveInput q dr B V a := by
    unfold markedEffectiveInput
    rw [continuous_vector_integral_split (f := fun u => dr.driver (V u)) (dr.driver_lip.continuous.comp hV) a t]
    ring
  refine markedPairPath_of_extended hq (hE.append (hE'.congr_noise he) hV.fst hV.snd.fst hR) ?_
  intro t ht
  by_cases ha : t ≤ a
  · exact (h.eq t ha).2.2.2
  · have hta := le_of_not_ge ha
    have hd : t-a ≤ s := tsub_le_iff_right.2 (by simpa [add_comm] using ht)
    have hZt := (h'.eq (t-a) hd).2.2.2
    have hZa := (h.eq a le_rfl).2.2.2
    change (V (a+(t-a))).2.2.2=(V (a+0)).2.2.2+∫ u in (0:ℝ)..(t-a:ℝ≥0), dr.marks (V (a+u.toNNReal)) at hZt
    rw [add_tsub_cancel_of_le hta,add_zero,hZa] at hZt
    have hsplit := continuous_vector_integral_split (f := fun u => dr.marks (V u)) (dr.marks_lip.continuous.comp hV) a (t-a)
    rw [add_tsub_cancel_of_le hta] at hsplit
    rw [hsplit,hZt]
    abel

end IGBlueprint.Lib.N21_1Pair
