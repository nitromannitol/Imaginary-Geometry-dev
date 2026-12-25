import MoT.S07ADef

/-!
# Proof of 7.1 (d): the marked driver read backwards
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace MoT.S07A

variable {U V : ℝ → ℝ} {s t : ℝ}

/-- The signed inverse gap is integrable, because the gap has one sign. -/
theorem RevMarked.int' (h : RevMarked U V s t) :
    IntegrableOn (fun r => (V r - U r)⁻¹) (Icc s t) := by
  rcases h.side with hs | hs
  · exact h.int.congr_fun (fun r hr => by simp only [abs_of_nonneg (hs r hr)]) measurableSet_Icc
  · refine h.int.neg.congr_fun (fun r hr => ?_) measurableSet_Icc
    simp only [Pi.neg_apply, abs_of_nonpos (hs r hr), inv_neg, neg_neg]

/-- A marked reverse driver may be restricted to a smaller interval. -/
theorem RevMarked.mono (h : RevMarked U V s t) {s' t' : ℝ} (hs : s ≤ s') (hst : s' ≤ t')
    (ht : t' ≤ t) : RevMarked U V s' t' := by
  have hsub : Icc s' t' ⊆ Icc s t := Icc_subset_Icc hs ht
  have hii : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t,
      IntervalIntegrable (fun r => (V r - U r)⁻¹) volume a b := fun a ha b hb =>
    (h.int'.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hnull : {r ∈ Icc s' t' | V r - U r = 0} ⊆ {r ∈ Icc s t | V r - U r = 0} :=
    fun r hr => ⟨hsub hr.1, hr.2⟩
  refine ⟨hst, h.contU.mono hsub, h.contV.mono hsub,
    h.side.imp (fun k r hr => k r (hsub hr)) (fun k r hr => k r (hsub hr)),
    measure_mono_null hnull h.null, h.int.mono_set hsub,
    fun r hr => ?_⟩
  have h0 : s ∈ Icc s t := ⟨le_rfl, h.le⟩
  have h1 : s' ∈ Icc s t := ⟨hs, hst.trans ht⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hii s h0 s' h1)
    (hii s' h1 r (hsub hr))
  rw [h.eq r (hsub hr), h.eq s' h1, ← hadd]
  ring

theorem marked_rev (h : RevMarked U V s t) :
    FwdMarked (revDrive U s t) (fun v => V (t - v) - U t) (t - s) ∧
    ∀ v ∈ Icc 0 (t - s), (V (t - v) - U t) - revDrive U s t v = V (t - v) - U (t - v) := by
  have hL : 0 ≤ t - s := sub_nonneg.2 h.le
  have hdr : ∀ v ∈ Icc 0 (t - s), revDrive U s t v = U (t - v) - U t := fun v hv => by
    rw [revDrive, QuantumZipper.B2.vrev_of_mem hv]
    congr 2 <;> ring
  have hgap : ∀ v ∈ Icc 0 (t - s),
      (V (t - v) - U t) - revDrive U s t v = V (t - v) - U (t - v) := fun v hv => by
    rw [hdr v hv]; ring
  have hm : MapsTo (fun v => t - v) (Icc 0 (t - s)) (Icc s t) := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hc : ContinuousOn (fun v => t - v) (Icc 0 (t - s)) := by fun_prop
  have hmp := Measure.measurePreserving_sub_left volume t
  have hpre : (fun v => t - v) ⁻¹' Icc s t = Icc 0 (t - s) := by
    rw [preimage_const_sub_Icc, sub_self]
  have hii : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t,
      IntervalIntegrable (fun r => (V r - U r)⁻¹) volume a b := fun a ha b hb =>
    (h.int'.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  refine ⟨⟨hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hgap⟩
  · rw [hdr 0 ⟨le_rfl, hL⟩]; simp
  · exact ((h.contU.comp hc hm).sub continuousOn_const).congr hdr
  · exact (h.contV.comp hc hm).sub continuousOn_const
  · refine h.side.imp (fun k v hv => ?_) (fun k v hv => ?_)
    · rw [hgap v hv]; exact k _ (hm hv)
    · rw [hgap v hv]; exact k _ (hm hv)
  · refine measure_mono_null (fun v hv => ?_)
      (hmp.quasiMeasurePreserving.preimage_null h.null)
    refine ⟨hm hv.1, ?_⟩
    rw [← hgap v hv.1]; exact hv.2
  · have hi := (hmp.integrableOn_comp_preimage
      (Homeomorph.subLeft t).measurableEmbedding).2 h.int
    rw [hpre] at hi
    exact hi.congr_fun (fun v hv => by simp only [Function.comp, hgap v hv]) measurableSet_Icc
  · intro v hv
    have hs0 : s ∈ Icc s t := ⟨le_rfl, h.le⟩
    have ht0 : t ∈ Icc s t := ⟨h.le, le_rfl⟩
    have e1 : (∫ x in (0 : ℝ)..v, (V (t - x) - U t - revDrive U s t x)⁻¹) =
        ∫ x in t - v..t, (V x - U x)⁻¹ := by
      have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := v)
        (fun x => (V x - U x)⁻¹) t
      rw [sub_zero] at e
      rw [← e]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hv.1] at hx
      simp only [hgap x ⟨hx.1, hx.2.trans hv.2⟩]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hii s hs0 _ (hm hv))
      (hii _ (hm hv) t ht0)
    simp only [sub_zero]
    rw [e1, h.eq _ (hm hv), h.eq t ht0, ← hadd]
    ring

end MoT.S07A
