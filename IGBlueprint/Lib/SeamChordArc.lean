/-
Arcs of a chordal SLE trace are boundary arcs of a Hölder conformal map: for `κ < 4`, almost
surely every compact arc of the trace after time zero lies in the image of a bounded real
interval under a map which is Hölder on boxes, and avoids the image of the upper half-plane.
-/
import IGBlueprint.Lib.SeamCharts
import QuantumZipper.Proofs.RS.HolderClosure
import QuantumZipper.Proofs.RS.RohdeSchrammSimple
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.Loewner.CaraR8
import QuantumZipper.Proofs.Loewner.ReverseHolo
import QuantumZipper.Proofs.Zipper.UnzipInvariance
import QuantumZipper.Proofs.Thm14.FromThm13
import QuantumZipper.Proofs.RS.TraceShift
import IGBlueprint.Lib.ChartGirs

open Set Filter MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.JS 
open scoped NNReal

namespace IGBlueprint.SeamCharts

/-- `A` is carried by a boundary interval of a Hölder conformal map of the upper half-plane whose
image it avoids. -/
def HolderArc (A : Set ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ f QuantumZipper.H ∧ InjOn f QuantumZipper.H ∧
    (∀ N : ℝ, 0 < N → IsHolderOn f (Icc (-N) N ×ℂ Icc 0 N)) ∧
    A ⊆ f '' (((↑) : ℝ → ℂ) '' Icc (-M) M) ∧ Disjoint A (f '' QuantumZipper.H)

/-- One time of the forward flow: the arcs of the chord up to time `t` are Hölder arcs, as soon as
the reverse map of the time-reversed driver is Hölder. -/
theorem holderArc_of_simple {W V : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hW : Continuous W) (hW0 : W 0 = 0) (hV : Continuous V) (hV0 : V 0 = 0)
    (hη : IsSimpleChord η) (hull : fwdHull W t = η '' Ioc 0 t)
    (hrev : ∀ w ∈ QuantumZipper.H, fwdMapInv W t w = revMap V t w)
    (hhol : ∀ F : ℂ → ℂ, Blueprint.IsCaratheodoryRevExt V t F → ∀ R : ℝ, 0 < R →
      IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R))
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ t) : HolderArc (η '' Icc a b) := by
  obtain ⟨hη0, hηc, hηi, hηH, -⟩ := hη
  have himg : revMap V t '' QuantumZipper.H = QuantumZipper.H \ fwdHull W t := by
    rw [← RS.image_fwdMapInv_H hW hW0 ht.le]
    exact image_congr fun w hw => (hrev w hw).symm
  have harcH : η '' Ioc 0 t ⊆ QuantumZipper.H := by
    rintro _ ⟨s, hs, rfl⟩
    exact hηH s hs.1
  have hrh : revHull V t = η '' Ioc 0 t := by
    rw [revHull, himg, sdiff_sdiff_right_self, hull]
    exact inter_eq_right.2 harcH
  have hK : IsSimpleCurveHull (revHull V t) := by
    refine ⟨fun s => η (t * s), ?_, ?_, ?_, ?_, ?_⟩
    · exact hηc.comp (continuous_const.mul continuous_id).continuousOn
        fun s hs => mul_nonneg ht.le hs.1
    · intro x hx y hy h
      exact mul_left_cancel₀ ht.ne' (hηi (mul_nonneg ht.le hx.1) (mul_nonneg ht.le hy.1) h)
    · simp only [mul_zero]
      rw [hη0]; simp
    · exact fun s hs => hηH _ (mul_pos ht hs.1)
    · rw [hrh]
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u / t, ⟨div_pos hu.1 ht, (div_le_one ht).2 hu.2⟩, ?_⟩
        show η (t * (u / t)) = η u
        rw [mul_div_cancel₀ _ ht.ne']
      · rintro ⟨s, hs, rfl⟩
        exact ⟨t * s, ⟨mul_pos ht hs.1, mul_le_of_le_one_right ht.le hs.2⟩, rfl⟩
  obtain ⟨F, hF⟩ := CaraR.revMapCaratheodory V hV hV0 t ht hK
  have hF' := hF
  obtain ⟨hFeq, -, hFsurj, -, -, hFreal, -⟩ := hF'
  have hFimg : F '' QuantumZipper.H = QuantumZipper.H \ fwdHull W t := by rw [← himg]; exact image_congr hFeq
  have hsub : η '' Icc a b ⊆ fwdHull W t := by
    rw [hull]
    exact image_mono fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hdis : Disjoint (η '' Icc a b) (F '' QuantumZipper.H) := by
    rw [hFimg]
    exact disjoint_sdiff_right.mono_left hsub
  refine ⟨F, max |zeroMinus V t| |zeroPlus V t|, (differentiableOn_revMap V hV ht.le).congr hFeq,
    (injOn_revMap V hV ht.le).congr hFeq.symm, hhol F hF, ?_, hdis⟩
  rintro _ ⟨s, hs, rfl⟩
  have hsH : η s ∈ QuantumZipper.H := hηH s (ha.trans_le hs.1)
  obtain ⟨x, hx, hFx⟩ := hFsurj (show η s ∈ Hbar from le_of_lt (α := ℝ) hsH)
  have hx0 : x.im = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hx
    exact hdis.ne_of_mem (mem_image_of_mem η hs) (mem_image_of_mem F h) hFx.symm
  have hxre : ((x.re : ℝ) : ℂ) = x := Complex.ext rfl (by simp [hx0])
  have hin : ¬ (x.re ≤ zeroMinus V t ∨ zeroPlus V t ≤ x.re) := by
    rw [← hFreal x.re, hxre, hFx]
    exact ne_of_gt hsH
  rw [not_or, not_le, not_le] at hin
  refine ⟨x, ⟨x.re, ⟨?_, ?_⟩, hxre⟩, hFx⟩
  · have := neg_abs_le (zeroMinus V t)
    have := le_max_left |zeroMinus V t| |zeroPlus V t|
    linarith
  · have := le_abs_self (zeroPlus V t)
    have := le_max_right |zeroMinus V t| |zeroPlus V t|
    linarith

/-- **Arcs of chordal SLE are Hölder arcs.** For `κ < 4`, almost surely every compact arc of the
trace after time zero is a Hölder arc. -/
theorem ae_holderArc_sle {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, 0 < a → HolderArc (sleTrace κ B ω '' Icc a b) := by
  have hhol : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ F : ℂ → ℂ,
      Blueprint.IsCaratheodoryRevExt
        (drive κ (Thm14FromThm13.revBM B ((m : ℝ≥0) + 1)) ω) ((m : ℝ) + 1) F →
      ∀ R : ℝ, 0 < R → IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R) := by
    rw [ae_all_iff]
    intro m
    exact RS.revMapHolder κ hκ hκ4 ((m : ℝ) + 1) (by positivity) P _
      (Thm14FromThm13.isBrownianReal_revBM hB _)
  filter_upwards [hhol, hB.cont, hB.eval_zero_ae_eq_zero,
    RS.rohdeSchrammSimple κ hκ hκ4.le P B hB] with ω hω hc h0 hrs
  intro a b ha
  obtain ⟨m, hm⟩ := exists_nat_ge b
  set τ : ℝ≥0 := (m : ℝ≥0) + 1 with hτ
  have hτr : (τ : ℝ) = (m : ℝ) + 1 := by simp [hτ]
  have ht : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : Continuous (drive κ B ω) :=
    continuous_const.mul (hc.comp continuous_real_toNNReal)
  have hW0 : drive κ B ω 0 = 0 := by simp [drive, h0]
  set V := drive κ (Thm14FromThm13.revBM B τ) ω with hVdef
  have hV : Continuous V := by
    have hr : Continuous fun s : ℝ≥0 => Thm14FromThm13.revBM B τ s ω := by
      simp only [Thm14FromThm13.revBM]
      exact (hc.comp (continuous_const.sub (continuous_id.min continuous_const))).sub
        (hc.comp (continuous_id.max continuous_const))
    exact continuous_const.mul (hr.comp continuous_real_toNNReal)
  have hV0 : V 0 = 0 := by
    simp [hVdef, drive, Thm14FromThm13.revBM]
  have heq : EqOn (fun s => drive κ B ω ((m : ℝ) + 1 - s) - drive κ B ω ((m : ℝ) + 1)) V
      (Icc 0 ((m : ℝ) + 1)) := by
    intro s hs
    have hle : s.toNNReal ≤ τ := by
      rw [Real.toNNReal_le_iff_le_coe, hτr]
      exact hs.2
    have h1 : ((m : ℝ) + 1 - s).toNNReal = τ - s.toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hs.2), NNReal.coe_sub hle,
        Real.coe_toNNReal _ hs.1, hτr]
    have h2 : ((m : ℝ) + 1).toNNReal = τ := by rw [← hτr, Real.toNNReal_coe]
    simp only [hVdef, drive, Thm14FromThm13.revBM, h1, h2, min_eq_left hle, max_eq_right hle]
    ring
  have hrev : ∀ w ∈ QuantumZipper.H, fwdMapInv (drive κ B ω) ((m : ℝ) + 1) w = revMap V ((m : ℝ) + 1) w := by
    intro w hw
    rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ hW hW0 ht.le hw]
    exact ReverseFlow.revMap_congr_drive w heq
  exact holderArc_of_simple ht hW hW0 hV hV0 hrs.1 (hrs.2 _ ht.le) hrev (hω m) ha
    (by linarith)

/-- **Hölder arcs under a bounded drift.** A Brownian motion with a bounded continuous adapted
drift has, almost surely, Hölder arcs: for every driver which agrees with it up to the time
`cap`, the arcs of the trace between two positive times up to `cap` are Hölder arcs. -/
theorem ae_holderArc_of_drift {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {Ω : Type}
    {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ≥0 → Ω → ℝ} (hβ : InteractingSLE.IsFilteredBrownianReal 𝓗 β P)
    (hβc : ∀ ω, Continuous (β · ω)) {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[𝓗 t] (Y t))
    (hYc : ∀ ω, Continuous (Y · ω)) {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ} (hFb : ∀ y, |F y| ≤ M)
    (cap : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 →
      EqOn W (fun s => Real.sqrt κ * (β s.toNNReal ω + ∫ r in (0 : ℝ)..s, F (Y r.toNNReal ω)))
        (Icc 0 cap) →
      ∀ a b : ℝ, 0 < a → b ≤ cap → HolderArc (trace W '' Icc a b) := by
  obtain ⟨Q, hQ, βt, hβt, hβtc, heq⟩ :=
    IGBlueprint.Lib.ChartGirs.exists_girsanov hβ hβc hYm hYc hF hFb cap
  have := hQ.isProb
  have h := ae_holderArc_sle hκ hκ4 Q βt hβt.1
  have h0 : ∀ᵐ ω ∂Q, βt 0 ω = 0 := hβt.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hQ.ac'.ae_le (h.and h0)] with ω hω
  intro W hW hW0 hEq a b ha hb
  have hW' : Continuous (drive κ βt ω) :=
    continuous_const.mul ((hβtc ω).comp continuous_real_toNNReal)
  have hW'0 : drive κ βt ω 0 = 0 := by simp [drive, hω.2]
  have hEq' : EqOn W (drive κ βt ω) (Icc 0 cap) := by
    intro s hs
    have hs' : s.toNNReal ≤ cap := Real.toNNReal_le_iff_le_coe.2 hs.2
    rw [hEq hs, drive, heq ω _ hs', Real.coe_toNNReal _ hs.1]
  have himg : trace W '' Icc a b = sleTrace κ βt ω '' Icc a b :=
    image_congr fun s hs => RS.trace_congr_drive hW hW0 hW' hW'0 (ha.le.trans hs.1)
      (hEq'.mono (Icc_subset_Icc le_rfl (hs.2.trans hb)))
  rw [himg]
  exact hω.1 a b ha

/-- A conformal image of a compact Hölder arc is covered by charts with finite shadow sums. -/
theorem charts_of_holderArc {G : ℂ → ℂ} {W A : Set ℂ} (h : HolderArc A) (hW : IsOpen W)
    (hG : DifferentiableOn ℂ G W) (hGi : InjOn G W) (hA : IsCompact A) (hAW : A ⊆ W) :
    IsCompact (G '' A) ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ), (∀ i, IsChart (G '' A) R (F i)) ∧
      (∀ i, shadowSum R (F i) < ⊤) ∧ G '' A ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Icc (-R) R) := by
  obtain ⟨f, M, hf, hfi, hH, hcov, hdis⟩ := h
  exact charts_of_holder_arc hf hfi hH hW hG hGi hA hAW hcov hdis

end IGBlueprint.SeamCharts
