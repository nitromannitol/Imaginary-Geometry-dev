import Mathlib

/-!
# Pasting optional sampling identities

`Opt P 𝓕 Z a` says that the process `Z` has equal integrals at all pairs of stopping times below `a`,
on the events known at the earlier one. The property passes to the maximum of two stopping times. This
is how the martingales of finitely many windows are pasted into one.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : ℝ≥0 → Ω → E} {a a₁ a₂ b c : Ω → ℝ≥0}

/-- `r` is a stopping time of `𝓕`. -/
abbrev IsST (𝓕 : Filtration ℝ≥0 mΩ) (r : Ω → ℝ≥0) : Prop :=
  IsStoppingTime 𝓕 fun o => (r o : WithTop ℝ≥0)

theorem IsST.min (ha : IsST 𝓕 a) (hb : IsST 𝓕 b) : IsST 𝓕 fun o => Min.min (a o) (b o) := by
  have h := IsStoppingTime.min ha hb
  simpa only [IsST, WithTop.coe_min] using h

theorem IsST.max (ha : IsST 𝓕 a) (hb : IsST 𝓕 b) : IsST 𝓕 fun o => Max.max (a o) (b o) := by
  have h := IsStoppingTime.max ha hb
  simpa only [IsST, WithTop.coe_max] using h

/-- An event known at `c`, on the set where `c ≤ d`, is known at `min c d`. -/
theorem IsST.measurableSet_inter_le {d : Ω → ℝ≥0} (hc : IsST 𝓕 c) (hd : IsST 𝓕 d) {S : Set Ω}
    (hS : MeasurableSet[IsStoppingTime.measurableSpace hc] S) :
    MeasurableSet[IsStoppingTime.measurableSpace (hc.min hd)] (S ∩ {o | c o ≤ d o}) := by
  have h := IsStoppingTime.measurableSet_inter_le hc hd S hS
  have e : {o | (c o : WithTop ℝ≥0) ≤ (d o : WithTop ℝ≥0)} = {o | c o ≤ d o} := by
    ext o; exact WithTop.coe_le_coe
  rw [e] at h
  rw [IsStoppingTime.measurableSet] at h ⊢
  refine ⟨h.1, fun i => ?_⟩
  have := h.2 i
  have e' : {o | Min.min (c o : WithTop ℝ≥0) (d o : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} =
      {o | ((Min.min (c o) (d o) : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} := by
    ext o; simp only [WithTop.coe_min]
  rwa [e'] at this

/-- Equal integrals of `Z` at all pairs of stopping times below `a`. -/
structure Opt (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E) (a : Ω → ℝ≥0) :
    Prop where
  int : ∀ b : Ω → ℝ≥0, IsST 𝓕 b → (∀ o, b o ≤ a o) → Integrable (fun o => Z (b o) o) P
  eq : ∀ b c : Ω → ℝ≥0, ∀ hc : IsST 𝓕 c, IsST 𝓕 b → (∀ o, c o ≤ b o) → (∀ o, b o ≤ a o) →
    ∀ S, MeasurableSet[IsStoppingTime.measurableSpace hc] S →
      ∫ o in S, Z (b o) o ∂P = ∫ o in S, Z (c o) o ∂P

theorem Opt.mono (h : Opt P 𝓕 Z a) (hle : ∀ o, b o ≤ a o) : Opt P 𝓕 Z b :=
  ⟨fun d hd hdb => h.int d hd fun o => (hdb o).trans (hle o),
    fun d c hc hd hcd hdb => h.eq d c hc hd hcd fun o => (hdb o).trans (hle o)⟩

/-- The identity for two times stopped at `d`. -/
theorem Opt.eq_min {d : Ω → ℝ≥0} (h : Opt P 𝓕 Z d) (hd : IsST 𝓕 d) (hc : IsST 𝓕 c)
    (hb : IsST 𝓕 b) (hcb : ∀ o, c o ≤ b o) {S : Set Ω}
    (hS : MeasurableSet[IsStoppingTime.measurableSpace hc] S) :
    ∫ o in S, Z (Min.min (b o) (d o)) o ∂P = ∫ o in S, Z (Min.min (c o) (d o)) o ∂P := by
  have hbd : Integrable (fun o => Z (Min.min (b o) (d o)) o) P :=
    h.int _ (hb.min hd) fun o => min_le_right _ _
  have hcd : Integrable (fun o => Z (Min.min (c o) (d o)) o) P :=
    h.int _ (hc.min hd) fun o => min_le_right _ _
  set T : Set Ω := S ∩ {o | c o ≤ d o} with hT
  have hTm : MeasurableSet[IsStoppingTime.measurableSpace (hc.min hd)] T :=
    hc.measurableSet_inter_le hd hS
  have h1 := h.eq (fun o => Min.min (b o) (d o)) (fun o => Min.min (c o) (d o)) (hc.min hd)
    (hb.min hd) (fun o => min_le_min_right _ (hcb o)) (fun o => min_le_right _ _) T hTm
  have hSm : MeasurableSet S := IsStoppingTime.measurableSpace_le hc _ hS
  have hle : MeasurableSet {o | c o ≤ d o} := by
    have hm : ∀ r : Ω → ℝ≥0, IsST 𝓕 r → Measurable r := fun r hr => by
      have h1 : Measurable fun o => (r o : WithTop ℝ≥0) :=
        hr.measurable.mono (IsStoppingTime.measurableSpace_le hr) le_rfl
      exact (WithTop.measurable_untopD (0 : ℝ≥0)).comp h1
    exact measurableSet_le (hm c hc) (hm d hd)
  have hTm' : MeasurableSet T := hSm.inter hle
  have hrest : ∫ o in S \ T, Z (Min.min (b o) (d o)) o ∂P =
      ∫ o in S \ T, Z (Min.min (c o) (d o)) o ∂P := by
    refine setIntegral_congr_fun (hSm.diff hTm') fun o ho => ?_
    have hdc : d o < c o := not_le.1 fun hh => ho.2 ⟨ho.1, hh⟩
    simp only [min_eq_right hdc.le, min_eq_right (hdc.le.trans (hcb o))]
  have hTS : S ∩ T = T := inter_eq_right.2 inter_subset_left
  rw [← integral_inter_add_sdiff (s := S) hTm' hbd.integrableOn,
    ← integral_inter_add_sdiff (s := S) hTm' hcd.integrableOn, hTS, h1, hrest]

/-- **The identity passes to the maximum of two stopping times.** -/
theorem Opt.max (h1 : Opt P 𝓕 Z a₁) (h2 : Opt P 𝓕 Z a₂) (ha₁ : IsST 𝓕 a₁) (ha₂ : IsST 𝓕 a₂) :
    Opt P 𝓕 Z fun o => Max.max (a₁ o) (a₂ o) := by
  have h12 : Opt P 𝓕 Z fun o => Min.min (a₁ o) (a₂ o) := h1.mono fun o => min_le_left _ _
  have split : ∀ r : Ω → ℝ≥0, (∀ o, r o ≤ Max.max (a₁ o) (a₂ o)) → (fun o => Z (r o) o) =
      fun o => Z (Min.min (r o) (a₁ o)) o + Z (Min.min (r o) (a₂ o)) o -
        Z (Min.min (r o) (Min.min (a₁ o) (a₂ o))) o := by
    intro r hr
    funext o
    rcases le_total (a₁ o) (a₂ o) with h | h
    · have hr2 : r o ≤ a₂ o := by simpa [max_eq_right h] using hr o
      rw [min_eq_left h, min_eq_left hr2]
      abel
    · have hr1 : r o ≤ a₁ o := by simpa [max_eq_left h] using hr o
      rw [min_eq_right h, min_eq_left hr1]
      abel
  have hint : ∀ r : Ω → ℝ≥0, IsST 𝓕 r →
      Integrable (fun o => Z (Min.min (r o) (a₁ o)) o) P ∧
      Integrable (fun o => Z (Min.min (r o) (a₂ o)) o) P ∧
      Integrable (fun o => Z (Min.min (r o) (Min.min (a₁ o) (a₂ o))) o) P := fun r hr =>
    ⟨h1.int _ (hr.min ha₁) fun o => min_le_right _ _,
      h2.int _ (hr.min ha₂) fun o => min_le_right _ _,
      h12.int _ (hr.min (ha₁.min ha₂)) fun o => min_le_right _ _⟩
  refine ⟨fun r hr hra => ?_, fun b c hc hb hcb hba S hS => ?_⟩
  · rw [split r hra]
    exact ((hint r hr).1.add (hint r hr).2.1).sub (hint r hr).2.2
  · have hca : ∀ o, c o ≤ Max.max (a₁ o) (a₂ o) := fun o => (hcb o).trans (hba o)
    have expand : ∀ r : Ω → ℝ≥0, IsST 𝓕 r → (∀ o, r o ≤ Max.max (a₁ o) (a₂ o)) →
        ∫ o in S, Z (r o) o ∂P =
          (∫ o in S, Z (Min.min (r o) (a₁ o)) o ∂P) +
            (∫ o in S, Z (Min.min (r o) (a₂ o)) o ∂P) -
              ∫ o in S, Z (Min.min (r o) (Min.min (a₁ o) (a₂ o))) o ∂P := by
      intro r hr hra
      obtain ⟨i1, i2, i3⟩ := hint r hr
      have hadd : Integrable (fun o => Z (Min.min (r o) (a₁ o)) o + Z (Min.min (r o) (a₂ o)) o) P :=
        i1.add i2
      rw [split r hra, integral_sub hadd.integrableOn i3.integrableOn,
        integral_add i1.integrableOn i2.integrableOn]
    rw [expand b hb hba, expand c (hc) hca, h1.eq_min ha₁ hc hb hcb hS,
      h2.eq_min ha₂ hc hb hcb hS, h12.eq_min (ha₁.min ha₂) hc hb hcb hS]

/-- The integral identity against a bounded function known at the earlier time. -/
theorem Opt.integral_smul [CompleteSpace E] [IsFiniteMeasure P] (h : Opt P 𝓕 Z a) (hc : IsST 𝓕 c)
    (hb : IsST 𝓕 b) (hcb : ∀ o, c o ≤ b o) (hba : ∀ o, b o ≤ a o) {g : Ω → ℝ}
    (hg : StronglyMeasurable[IsStoppingTime.measurableSpace hc] g) {C : ℝ} (hC : ∀ o, ‖g o‖ ≤ C) :
    ∫ o, g o • Z (b o) o ∂P = ∫ o, g o • Z (c o) o ∂P := by
  have hm : IsStoppingTime.measurableSpace hc ≤ mΩ := IsStoppingTime.measurableSpace_le hc
  have hib : Integrable (fun o => Z (b o) o) P := h.int b hb hba
  have hic : Integrable (fun o => Z (c o) o) P := h.int c hc fun o => (hcb o).trans (hba o)
  set f : Ω → E := fun o => Z (b o) o - Z (c o) o with hf
  have hif : Integrable f P := hib.sub hic
  have h0 : (0 : Ω → E) =ᵐ[P] P[f | IsStoppingTime.measurableSpace hc] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hif
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) (fun S hS _ => ?_)
      aestronglyMeasurable_zero
    have hi1 : ∫ o in S, f o ∂P = ∫ o in S, Z (b o) o ∂P - ∫ o in S, Z (c o) o ∂P :=
      integral_sub hib.integrableOn hic.integrableOn
    rw [hi1, h.eq b c hc hb hcb hba S hS, sub_self]
    simp
  have hgm : AEStronglyMeasurable g P := (hg.mono hm).aestronglyMeasurable
  have higf : Integrable (fun o => g o • f o) P := hif.bdd_smul C hgm (.of_forall hC)
  have hpull := condExp_smul_of_aestronglyMeasurable_left (μ := P)
    (m := IsStoppingTime.measurableSpace hc) (f := g) (g := f) hg.aestronglyMeasurable higf hif
  have hz : ∫ o, g o • f o ∂P = 0 := by
    have h1 : ∫ o, (P[g • f | IsStoppingTime.measurableSpace hc]) o ∂P = ∫ o, (g • f) o ∂P :=
      integral_condExp hm
    have h2 : (P[g • f | IsStoppingTime.measurableSpace hc]) =ᵐ[P] 0 := by
      filter_upwards [hpull, h0] with o h3 h4
      rw [h3]
      show g o • (P[f | IsStoppingTime.measurableSpace hc]) o = 0
      rw [← h4]
      exact smul_zero _
    rw [integral_congr_ae h2] at h1
    simpa using h1.symm
  have i1 : Integrable (fun o => g o • Z (b o) o) P := hib.bdd_smul C hgm (.of_forall hC)
  have i2 : Integrable (fun o => g o • Z (c o) o) P := hic.bdd_smul C hgm (.of_forall hC)
  have e : (fun o => g o • f o) = fun o => g o • Z (b o) o - g o • Z (c o) o := by
    funext o; simp [hf, smul_sub]
  rw [e, integral_sub i1 i2] at hz
  exact sub_eq_zero.1 hz

end IGBlueprint.PrintedIV.R4A
