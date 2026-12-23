import IGBlueprint.Lib.N32_3FinSpC
import IGBlueprint.Lib.N48_2FinPul

/-!
# Node 48.2: the field on one part given the field everywhere off this part

`side_law`: let the field `H` be Gaussian with the mean `M` on the open set `O`, given the record `Z`, and let the open set `B` be a union of
components of `O`. Given the record and the field on a window `A` which does not meet `B`, the field on `B` is Gaussian with the mean
`M`. The window `A` may contain a part of the complement of `O`. This is `N32_3Fin.HalfStep` without the condition that `A` is in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker)

/-- The window `A` does not meet `B`, and `B` and a part of `A` are the two parts of `O`. -/
def Sides (O A B : Window) : Prop := Disjoint (points A) (points B) ∧ ∃ C, Parts O C B ∧ C ≤ A

theorem sides_cls {O B : Window} (h : B ≤ O) (hcl : ∀ p ∈ points O, p ∈ closure (points B) → p ∈ points B) : Sides O (cls B) B := by
  refine ⟨?_, O ⊓ cls B, ?_, inf_le_right⟩
  · rw [points_cls]; exact disjoint_left.2 fun p hp hp' => hp (subset_closure hp')
  · have := parts_cls hcl
    rwa [inf_eq_right.2 h] at this

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H M : Ω → PlaneField} {O A B : Ω → Window}

/-- **One test on each side.** -/
theorem side_two (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) {φ ψ : PlaneTest}
    (hB : AEStronglyMeasurable[G] (fun x => greenCov (points (B x)) φ φ) P) {w : Ω → ℂ} (hw : Wgt P G w)
    (hφ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (φ : ℂ → ℝ) ⊆ points (B x))
    (hψ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (ψ : ℂ → ℝ) ⊆ points (A x)) :
    ∫ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * cis (H x ψ) ∂P = 0 := by
  have hMφ := mean_aesm hM φ
  have w1 : Wgt P G fun x => w x * cis (-(M x φ)) := hw.mul (Wgt.char hMφ.neg)
  have w2 : Wgt P G fun x => w x * ev (greenCov (points (B x)) φ φ) := hw.mul (Wgt.var hB)
  have h1 := green_int hG hH hM hO w1 (ψ + φ)
  have h2 := green_int hG hH hM hO w2 ψ
  have e : ∀ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * cis (H x ψ) =
      w x * cis (-(M x φ)) * cis (H x (ψ + φ)) - w x * ev (greenCov (points (B x)) φ φ) * cis (H x ψ) := fun x => by
    have : (H x - M x) φ = -(M x φ) + H x φ := by show H x φ - M x φ = _; ring
    rw [this, cis_add, map_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((w1.mono hG).int_mul (wgt_field hH _).int) ((w2.mono hG).int_mul (wgt_field hH _).int), h1, h2,
    sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [hO, hP, hφ, hψ] with x a1 a2 a3 a4
  by_cases h0 : w x = 0
  · rw [h0]; ring
  obtain ⟨c1, C, c2, c3⟩ := a2
  obtain ⟨b1, b2⟩ := adm_parts a1 c2
  rw [gc_sum a1 c2 (off_of_supp (a4 h0) c1) (off_of_supp (a3 h0) c2.2.symm), ev_add (gc_nonneg a1 _) (gc_nonneg b2 _),
    map_add, cis_add]
  linear_combination (w x * cis (M x ψ) * ev (greenCov (points (O x)) ψ ψ) * ev (greenCov (points (B x)) φ φ)) *
    cis_neg_mul (M x φ)

/-- **All readings on the side `A`.** -/
theorem side_many (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) {φ : PlaneTest}
    (hB : AEStronglyMeasurable[G] (fun x => greenCov (points (B x)) φ φ) P)
    (hA : ∀ i : PlaneTest, Known P G {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}) (a : PlaneTest → ℝ) (J : Finset PlaneTest) :
    ∀ (w : Ω → ℂ) (ψ : PlaneTest), Wgt P G w → (∀ᵐ x ∂P, w x ≠ 0 → tsupport (φ : ℂ → ℝ) ⊆ points (B x)) →
      (∀ᵐ x ∂P, w x ≠ 0 → tsupport (ψ : ℂ → ℝ) ⊆ points (A x)) →
        ∫ x, w x * (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) *
          (cis (H x ψ) * cis (∑ i ∈ J, a i * rd A H x i)) ∂P = 0 := by
  induction J using Finset.induction_on with
  | empty =>
    intro w ψ hw hφ hψ
    rw [← side_two hG hH hM hO hP hB hw hφ hψ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ψ hw hφ hψ
    let S := {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}
    have hS := Wgt.event (hA i)
    have hSc := Wgt.event (known_compl (hA i))
    have h1 := ih (fun x => w x * wt S x) (ψ + a i • i) (hw.mul hS) (hφ.mono fun x hx h => hx (left_ne_zero_of_mul h)) (by
      filter_upwards [hψ] with x hx h
      have hxS : x ∈ S := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      refine (tsupport_add (f := (ψ : ℂ → ℝ)) (g := ((a i • i : PlaneTest) : ℂ → ℝ))).trans (union_subset (hx (left_ne_zero_of_mul h)) ?_)
      exact (tsupport_smul_subset_right (fun _ => a i) (i : ℂ → ℝ)).trans hxS)
    have h2 := ih (fun x => w x * wt Sᶜ x) ψ (hw.mul hSc) (hφ.mono fun x hx h => hx (left_ne_zero_of_mul h))
      (hψ.mono fun x hx h => hx (left_ne_zero_of_mul h))
    have hD : Integrable (fun x => cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) P := by
      refine Integrable.sub ?_ ((Wgt.var hB).mono hG).int
      exact (Wgt.char (G := mΩ) (((pair_aem hH φ).sub (pair_aem hM.1 φ)).aestronglyMeasurable)).int
    have hr : Wgt P mΩ fun x => cis (∑ i ∈ J, a i * rd A H x i) := by
      refine Wgt.char (AEMeasurable.aestronglyMeasurable ?_)
      exact Finset.aemeasurable_fun_sum _ fun i _ => (rd_aem hG hH (hA i)).const_mul _
    have int : ∀ (v : Ω → ℂ) (χ : PlaneTest), Wgt P G v → Integrable (fun x => v x *
        (cis ((H x - M x) φ) - ev (greenCov (points (B x)) φ φ)) * (cis (H x χ) * cis (∑ i ∈ J, a i * rd A H x i))) P :=
      fun v χ hv => by
        refine (((hv.mono hG).mul ((wgt_field hH χ).mul hr)).int_mul hD).congr (ae_of_all _ fun x => ?_)
        show v x * (_ * _) * _ = v x * _ * (_ * _)
        ring
    have h3 := congrArg₂ (· + ·) h1 h2
    simp only [add_zero] at h3
    rw [← integral_add (int _ _ (hw.mul hS)) (int _ _ (hw.mul hSc))] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = _ + _
    simp only [Finset.sum_insert hi]
    by_cases hx : x ∈ S
    · have e : rd A H x i = H x i := ite_eq_left hx
      rw [wt_mem hx, wt_not (fun h : x ∈ Sᶜ => h hx), e, cis_add, map_add, map_smul, cis_add, smul_eq_mul]
      ring
    · have e : rd A H x i = 0 := ite_eq_right hx
      rw [wt_not hx, wt_mem (show x ∈ Sᶜ from hx), e, cis_add]
      simp [cis]

/-- **The law of the field on the other side.** -/
theorem side_law {X : Type} [MeasurableSpace X] {Z : Ω → X} (hH : AEMeasurable H P) (hA : Recovers P Z A) (hB : Recovers P Z B)
    (hK : Ker P Z H M O) (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) (φ : PlaneTest) :
    ∀ᵐ x ∂P, tsupport φ ⊆ points (B x) →
      condExp (readSigma P (Seen Z A H)) P (fun y => cis ((H y - M y) φ)) x = charGaussian 0 (greenCov (points (B x)) φ φ) := by
  have hZ := hA.1
  have hG := sig_le (P := P) Z
  let S := {x | tsupport (φ : ℂ → ℝ) ⊆ points (B x)}
  have hS : Wgt P (readSigma P Z) (wt S) := Wgt.event (known_win hB φ)
  let f : Ω → ℂ := fun x => cis ((H x - M x) φ)
  let g : Ω → ℂ := fun x => ev (greenCov (points (B x)) φ φ)
  have hf : Integrable f P :=
    (Wgt.char (G := inferInstance) (((pair_aem hH φ).sub (pair_aem hK.law.1 φ)).aestronglyMeasurable)).int
  have hg : Wgt P (readSigma P Z) g := Wgt.var (aesm_gc hB φ)
  have hZG := sig_mono (seen_fst hA hH)
  have h1 : P[fun x => wt S x * (f x - g x) | readSigma P (Seen Z A H)] =ᵐ[P] 0 := by
    refine zero_seen hA hH ((hS.mono hG).int_mul (hf.sub (hg.mono hG).int)) fun C hC J a => ?_
    rw [← side_many hG hH hK.law hK.adm hP (φ := φ) (aesm_gc hB φ) (known_win hA) a J
      (fun x => wt (Z ⁻¹' C) x * wt S x) 0 ((Wgt.event (known_fun hZ hC)).mul hS) ?_ ?_]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show _ = _ * (f x - g x) * _
      simp only [map_zero]
      rw [show cis 0 = 1 by simp [cis]]
      ring
    · refine ae_of_all _ fun x h => ?_
      by_contra h'
      exact right_ne_zero_of_mul h (wt_not h')
    · refine ae_of_all _ fun x _ => ?_
      rw [show ((0 : PlaneTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := readSigma P (Seen Z A H))
    (ContinuousLinearMap.mul ℝ ℂ) (hS.mono hZG).1 ((hS.mono hG).int_mul (hf.sub (hg.mono hG).int)) (hf.sub (hg.mono hG).int)
  have h3 := condExp_sub hf (hg.mono hG).int (readSigma P (Seen Z A H))
  have h4 := condExp_of_aestronglyMeasurable' (sig_le (P := P) (Seen Z A H)) (hg.mono hZG).1 (hg.mono hG).int
  filter_upwards [h1, h2, h3, h4, hK.adm, hP] with x a1 a2 a3 a4 a5 a6 hx
  have b1 : wt S x * (P[f - g | readSigma P (Seen Z A H)]) x = 0 := a2.symm.trans a1
  rw [wt_mem (show x ∈ S from hx), one_mul, a3, Pi.sub_apply, a4, sub_eq_zero] at b1
  refine b1.trans ?_
  show ev _ = _
  rw [char_ev _ (gc_nonneg (let ⟨_, _, c2, _⟩ := a6; (adm_parts a5 c2).2) φ), show cis 0 = 1 by simp [cis], one_mul]

end IGBlueprint.Lib.N48_2Fin
