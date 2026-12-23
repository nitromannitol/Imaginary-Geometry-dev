import IGBlueprint.Lib.N48_2FinSid

/-!
# Node 48.2, step 14: tests which cross the boundary of the domain

Let the field `H` be Gaussian with the mean `M` on the open set `O`, given the record `Z`, and let `B` be a union of components of `O`. The window `A`
contains the other components and does not meet `B`. Let the test `χ` have its support in `B`; the test `ψ` is arbitrary.
`cross`: given the record and the field on `A`, the characters of `χ + ψ` and of `ψ` differ by a factor which depends on `M`, `B` and the tests only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker)

/-- The variance of a test. -/
abbrev qf (V : Window) (φ : PlaneTest) : ℝ := greenCov (points V) φ φ

/-- The difference of the two characters. -/
def Df (V : Window) (m T : PlaneField) (χ ψ : PlaneTest) : ℂ :=
  ev (qf V ψ) * cis (T (χ + ψ)) - cis (m χ) * ev (qf V (χ + ψ)) * cis (T ψ)

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H M : Ω → PlaneField} {O A B : Ω → Window}

/-- **One test on the side `A`.** -/
theorem cross_one (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) {χ ψ ξ : PlaneTest}
    (hB : ∀ φ : PlaneTest, AEStronglyMeasurable[G] (fun x => qf (B x) φ) P) {w : Ω → ℂ} (hw : Wgt P G w)
    (hχ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (χ : ℂ → ℝ) ⊆ points (B x))
    (hξ : ∀ᵐ x ∂P, w x ≠ 0 → tsupport (ξ : ℂ → ℝ) ⊆ points (A x)) :
    ∫ x, w x * Df (B x) (M x) (H x) χ ψ * cis (H x ξ) ∂P = 0 := by
  have w1 : Wgt P G fun x => w x * ev (qf (B x) ψ) := hw.mul (Wgt.var (hB ψ))
  have w2 : Wgt P G fun x => w x * (cis (M x χ) * ev (qf (B x) (χ + ψ))) := hw.mul ((Wgt.char (mean_aesm hM χ)).mul (Wgt.var (hB _)))
  have h1 := green_int hG hH hM hO w1 (χ + ψ + ξ)
  have h2 := green_int hG hH hM hO w2 (ψ + ξ)
  have e : ∀ x, w x * Df (B x) (M x) (H x) χ ψ * cis (H x ξ) =
      w x * ev (qf (B x) ψ) * cis (H x (χ + ψ + ξ)) - w x * (cis (M x χ) * ev (qf (B x) (χ + ψ))) * cis (H x (ψ + ξ)) := fun x => by
    unfold Df
    rw [map_add (H x) (χ + ψ) ξ, map_add (H x) ψ ξ, cis_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((w1.mono hG).int_mul (wgt_field hH _).int) ((w2.mono hG).int_mul (wgt_field hH _).int), h1, h2, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [hO, hP, hχ, hξ] with x a1 a2 a3 a4
  by_cases h0 : w x = 0
  · rw [h0]; ring
  obtain ⟨c1, C, c2, c3⟩ := a2
  obtain ⟨b1, b2⟩ := adm_parts a1 c2
  have z1 := off_of_supp (a3 h0) c2.2.symm
  have z2 := off_of_supp (a4 h0) c1
  have q1 : greenCov (points (O x)) (χ + ψ + ξ : PlaneTest) (χ + ψ + ξ : PlaneTest) = qf C (ψ + ξ) + qf (B x) (χ + ψ) := by
    rw [gc_split a1 c2, gc_loc b1 (σ := ψ + ξ) fun z hz => by show χ z + ψ z + ξ z = ψ z + ξ z; rw [z1 z hz, zero_add],
      gc_loc b2 (σ := χ + ψ) fun z hz => by show χ z + ψ z + ξ z = χ z + ψ z; rw [z2 z hz, add_zero]]
  have q2 : greenCov (points (O x)) (ψ + ξ : PlaneTest) (ψ + ξ : PlaneTest) = qf C (ψ + ξ) + qf (B x) ψ := by
    rw [gc_split a1 c2, gc_loc b2 (ρ := ψ + ξ) (σ := ψ) fun z hz => by show ψ z + ξ z = ψ z; rw [z2 z hz, add_zero]]
  rw [q1, q2, ev_add (gc_nonneg b1 _) (gc_nonneg b2 _), ev_add (gc_nonneg b1 _) (gc_nonneg b2 _), map_add (M x) (χ + ψ) ξ, map_add (M x) χ ψ,
    map_add (M x) ψ ξ, cis_add, cis_add, cis_add]
  ring

/-- **All readings on the side `A`.** -/
theorem cross_many (hG : G ≤ mΩ) (hH : AEMeasurable H P) (hM : GreenGiven P G H M fun x => points (O x))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) {χ ψ : PlaneTest}
    (hB : ∀ φ : PlaneTest, AEStronglyMeasurable[G] (fun x => qf (B x) φ) P)
    (hD : Integrable (fun x => Df (B x) (M x) (H x) χ ψ) P)
    (hA : ∀ i : PlaneTest, Known P G {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}) (a : PlaneTest → ℝ) (J : Finset PlaneTest) :
    ∀ (w : Ω → ℂ) (ξ : PlaneTest), Wgt P G w → (∀ᵐ x ∂P, w x ≠ 0 → tsupport (χ : ℂ → ℝ) ⊆ points (B x)) →
      (∀ᵐ x ∂P, w x ≠ 0 → tsupport (ξ : ℂ → ℝ) ⊆ points (A x)) →
        ∫ x, w x * Df (B x) (M x) (H x) χ ψ * (cis (H x ξ) * cis (∑ i ∈ J, a i * rd A H x i)) ∂P = 0 := by
  induction J using Finset.induction_on with
  | empty =>
    intro w ξ hw hχ hξ
    rw [← cross_one hG hH hM hO hP (ψ := ψ) hB hw hχ hξ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ξ hw hχ hξ
    let S := {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}
    have hS := Wgt.event (hA i)
    have hSc := Wgt.event (known_compl (hA i))
    have h1 := ih (fun x => w x * wt S x) (ξ + a i • i) (hw.mul hS) (hχ.mono fun x hx h => hx (left_ne_zero_of_mul h)) (by
      filter_upwards [hξ] with x hx h
      have hxS : x ∈ S := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      refine (tsupport_add (f := (ξ : ℂ → ℝ)) (g := ((a i • i : PlaneTest) : ℂ → ℝ))).trans (union_subset (hx (left_ne_zero_of_mul h)) ?_)
      exact (tsupport_smul_subset_right (fun _ => a i) (i : ℂ → ℝ)).trans hxS)
    have h2 := ih (fun x => w x * wt Sᶜ x) ξ (hw.mul hSc) (hχ.mono fun x hx h => hx (left_ne_zero_of_mul h))
      (hξ.mono fun x hx h => hx (left_ne_zero_of_mul h))
    have hr : Wgt P mΩ fun x => cis (∑ i ∈ J, a i * rd A H x i) := by
      refine Wgt.char (AEMeasurable.aestronglyMeasurable ?_)
      exact Finset.aemeasurable_fun_sum _ fun i _ => (rd_aem hG hH (hA i)).const_mul _
    have int : ∀ (v : Ω → ℂ) (φ : PlaneTest), Wgt P G v → Integrable (fun x => v x * Df (B x) (M x) (H x) χ ψ *
        (cis (H x φ) * cis (∑ i ∈ J, a i * rd A H x i))) P := fun v φ hv => by
      refine (((hv.mono hG).mul ((wgt_field hH φ).mul hr)).int_mul hD).congr (ae_of_all _ fun x => ?_)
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

variable {X : Type} [MeasurableSpace X] {Z : Ω → X}

/-- The difference is integrable. -/
theorem df_int (hH : AEMeasurable H P) (hB : Recovers P Z B) (hK : Ker P Z H M O) (χ ψ : PlaneTest) :
    Integrable (fun x => Df (B x) (M x) (H x) χ ψ) P := by
  have hG := sig_le (P := P) Z
  have w1 := (Wgt.var (aesm_gc hB ψ)).mono hG
  have w2 := ((Wgt.char (mean_aesm hK.law χ)).mul (Wgt.var (aesm_gc hB (χ + ψ)))).mono hG
  exact (w1.int_mul (wgt_field hH (χ + ψ)).int).sub (w2.int_mul (wgt_field hH ψ).int)

/-- **The characters of `χ + ψ` and of `ψ`**, given the record and the field on the side `A`. -/
theorem cross (hH : AEMeasurable H P) (hA : Recovers P Z A) (hB : Recovers P Z B) (hK : Ker P Z H M O)
    (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) (χ ψ : PlaneTest) :
    P[fun x => wt {x | tsupport (χ : ℂ → ℝ) ⊆ points (B x)} x * Df (B x) (M x) (H x) χ ψ | readSigma P (Seen Z A H)] =ᵐ[P] 0 := by
  have hZ := hA.1
  have hG := sig_le (P := P) Z
  have hS : Wgt P (readSigma P Z) (wt {x | tsupport (χ : ℂ → ℝ) ⊆ points (B x)}) := Wgt.event (known_win hB χ)
  have hD := df_int hH hB hK χ ψ
  refine zero_seen hA hH ((hS.mono hG).int_mul hD) fun C hC J a => ?_
  rw [← cross_many hG hH hK.law hK.adm hP (χ := χ) (ψ := ψ) (aesm_gc hB) hD (known_win hA) a J
    (fun x => wt (Z ⁻¹' C) x * wt {x | tsupport (χ : ℂ → ℝ) ⊆ points (B x)} x) 0 ((Wgt.event (known_fun hZ hC)).mul hS) ?_ ?_]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = _ * Df (B x) (M x) (H x) χ ψ * _
    simp only [map_zero]
    rw [show cis 0 = 1 by simp [cis]]
    ring
  · refine ae_of_all _ fun x h => ?_
    by_contra h'
    exact right_ne_zero_of_mul h (wt_not h')
  · refine ae_of_all _ fun x _ => ?_
    rw [show ((0 : PlaneTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]
    exact empty_subset _

/-- **The same on an event of the record and the field on `A`.** -/
theorem cross_ev (hH : AEMeasurable H P) (hA : Recovers P Z A) (hB : Recovers P Z B) (hK : Ker P Z H M O)
    (hP : ∀ᵐ x ∂P, Sides (O x) (A x) (B x)) (χ ψ : PlaneTest) {S : Set Ω} (hS : Known P (readSigma P (Seen Z A H)) S) :
    ∫ x in S, wt {x | tsupport (χ : ℂ → ℝ) ⊆ points (B x)} x * Df (B x) (M x) (H x) χ ψ ∂P = 0 := by
  obtain ⟨C, hC, h1⟩ := hS
  have hle := sig_le (P := P) (Seen Z A H)
  have hi := (((Wgt.event (known_win hB χ)).mono (sig_le Z)).int_mul (df_int hH hB hK χ ψ))
  rw [setIntegral_congr_set (h1.mono fun _ h => propext h), ← setIntegral_condExp hle hi hC]
  refine (setIntegral_congr_ae (g := fun _ => 0) (hle _ hC) ((cross hH hA hB hK hP χ ψ).mono fun x hx _ => hx)).trans ?_
  exact integral_zero _ _

end IGBlueprint.Lib.N48_2Fin.Prj
