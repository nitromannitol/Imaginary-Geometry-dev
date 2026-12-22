import IGBlueprint.Lib.N34_5FinPrjTst

/-!
# Node 34.5, the projection test in the plane: conditional law

`proj_seen`: given a record `Z`, let the field be Gaussian on the open set `O` with a mean which is harmonic there. On an event known
from `Z` let `W` be a part of `O` which is disjoint from the window `A`; both are read from `Z`. Then the coefficients of orthonormal
tests in `W` are standard Gaussian given `Z`, the remainder and the field on `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric N32_3FinSp
open IGBlueprint.Lib.N32_3Fin (Seen Ker)

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → X} {H M : Ω → PlaneField} {O A W : Ω → Window} {S : Set Ω} {n : ℕ} {v : Fin n → PlaneTest}

/-- The standing hypotheses. -/
structure Hyp (P : Measure Ω) (Z : Ω → X) (H M : Ω → PlaneField) (O A W : Ω → Window) (S : Set Ω) : Prop where
  meas : AEMeasurable H P
  ker : Ker P Z H M O
  harm : ∀ᵐ x ∂P, HarmonicDist (M x) (points (O x))
  known : Known P (readSigma P Z) S
  readA : Recovers P Z A
  readW : Recovers P Z W
  geo : ∀ᵐ x ∂P, x ∈ S → points (W x) ⊆ points (O x) ∧ Disjoint (points (A x)) (points (W x))

/-- One test which is orthogonal to `v`. -/
theorem one_test (h : Hyp P Z H M O A W S) (hv : OrthonormalTests v) (u : Fin n → ℝ) {w : Ω → ℂ}
    (hw : Wgt P (readSigma P Z) w) (h1 : ∀ᵐ x ∂P, w x ≠ 0 → x ∈ S ∧ ∀ i, tsupport (v i : ℂ → ℝ) ⊆ points (W x)) {ψ : PlaneTest}
    (h2 : ∀ᵐ x ∂P, w x ≠ 0 → ∀ i, ∫ z, v i z * ψ z = 0) :
    ∫ x, w x * (cis (H x (dirTest (cmb v u))) - ev (∑ i, u i ^ 2)) * cis (H x ψ) ∂P = 0 := by
  have hG := sig_le (P := P) Z
  have w2 : Wgt P (readSigma P Z) fun x => w x * ev (∑ i, u i ^ 2) :=
    hw.mul (⟨aestronglyMeasurable_const, fun _ => norm_ev _⟩ : Wgt P (readSigma P Z) fun _ => ev (∑ i, u i ^ 2))
  have e : ∀ x, w x * (cis (H x (dirTest (cmb v u))) - ev (∑ i, u i ^ 2)) * cis (H x ψ) =
      w x * cis (H x (ψ + dirTest (cmb v u))) - w x * ev (∑ i, u i ^ 2) * cis (H x ψ) := fun x => by
    rw [map_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((hw.mono hG).int_mul (wgt_field h.meas _).int) ((w2.mono hG).int_mul (wgt_field h.meas _).int),
    green_int hG h.meas h.ker.law h.ker.adm hw, green_int hG h.meas h.ker.law h.ker.adm w2, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [h.ker.adm, h.harm, h.geo, h1, h2] with x a1 a2 a3 a4 a5
  by_cases h0 : w x = 0
  · rw [h0]; ring
  have hs := (tsupport_cmb v u (a4 h0).2).trans (a3 (a4 h0).1).1
  have b1 : ∫ z, cmb v u z * ψ z = 0 := by
    rw [int_cmb]; exact Finset.sum_eq_zero fun i _ => by rw [a5 h0 i, mul_zero]
  rw [cov_quad a1 hs, b1, cmb_sq v hv, map_add, harmonic_dir (O x).isOpen a2 hs, mul_zero, add_zero, add_zero,
    ev_add (gc_nonneg a1 _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  ring

/-- All readings on the window `A`. -/
theorem many_tests (h : Hyp P Z H M O A W S) (hv : OrthonormalTests v) (u : Fin n → ℝ) (a : PlaneTest → ℝ) (J : Finset PlaneTest) :
    ∀ (w : Ω → ℂ) (ψ : PlaneTest), Wgt P (readSigma P Z) w →
      (∀ᵐ x ∂P, w x ≠ 0 → x ∈ S ∧ ∀ i, tsupport (v i : ℂ → ℝ) ⊆ points (W x)) →
      (∀ᵐ x ∂P, w x ≠ 0 → ∀ i, ∫ z, v i z * ψ z = 0) →
      ∫ x, w x * (cis (H x (dirTest (cmb v u))) - ev (∑ i, u i ^ 2)) *
        (cis (H x ψ) * cis (∑ i ∈ J, a i * rd A H x i)) ∂P = 0 := by
  have hG := sig_le (P := P) Z
  have hA := known_win h.readA
  induction J using Finset.induction_on with
  | empty =>
    intro w ψ hw h1 h2
    rw [← one_test h hv u hw h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ψ hw h1 h2
    let E := {x | tsupport (i : ℂ → ℝ) ⊆ points (A x)}
    have hS := Wgt.event (hA i)
    have hSc := Wgt.event (known_compl (hA i))
    have c1 := ih (fun x => w x * wt E x) (ψ + a i • i) (hw.mul hS) (h1.mono fun x hx h => hx (left_ne_zero_of_mul h)) (by
      filter_upwards [h1, h2, h.geo] with x a1 a2 a3 h j
      have b0 := left_ne_zero_of_mul h
      have hxS : x ∈ E := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      have b1 : ∫ z, v j z * i z = 0 := by
        rw [← integral_zero ℂ ℝ]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ tsupport (v j : ℂ → ℝ)
        · have b2 : z ∉ tsupport (i : ℂ → ℝ) := fun hz' =>
            (a3 (a1 b0).1).2.le_bot ⟨hxS hz', (a1 b0).2 j hz⟩
          show v j z * i z = 0
          rw [image_eq_zero_of_notMem_tsupport b2, mul_zero]
        · show v j z * i z = 0
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      rw [← reg_test, map_add, map_smul, reg_test, reg_test, a2 b0 j, b1, smul_zero, add_zero])
    have c2 := ih (fun x => w x * wt Eᶜ x) ψ (hw.mul hSc) (h1.mono fun x hx h => hx (left_ne_zero_of_mul h))
      (h2.mono fun x hx h => hx (left_ne_zero_of_mul h))
    have hD : Integrable (fun x => cis (H x (dirTest (cmb v u))) - ev (∑ i, u i ^ 2)) P :=
      (wgt_field h.meas _).int.sub (integrable_const _)
    have hr : Wgt P mΩ fun x => cis (∑ i ∈ J, a i * rd A H x i) := by
      refine Wgt.char (AEMeasurable.aestronglyMeasurable ?_)
      exact Finset.aemeasurable_fun_sum _ fun i _ => (rd_aem hG h.meas (hA i)).const_mul _
    have int : ∀ (y : Ω → ℂ) (χ : PlaneTest), Wgt P (readSigma P Z) y → Integrable (fun x => y x *
        (cis (H x (dirTest (cmb v u))) - ev (∑ i, u i ^ 2)) * (cis (H x χ) * cis (∑ i ∈ J, a i * rd A H x i))) P :=
      fun y χ hy => by
        refine (((hy.mono hG).mul ((wgt_field h.meas χ).mul hr)).int_mul hD).congr (ae_of_all _ fun x => ?_)
        show y x * (_ * _) * _ = y x * _ * (_ * _)
        ring
    have h3 := congrArg₂ (· + ·) c1 c2
    simp only [add_zero] at h3
    rw [← integral_add (int _ _ (hw.mul hS)) (int _ _ (hw.mul hSc))] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = _ + _
    simp only [Finset.sum_insert hi]
    by_cases hx : x ∈ E
    · have e : rd A H x i = H x i := ite_eq_left hx
      rw [wt_mem hx, wt_not (fun h : x ∈ Eᶜ => h hx), e, cis_add, map_add, map_smul, cis_add, smul_eq_mul]
      ring
    · have e : rd A H x i = 0 := ite_eq_right hx
      rw [wt_not hx, wt_mem (show x ∈ Eᶜ from hx), e, cis_add]
      simp [cis]

theorem rem_meas {α : Type} [MeasurableSpace α] {z : α → X} {k : α → PlaneField}
    (h : Measurable fun x => (z x, fun χ : PlaneTest => remainder v 0 (k x) χ)) : Measurable fun x => (z x, remainder v 0 (k x)) :=
  (measurable_fst.comp h).prodMk (measurable_distOn_iff.2 fun χ => (measurable_pi_apply χ).comp (measurable_snd.comp h))

/-- The record with the remainder. -/
def Zr (v : Fin n → PlaneTest) (Z : Ω → X) (H : Ω → PlaneField) (x : Ω) : X × PlaneField := (Z x, remainder v 0 (H x))

omit [IsProbabilityMeasure P] in
theorem Zr_aem (h : Hyp P Z H M O A W S) : AEMeasurable (Zr v Z H) P :=
  h.readA.1.prodMk ((N4_1.measurable_remainder v 0).comp_aemeasurable h.meas)

omit [IsProbabilityMeasure P] in
theorem Zr_rec (h : Hyp P Z H M O A W S) {Y : Type} [MeasurableSpace Y] {f : Ω → Y} (hf : Recovers P Z f) :
    Recovers P (Zr v Z H) f := by
  obtain ⟨-, g, hg, h1⟩ := hf
  exact ⟨Zr_aem h, fun x => g x.1, hg.comp measurable_fst, h1⟩

/-- **The coefficients given the record, the remainder and the field on the window.** -/
theorem proj_seen (h : Hyp P Z H M O A W S) (hv : OrthonormalTests v) (u : Fin n → ℝ) :
    ∀ᵐ x ∂P, x ∈ S → (∀ i, tsupport (v i : ℂ → ℝ) ⊆ points (W x)) →
      (P[fun y => cis (∑ i, u i * coefficients v 0 (H y) i) | readSigma P (Seen (Zr v Z H) A H)]) x =
        charGaussian 0 (∑ i, u i ^ 2) := by
  have hZ := h.readA.1
  have hG := sig_le (P := P) Z
  let E := S ∩ ⋂ i, {x | tsupport (v i : ℂ → ℝ) ⊆ points (W x)}
  have hE : Known P (readSigma P Z) E := by
    have h1 : ∀ i, Known P (readSigma P Z) {x | tsupport (v i : ℂ → ℝ) ⊆ points (W x)} := fun i => known_win h.readW (v i)
    obtain ⟨C, hC, h2⟩ := h.known
    choose D hD h3 using h1
    refine ⟨C ∩ ⋂ i, D i, hC.inter (@MeasurableSet.iInter _ _ (readSigma P Z) _ _ hD), ?_⟩
    filter_upwards [h2, ae_all_iff.2 h3] with x a1 a2
    exact and_congr a1 (by rw [mem_iInter, mem_iInter]; exact forall_congr' a2)
  have hS : Wgt P (readSigma P Z) (wt E) := Wgt.event hE
  let c := ev (∑ i, u i ^ 2)
  let f : Ω → ℂ := fun x => cis (H x (dirTest (cmb v u)))
  have hf : Integrable f P := (wgt_field h.meas _).int
  have hA' := Zr_rec (v := v) h h.readA
  have hZG := (sig_mono (Zr_rec (v := v) h (⟨hZ, id, measurable_id, ae_of_all _ fun _ => rfl⟩ : Recovers P Z Z))).trans
    (sig_mono (seen_fst hA' h.meas))
  have hq : Integrable (fun x => wt E x * (f x - c)) P := (hS.mono hG).int_mul (hf.sub (integrable_const _))
  have h1 : P[fun x => wt E x * (f x - c) | readSigma P (Seen (Zr v Z H) A H)] =ᵐ[P] 0 := by
    refine zero_seen hA' h.meas hq fun B hB J a => ?_
    -- a function with the same integrals, for the events of the pair
    have hr : Wgt P mΩ fun x => cis (∑ i ∈ J, a i * rd A H x i) :=
      Wgt.char (Finset.aemeasurable_fun_sum _ fun i _ => (rd_aem hG h.meas (known_win h.readA i)).const_mul _).aestronglyMeasurable
    let q' : Ω → ℂ := fun x => cis (∑ i ∈ J, a i * rd A H x i) * (wt E x * (f x - c))
    have hq' : Integrable q' P := hr.int_mul hq
    let Z' := hZ.mk Z
    let H' := h.meas.mk H
    have hZ' : Measurable Z' := hZ.measurable_mk
    have hH' : Measurable H' := h.meas.measurable_mk
    let R : Ω → PlaneTest → ℝ := fun x χ => remainder v 0 (H' x) χ
    have hR : Measurable R := measurable_pi_iff.2 fun χ =>
      (measurable_distOn_apply χ).comp ((N4_1.measurable_remainder v 0).comp hH')
    have key : ∀ D, MeasurableSet[observed fun x => (Z' x, R x)] D → ∫ x in D, q' x ∂P = 0 := fun D hD => by
      refine zeroC hZ' hR (fun (p : Finset PlaneTest × (PlaneTest → ℝ)) w => cis (∑ i ∈ p.1, p.2 i * w i)) (fun p => ?_)
        (fun p w => (norm_cis _).le) (fun p => ⟨(p.1, fun i => -p.2 i), fun w => ?_⟩) (fun μ ν _ _ h => law_reads h) hq'
        (fun B hB p => ?_) hD
      · exact measurable_cis.comp (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
      · simp only [neg_mul, Finset.sum_neg_distrib]
        unfold cis
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1; push_cast; ring
      · let χ : PlaneTest := ∑ i ∈ p.1, p.2 i • i
        rw [← many_tests h hv u a J (fun x => wt (Z ⁻¹' B) x * wt E x) (p0 v χ) ((Wgt.event (known_fun hZ hB)).mul hS)
          (ae_of_all _ fun x hx => ?_) (ae_of_all _ fun x _ => p0_orth v hv χ)]
        · refine integral_congr_ae ?_
          filter_upwards [hZ.ae_eq_mk, h.meas.ae_eq_mk] with x b1 b2
          have b3 : ∑ i ∈ p.1, p.2 i * R x i = H x (p0 v χ) := by
            rw [T_p0, map_sum, b2]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
          have b4 : wt (Z' ⁻¹' B) x = wt (Z ⁻¹' B) x := by
            show wt B (Z' x) = wt B (Z x)
            rw [b1]
          show wt (Z' ⁻¹' B) x * q' x * cis (∑ i ∈ p.1, p.2 i * R x i) = _
          rw [b3, b4]
          show _ * (_ * (_ * (f x - c))) * _ = _ * _ * (f x - c) * (_ * _)
          ring
        · have hx' : x ∈ E := by
            by_contra h'
            exact right_ne_zero_of_mul hx (wt_not h')
          exact ⟨hx'.1, mem_iInter.1 hx'.2⟩
    have hd : MeasurableSet[observed fun x => (Z' x, R x)] ((fun x => (Z' x, remainder v 0 (H' x))) ⁻¹' B) :=
      @rem_meas X _ n v Ω (observed fun x => (Z' x, R x)) Z' H' (comap_measurable _) B hB
    refine Eq.trans ?_ (key _ hd)
    have hm : MeasurableSet ((fun x => (Z' x, remainder v 0 (H' x))) ⁻¹' B) :=
      (hZ'.prodMk ((N4_1.measurable_remainder v 0).comp hH')) hB
    rw [← integral_indicator hm]
    refine integral_congr_ae ?_
    filter_upwards [hZ.ae_eq_mk, h.meas.ae_eq_mk] with x b1 b2
    have b3 : Zr v Z H x = (Z' x, remainder v 0 (H' x)) := by unfold Zr; rw [b1, b2]
    by_cases hx : Zr v Z H x ∈ B
    · rw [indicator_of_mem (show x ∈ _ from by show (Z' x, remainder v 0 (H' x)) ∈ B; rw [← b3]; exact hx), wt_mem (show x ∈ Zr v Z H ⁻¹' B from hx)]
      show _ = cis _ * _
      ring
    · rw [indicator_of_notMem (show x ∉ _ from by show ¬ (Z' x, remainder v 0 (H' x)) ∈ B; rw [← b3]; exact hx), wt_not (show x ∉ Zr v Z H ⁻¹' B from hx)]
      ring
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := readSigma P (Seen (Zr v Z H) A H))
    (ContinuousLinearMap.mul ℝ ℂ) (hS.mono hZG).1 hq (hf.sub (integrable_const c))
  have h3 := condExp_sub hf (integrable_const c) (readSigma P (Seen (Zr v Z H) A H))
  have h4 : P[fun _ : Ω => c | readSigma P (Seen (Zr v Z H) A H)] = fun _ => c :=
    condExp_const (sig_le (P := P) (Seen (Zr v Z H) A H)) c
  have h5 : (fun y => cis (∑ i, u i * coefficients v 0 (H y) i)) = f := funext fun y => by rw [← T_cmb]
  rw [h5]
  filter_upwards [h1, h2, h3] with x a1 a2 a3 hx hx'
  have b1 : wt E x * (P[f - (fun _ => c) | readSigma P (Seen (Zr v Z H) A H)]) x = 0 := a2.symm.trans a1
  rw [wt_mem (show x ∈ E from ⟨hx, mem_iInter.2 hx'⟩), one_mul, a3, Pi.sub_apply, h4, sub_eq_zero] at b1
  refine b1.trans ?_
  show ev _ = _
  rw [char_ev _ (Finset.sum_nonneg fun i _ => sq_nonneg _), show cis 0 = 1 by simp [cis], one_mul]

end IGBlueprint.Lib.N34_5FinPrj
