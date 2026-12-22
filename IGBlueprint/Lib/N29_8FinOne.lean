import IGBlueprint.Lib.N29_8FinSmp

/-!
# Node 29.8: the field given the past of one ray

`one_res`: given the past up to `t` of the entrance law, the lift of the field which belongs to an aligned ray is
the mean of this ray plus a free field with zero boundary values. `Smp.one`: the same for the second ray of a
sample, in the frame of the first ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (Fst hist StopData dif nIdx nearTest idx)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

theorem mean_cont {e : PlaneRay} {t : ℝ} (hb : e.hasBanks p t) : ContinuousOn (e.mean p t) (e.outside t) := fun z hz =>
  (hb.1 z hz).1.continuousAt.continuousWithinAt

theorem isOpen_outside {e : PlaneRay} (hg : e.generated) (t : ℝ) : IsOpen (e.outside t) :=
  ((N24_3Fin.hull_trace (hg t) (le_refl t)).comp.isClosed).isOpen_compl

omit mΩ in
theorem aem_fld {U : Window} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → Fld U} {a : Ω → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) (ha : AEMeasurable a P) : AEMeasurable (fun x => shift (f x - g x) (a x)) P := by
  refine ⟨fun x => shift (hf.mk f x - hg.mk g x) (ha.mk a x), ?_, ?_⟩
  · refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [N25_2Pin.shift_apply]
    exact (((LQGMetric.measurable_distOn_apply φ).comp hf.measurable_mk).sub
      ((LQGMetric.measurable_distOn_apply φ).comp hg.measurable_mk)).add (ha.measurable_mk.mul_const _)
  · filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, ha.ae_eq_mk] with x h1 h2 h3
    rw [← h1, ← h2, ← h3]

/-- **The field given the past of one ray.** -/
theorem one_res (hp : p.good) (t : ℝ) : ∃ (R M : PlanePair p → PlaneField) (n : PlanePair p → ℤ), Measurable R ∧
    StopData (entrance p) (fun _ => t) M n ∧
    (∀ᵐ x ∂entrance p, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) →
      shift x.2.rep (m * p.r) - R x = shift (M x) ((i - n x) * p.r)) ∧
    GreenGiven (entrance p) (Fst (entrance p) fun _ => t) R (fun _ => 0) (fun x => x.1.outside t) ∧
    ∀ᵐ x ∂entrance p, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) →
      Represents (shift x.2.rep (m * p.r) - R x) (x.1.outside t) fun z => (x.1.addIndex i).mean p t z := by
  have hr := N21_3Fin.r_pos hp
  have hJ := (N24_5.Closed.isEntrance hp).2.1
  have hE : IsProbabilityMeasure (entrance p) := hJ.1
  obtain ⟨M, n, hS⟩ := N22_1Fin.exists_stopData hJ (τ := fun _ => t) (N25_1Fin.stop_const (ν := entrance p) t)
  obtain ⟨M₀, n₀, hS₀⟩ := N22_1Fin.exists_stopData hJ (τ := fun _ => (0 : ℝ)) (N25_1Fin.stop_const (ν := entrance p) 0)
  have hidx : ∀ᵐ x ∂entrance p, idx M₀ n₀ x = idx M n x := by
    rcases le_total 0 t with h0 | h0
    · exact N22_1Fin.idx_const hp hJ hS₀ hS (ae_of_all _ fun _ => h0)
    · exact (N22_1Fin.idx_const hp hJ hS hS₀ (ae_of_all _ fun _ => h0)).mono fun _ h => h.symm
  -- the residual
  let N : PlanePair p → ℝ := fun x => p.r * nIdx p.r fun n => dif Prod.snd M (nearTest n) x
  let R : PlanePair p → PlaneField := fun x => shift (x.2.rep - M x) (-N x)
  have hR : ∀ x φ, R x φ = dif Prod.snd M φ x - N x * mass φ := fun x φ => by
    show shift (x.2.rep - M x) (-N x) φ = _
    rw [N25_2Pin.shift_apply]
    show (x.2.rep φ - M x φ) + _ = _
    unfold dif; ring
  have hcg := fun φ => cg_stop hp hJ hS φ
  have hdm := fun φ => N22_1Fin.aemeasurable_dif hr measurable_snd.aemeasurable hS.green φ
  have hNm : AEMeasurable N (entrance p) := ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp_aemeasurable
    ((N22_1Fin.measurable_nIdx p.r).comp_aemeasurable (aemeasurable_pi_iff.2 fun n => hdm (nearTest n)))).const_mul _
  have hRm : AEMeasurable R (entrance p) :=
    aem_fld ((N21_2.measurable_rep hr).comp_aemeasurable measurable_snd.aemeasurable) hS.green.1 hNm.neg
  have hG : GreenGiven (entrance p) (Fst (entrance p) fun _ => t) R (fun _ => 0) (fun x => x.1.outside t) := by
    refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
    · by_cases h0 : (0 : PlaneField) ∈ B
      · exact ⟨univ, @MeasurableSet.univ _ (_), ae_of_all _ fun x => by simp [h0]⟩
      · exact ⟨∅, @MeasurableSet.empty _ (_), ae_of_all _ fun x => by simp [h0]⟩
    · have h1 := condExp_mean (N22_1Fin.fst_le _) (hcg φ) (m := fun _ => 0) aestronglyMeasurable_const
      refine EventuallyEq.trans ?_ h1
      refine condExp_congr_ae (ae_of_all _ fun x => ?_)
      show cis (R x φ) = cis (0 + _)
      rw [hR, zero_add]
  have hkn : ∀ᵐ x ∂entrance p, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) →
      shift x.2.rep (m * p.r) - R x = shift (M x) ((i - n x) * p.r) := by
    filter_upwards [N25_1Fin.align_idx hp hJ hS₀, hidx] with x h1 h2 i m hal
    have h5 := h1 i m hal
    rw [h2] at h5
    refine DFunLike.ext _ _ fun φ => ?_
    show shift x.2.rep (m * p.r) φ - R x φ = _
    rw [hR, N25_2Pin.shift_apply, N25_2Pin.shift_apply, h5]
    simp only [N, idx, dif]
    push_cast
    ring
  have hrep : ∀ᵐ x ∂entrance p, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) →
      Represents (shift x.2.rep (m * p.r) - R x) (x.1.outside t) fun z => (x.1.addIndex i).mean p t z := by
    have hgen : ∀ᵐ x ∂entrance p, x.1.generated := by
      have := N25_1Fin.ae_gen hJ
      exact this
    filter_upwards [N25_1Fin.align_idx hp hJ hS₀, hidx, hS.rep, hgen] with x h1 h2 h3 h4 i m hal
    have h5 := h1 i m hal
    rw [h2] at h5
    intro φ hφ
    have h6 := h3.2 φ hφ
    have hO := isOpen_outside h4 t
    have e1 : ∫ z, (x.1.addIndex i).mean p t z * φ z = (∫ z, (x.1.mean p t z + n x * p.r) * φ z) +
        (i - n x) * p.r * mass φ := by
      have hc : ContinuousOn (fun z => x.1.mean p t z + n x * p.r) (x.1.outside t) :=
        (mean_cont h3.1).add continuousOn_const
      have e2 : (i - n x : ℝ) * p.r * mass φ = ∫ z, (i - n x : ℝ) * p.r * φ z := (integral_const_mul _ _).symm
      rw [e2, ← integral_add (integrable_mul hO hc hφ) ((N25_1Fin.integrable_testC φ).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ x.1.outside t
      · show (x.1.addIndex i).mean p t z * φ z = _
        rw [N26_1Fin.mean_addIndex x.1 i p hp.1 h3.1 hz]; ring
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
        simp [this]
    show shift x.2.rep (m * p.r) φ - R x φ = _
    rw [e1, ← h6, hR, N25_2Pin.shift_apply, h5]
    simp only [N, idx, dif]
    push_cast
    ring
  -- a measurable version
  refine ⟨hRm.mk R, M, n, hRm.measurable_mk, hS, ?_, ⟨hG.1, hG.2.1, fun φ => ?_⟩, ?_⟩
  · filter_upwards [hkn, hRm.ae_eq_mk] with x h1 h2
    rw [← h2]; exact h1
  · refine EventuallyEq.trans (condExp_congr_ae ?_) (hG.2.2 φ)
    filter_upwards [hRm.ae_eq_mk] with x hx
    show cis (hRm.mk R x φ) = _
    rw [← hx]
  · filter_upwards [hrep, hRm.ae_eq_mk] with x h1 h2
    rw [← h2]; exact h1

/-- **The grounded field given the past of the second ray.** -/
theorem Smp.one (S : Smp P p θ h γ e j) (t : ℝ) : ∃ (R : Ω → PlaneField) (M : PlanePair p → PlaneField)
    (n : PlanePair p → ℤ), AEMeasurable R P ∧ StopData (entrance p) (fun _ => t) M n ∧
    (∀ᵐ x ∂P, gr p h j x - R x = shift (M (frm p θ h e 1 x))
      ((j x 1 - j x 0 - n (frm p θ h e 1 x)) * p.r - θ 1 * p.σ)) ∧
    GreenGiven P (readSigma P fun x => hist (p := p) (fun _ => t) (frm p θ h e 1 x)) R (fun _ => 0)
      (fun x => (nu e j x).outside t) ∧
    ∀ᵐ x ∂P, Represents (gr p h j x - R x) ((nu e j x).outside t) fun z => (nu e j x).mean p t z - θ 1 * p.σ := by
  have hr := N21_3Fin.r_pos S.good
  have := S.prob
  obtain ⟨R, M, n, hRm, hS, hkn, hR, hrep⟩ := one_res S.good t
  have hJ := (N24_5.Closed.isEntrance S.good).2.1
  have hE : IsProbabilityMeasure (entrance p) := hJ.1
  refine ⟨fun x => R (frm p θ h e 1 x), M, n, hRm.comp_aemeasurable (S.law 1).1, hS, ?_, ?_, ?_⟩
  · rw [← (S.law 1).2] at hkn
    filter_upwards [ae_of_ae_map (S.law 1).1 hkn, S.al] with x h2 h4
    obtain ⟨m, hm⟩ := N25_1Fin.exists_turn_rep hr (moveField ⊤ 0 (θ 1 * p.σ) (h x))
    have h5 := h2 (j x 1) m (hm ▸ h4 1)
    change shift (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h x))).rep (m * p.r) - _ = _ at h5
    rw [← hm, N29_1.moveField_plane_zero] at h5
    refine DFunLike.ext _ _ fun φ => ?_
    have h6 := DFunLike.congr_fun h5 φ
    change shift (h x) (θ 1 * p.σ) φ - _ = _ at h6
    show shift (h x) _ φ - _ = _
    rw [N25_2Pin.shift_apply] at h6 ⊢
    rw [N25_2Pin.shift_apply] at h6 ⊢
    linear_combination h6
  · exact N27_3K1.green_pull (S.law 1).1 (S.law 1).2 (N22_1Fin.aem_hist S.good hJ (N25_1Fin.stop_const (ν := entrance p) t)) hRm hR
  · have h1 := hrep
    have hbk : ∀ᵐ x ∂entrance p, x.1.hasBanks p t ∧ x.1.generated := by
      obtain ⟨M, n, hS⟩ := N22_1Fin.exists_stopData hJ (τ := fun _ => t) (N25_1Fin.stop_const (ν := entrance p) t)
      filter_upwards [hS.rep, N25_1Fin.ae_gen hJ] with x h3 h4 using ⟨h3.1, h4⟩
    rw [← (S.law 1).2] at h1 hbk
    filter_upwards [ae_of_ae_map (S.law 1).1 h1, ae_of_ae_map (S.law 1).1 hbk, S.al] with x h2 h3 h4 φ hφ
    obtain ⟨m, hm⟩ := N25_1Fin.exists_turn_rep hr (moveField ⊤ 0 (θ 1 * p.σ) (h x))
    have h5 := h2 (j x 1) m (hm ▸ h4 1) φ hφ
    change shift (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h x))).rep (m * p.r) φ - R (frm p θ h e 1 x) φ = _ at h5
    rw [← hm, N29_1.moveField_plane_zero, N25_2Pin.shift_apply] at h5
    have hO := isOpen_outside h3.2 t
    have hc : ContinuousOn (fun z => (nu e j x).mean p t z - θ 1 * p.σ) ((e x 1).outside t) := by
      have h6 : ContinuousOn (fun z => (e x 1).mean p t z + (j x 1 - j x 0 : ℤ) * p.r) ((e x 1).outside t) :=
        (mean_cont h3.1).add continuousOn_const
      exact (h6.congr fun z hz => N26_1Fin.mean_addIndex (e x 1) _ p S.good.1 h3.1 hz).sub continuousOn_const
    have e1 : ∫ z, ((e x 1).addIndex (j x 1)).mean p t z * φ z =
        (∫ z, ((nu e j x).mean p t z - θ 1 * p.σ) * φ z) + (j x 0 * p.r + θ 1 * p.σ) * mass φ := by
      have e2 : (j x 0 * p.r + θ 1 * p.σ) * mass φ = ∫ z, (j x 0 * p.r + θ 1 * p.σ) * φ z := (integral_const_mul _ _).symm
      rw [e2, ← integral_add (integrable_mul hO hc hφ) ((N25_1Fin.integrable_testC φ).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (e x 1).outside t
      · show ((e x 1).addIndex (j x 1)).mean p t z * φ z = (((e x 1).addIndex _).mean p t z - _) * φ z + _
        rw [N26_1Fin.mean_addIndex (e x 1) _ p S.good.1 h3.1 hz, N26_1Fin.mean_addIndex (e x 1) _ p S.good.1 h3.1 hz]
        push_cast; ring
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
        simp [this]
    show shift (h x) _ φ - R (frm p θ h e 1 x) φ = _
    rw [N25_2Pin.shift_apply]
    change _ = ∫ z, ((e x 1).addIndex (j x 1)).mean p t z * φ z at h5
    rw [e1] at h5
    linarith

end IGBlueprint.Lib.N29_8Fin
