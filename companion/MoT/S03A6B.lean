import MoT.S03A6BA
import MoT.S03A5
import MoT.S03A6A

/-!
# 3.A6b. Unit bands of the lateral fields, uniformly in the position (text §3.3, Lemma 3.1, `05-field.tex` 216-221, 310-313)

The law of the lateral field is invariant under dilations (3.F3), so the band at `x` is no worse
than the band at `0` (`S03A6BA`). There: area on the half-plane by 3.A6a (the band at `0` with its two unit intervals is compact and
stays away from `0`), area on the plane and length by the mean, 3.A5b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A6B

open MoT.Anc MoT.Sk03

variable {γ : ℝ}

/-- `log max`, the continuous part of the lateral kernels. -/
def lm (z w : ℂ) : ℝ := Real.log (max ‖z‖ ‖w‖)

theorem lm_cont {A : Set ℂ} (h0 : (0 : ℂ) ∉ A) : Cont2 lm A := by
  refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
  have h : 0 < ‖p.1‖ := norm_pos_iff.2 fun h => h0 (h ▸ hp.1)
  exact (h.trans_le (le_max_left _ _)).ne'

theorem gauss_latH : IsGaussField hWin (edgeKer fun z w => 2 * lm z w) (gaussField hWin latH) := by
  have h : IsGaussField hWin latH (gaussField hWin latH) := by
    unfold gaussField; rw [dite_eq_left S03F3.exists_latH]; exact S03F3.exists_latH.choose_spec
  exact h

theorem gauss_latC : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
  unfold gaussField; rw [dite_eq_left S03F3.exists_latC]; exact S03F3.exists_latC.choose_spec

/-- The lateral field of the plane, off the origin. -/
def latD : Measure (Fld deletedPlane) := (gaussField ⊤ latC).map (restrictField deletedPlane)

theorem meas_rest : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) :=
  Lib.N2_3R.measurable_restrictField le_top

theorem gauss_latD : IsGaussField deletedPlane (bulkKer lm) latD := by
  refine ⟨⟨by rw [latD, Measure.map_apply meas_rest MeasurableSet.univ, preimage_univ, measure_univ]⟩, fun φ => ?_⟩
  have hm : Measurable fun h : Fld deletedPlane => cis (h φ) := by
    have h1 : Measurable fun h : Fld deletedPlane => h φ := Lib.N2_3R.measurable_fld_iff.1 measurable_id φ
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
  rw [latD, integral_map meas_rest.aemeasurable hm.aestronglyMeasurable]
  simp only [S03F1.restrict_eval (le_top : deletedPlane ≤ ⊤)]
  rw [gauss_latC.2]
  simp only [S03F1.asTest_apply (le_top : deletedPlane ≤ ⊤)]
  rfl

theorem off_eq : offMarks (![0] : Fin 1 → ℂ) = deletedPlane := by
  unfold offMarks deletedPlane; rw [S03S2.range_zero]

theorem loc_latD : LocGFF deletedPlane latD := by
  have h := S03S2.marked_latC.1
  rw [off_eq] at h
  exact h

theorem points_del : points deletedPlane = {0}ᶜ := by rw [← off_eq]; exact S03S2.points_off

theorem del_ne0 : (0 : ℂ) ∉ points deletedPlane := by rw [points_del]; simp

theorem conf_del {a : ℝ} (ha : 0 < a) : Conf (dil a) deletedPlane deletedPlane := by
  refine conf_dil ha fun z hz => ?_
  rw [points_del] at hz ⊢
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') hz

theorem half_ne0' : (0 : ℂ) ∉ points hWin := fun h => half_ne0 (Or.inl h)

/-! ## The band at `0` -/

theorem fac_rpow {q : ℝ} (hq : 0 < q) (lam : ℝ) (m : ℝ≥0∞) : (fac lam γ * m) ^ q = fac lam γ ^ q * m ^ q :=
  ENNReal.mul_rpow_of_nonneg _ _ hq.le

theorem fac_rpow_lt {q : ℝ} (hq : 0 < q) (lam : ℝ) : fac lam γ ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le (fac_lt lam).ne

/-- The half-annulus at `0` with its two unit intervals. -/
def hband : Set ℂ := Anc.band 0 ∩ {z | 0 ≤ z.im}

theorem hband_compact : IsCompact hband := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Icc.preimage continuous_norm).inter (isClosed_le continuous_const Complex.continuous_im)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (0 + 1))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact hz.1.2

theorem hband_sub : hband ⊆ points hWin ∪ onLine {0}ᶜ := by
  rintro z ⟨h1, h2⟩
  rcases lt_or_eq_of_le (show 0 ≤ z.im from h2) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨z.re, fun h0 => ?_, Complex.ext rfl h⟩
    have e : z = 0 := Complex.ext h0 h.symm
    have h3 : Real.exp 0 ≤ ‖z‖ := h1.1
    rw [e, norm_zero] at h3
    exact absurd h3 (not_le.2 (Real.exp_pos _))

theorem half_fin (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q < min 1 (2 / γ ^ 2)) :
    ∫⁻ Y, qArea γ Y (Anc.band 0 ∩ points hWin) ^ q ∂gaussField hWin latH < ⊤ := by
  have hg : Cont2 (fun z w => 2 * lm z w) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const.mul (lm_cont half_ne0)
  refine lt_of_le_of_lt (lintegral_mono fun Y => ENNReal.rpow_le_rpow (measure_mono ?_) hq.le)
    (MoT.S03A6A.moment_edge hγ hq hq' hWin {0}ᶜ _ _ flat0 hg gauss_latH S03S2.loc_latH hband hband_sub hband_compact)
  exact inter_subset_inter_right _ fun z hz => (S03F1.mem_half.1 hz).le

/-- An integral of a bounded density over a bounded set. -/
theorem int_fin {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X} {f : X → ℝ} {c : ℝ} (hS : μ S < ⊤) (h : ∀ x ∈ S, f x ≤ c) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (f x)) ∂μ < ⊤ := by
  refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h x hx))) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS

theorem lm_diag {z : ℂ} (h1 : Real.exp 0 ≤ ‖z‖) (h2 : ‖z‖ ≤ Real.exp (0 + 1)) : lm z z ≤ 1 := by
  unfold lm; rw [max_self]; exact (log_unit h1 h2).2

theorem plane_mean (hγ : γ ∈ Ioo 0 2) : ∫⁻ Y, qArea γ Y (Anc.band 0 ∩ points deletedPlane) ∂latD < ⊤ := by
  rw [(MoT.S03A5.mean hγ).1 deletedPlane lm latD (lm_cont del_ne0) gauss_latD loc_latD _ inter_subset_right
    ((measurableSet_band 0).inter deletedPlane.isOpen.measurableSet)]
  refine int_fin (c := γ ^ 2 / 2) ?_ fun z hz => ?_
  · refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℂ) (Real.exp (0 + 1))) fun z hz => ?_) measure_closedBall_lt_top
    rw [mem_closedBall_zero_iff]; exact hz.1.2
  · have := mul_le_mul_of_nonneg_left (lm_diag hz.1.1 hz.1.2) (sq_nonneg γ)
    linarith

theorem edge_mean (hγ : γ ∈ Ioo 0 2) (s : Side) : ∫⁻ Y, edgeLen γ {0}ᶜ Y (ebd s 0) ∂gaussField hWin latH < ⊤ := by
  have hg : Cont2 (fun z w => 2 * lm z w) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const.mul (lm_cont half_ne0)
  rw [(MoT.S03A5.mean hγ).2 hWin {0}ᶜ _ _ flat0 hg gauss_latH S03S2.edge_latH _ (ebd_ne s 0) (measurableSet_ebd s 0)]
  refine int_fin (c := (γ / 2) ^ 2) ?_ fun t ht => ?_
  · refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℝ) (Real.exp (0 + 1))) fun t ht => ?_) measure_closedBall_lt_top
    have := (ebd_abs ht).2
    rw [mem_closedBall_zero_iff]; rwa [Complex.norm_real] at this
  · have := mul_le_mul_of_nonneg_left (lm_diag (ebd_abs ht).1 (ebd_abs ht).2) (sq_nonneg (γ / 2))
    linarith

/-! ## The three clauses -/

/-- Invariance under a dilation, in the form which asks for no measurability of `F`. -/
theorem inv_le {U : Window} {P : Measure (Fld U)} {a : ℝ} (h : HasLawOn P (S03F1.comp U (dil a)) P) (F : Fld U → ℝ≥0∞) :
    ∫⁻ Y, F Y ∂P ≤ ∫⁻ Y, F (S03F1.comp U (dil a) Y) ∂P := by
  conv_lhs => rw [← h.2]
  exact lintegral_map_le F h.1

theorem half_band (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q < min 1 (2 / γ ^ 2)) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
    ∫⁻ Y, qArea γ (latField γ Y) (Anc.band x) ^ q ∂gaussField hWin latH ≤ C := by
  refine ⟨_, ENNReal.mul_lt_top (fac_rpow_lt (γ := γ) hq γ) (half_fin hγ hq hq'), fun x => ?_⟩
  refine (inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-x))) _).trans ?_
  rw [← lintegral_const_mul' _ _ (fac_rpow_lt hq γ).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [MoT.Sk03.A2a_of hγ S03S2.loc_latH] with Y H
  rw [← fac_rpow hq]
  exact ENNReal.rpow_le_rpow (area_bound hγ half_ne0' (conf_half (Real.exp_pos _)) H.1) hq.le

theorem plane_lat (Y : PlaneField) {a : ℝ} (ha : 0 < a) :
    restrictField deletedPlane (latField γ (S03F1.comp ⊤ (dil a) Y)) =
      latField γ (S03F1.comp deletedPlane (dil a) (restrictField deletedPlane Y)) := by
  have hl : LocallyIntegrableOn (lg γ) (points (⊤ : Window)) := by
    have h1 : LocallyIntegrable fun z : ℂ => Real.log ‖z‖ := QuantumZipper.K3.locallyIntegrable_log_norm
    have h2 : LocallyIntegrable (lg γ) := by
      have h3 := (h1.smul (-Q γ))
      refine h3.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, lg]; ring
    exact h2.locallyIntegrableOn _
  have hc : Conf (dil a) ⊤ ⊤ := conf_mul_plane (Complex.ofReal_ne_zero.2 ha.ne')
  rw [latField_eq, latField_eq, S03S2.rest_add le_top, S03S2.rest_reg le_top hl, S03S2.comp_rest (conf_del ha) le_top]
  congr 1
  exact Lib.N21_2.restrictField_pullAdd le_top hc.diff hc.inj hc.maps continuousOn_const Y

theorem rpow_le_one_add {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (m : ℝ≥0∞) : m ^ q ≤ 1 + m := by
  rcases le_total m 1 with h | h
  · exact (ENNReal.rpow_le_one h hq.le).trans le_self_add
  · exact ((ENNReal.rpow_le_rpow_of_exponent_le h hq').trans_eq (ENNReal.rpow_one m)).trans le_add_self

theorem plane_band (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
    ∫⁻ Y, planeArea γ (latField γ Y) (Anc.band x) ^ q ∂gaussField ⊤ latC ≤ C := by
  have hB : MeasurableSet (Anc.band 0 ∩ points deletedPlane) := (measurableSet_band 0).inter deletedPlane.isOpen.measurableSet
  have hm : Measurable fun Y : Fld deletedPlane => qArea γ Y (Anc.band 0 ∩ points deletedPlane) :=
    (Measure.measurable_coe hB).comp ((MoT.S03A2M.choice_borel γ).1 deletedPlane).1
  have hf : 1 + ∫⁻ Y, qArea γ Y (Anc.band 0 ∩ points deletedPlane) ∂latD < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, plane_mean hγ⟩
  refine ⟨_, ENNReal.mul_lt_top (fac_rpow_lt (γ := γ) hq γ) hf, fun x => ?_⟩
  have ha := Real.exp_pos (-x)
  refine (inv_le (S03F3.symm_plane.1 _ (Complex.ofReal_ne_zero.2 ha.ne')) _).trans ?_
  have hG : ∀ᵐ Y ∂gaussField ⊤ latC, AreaGood γ (restrictField deletedPlane Y) :=
    ae_of_ae_map meas_rest.aemeasurable ((MoT.Sk03.A2a_of hγ loc_latD).mono fun Y H => H.1)
  calc _ ≤ ∫⁻ Y, fac γ γ ^ q * (1 + qArea γ (restrictField deletedPlane Y) (Anc.band 0 ∩ points deletedPlane)) ∂gaussField ⊤ latC := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG] with Y H
        unfold planeArea
        rw [plane_lat Y ha]
        refine (ENNReal.rpow_le_rpow (area_bound hγ del_ne0 (conf_del ha) H) hq.le).trans ?_
        rw [fac_rpow hq]
        exact mul_le_mul_right (rpow_le_one_add hq hq' _) _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (fac_rpow_lt hq γ).ne, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          latD, lintegral_map hm meas_rest]

theorem bank_band (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
    ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ∂gaussField hWin latH ≤ C := by
  let I : Side → ℝ≥0∞ := fun s => ∫⁻ Y, edgeLen γ {0}ᶜ Y (ebd s 0) ∂gaussField hWin latH
  refine ⟨fac (γ / 2) γ * (I .left + I .right), ENNReal.mul_lt_top (fac_lt _) (ENNReal.add_lt_top.2 ⟨edge_mean hγ _, edge_mean hγ _⟩),
    fun s x => ?_⟩
  refine (inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-x))) _).trans ?_
  have h1 : I s ≤ I .left + I .right := by cases s; exacts [le_self_add, le_add_self]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ (fac_lt _).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [MoT.Sk03.A2b_of hγ flat0 S03S2.edge_latH] with Y H
  exact edge_bound hγ s x H

/-- **3.A6b, unit bands of the lateral fields**, uniformly in the position (05-field 216-221, 310-313): area on the strip for
`0 < q < min(1, 2/k)`, area on the cylinder for `0 < q ≤ 1`, length on either bank in the mean. -/
theorem band_moments : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ q : ℝ, 0 < q → q < Min.min 1 (2 / γ ^ 2) → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, qArea γ (latField γ Y) (band x) ^ q ∂gaussField hWin latH ≤ C) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, planeArea γ (latField γ Y) (band x) ^ q ∂gaussField ⊤ latC ≤ C) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
      ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ∂gaussField hWin latH ≤ C := by
  intro γ hγ
  exact ⟨fun q hq hq' => half_band hγ hq hq', fun q hq hq' => plane_band hγ hq hq', bank_band hγ⟩

end MoT.S03A6B
