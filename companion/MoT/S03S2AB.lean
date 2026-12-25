import MoT.S03S2D
import MoT.Sk03Def

/-!
# 3.S2d, part B: fields with marked points under similarities `z ↦ a z + b`

Near a mark the addition is only locally integrable. The chart carries it to `u(a z + b) + Q log|a|`, and the zero boundary field of the
disk of radius `r` to that of the disk of radius `r/|a|`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2A
open MoT.Anc MoT.S03S2 MoT.Sk03

variable {U V : Window}

/-- `chg_add` for additions which are only locally integrable. -/
theorem chg_add_loc (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (hc : LocallyIntegrableOn (fun z => u (f z)) (points V)) :
    chg γ V f (h + regular U u) = chg γ V f h + regular V fun z => u (f z) := by
  obtain ⟨P, -, hP, hI, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps (hf.corr_cont γ)
  refine fext fun φ => ?_
  unfold chg
  rw [add_app, hP, hP, add_app, reg_apply hu, hI, reg_apply hc]
  ring

theorem simil_deriv (a b z : ℂ) : HasDerivAt (simil a b) a z := by
  have h : HasDerivAt (fun z : ℂ => a * z + b) (a * 1) z := ((hasDerivAt_id z).const_mul a).add_const b
  rwa [mul_one] at h

/-- A locally integrable function in a homeomorphic chart which scales the area by a constant. -/
theorem simil_loc {a b : ℂ} (ha : a ≠ 0) {u : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) (hu : LocallyIntegrableOn u S) :
    LocallyIntegrableOn (fun z => u (simil a b z)) (simil a b ⁻¹' S) := by
  have hc : Continuous (simil a b) := (continuous_const.mul continuous_id).add continuous_const
  have hi : Function.Injective (simil a b) := fun z w h => mul_left_cancel₀ ha (add_right_cancel h)
  have hd : ∀ z, HasDerivAt (simil a b) a z := simil_deriv a b
  rw [locallyIntegrableOn_iff (hS.preimage hc).isLocallyClosed]
  intro K hK hKc
  have h1 : IntegrableOn u (simil a b '' K) :=
    hu.integrableOn_compact_subset (image_subset_iff.2 hK) (hKc.image hc)
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hKc.measurableSet
    (fun z _ => ((hd z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi.injOn u).1 h1
  have h4 := h2.const_mul (‖a‖ ^ 2)⁻¹
  refine h4.congr (Eventually.of_forall fun z => ?_)
  have h3 : |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
    rw [SmallGammaGeodesics.NIC.NearIdPair.det_restrictScalars_toSpanSingleton, abs_of_nonneg (by positivity)]
  simp only [smul_eq_mul]
  rw [h3, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem simil_inj {a : ℂ} (ha : a ≠ 0) (b : ℂ) : Function.Injective (simil a b) :=
  fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)

theorem simil_conf {a : ℂ} (ha : a ≠ 0) (b : ℂ) (h : MapsTo (simil a b) (points V) (points U)) : Conf (simil a b) V U :=
  ⟨fun z _ => (simil_deriv a b z).differentiableAt.differentiableWithinAt, (simil_inj ha b).injOn, h⟩

theorem simil_back {a : ℂ} (ha : a ≠ 0) (b w : ℂ) : simil a b ((w - b) / a) = w := by
  unfold simil; field_simp; ring

theorem simil_ball {a : ℂ} (ha : a ≠ 0) (b w : ℂ) (r : ℝ) :
    simil a b ⁻¹' Metric.ball w r = Metric.ball ((w - b) / a) (r / ‖a‖) := by
  ext z
  have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, lt_div_iff₀ h0, ← norm_mul]
  have : simil a b z - w = (z - (w - b) / a) * a := by unfold simil; field_simp; ring
  rw [this]

theorem simil_range {a : ℂ} (ha : a ≠ 0) (b : ℂ) {n : ℕ} (p : Fin n → ℂ) (z : ℂ) :
    simil a b z ∈ range p ↔ z ∈ range (backMarks a b p) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, simil_inj ha b (by rw [show backMarks a b p i = (p i - b) / a from rfl, simil_back ha, hi])⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (simil_back ha b (p i)).symm⟩

theorem points_offMarks {n : ℕ} (p : Fin n → ℂ) : points (offMarks p) = (range p)ᶜ :=
  (finite_range p).isClosed.isOpen_compl.interior_eq

/-- **3.S2d, second clause.** -/
theorem marked_simil (γ : ℝ) {n : ℕ} {p : Fin n → ℂ} {μ : Measure PlaneField} {a : ℂ} (b : ℂ) (ha : a ≠ 0) (H : MarkedGFF p μ) :
    MarkedGFF (backMarks a b p) (μ.map (chg γ ⊤ (simil a b))) := by
  have hT : Conf (simil a b) ⊤ ⊤ := simil_conf ha b fun z _ => mem_univ _
  have mT := measurable_chg γ hT
  -- the chart on a smaller window
  have key : ∀ {V U : Window} (hc : Conf (simil a b) V U), (μ.map (chg γ ⊤ (simil a b))).map (restrictField V) =
      (μ.map (restrictField U)).map (chg γ V (simil a b)) := fun {V U} hc => by
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) mT,
      Measure.map_map (measurable_chg γ hc) (Lib.N2_3R.measurable_restrictField le_top)]
    congr 1
    funext k
    exact (rest_chg γ hT le_top k).trans (chg_rest γ hc le_top k).symm
  refine ⟨?_, fun i => ?_⟩
  · have hc : Conf (simil a b) (offMarks (backMarks a b p)) (offMarks p) := simil_conf ha b fun z hz => by
      rw [points_offMarks] at hz ⊢
      exact fun h => hz ((simil_range ha b p z).1 h)
    rw [key hc]
    exact locGFF_chg γ hc H.1
  · obtain ⟨r, hr, Ω, _, P, Z, u, h1, h2, h3, h4, h5⟩ := H.2 i
    have hb := simil_ball ha b (p i) r
    have hc : Conf (simil a b) (ballW (backMarks a b p i) (r / ‖a‖)) (ballW (p i) r) :=
      simil_conf ha b fun z hz => by
        have : z ∈ simil a b ⁻¹' Metric.ball (p i) r := by rw [hb]; exact hz
        exact this
    have hs : simil a b '' points (ballW (backMarks a b p i) (r / ‖a‖)) = points (ballW (p i) r) := by
      have e : points (ballW (backMarks a b p i) (r / ‖a‖)) = simil a b ⁻¹' Metric.ball (p i) r := hb.symm
      rw [e]
      exact image_preimage_eq _ fun w => ⟨_, simil_back ha b w⟩
    have hm := measurable_chg γ hc
    have hcc := hc.corr_cont γ
    have lu : ∀ ω, LocallyIntegrableOn (fun z => u ω (simil a b z)) (Metric.ball (backMarks a b p i) (r / ‖a‖)) := fun ω => by
      have := simil_loc (b := b) ha Metric.isOpen_ball (h3 ω)
      rwa [hb] at this
    have he : (fun ω => chg γ (ballW (backMarks a b p i) (r / ‖a‖)) (simil a b) (Z ω + regular (ballW (p i) r) (u ω))) =
        fun ω => S03F1.comp (ballW (backMarks a b p i) (r / ‖a‖)) (simil a b) (Z ω) +
          regular (ballW (backMarks a b p i) (r / ‖a‖)) fun z => corr γ (simil a b) z + u ω (simil a b z) := by
      funext ω
      rw [chg_add_loc γ hc _ (h3 ω) (lu ω), chg_eq γ hc, reg_add (loc_cont hcc) (lu ω), add_assoc]
    refine ⟨r / ‖a‖, div_pos hr (norm_pos_iff.2 ha), Ω, _, P,
      fun ω => S03F1.comp (ballW (backMarks a b p i) (r / ‖a‖)) (simil a b) (Z ω), fun ω z => corr γ (simil a b) z + u ω (simil a b z),
      comp_zb hc hs h1, fun ω => ?_, fun ω => (loc_cont hcc).add (lu ω),
      he ▸ hm.comp_aemeasurable h4, ?_⟩
    · refine ContinuousOn.add (hcc.mono sdiff_subset) ((h2 ω).comp ?_ fun z hz => ⟨hc.maps hz.1, fun h => hz.2 ((simil_range ha b p z).1 h)⟩)
      exact fun z _ => (simil_deriv a b z).continuousAt.continuousWithinAt
    · rw [key hc, ← he]
      have := h5.map hm
      rwa [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h4] at this

end MoT.S03S2A
