import MoT.S15A52C
import MoT.S15A51B
import MoT.S12NC
import MoT.Sk03JoinB

/-!
# 15.A52, part E: the length of the field in the chart of the contact, corrected near the old point `∞`

The function `gx` of part C is `-∞` or `+∞` like a logarithm at `1`. `un γ θ ε` is `0` off the ball of radius `ε` about `1` and `gx + un` is
continuous on the closed half-plane. So the corrected field has the readings of the length (3.1), and gives no length to the contacts of an
independent path (the mean of the length has a density).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15 MoT.S03F1

variable {γ θ x ε : ℝ} {h : HField}

/-! ## Continuous additions -/

theorem closed_set : {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} = points hWin ∪ onLine {0}ᶜ := S15A51.edge_set.symm

theorem sfinite_len (γ : ℝ) (h : HField) : SFinite (qLen γ h) := by
  obtain ⟨h1, h2⟩ := S12N.loc_len γ {0}ᶜ h
  have hs : SigmaFinite (qLen γ h) := by
    refine ⟨⟨⟨fun n => {y : ℝ | 1 / ((n : ℝ) + 1) ≤ |y| ∧ |y| ≤ n} ∪ {0}, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
    · refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h2 _ ?_ ?_, ?_⟩)
      · refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)) ?_
        exact (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n)).subset fun y hy => by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hy.2
      · rintro y ⟨hy, -⟩ rfl
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_zero] at hy; linarith
      · rw [show ({0} : Set ℝ) = ({0}ᶜ)ᶜ from (compl_compl _).symm]
        exact lt_of_eq_of_lt h1 ENNReal.zero_lt_top
    · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      by_cases hy : y = 0
      · exact ⟨0, Or.inr hy⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hy)
        obtain ⟨m, hm⟩ := exists_nat_ge |y|
        refine ⟨max n m, Or.inl ⟨?_, hm.trans (by exact_mod_cast le_max_right n m)⟩⟩
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le
        have : (n : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_left n m
        linarith
  infer_instance

theorem aemeas_edge {μ : Measure ℝ} (h0 : μ {0} = 0) {v : ℂ → ℝ} (hv : ContinuousOn v {z | 0 ≤ z.im ∧ z ≠ 0}) :
    AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * v y))) μ := by
  have hc : ContinuousOn (fun y : ℝ => v y) {0}ᶜ :=
    hv.comp Complex.continuous_ofReal.continuousOn fun y hy => ⟨by simp, by simpa using hy⟩
  have h1 := hc.aemeasurable (μ := μ) (measurableSet_singleton 0).compl
  have h2 : μ.restrict {0}ᶜ = μ := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h0)
  rw [h2] at h1
  exact (Real.measurable_exp.comp_aemeasurable (h1.const_mul _)).ennreal_ofReal

/-- **A field with the rule of the length keeps the readings after a continuous addition**, and the null sets of its length. -/
theorem read_add (H : EdgeRule γ hWin {0}ᶜ h) {v : ℂ → ℝ} (hv : ContinuousOn v {z | 0 ≤ z.im ∧ z ≠ 0}) :
    LengthReadings γ (h + regular hWin v) ∧ ∀ B, qLen γ h B = 0 → qLen γ (h + regular hWin v) B = 0 := by
  have hr : LengthReadings γ h := S15A51.readings (H := H)
  have h0 : qLen γ h {0} = 0 := hr.diffuse.1 0
  have hsub : points hWin ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := closed_set ▸ subset_union_left
  have hac : ∀ B, qLen γ h B = 0 → qLen γ (h + regular hWin v) B = 0 := fun B hB => by
    rw [hr.add v hv]; exact withDensity_absolutelyContinuous _ _ hB
  have h1 := S15A51.rule_move (a := 1) (b := 0) H one_pos hv (conf_id hWin) isOpen_compl_singleton
    (g := fun y => y) fun y hy => ⟨hy, S15A51.tendsto_id' y⟩
  simp only [S15A51.mv_one, chg_id] at h1
  refine ⟨⟨h1.1, h1.2.1, fun u hu => ?_, fun ψ hψ I hI g hg B hB hBm => ?_⟩, hac⟩
  · rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont (hv.mono hsub)) (S03S2.loc_cont (hu.mono hsub)), hr.add (fun z => v z + u z) (hv.add hu), hr.add v hv,
      ← withDensity_mul₀ (aemeas_edge h0 hv) (aemeas_edge h0 hu)]
    congr 1
    funext y
    show _ = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  · have h2 := (S15A51.rule_move (a := 1) (b := 0) H one_pos hv hψ hI hg).2.2 B hB hBm
    simp only [S15A51.mv_one] at h2
    have := sfinite_len γ h
    rw [h2, hr.add v hv, withDensity_apply']
    simp

/-! ## The correction -/

/-- The correction near `1`. -/
def un (γ θ ε : ℝ) (z : ℂ) : ℝ := (2 * Q γ - θ) * min (Real.log ‖1 - z‖ - Real.log ε) 0

theorem un_cont : ContinuousOn (un γ θ ε) (points hWin) := by
  have h1 : Continuous fun z : ℂ => ‖1 - z‖ := by fun_prop
  have h2 : ContinuousOn (fun z : ℂ => Real.log ‖1 - z‖) (points hWin) :=
    ContinuousOn.log h1.continuousOn fun z hz => norm_ne_zero_iff.2 (one_sub_ne hz)
  have h3 : Continuous fun t : ℝ => (2 * Q γ - θ) * min (t - Real.log ε) 0 := by fun_prop
  exact h3.comp_continuousOn h2

theorem un_zero (hε : 0 < ε) {z : ℂ} (hz : ε ≤ ‖1 - z‖) : un γ θ ε z = 0 := by
  unfold un
  rw [min_eq_right (sub_nonneg.2 (Real.log_le_log hε hz)), mul_zero]

/-- `gx + un`, continuous. -/
def wx (γ θ x ε : ℝ) (z : ℂ) : ℝ := (Q γ - θ) * Real.log x + (θ - 2 * Q γ) * Real.log (max ‖1 - z‖ ε)

theorem wx_cont (hε : 0 < ε) : Continuous (wx γ θ x ε) :=
  continuous_const.add (continuous_const.mul (Continuous.log ((continuous_const.sub continuous_id).norm.max continuous_const)
    fun _ => (hε.trans_le (le_max_right _ _)).ne'))

theorem wx_eq (hε : 0 < ε) {z : ℂ} (hz : z ∈ points hWin) : gx γ θ x z + un γ θ ε z = wx γ θ x ε z := by
  have hn : 0 < ‖1 - z‖ := norm_pos_iff.2 (one_sub_ne hz)
  unfold gx un wx
  rcases le_total ε ‖1 - z‖ with h | h
  · rw [max_eq_left h, min_eq_right (sub_nonneg.2 (Real.log_le_log hε h))]; ring
  · rw [max_eq_right h, min_eq_left (sub_nonpos.2 (Real.log_le_log hn h))]; ring

/-! ## Pinned fields -/

theorem rule_pin (hγ : γ ∈ Ioo 0 2) {σ : Measure ℂ} (hσ : IsPin hWin σ) :
    ∀ᵐ h ∂gaussField hWin (pinKer kerH σ), EdgeRule γ hWin {0}ᶜ h := by
  obtain ⟨y, r, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ hσ
  exact (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) ⟨y, r, h1, (subset_univ _).trans h2, h3⟩

theorem pot_cont {σ : Measure ℂ} (hσ : IsPin hWin σ) : Continuous (pot kerH σ) := by
  rw [show pot kerH σ = fun z => pot kerC σ z + pot kerC σ (star z) from funext (pot_kerH hσ.int)]
  exact hσ.cont.add (hσ.cont.comp continuous_star)

theorem edge_pin (hγ : γ ∈ Ioo 0 2) {σ : Measure ℂ} (hσ : IsPin hWin σ) : LocGFFEdge hWin {0}ᶜ (gaussField hWin (pinKer kerH σ)) := by
  obtain ⟨y, r, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ hσ
  exact ⟨y, r, h1, (subset_univ _).trans h2, h3⟩

theorem null_edge (hγ : γ ∈ Ioo 0 2) {g : ℂ → ℂ → ℝ} {P : Measure HField} (hc : Continuous fun p : ℂ × ℂ => g p.1 p.2)
    (hP : IsGaussField hWin (edgeKer g) P) (hL : LocGFFEdge hWin {0}ᶜ P) {B : Set ℝ} (hB : MeasurableSet B) (hs : B ⊆ {0}ᶜ)
    (h0 : volume B = 0) : ∀ᵐ h ∂P, edgeLen γ {0}ᶜ h B = 0 := by
  have hJ : FlatEdge hWin {0}ᶜ := flatEdge_half isOpen_compl_singleton
  have hm := (MoT.Sk03.lem3_1 hγ).2.2.2.2.2.2.2.1 hWin {0}ᶜ g P hJ hc.continuousOn hP hL B hs hB
  rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure] at hm
  have hmeas : Measurable fun h : HField => edgeLen γ {0}ᶜ h B :=
    (Measure.measurable_coe hB).comp ((MoT.Sk03.lem3_1 hγ).2.2.2.1 hWin {0}ᶜ hJ)
  exact (lintegral_eq_zero_iff hmeas).1 hm

/-- `G - pot - pot + ∫ pot`. -/
def pg (σ : Measure ℂ) (z w : ℂ) : ℝ := -pot kerH σ z - pot kerH σ w + ∫ u, pot kerH σ u ∂σ

theorem pg_eq (σ : Measure ℂ) : edgeKer (pg σ) = pinKer kerH σ := by
  funext z w; simp only [edgeKer, pinKer, pg]; ring

/-- A null set of the line has no length. -/
theorem null_pin (hγ : γ ∈ Ioo 0 2) {σ : Measure ℂ} (hσ : IsPin hWin σ) {B : Set ℝ} (hB : MeasurableSet B) (h0 : volume B = 0) :
    ∀ᵐ h ∂gaussField hWin (pinKer kerH σ), qLen γ h B = 0 := by
  have hpot := pot_cont hσ
  have hc : Continuous fun p : ℂ × ℂ => pg σ p.1 p.2 :=
    ((hpot.comp continuous_fst).neg.sub (hpot.comp continuous_snd)).add continuous_const
  have hG : IsGaussField hWin (edgeKer (pg σ)) (gaussField hWin (pinKer kerH σ)) := by
    rw [pg_eq]; exact isGaussField_pin Flat.half hσ
  have h1 := null_edge hγ hc hG (edge_pin hγ hσ) (hB.inter (measurableSet_singleton 0).compl) inter_subset_right
    (measure_mono_null inter_subset_left h0)
  filter_upwards [h1] with h hh
  rw [edgeLen_half] at hh
  exact (measure_inter_conull (S12N.loc_len γ {0}ᶜ h).1).symm.trans hh

/-- The law of the field in the chart of the contact. -/
abbrev Mx (γ θ x : ℝ) : Measure HField := (modelH θ).map (chg γ hWin (fromContact x))

theorem prob_Mx (hx : 0 < x) : IsProbabilityMeasure (Mx γ θ x) := by
  have h0 := prob_Gx hx
  unfold Mx
  rw [fld_law hx]
  exact (Measure.isProbabilityMeasure_map_iff (S11ZG.measurable_add_fld _).aemeasurable).2 inferInstance

theorem meas_add_un : Measurable fun h : HField => h + regular hWin (un γ θ ε) := S11ZG.measurable_add_fld _

/-- **The corrected field has the readings of the length, and an independent path with null contacts has no length.** -/
theorem ae_reads (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hε : 0 < ε) {ρ : Measure Curve} [SFinite ρ] (hρ : ∀ᵐ c ∂ρ, volume c.realTrace = 0) :
    ∀ᵐ q ∂(Mx γ θ x).prod ρ, LengthReadings γ (q.1 + regular hWin (un γ θ ε)) ∧
      qLen γ (q.1 + regular hWin (un γ θ ε)) q.2.realTrace = 0 := by
  have := prob_Mx (γ := γ) (θ := θ) hx
  have := prob_Gx hx
  have key : ∀ (B : Set ℝ), MeasurableSet B → volume B = 0 → ∀ᵐ h ∂Mx γ θ x, LengthReadings γ (h + regular hWin (un γ θ ε)) ∧
      qLen γ (h + regular hWin (un γ θ ε)) B = 0 := fun B hB h0 => by
    unfold Mx
    rw [fld_law hx]
    refine S03F2.ae_law (S11ZG.measurable_add_fld _) ?_
    filter_upwards [rule_pin hγ (isPin_pin hx), null_pin hγ (isPin_pin hx) hB h0] with h h1 h2
    have e : h + regular hWin (gx γ θ x) + regular hWin (un γ θ ε) = h + regular hWin (wx γ θ x ε) := by
      rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont gx_cont) (S03S2.loc_cont un_cont)]
      congr 1
      exact S03S2.reg_congr fun z hz => wx_eq hε hz
    rw [e]
    obtain ⟨h3, h4⟩ := read_add h1 (wx_cont (γ := γ) (θ := θ) (x := x) hε).continuousOn
    exact ⟨h3, h4 B h2⟩
  have h1 : ∀ᵐ q ∂(Mx γ θ x).prod ρ, LengthReadings γ (q.1 + regular hWin (un γ θ ε)) :=
    Measure.quasiMeasurePreserving_fst.ae ((key ∅ MeasurableSet.empty measure_empty).mono fun _ h => h.1)
  have hS : MeasurableSet {q : HField × Curve | qLen γ (q.1 + regular hWin (un γ θ ε)) q.2.realTrace = 0} :=
    ((meas_add_un.comp measurable_fst).prodMk measurable_snd)
      (S12N.measurableSet_null isOpen_compl_singleton (S12N.meas_len γ) (S12N.loc_len γ {0}ᶜ) S12N.meas_real)
  have hB : ∀ c : Curve, MeasurableSet c.realTrace := fun c =>
    (((Lib.N9_8.isClosed_trace c).preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal))).measurableSet
  have h2 : ∀ᵐ c ∂ρ, ∀ᵐ h ∂Mx γ θ x, (h, c) ∈ {q : HField × Curve | qLen γ (q.1 + regular hWin (un γ θ ε)) q.2.realTrace = 0} :=
    hρ.mono fun c hc => (key _ (hB c) hc).mono fun _ h => h.2
  have h3 : ∀ᵐ q ∂(Mx γ θ x).prod ρ, q ∈ {q : HField × Curve | qLen γ (q.1 + regular hWin (un γ θ ε)) q.2.realTrace = 0} := by
    have h4 := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := ρ) (ν := Mx γ θ x) (measurable_swap hS)).2 h2
    rw [← Measure.prod_swap]
    exact (ae_map_iff measurable_swap.aemeasurable hS).2 h4
  filter_upwards [h1, h3] with q a b using ⟨a, b⟩

end MoT.S15A52
