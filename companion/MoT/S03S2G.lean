import MoT.S03S2F

/-!
# 3.S2, part G: the radial processes; thick wedges and beads

`good_ae`: for almost all Brownian motions `firstHit` and `hat` are continuous paths, and `X(log |z|)` is locally integrable at `0`.
`half_rad`: a radial process with any dependence on a lateral field keeps the class on `ℍ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Monotonicity -/

theorem loc_mono {U : Window} {μ ν : Measure (Fld U)} (H : LocGFF U μ) (h : ν ≪ μ) : LocGFF U ν := by
  obtain ⟨z, r, h1, h2, h3⟩ := H
  exact ⟨z, r, h1, h2, fun i => domGFF_iff.2 ((domGFF_iff.1 (h3 i)).mono
    (h.map (Lib.N2_3R.measurable_restrictField (Metric.ball_subset_closedBall.trans (h1 i)))))⟩

theorem edge_mono {U : Window} {J : Set ℝ} {μ ν : Measure (Fld U)} (H : LocGFFEdge U J μ) (h : ν ≪ μ) : LocGFFEdge U J ν := by
  obtain ⟨x, r, h1, h2, h3⟩ := H
  exact ⟨x, r, h1, h2, fun i => domMixed_iff.2 ((domMixed_iff.1 (h3 i)).mono
    (h.map (Lib.N2_3R.measurable_restrictField (h1 i))))⟩

/-! ## The paths -/

/-- Zero at zero, and locally integrable around `0` in the chart `log |z|`. -/
def Good (b : TwoSided) : Prop :=
  b.1 0 = 0 ∧ (∀ i, b.2.1 i 0 = 0) ∧ (∀ i, b.2.2 i 0 = 0) ∧
    ∀ i, LocallyIntegrable fun z : ℂ => b.2.1 i (-Real.log ‖z‖).toNNReal

/-- Locally integrable near `0` and continuous off `0`. -/
theorem li_near {f g : ℂ → ℝ} (hf : ContinuousOn f {0}ᶜ) (hg : LocallyIntegrable g) (h : EqOn g f (Metric.ball 0 1)) :
    LocallyIntegrable f := by
  intro z
  by_cases hz : z = 0
  · subst hz
    obtain ⟨s, hs, hi⟩ := hg 0
    obtain ⟨t, hts, ht, h0⟩ := mem_nhds_iff.1 hs
    refine ⟨t ∩ Metric.ball 0 1, inter_mem (ht.mem_nhds h0) (Metric.ball_mem_nhds _ one_pos), ?_⟩
    exact (hi.mono_set (inter_subset_left.trans hts)).congr_fun (h.mono inter_subset_right)
      (ht.inter Metric.isOpen_ball).measurableSet
  · have := (hf.locallyIntegrableOn (μ := volume) isOpen_compl_singleton.measurableSet) z hz
    rwa [isOpen_compl_singleton.nhdsWithin_eq (show z ∈ ({0}ᶜ : Set ℂ) from hz)] at this

theorem toNN_cont (w : HalfPath) : ContinuousOn (fun z : ℂ => w (-Real.log ‖z‖).toNNReal) {0}ᶜ :=
  log_cont ⟨fun x => w (-x).toNNReal, by fun_prop⟩

theorem log_neg {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) 1) : Real.log ‖z‖ ≤ 0 :=
  Real.log_nonpos (norm_nonneg _) (mem_ball_zero_iff.1 h).le

theorem good_ae : ∀ᵐ b ∂twoSided, Good b := by
  have h0 : ∀ᵐ w : HalfPath ∂wiener, w 0 = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have q1 : Measure.QuasiMeasurePreserving (fun b : TwoSided => b.1) twoSided wiener := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ => wiener) :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  have q3 : Measure.QuasiMeasurePreserving (fun b : TwoSided => b.2.2) twoSided (Measure.pi fun _ => wiener) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  have hp : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), ∀ i, b i 0 = 0 :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => wiener) i).ae h0
  have hr : ∀ᵐ b ∂twoSided, LocallyIntegrable fun z : ℂ => b.2.1 0 (-Real.log ‖z‖).toNNReal := by
    have h1 := S03F3.radFld_loc.2 zero_le_one
    have h2 : ∀ᵐ b ∂twoSided, LocallyIntegrable fun z : ℂ => S03F3.radPath 1 b (Real.log ‖z‖) :=
      ae_of_ae_map (Measurable.aemeasurable (ContinuousMap.measurable_iff_eval.2 fun x => by
        show Measurable fun b : TwoSided => √1 * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))
        have e : ∀ t : ℝ≥0, Measurable fun w : HalfPath => w t := fun t => ContinuousMap.measurable_eval t
        exact ((((e _).comp measurable_fst).sub ((e _).comp measurable_fst)).add
          (((e _).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).sub
            ((e _).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))))).const_mul _)) h1
    filter_upwards [h2] with b hb
    refine li_near (toNN_cont _) (hb.add (locallyIntegrable_const (b.2.1 0 0))) fun z hz => ?_
    have hl := log_neg hz
    show √1 * ((b.1 (Real.log ‖z‖).toNNReal - b.1 0) + (b.2.1 0 (-Real.log ‖z‖).toNNReal - b.2.1 0 0)) + b.2.1 0 0 = _
    rw [Real.toNNReal_of_nonpos hl, Real.sqrt_one]
    ring
  have hr1 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), LocallyIntegrable fun z : ℂ => b 0 (-Real.log ‖z‖).toNNReal := by
    obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod hr).exists
    exact (Measure.ae_ae_of_ae_prod hw).mono fun b hb => hb.exists.choose_spec
  have hr2 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), ∀ i, LocallyIntegrable fun z : ℂ => b i (-Real.log ‖z‖).toNNReal := by
    refine ae_all_iff.2 fun i => ?_
    have hm := measurePreserving_piCongrLeft (fun _ : Fin 3 => wiener) (Equiv.swap 0 i)
    filter_upwards [hm.quasiMeasurePreserving.ae hr1] with b hb
    have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => HalfPath) (Equiv.swap 0 i)) b 0 = b i := by
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => HalfPath) (Equiv.swap 0 i) b i
      rwa [Equiv.swap_apply_right] at this
    rwa [e] at hb
  filter_upwards [q1.ae h0, q2.ae hp, q3.ae hp, q2.ae hr2] with b h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem condPos_zero {b : Fin 3 → HalfPath} (h : ∀ i, b i 0 = 0) (v d : ℝ) : condPos v d b 0 = 0 := by
  simp [condPos, h]

theorem cont_first {b : TwoSided} (hb : Good b) (v d : ℝ) : Continuous (firstHit v d b) := by
  unfold firstHit
  refine Continuous.if_le (by fun_prop) ((continuous_condPos v d b.2.1).comp (by fun_prop)).neg continuous_const continuous_id
    fun x hx => ?_
  rw [← hx]
  simp [hb.1, condPos_zero hb.2.1]

theorem cont_hat {b : TwoSided} (hb : Good b) (v c : ℝ) : Continuous (hat v c b) := by
  unfold hat
  refine Continuous.if_le ((continuous_condPos v c b.2.2).comp (by fun_prop)).neg
    ((continuous_condPos v c b.2.1).comp (by fun_prop)).neg continuous_const continuous_id fun x hx => ?_
  rw [← hx]
  simp [condPos_zero hb.2.1, condPos_zero hb.2.2.1]

theorem condPos_le (v d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) :
    condPos v d b t ≤ √v * |b 0 t| + |d| * t + √v * |b 1 t| + √v * |b 2 t| := by
  have hs := Real.sqrt_nonneg v
  have ht : (0 : ℝ) ≤ t := t.2
  by_cases hv : 0 ≤ v
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e := Real.sq_sqrt hv
    have h1 : (√v * b 0 t + d * t) ^ 2 ≤ (√v * |b 0 t| + |d| * t) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    have h2 : v * b 1 t ^ 2 = (√v * |b 1 t|) ^ 2 := by rw [mul_pow, e, sq_abs]
    have h3 : v * b 2 t ^ 2 = (√v * |b 2 t|) ^ 2 := by rw [mul_pow, e, sq_abs]
    rw [h2, h3]
    have a1 : 0 ≤ √v * |b 0 t| + |d| * t := by positivity
    have a2 : 0 ≤ √v * |b 1 t| := by positivity
    have a3 : 0 ≤ √v * |b 2 t| := by positivity
    nlinarith [mul_nonneg a1 a2, mul_nonneg a1 a3, mul_nonneg a2 a3]
  · have e : √v = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.1 hv).le
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [e]
    have h1 : v * b 1 t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hv).le (sq_nonneg _)
    have h2 : v * b 2 t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hv).le (sq_nonneg _)
    simp only [zero_mul, zero_add, add_zero, mul_pow, sq_abs]
    linarith

theorem li_abs {f : ℂ → ℝ} (h : LocallyIntegrable f) (a : ℝ) : LocallyIntegrable fun z => a * |f z| := by
  have h1 : LocallyIntegrable fun z => |f z| := fun z => (h z).norm
  exact h1.smul a

theorem loc_cond {b : TwoSided} (hb : Good b) (v d : ℝ) :
    LocallyIntegrable fun z : ℂ => condPos v d b.2.1 (-Real.log ‖z‖).toNNReal := by
  have ha : ∀ i, LocallyIntegrable fun z : ℂ => √v * |b.2.1 i (-Real.log ‖z‖).toNNReal| := fun i => li_abs (hb.2.2.2 i) _
  have hl : LocallyIntegrable fun z : ℂ => |d| * |Real.log ‖z‖| := li_abs QuantumZipper.K3.locallyIntegrable_log_norm _
  refine (((ha 0).add hl).add (ha 1)).add (ha 2) |>.mono ?_ (Eventually.of_forall fun z => ?_)
  · exact ((continuous_condPos v d b.2.1).measurable.comp
      (Real.measurable_log.comp measurable_norm).neg.real_toNNReal).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (condPos_nonneg _ _ _ _)]
    refine (condPos_le v d b.2.1 _).trans (le_trans ?_ (le_abs_self _))
    have h1 : ((-Real.log ‖z‖).toNNReal : ℝ) ≤ |Real.log ‖z‖| := by
      rw [Real.coe_toNNReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
    simp only [Pi.add_apply]
    linarith

theorem loc_first {b : TwoSided} (hb : Good b) (v d : ℝ) : LocallyIntegrable fun z : ℂ => firstHit v d b (Real.log ‖z‖) := by
  refine li_near (log_cont ⟨_, cont_first hb v d⟩) (loc_cond hb v d).neg fun z hz => ?_
  rcases (log_neg hz).lt_or_eq with h | h
  · simp [firstHit, not_le.2 h]
  · simp [firstHit, h, hb.1, condPos_zero hb.2.1]

theorem loc_hat {b : TwoSided} (hb : Good b) (v c : ℝ) : LocallyIntegrable fun z : ℂ => hat v c b (Real.log ‖z‖) := by
  refine li_near (log_cont ⟨_, cont_hat hb v c⟩) (loc_cond hb v c).neg fun z hz => ?_
  rcases (log_neg hz).lt_or_eq with h | h
  · simp [hat, not_le.2 h]
  · simp [hat, h, condPos_zero hb.2.1, condPos_zero hb.2.2.1]

/-! ## The half-plane -/

theorem rad_cont {X : ℝ → ℝ} (hX : Continuous X) (q : ℝ) :
    ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - q * Real.log ‖z‖) {0}ᶜ :=
  log_cont ⟨fun x => X x - q * x, by fun_prop⟩

theorem half_rad [SFinite P] (γ : ℝ) {h : Ω → HField} (hh : AEMeasurable h P) (hac : P.map h ≪ gaussField hWin latH) {X : Ω → ℝ → ℝ}
    (mX : ∀ x, Measurable fun ω => X ω x) (cX : ∀ᵐ ω ∂P, Continuous (X ω)) :
    LocGFF hWin (P.map fun ω => radField γ (X ω) (h ω)) ∧ LocGFFEdge hWin {0}ᶜ (P.map fun ω => radField γ (X ω) (h ω)) :=
  ⟨locGFF_add hh (fun _ => (mX _).sub_const _) (cX.mono fun _ hc => (rad_cont hc _).mono fun _ hz => half_nz hz) (loc_mono loc_latH hac),
    locGFFEdge_add isOpen_compl_singleton hh (fun _ => (mX _).sub_const _) (cX.mono fun _ hc => (rad_cont hc _).mono half_edge)
      (edge_mono edge_latH hac)⟩

theorem thick (γ W : ℝ) : LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W) := by
  refine half_rad γ (P := fieldSample hWin latH) (h := Prod.snd) measurable_snd.aemeasurable
    Measure.quasiMeasurePreserving_snd.absolutelyContinuous
    (X := fun p => firstHit 2 (wedgeDrift γ W) p.1) (fun x => ?_) ?_
  · exact (measurable_firstHit 2 _).comp (measurable_fst.prodMk measurable_const)
  · exact (Measure.quasiMeasurePreserving_fst.ae good_ae).mono fun p hp => cont_first hp _ _

theorem bead (γ c : ℝ) : LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c) := by
  have q : Measure.QuasiMeasurePreserving (fun p : (TwoSided × HField) × ℝ => p.1.1) ((fieldSample hWin latH).prod (maxInt 2 c)) twoSided :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have q' : Measure.QuasiMeasurePreserving (fun p : (TwoSided × HField) × ℝ => p.1.2) ((fieldSample hWin latH).prod (maxInt 2 c))
      (gaussField hWin latH) := Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
  refine half_rad γ (P := (fieldSample hWin latH).prod (maxInt 2 c)) q'.measurable.aemeasurable q'.absolutelyContinuous
    (X := fun p x => p.2 + hat 2 c p.1.1 x) (fun x => ?_) ?_
  · exact measurable_snd.add ((measurable_hat 2 c).comp ((measurable_fst.comp measurable_fst).prodMk measurable_const))
  · exact (q.ae good_ae).mono fun p hp => continuous_const.add (cont_hat hp _ _)

end MoT.S03S2
