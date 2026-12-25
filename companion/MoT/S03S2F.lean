import MoT.S03S2D
import MoT.S03F2
import MoT.S03F3
import MoT.S03F1

/-!
# 3.S2, part F: the free fields and the lateral fields lie in the class

`dom_free`, `mixed_free`: one cell, from the splitting S03F2. `loc_disk`: the disk, by the Möbius map onto `ℍ`.
`loc_latH`, `edge_latH`: the lateral field is the pinned field minus its radial part (S03F3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window}

theorem reg_neg {W : Window} {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points W)) :
    regular W (fun z => -g z) = -regular W g := by
  have hs : LocallyIntegrableOn (fun z => -g z) (points W) := hg.neg
  refine fext fun φ => ?_
  show _ = -(regular W g φ)
  rw [reg_apply hs, reg_apply hg, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

/-- What the splitting says in one cell: the field is the local field plus a random continuous function. -/
theorem split_cell {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {h : Ω → Fld U} (hh : S03F1.IsFree U K P h) (C : S03F2.Cell)
    (hC : C.Fits U) (hle : C.dom ≤ U) :
    ∃ (Z : Ω → Fld C.dom) (u : Ω → ℂ → ℝ), C.IsLocal P Z ∧
      (∀ ω, ∃ g, ∃ c : ℝ, (C.Harm g ∨ g = fun _ => 0) ∧ u ω = fun z => g z + c) ∧
      ∀ᵐ ω ∂P, restrictField C.dom (h ω) = Z ω + regular C.dom (u ω) := by
  obtain ⟨c, Z, R, -, S⟩ := S03F2.split_free hM hh (ι := Unit) (fun _ => C) (fun _ => hC)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  let p : Ω → (ℂ → ℝ) → Prop := fun ω g => C.Harm g ∧ restrictField C.dom (R ω) = regular C.dom g
  have hcont : ∀ g : ℂ → ℝ, C.Harm g → ContinuousOn g (points C.dom) := fun g hg => by
    cases C with
    | disk z r => exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
    | half x r => exact fun w hw => (hg.1 w hw.1).1.continuousAt.continuousWithinAt
  refine ⟨Z (), fun ω z => (if h : ∃ g, p ω g then h.choose else fun _ => 0) z + c ω, S.loc (), fun ω => ⟨_, c ω, ?_, rfl⟩, ?_⟩
  · by_cases h : ∃ g, p ω g
    · simp only [h, ↓reduceDIte]; exact Or.inl h.choose_spec.1
    · simp only [h, ↓reduceDIte]; exact Or.inr trivial
  · filter_upwards [S.inside (), S.harm ()] with ω h1 h2
    have h' : ∃ g, p ω g := h2
    simp only [h', ↓reduceDIte]
    have hg := hcont _ h'.choose_spec.1
    have hc : ContinuousOn (fun _ : ℂ => -c ω) (points U) := continuousOn_const
    have hc' : ContinuousOn (fun _ : ℂ => c ω) (points C.dom) := continuousOn_const
    have h3 : restrictField C.dom (h ω + regular U fun _ => -c ω) = Z () ω + restrictField C.dom (R ω) := h1
    rw [rest_add hle, rest_reg hle (loc_cont hc), h'.choose_spec.2, reg_neg (loc_cont hc')] at h3
    rw [reg_add (loc_cont hg) (loc_cont hc'), ← add_assoc, ← h3, neg_add_cancel_right]

theorem dom_free {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {h : Ω → Fld U} (hh : S03F1.IsFree U K P h) {z : ℂ} {r : ℝ}
    (hle : ballW z r ≤ U) : DomGFF (ballW z r) ((P.map h).map (restrictField (ballW z r))) := by
  obtain ⟨Z, u, h1, h2, h3⟩ := split_cell hM hh (.disk z r) hle hle
  have hr := Lib.N2_3R.measurable_restrictField hle
  have hP := hh.prob
  refine ⟨Ω, _, P, Z, u, gff_iff_zb.2 ⟨hP, h1⟩, fun ω => ?_, (hr.comp_aemeasurable hh.meas).congr h3, ?_⟩
  · obtain ⟨g, c, hg, he⟩ := h2 ω
    rw [he]
    refine ContinuousOn.add ?_ continuousOn_const
    rcases hg with hg | rfl
    · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
    · exact continuousOn_const
  · rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hh.meas]
    exact Measure.absolutelyContinuous_of_eq (Measure.map_congr h3)

theorem mixed_free {h : Ω → HField} (hh : S03F1.IsFree hWin S03F1.kerH P h) (x r : ℝ) :
    DomMixed x r ((P.map h).map (restrictField (halfBallW x r))) := by
  have hle : halfBallW x r ≤ hWin := inf_le_right
  obtain ⟨Y, u, h1, h2, h3⟩ := split_cell .half hh (.half x r) rfl hle
  have hP := hh.prob
  obtain ⟨Ω', _, P', q, Z, hq, hZ, hY, -⟩ := S03F2.half_literal h1
  have hP' : IsProbabilityMeasure P' := ⟨by
    rw [← preimage_univ (f := q), hq.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have hr := Lib.N2_3R.measurable_restrictField hle
  have hm : AEMeasurable (fun ω => restrictField (halfBallW x r) (h ω)) P := hr.comp_aemeasurable hh.meas
  have he : (fun ω => restrictField (halfBallW x r) (h (q ω))) =ᵐ[P']
      fun ω => S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u (q ω)) := by
    filter_upwards [hY, hq.quasiMeasurePreserving.ae h3] with ω k1 k2
    exact k2.trans (congrArg (fun T : Fld (halfBallW x r) => T + regular (halfBallW x r) (u (q ω))) k1)
  refine ⟨Ω', _, P', Z, fun ω => u (q ω), gff_iff_zb.2 ⟨hP', hZ⟩, fun ω => ?_,
    (hm.comp_quasiMeasurePreserving hq.quasiMeasurePreserving).congr he, ?_⟩
  · obtain ⟨g, c, hg, he⟩ := h2 (q ω)
    simp only [he]
    refine ContinuousOn.add ?_ continuousOn_const
    rcases hg with hg | rfl
    · exact fun w hw => (hg.1 w hw.1).1.continuousAt.continuousWithinAt
    · exact continuousOn_const
  · have hl : P.map (fun ω => restrictField (halfBallW x r) (h ω)) =
        P'.map fun ω => restrictField (halfBallW x r) (h (q ω)) := by
      conv_lhs => rw [← hq.map_eq]
      rw [AEMeasurable.map_map_of_aemeasurable (by rw [hq.map_eq]; exact hm) hq.measurable.aemeasurable]
      rfl
    rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hh.meas]
    exact Measure.absolutelyContinuous_of_eq (hl.trans (Measure.map_congr he))

theorem loc_free {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {h : Ω → Fld U} (hh : S03F1.IsFree U K P h) : LocGFF U (P.map h) :=
  locGFF_of fun z hz => by
    obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hz)
    exact ⟨r, hr, h1, dom_free hM hh (Metric.ball_subset_closedBall.trans h1)⟩

theorem edge_free {h : Ω → HField} (hh : S03F1.IsFree hWin S03F1.kerH P h) (J : Set ℝ) : LocGFFEdge hWin J (P.map h) :=
  locGFFEdge_of fun x _ => ⟨1, one_pos, inter_subset_right, mixed_free hh x 1⟩

/-! ## Pinned fields -/

theorem free_pinned {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {σ : Measure ℂ} (hσ : S03F1.IsPin U σ) :
    S03F1.IsGauss U (S03F1.pinKer K σ) (gaussField U (S03F1.pinKer K σ)) id ∧
      S03F1.IsFree U K (gaussField U (S03F1.pinKer K σ)) id := by
  have h1 := S03F1.isGauss_id.2 (S03F1.isGaussField_pin hM hσ)
  exact ⟨h1, h1.free hM.model.ker (S03F1.good_of_pin hM hσ)⟩

theorem loc_pinned {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {σ : Measure ℂ} (hσ : S03F1.IsPin U σ) :
    LocGFF U (gaussField U (S03F1.pinKer K σ)) := by
  have := loc_free hM (free_pinned hM hσ).2
  rwa [Measure.map_id] at this

theorem edge_pinned {σ : Measure ℂ} (hσ : S03F1.IsPin hWin σ) (J : Set ℝ) :
    LocGFFEdge hWin J (gaussField hWin (S03F1.pinKer S03F1.kerH σ)) := by
  have := edge_free (free_pinned .half hσ).2 J
  rwa [Measure.map_id] at this

/-! ## The disk -/

/-- The Möbius map of `𝔻` onto `ℍ` which sends `0` to `i`. -/
def mob (z : ℂ) : ℂ := (Complex.I - star Complex.I * z) / (1 - z)

theorem conf_mob : Conf mob dWin hWin := by
  have hp : ∀ z ∈ points dWin, 1 - z ≠ 0 := fun z hz h => by
    rw [S03F1.mem_disk, ← sub_eq_zero.1 h, norm_one] at hz
    exact lt_irrefl _ hz
  refine S03F1.conf_of_quot (p := fun z => 1 - z) (D := Complex.I - star Complex.I) (S03F1.im_ne (by simp))
    (DifferentiableOn.div (by fun_prop) (by fun_prop) hp) (fun z hz w hw => ?_) fun z hz => ?_
  · have := hp z hz; have := hp w hw
    unfold mob
    field_simp; ring
  · show 0 < (mob z).im
    have h1 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (hp z hz)
    have h2 : z.re * z.re + z.im * z.im < 1 := by
      rw [S03F1.mem_disk] at hz
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have e : (mob z).im = (1 - (z.re * z.re + z.im * z.im)) / Complex.normSq (1 - z) := by
      unfold mob
      rw [Complex.div_im]
      simp
      ring
    rw [e]
    exact div_pos (by linarith) h1

theorem loc_disk (ρ : Test dWin) (μ : Measure (Fld dWin)) (hρ : ∫ z, ρ z = 1)
    (hμ : IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ) : LocGFF dWin μ := by
  obtain ⟨P, hP⟩ := S03F1.exists_free .half
  have := hP.prob
  have hF := S03F1.free_half_disk (a := Complex.I) (by simp) hP
  have h1 := S03F1.free_pin_smooth .disk ρ hρ hF
  have h2 : μ = P.map fun ω => shift (S03F1.comp dWin mob (id ω)) (-(S03F1.comp dWin mob (id ω) ρ)) := by
    have e1 := h1.map_eq
    have e2 := (S03F1.isGauss_id.2 hμ).map_eq
    rw [Measure.map_id] at e2
    exact e2.trans e1.symm
  have hc := conf_mob
  have h3 := locGFF_chg 1 hc (loc_free .half hP)
  rw [Measure.map_id] at h3
  have hm := measurable_chg 1 hc
  have hcc := hc.corr_cont 1
  have hmc : Measurable fun k : HField => S03F1.comp dWin mob k ρ := (S03F1.measurable_eval ρ).comp (S03F1.measurable_comp hc)
  have h4 := locGFF_add (P := P) (h := chg 1 dWin mob)
    (u := fun k z => -(if z ∈ points dWin then corr 1 mob z else 0) + -(S03F1.comp dWin mob k ρ))
    hm.aemeasurable (fun z => measurable_const.add hmc.neg)
    (Eventually.of_forall fun k => ((hcc.congr fun z hz => by simp only [hz, ↓reduceIte]).neg).add continuousOn_const) h3
  rw [h2]
  convert h4 using 2
  funext k
  have c1 : ContinuousOn (fun z => -corr 1 mob z) (points dWin) := hcc.neg
  have c2 : ContinuousOn (fun _ : ℂ => -(S03F1.comp dWin mob k ρ)) (points dWin) := continuousOn_const
  have e : regular dWin (fun z => -(if z ∈ points dWin then corr 1 mob z else 0) + -(S03F1.comp dWin mob k ρ)) =
      -regular dWin (corr 1 mob) + regular dWin fun _ => -(S03F1.comp dWin mob k ρ) := by
    rw [reg_congr (g := fun z => -corr 1 mob z + -(S03F1.comp dWin mob k ρ)) (fun z hz => by simp only [hz, ↓reduceIte]),
      reg_add (loc_cont c1) (loc_cont c2), reg_neg (loc_cont hcc)]
  show S03F1.comp dWin mob k + regular dWin (fun _ => -(S03F1.comp dWin mob k ρ)) = _
  rw [e, chg_eq 1 hc]
  abel

/-! ## The lateral field on the half-plane -/

theorem half_nz {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h] at h1; simp at h1

theorem log_cont (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) ({0}ᶜ) :=
  X.continuous.comp_continuousOn (ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz)

theorem half_edge : points hWin ∪ onLine ({0}ᶜ : Set ℝ) ⊆ ({0}ᶜ : Set ℂ) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact half_nz hz
  · simpa using hx

/-- The lateral field is the pinned field plus a random continuous function. -/
theorem lat_half : ∃ R : HField → C(ℝ, ℝ), Measurable R ∧ gaussField hWin latH =
    (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map
      fun k => k + regular hWin fun z => -(R k (Real.log ‖z‖)) := by
  obtain ⟨R, mR, h⟩ := S03F3.radial_half
  refine ⟨R, mR, ?_⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := h (free_pinned .half S03F1.semi_pin.1).1
  have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have h3 := congrArg (Measure.map Prod.snd) h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h3
  rw [← h3]
  congr 1
  funext k
  rw [reg_neg (loc_cont ((log_cont (R k)).mono fun z hz => half_nz hz))]
  exact sub_eq_add_neg _ _

theorem meas_path {S : Type} [MeasurableSpace S] {R : S → C(ℝ, ℝ)} (mR : Measurable R) (x : ℝ) : Measurable fun s => R s x :=
  (ContinuousMap.measurable_eval x).comp mR

theorem loc_latH : LocGFF hWin (gaussField hWin latH) := by
  obtain ⟨R, mR, h⟩ := lat_half
  rw [h]
  have h1 := loc_pinned .half S03F1.semi_pin.1
  rw [← Measure.map_id (μ := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))] at h1
  exact locGFF_add aemeasurable_id (fun z => (meas_path mR _).neg)
    (Eventually.of_forall fun k => ((log_cont (R k)).mono fun z hz => half_nz hz).neg) h1

theorem edge_latH : LocGFFEdge hWin {0}ᶜ (gaussField hWin latH) := by
  obtain ⟨R, mR, h⟩ := lat_half
  rw [h]
  have h1 := edge_pinned S03F1.semi_pin.1 {0}ᶜ
  rw [← Measure.map_id (μ := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))] at h1
  exact locGFFEdge_add isOpen_compl_singleton aemeasurable_id (fun z => (meas_path mR _).neg)
    (Eventually.of_forall fun k => ((log_cont (R k)).mono half_edge).neg) h1

end MoT.S03S2
