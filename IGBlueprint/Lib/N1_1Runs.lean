import IGBlueprint.Lib.N1_1Front
import IGBlueprint.Lib.N1_1Body
import IGBlueprint.Lib.N1_2Path

/-!
# Node 1.1: the runs of the stage map, from the gap equation

Steps 2 and 3 of the printed proof give every clause of the hypothesis `hrun` of
`oneBody_right_of_runs` for the stage map `stageE`, except the clauses that come from steps 4-5
(Lévy, time change, Itô, Bessel, zeros, `T = ∞`):

* `capLife (cf c) = ⊤` almost surely;
* a filtration and a Brownian motion `B` with the gap equation
  `V − W = x − σ B + ∫ (ρ + 2)/(V − W)` almost surely (`GapData`);
* at `σ = 0`, a Dirac law.

`runs_of_gap` assembles `hrun` at one point `x` from these, and `oneBody_right_of_gap` gives
`OneBody` for one pair `(σ, ρ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StageLaw (reg continuous_reg reg_eq measurable_reg continuous_creg)

/-! ### Measurable sets of stages -/

open Classical in
theorem stage_meas : Measurable (fun a : Stage => a.W) ∧ Measurable (fun a : Stage => a.V) ∧
    Measurable (fun a : Stage => a.life) ∧ Measurable (fun a : Stage => a.η) ∧
    Measurable (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ∧
    Measurable (fun a : Stage => decide (Continuous a.η)) := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  exact ⟨(measurable_fst.comp hDr).comp mD, (measurable_fst.comp (measurable_snd.comp hDr)).comp mD,
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD,
    measurable_fst.comp (measurable_snd.comp hS),
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD,
    measurable_snd.comp (measurable_snd.comp hS)⟩

open Classical in
/-- **A stage with continuous coordinates is a measurable singleton.** -/
theorem measurableSet_singleton_stage {a₀ : Stage} (hη : Continuous a₀.η) (hW : Continuous a₀.W)
    (hV : ∀ s i, Continuous (a₀.V s i)) : MeasurableSet ({a₀} : Set Stage) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨mW, mV, ml, mη, mb, mηb⟩ := stage_meas
  have mVt : ∀ (s' : Side) (i : ℕ) (t : ℝ≥0), Measurable (fun a : Stage => a.V s' i t) :=
    fun s' i t => (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s').comp mV))
  have hmeas : MeasurableSet ({a : Stage | decide (Continuous a.η) = true} ∩
      {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩
      {a | a.life = a₀.life} ∩
      ⋂ t ∈ D, ({a : Stage | a.W t = a₀.W t} ∩ {a | a.η t = a₀.η t} ∩
        ⋂ i : ℕ, ({a | a.V .left i t = a₀.V .left i t} ∩
          {a | a.V .right i t = a₀.V .right i t}))) := by
    refine (((mηb (measurableSet_singleton true)).inter (mb (measurableSet_singleton true))).inter
      (ml (measurableSet_singleton _))).inter (MeasurableSet.biInter hDc fun t _ => ?_)
    exact ((((measurable_pi_apply t).comp mW) (measurableSet_singleton _)).inter
      (((measurable_pi_apply t).comp mη) (measurableSet_singleton _))).inter
      (MeasurableSet.iInter fun i => ((mVt .left i t) (measurableSet_singleton _)).inter
        ((mVt .right i t) (measurableSet_singleton _)))
  convert hmeas using 1
  ext a
  constructor
  · rintro rfl
    exact ⟨⟨⟨decide_eq_true hη, decide_eq_true ⟨hW, hV⟩⟩, rfl⟩,
      Set.mem_iInter₂.2 fun t _ => ⟨⟨rfl, rfl⟩, Set.mem_iInter.2 fun i => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hηc : Continuous a.η := of_decide_eq_true h1
    obtain ⟨hWc, hVc⟩ := of_decide_eq_true h2
    have h4' := fun t ht => Set.mem_iInter₂.1 h4 t ht
    have hW' : a.W = a₀.W := Continuous.ext_on hDd hWc hW fun t ht => (h4' t ht).1.1
    have hη' : a.η = a₀.η := Continuous.ext_on hDd hηc hη fun t ht => (h4' t ht).1.2
    have hV' : a.V = a₀.V := by
      funext s' i
      refine Continuous.ext_on hDd (hVc s' i) (hV s' i) fun t ht => ?_
      have := Set.mem_iInter.1 (h4' t ht).2 i
      cases s'
      · exact this.1
      · exact this.2
    exact Set.mem_singleton_iff.2 (N1_2.stage_ext hW' hV' h3 hη')

theorem measurable_rightImg_reg (x : ℝ) (t : ℝ≥0) :
    Measurable fun a : Stage => rightImg (wR (reg a.W)) x t := by
  have hm : ∀ u, Measurable fun a : Stage => reg a.W u := fun u =>
    (measurable_pi_apply u).comp (measurable_reg (X := fun u (a : Stage) => a.W u)
      fun s => (measurable_pi_apply s).comp stage_meas.1)
  exact MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
    (W := fun u (a : Stage) => reg a.W u) hm (fun a => continuous_reg _) x t

open Classical in
/-- The stages whose right mark is the force image of their driver (read at rational times). -/
def MarkSet (x : ℝ) : Set Stage :=
  {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩ ({a | a.W 0 = 0} ∩
    ⋂ q : ℚ, {a | a.V .right 0 (q : ℝ).toNNReal =
      rightImg (wR (reg a.W)) x (((q : ℝ).toNNReal : ℝ≥0) : ℝ)})

theorem measurableSet_markSet (x : ℝ) : MeasurableSet (MarkSet x) := by
  obtain ⟨mW, mV, -, -, mb, -⟩ := stage_meas
  refine (mb (measurableSet_singleton true)).inter
    ((((measurable_pi_apply 0).comp mW) (measurableSet_singleton 0)).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun ?_ (measurable_rightImg_reg x _)))
  exact (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp
    ((measurable_pi_apply Side.right).comp mV))

open Classical in
theorem stageE_mem_markSet {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) (x : ℝ) : stageE E x c ∈ MarkSet x := by
  refine ⟨decide_eq_true ⟨continuous_WE E c, fun s i => continuous_driveE_V E x c s i⟩,
    WE_zero hcE hd hL, mem_iInter.2 fun q => ?_⟩
  show (driveE E x c).V .right 0 _ = rightImg (wR (reg (WE E c))) x _
  rw [driveE_right, reg_eq (continuous_WE E c)]
  rfl

/-- A drive whose right mark is the force image of its driver transports its mark. -/
theorem transports_of_rightImg {a : Drive} (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) (ρ : ℝ) (hV : ∀ t : ℝ≥0, a.V .right 0 t = rightImg (wR a.W) x t) :
    a.transports (.one .right x ρ) := by
  intro t _
  refine ⟨fun i => i.elim0, fun i => ?_⟩
  have hi : (i : ℕ) = 0 := by
    rcases i with ⟨k, hk⟩
    have h1 : (Word.one .right x ρ).right.length = 1 := rfl
    show k = 0
    omega
  have hsc : Continuous (a.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hs0 : a.stopW t 0 = 0 := by
    show a.W (min t 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
    exact hW0
  refine ⟨_, xR_one_right' x ρ i ▸ isRightForceImage_rightImg hsc hs0 hx, fun u hu => ?_⟩
  show a.V .right (i : ℕ) u = _
  rw [hi, hV, xR_one_right']
  refine Supp8.GB6.rightImg_congr ((hsc.comp continuous_real_toNNReal)) u.coe_nonneg
    fun r hr => ?_
  show a.W r.toNNReal = a.W (min t r.toNNReal)
  rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu.2)]

open Classical in
theorem transports_of_mem_markSet {a : Stage} {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ)
    (ha : a ∈ MarkSet x) : a.toDrive.transports (.one .right x ρ) := by
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨hW, hV⟩ := of_decide_eq_true h1
  have h3' := mem_iInter.1 h3
  have hw : Continuous (wR a.W) := hW.comp continuous_real_toNNReal
  have hf : Continuous fun s : ℝ => a.V .right 0 s.toNNReal :=
    (hV .right 0).comp continuous_real_toNNReal
  have hg : Continuous fun s : ℝ => rightImg (wR a.W) x (s.toNNReal : ℝ) :=
    (continuousOn_rightImg hw x).comp_continuous
      (NNReal.continuous_coe.comp continuous_real_toNNReal) fun s => NNReal.coe_nonneg _
  have heq := Continuous.ext_on Rat.denseRange_cast hf hg (by
    rintro _ ⟨q, rfl⟩
    have h := h3' q
    simp only [mem_setOf_eq, reg_eq hW] at h
    exact h)
  refine transports_of_rightImg hW h2 hx ρ fun t => ?_
  have := congrFun heq t
  simpa only [Real.toNNReal_coe] using this

theorem of_ae_dirac_curve {c₀ : Curve} {p : Curve → Prop} (h : ∀ᵐ c ∂Measure.dirac c₀, p c) :
    p c₀ := by
  by_contra hn
  have h1 : Measure.dirac c₀ {c | ¬ p c} = 0 := ae_iff.1 h
  have h2 : Measure.dirac c₀ ({c₀} : Set Curve) ≤ Measure.dirac c₀ {c | ¬ p c} :=
    measure_mono fun c hc => by rw [mem_singleton_iff.1 hc]; exact hn
  rw [h1, Measure.dirac_apply' _ (N1_2.measurableSet_singleton_curve c₀)] at h2
  simp at h2

/-- **The mark path of the stage of a good chord**, from its gap equation. -/
theorem oneRightPath_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {x σ ρ : ℝ} (hx : 0 ≤ x)
    {b : ℝ≥0 → ℝ}
    (hgap : ∀ t : ℝ≥0, VE E x c t - WE E c t =
      x - σ * b t + ∫ s in (0 : ℝ)..t, (ρ + 2) / (VE E x c s.toNNReal - WE E c s.toNNReal)) :
    OneRightPath σ x ρ (driveE E x c) b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mark_fields_stageE hcE hg hd hL hx
  have eV := driveE_right E x c
  refine ⟨continuous_WE E c, ?_, WE_zero hcE hd hL, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eV]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact hgap
  · exact h6

/-- **What steps 4-5 give at one point `x`**: a probability space carrying a curve `Y` of law `μ`
and a Brownian motion `B` (local martingales `B`, `B² − t`) for one filtration to which the stage
driver and mark are adapted, with the gap equation of the stage almost surely. -/
def GapData (μ : Measure Curve) (E : Set Curve) (x σ ρ : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 mΩ) (Y : Ω → Curve) (B : ℝ≥0 → Ω → ℝ),
    Measurable Y ∧ P.map Y = μ ∧
    Adapted 𝓕 (fun t ω => WE E (Y ω) t) ∧ Adapted 𝓕 (fun t ω => VE E x (Y ω) t) ∧
    StronglyAdapted 𝓕 B ∧ (∀ ω, Continuous fun t => B t ω) ∧ (∀ ω, B 0 ω = 0) ∧
    IsLocalMartingale B 𝓕 P ∧ IsLocalMartingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, VE E x (Y ω) t - WE E (Y ω) t =
      x - σ * B t ω + ∫ s in (0 : ℝ)..t,
        (ρ + 2) / (VE E x (Y ω) s.toNNReal - WE E (Y ω) s.toNNReal))

open Classical in
/-- **The hypothesis `hrun` of `oneBody_right_of_runs` at one point**, from the gap data. -/
theorem runs_of_gap {μ : Measure Curve} {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) {x σ ρ : ℝ} (hx : 0 ≤ x)
    (hae : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ capLife (cf c) = ⊤)
    (hgd : GapData μ E x σ ρ) (hzero : σ = 0 → Deterministic μ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (B : ℝ≥0 → Ω → ℝ),
      Measurable X ∧ (∀ ω, (X ω).life = ⊤) ∧
      Adapted 𝓕 (fun t ω => (X ω).W t) ∧ Adapted 𝓕 (fun t ω => (X ω).V .right 0 t) ∧
      StronglyAdapted 𝓕 B ∧ (∀ ω, Continuous fun t => B t ω) ∧ (∀ ω, B 0 ω = 0) ∧
      IsLocalMartingale B 𝓕 P ∧ IsLocalMartingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P ∧
      (∀ᵐ ω ∂P, OneRightPath σ x ρ (X ω).toDrive (fun t => B t ω) ∧
        (X ω).toDrive.frozen (.one .right x ρ) ∧ (X ω).generated) ∧
      HasLawOn (P.map X) Stage.path μ ∧
      (∀ᵐ a ∂(P.map X), a.toDrive.transports (.one .right x ρ)) ∧
      (σ = 0 → Deterministic μ ∧ ∀ᵐ a ∂(P.map X), OneRightPath 0 x ρ a.toDrive 0) := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, Y, B, hY, hPY, hW, hV, hBa, hBc, hB0, hB, hB2, hgap⟩ := hgd
  have hX : Measurable (stageE E x ∘ Y) := (measurable_stageE hE hd x).comp hY
  have hmap : P.map (stageE E x ∘ Y) = μ.map (stageE E x) := by
    rw [← hPY, Measure.map_map (measurable_stageE hE hd x) hY]
  have haeP : ∀ᵐ ω ∂P, Y ω ∈ E ∧ Good (Y ω) ∧ capLife (cf (Y ω)) = ⊤ := by
    rw [← hPY] at hae
    exact ae_of_ae_map hY.aemeasurable hae
  have hV' : Adapted 𝓕 (fun t ω => (stageE E x (Y ω)).V .right 0 t) := by
    have e : (fun t ω => (stageE E x (Y ω)).V .right 0 t) = fun t ω => VE E x (Y ω) t := by
      funext t ω
      show (driveE E x (Y ω)).V .right 0 t = _
      rw [driveE_right]
    rw [e]
    exact hV
  refine ⟨Ω, mΩ, P, hP, 𝓕, stageE E x ∘ Y, B, hX, fun _ => rfl, hW, hV', hBa, hBc, hB0, hB, hB2,
    ?_, ?_, ?_, fun h0 => ⟨hzero h0, ?_⟩⟩
  · filter_upwards [haeP, hgap] with ω hω hg
    obtain ⟨hcE, hgd, hL⟩ := hω
    exact ⟨oneRightPath_stageE hcE hgd (hd _ hcE) hL hx hg, frozen_stageE E x ρ (Y ω),
      generated_stageE hcE (hd _ hcE) hL (cf_props hgd.1 hgd.2.2).2.2.2 x⟩
  · rw [hmap]
    exact hasLawOn_stageE hE hd x hae
  · rw [hmap]
    have hm : ∀ᵐ a ∂μ.map (stageE E x), a ∈ MarkSet x := by
      refine (ae_map_iff (measurable_stageE hE hd x).aemeasurable (measurableSet_markSet x)).2 ?_
      filter_upwards [hae] with c hc
      exact stageE_mem_markSet hc.1 (hd _ hc.1) hc.2.2 x
    exact hm.mono fun a ha => transports_of_mem_markSet hx ρ ha
  · obtain ⟨c₀, hμ0⟩ := hzero h0
    have hY0 : ∀ᵐ ω ∂P, Y ω = c₀ := by
      have h1 : ∀ᵐ c ∂μ, c = c₀ := by
        rw [hμ0]
        exact (ae_dirac_iff (N1_2.measurableSet_singleton_curve c₀)).2 rfl
      rw [← hPY] at h1
      exact ae_of_ae_map hY.aemeasurable h1
    obtain ⟨ω, hgω, hYω⟩ := (hgap.and hY0).exists
    rw [hYω] at hgω
    have hc₀ : c₀ ∈ E ∧ Good c₀ ∧ capLife (cf c₀) = ⊤ := by
      rw [hμ0] at hae
      exact of_ae_dirac_curve hae
    obtain ⟨hcE, hgd, hL⟩ := hc₀
    rw [hmap, hμ0, Measure.map_dirac' (measurable_stageE hE hd x)]
    refine N1_2.ae_dirac_stage (measurableSet_singleton_stage (continuous_creg _)
      (continuous_WE E c₀) (fun s i => continuous_driveE_V E x c₀ s i)) ?_
    refine oneRightPath_stageE hcE hgd (hd _ hcE) hL hx fun t => ?_
    rw [hgω t, h0]
    ring

/-- **`OneBody` for one pair**, from step 1 and the data of steps 4-5 for every `x ≥ 0`. -/
theorem oneBody_right_of_gap {G : ℝ → Measure Curve} {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : -2 < ρ)
    (h : ∀ x : ℝ, 0 ≤ x → ∃ E : Set Curve, MeasurableSet E ∧ (∀ c ∈ E, IsDrivenCurve (cf c)) ∧
      (∀ᵐ c ∂G x, c ∈ E ∧ Good c ∧ capLife (cf c) = ⊤) ∧ GapData (G x) E x σ ρ ∧
      (σ = 0 → Deterministic (G x))) :
    OneBody .right G (σ ^ 2) ρ :=
  oneBody_right_of_runs hσ hρ fun x hx => by
    obtain ⟨E, hE, hd, hae, hgd, hz⟩ := h x hx
    exact runs_of_gap hE hd hx hae hgd hz

end IGBlueprint.Lib.N1_1
