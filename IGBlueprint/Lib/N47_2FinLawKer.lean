import IGBlueprint.Lib.N47_2FinLawAct
import IGBlueprint.Lib.N37_3CapPath

/-!
# Node 47.2, step `LawStep`: the law of the field in a cell

`cell_law`: **if the field in the component chart has the data of the cell and its counterflow is the relative path, the field of each code of
the cell has the law of its word, and the piece of the path in the cell is read from it.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint (jointGraph)
open InteractingSLE.Sec7.StripSysField (returnField)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.FlowLineLaw (drvPath)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {K : ℝ} {p : Word × ℝ} {L R c₀ : Curve} {n : ℕ} {c : Cod} {C : Chamber} {V : Set ℂ} {ch : InteractingSLE.Chart}

/-- The inverse of a component chart. -/
theorem Cel.conf (h : Cel L R V ch C) : ch.IsConformal := by
  have hVoff : ∀ z ∈ V, z ∈ QuantumZipper.H := by
    obtain ⟨v, -, -, -, rfl⟩ := h.mem
    exact fun z hz => (connectedComponentIn_subset _ _ hz).1
  exact ⟨InteractingSLE.Theorem14.GW3Word.differentiableOn_inv_of_isComponentChart h.cht h.isOpen, fun z hz => hVoff _ (h.cht.2.2.1 hz),
    fun w hw => h.cht.2.2.2.1.2 hw⟩

theorem dil_half {β : ℝ} (hβ : 0 < β) : MapsTo (dilation β) (closure half) (closure half) := fun q hq => by
  rcases half_cases hq with rfl | ⟨w, hw, rfl⟩
  · exact N17_2Chart.pole_mem
  · exact pt_cl (dil_mem hβ hw)

/-- **The canonical chart of the chamber is the chart of the code up to a dilation.** -/
theorem Rel.chart_eq (hc : Rel K p L R n c) {β β₁ : ℝ} (hβ : 0 < β) (hβ₁ : 0 < β₁)
    (hs : StripChart C.chart C.U C.enter C.leave) (hg : ∀ z ∈ H, ch.2.1 z = c.f (β * z))
    (h1 : ∀ z ∈ QuantumZipper.H, pt (ch.2.1 z) = (C.chart ∘ exchange) (pt (β₁ * z))) :
    EqOn (C.chart ∘ dilation β₁⁻¹) ((c.sp ∘ exchange) ∘ dilation β⁻¹) (closure half) := by
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have key : EqOn (C.chart ∘ dilation β₁⁻¹) ((c.sp ∘ exchange) ∘ dilation β⁻¹) half := by
    rintro _ ⟨w, hw, rfl⟩
    have hz := conf_neginv.maps hw
    have hw0 : w ≠ 0 := fun e => by
      have h1 : 0 < w.im := hw
      rw [e] at h1; exact lt_irrefl _ h1
    have hexp : ∀ γ : ℝ, 0 < γ → exchange (pt ((γ : ℂ) * -w⁻¹)) = pt (((γ⁻¹ : ℝ) : ℂ) * w) := fun γ hγ => by
      have hγ' : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
      rw [N6_3.exchange_pt (mul_ne_zero hγ' (neg_ne_zero.2 (inv_ne_zero hw0)))]
      congr 1
      rw [Complex.ofReal_inv]
      field_simp
    have e1 := h1 _ hz
    show C.chart (pt (((β₁⁻¹ : ℝ) : ℂ) * w)) = c.sp (exchange (pt (((β⁻¹ : ℝ) : ℂ) * w)))
    rw [← hexp β₁ hβ₁, ← hexp β hβ, N3_2.exchange_exchange]
    refine Eq.trans e1.symm ?_
    rw [hg _ hz]
    exact (hc.val _ (subset_closure (dil_memH hβ hz))).symm
  refine key.of_subset_closure ?_ ?_ subset_closure subset_rfl
  · exact hs.1.1.2.comp (N17_1Fin.dil_cont (inv_pos.2 hβ₁)).continuousOn (dil_half (inv_pos.2 hβ₁))
  · exact ((sp_cont c).comp hex N17_2Raw.mapsTo_exchange).comp (N17_1Fin.dil_cont (inv_pos.2 hβ)).continuousOn (dil_half (inv_pos.2 hβ))

/-- **The law of the field in a cell.** -/
theorem cell_law (hK : 4 < K) (hf : frontierOrder L R c₀) (hc : Rel K p L R n c) (h : Cel L R V ch C) {β : ℝ} (hβ : 0 < β)
    (hU : c.f '' H = V) (h0 : c.sp (pt 0) = C.leave) (h1 : c.sp pole = C.enter) (hg : ∀ z ∈ H, ch.2.1 z = c.f (β * z))
    (ha : ∀ z ∈ H, -ch.2.2 (ch.2.1 z) = c.ar (β * z)) {bC : Steps} (hbC : bC.valid) (hl : (bC.innerWord K).legal)
    (hv : ∀ x, x ≠ 0 → x ∉ bC.changes → β * x ∉ (c.v.outerSteps K).changes → (c.v.outerSteps K).value (β * x) = bC.value x)
    {ν : Measure HField} [IsProbabilityMeasure ν] {hC : HField → HField}
    (htr : ∀ ω, InteractingSLE.IsChartTransport ch 1 0 (QuantumZipper.chiC (dual K)) ω (hC ω))
    (hgf : InteractingSLE.IsGFFWithBoundaryData ν hC bC.value bC.changes) {WC : ℝ≥0 → HField → ℝ} {ζC : HField → ℝ≥0∞}
    (hW : InteractingSLE.IsCenteredCounterflowDriver (dual K) ν hC WC ζC) {X : HField → Stage}
    (ht : ∀ᵐ ω ∂ν, InteractingSLE.IsComponentTraversal ch.2.1 (X ω).W fun t => WC t ω)
    (hX : ∀ᵐ ω ∂ν, Nice (X ω) ∧ (∀ t : ℝ≥0, 0 < t → (X ω).η t ≠ 0) ∧ out K p ω = (X ω).path.map exchange) :
    HasLawOn ν (c.act K) (c.v.field K) ∧ (∀ᵐ ω ∂ν, Drn K p c ω) ∧
      ∃ Ψ : HField → HField, Measurable Ψ ∧ ∀ ω, c.act K ω = Ψ (hC ω) := by
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK
  have hdd := N17_1Fin.dual_dual hK0
  have hsig : Measurable (signedIn (dual K)) := by
    rw [funext (N42_3Fin.signedIn_eq (dual K))]
    exact InteractingSLE.Sec7.StripSysField.measurable_returnField _ _
  -- the field of the code
  have hcf : Conf c.f := ⟨hc.hol, hc.geom.ginj.mono subset_closure, hc.up⟩
  have har : ContinuousOn c.ar IGBlueprint.H := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine c.2.1.2.continuous.congr fun z => ?_
    exact (N29_8Plane.ext0_eq _ z.2).symm
  have hact : ∀ ω, c.act K ω = dilField (inv_pos.2 hβ) (signedIn (dual K) (hC ω)) := fun ω => by
    unfold Cod.act
    rw [act_dil hcf har hβ, transport_eq h.conf (htr ω)]
    unfold coordField
    rw [N42_1Fin.pullAdd_congr (fun z hz => (hg z hz).symm) (fun z hz => ?_) ω]
    show -chi (dual K) * c.ar (β * z) = -chi (dual K) * -ch.2.2 (ch.2.1 z)
    rw [ha z hz]
  -- the coupled law
  have hl' : (N19_1Cor.cfW K bC).legal := by
    have := N47_2Fin.Wal.inner_eq K bC
    rwa [this] at hl
  obtain ⟨g1, g2, g3⟩ := N19_1Cor.gen_counter hK (b := bC) hbC hgf hl' hW
  have hp := N33_1FinBd.counterflow_pair hk hdd hbC hgf hW hl (N47_2Fin.Wal.inner_eq K bC).symm
  have hD : Measurable fun q : Curve × HField => (q.1.map (dilation β⁻¹), dilField (inv_pos.2 hβ) q.2) :=
    ((N61_1.measurable_cmap (N17_1Fin.dil_cont (inv_pos.2 hβ))).comp measurable_fst).prodMk ((measurable_dilField _).comp measurable_snd)
  have hp1 : HasLawOn ν (fun ω => ((drvPath (fun t => WC t ω) (ζC ω)).map (dilation β⁻¹), c.act K ω)) (paired K c.v) := by
    have e : (fun ω => ((drvPath (fun t => WC t ω) (ζC ω)).map (dilation β⁻¹), c.act K ω)) =
        (fun q : Curve × HField => (q.1.map (dilation β⁻¹), dilField (inv_pos.2 hβ) q.2)) ∘ fun ω =>
          (drvPath (fun t => WC t ω) (ζC ω), returnField (Real.pi * QuantumZipper.chiC (dual K)) (QuantumZipper.chiC (dual K)) (hC ω)) :=
      funext fun ω => by
        show _ = ((drvPath (fun t => WC t ω) (ζC ω)).map (dilation β⁻¹), dilField (inv_pos.2 hβ) (returnField _ _ (hC ω)))
        rw [← N42_3Fin.signedIn_eq, hact]
    rw [e]
    refine ⟨hD.comp_aemeasurable hp.1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hD.aemeasurable hp.1, hp.2]
    exact paired_same hK hbC hc.leg.1 hβ hv
  refine ⟨⟨measurable_snd.comp_aemeasurable hp1.1, ?_⟩, ?_, ⟨fun g => dilField (inv_pos.2 hβ) (signedIn (dual K) g),
    (measurable_dilField _).comp hsig, hact⟩⟩
  · rw [← N37_3.paired_snd hK0 hc.leg.1, ← hp1.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp1.1]
    rfl
  · -- the piece of the path
    have hG := (N47_2Fin.Wal.jointGraph_spec.2 K c.v hK0 hc.leg.1).2
    rw [← hp1.2] at hG
    have hst : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec h.gap.1
    have hste := N15_7Fin.chart_exchange hst
    rw [h.reg] at hste
    obtain ⟨p₀, hp₀, hpl⟩ := h.zero
    obtain ⟨β₁, hβ₁, hsc⟩ := N17_1Fin.chart_scale hste h.isOpen (closed_finite R) (closed_finite L) h.off (common hf h) h.cht hp₀ hpl
    have hEq := hc.chart_eq hβ hβ₁ hst hg hsc
    have hcham : c.cham = C := by
      unfold Cod.cham
      rw [hU, h0, h1, ← h.reg]
    filter_upwards [ae_of_ae_map hp1.1 hG, g3, ht, hX] with ω a1 ⟨a2, r, hr, hrW, hr0, hrp⟩ a3 ⟨x1, x2, x3⟩
    unfold Drn
    rw [hcham, x3, N17_1Fin.piece_eq h.reg h.isOpen h.gap.1 (by rw [← hpl]; exact OnePoint.coe_ne_infty _) h.cht hβ₁ hsc x1 hr x2 hr0
      (hrW ▸ a3)]
    have a1' : jointGraph ((K, c.v), c.act K ω) = (drvPath (fun t => WC t ω) (ζC ω)).map (dilation β⁻¹) := a1
    rw [a1', a2, hrp]
    have htr : r.path.trace ⊆ closure half := N4_1.trace_path_subset hr.1
    rw [N17_2Chart.map_map (isClosed_closure (s := half)).isCompact (isClosed_closure (s := half)).isCompact htr
        ((N17_1Fin.dil_cont (inv_pos.2 hβ₁)).continuousOn) (dil_half (inv_pos.2 hβ₁)) hst.1.1.2,
      N17_2Chart.map_map (isClosed_closure (s := half)).isCompact (isClosed_closure (s := half)).isCompact htr
        ((N17_1Fin.dil_cont (inv_pos.2 hβ)).continuousOn) (dil_half (inv_pos.2 hβ))
        ((sp_cont c).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange)]
    exact N17_2Chart.map_congr htr hEq

end IGBlueprint.Lib.N47_2FinLaw
