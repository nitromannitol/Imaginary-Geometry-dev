import IGBlueprint.Lib.N42_3FinObs
import IGBlueprint.Lib.N47_2FinTipCha
import InteractingSLE.Spec.Supplement.GW2GmBack

/-!
# Node 42.3: the chart of the first piece in the first paper and in the blueprint

`cht_cut1`: the chart after the first cut is the Loewner chart of the driver. `rec_key`: on the event that the first cut is
available, the record of the first paper is a function of the record of the strand, and the field after the cut, returned to the
source at infinity, is the field in the own component chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw InteractingSLE.Supp8.GB6 InteractingSLE.Sec7.StripSysField
open InteractingSLE.Restart.StagedEntrance.Strip (recOfDriver measurable_recOfDriver)
open IGBlueprint.Lib.N42_1Fin (turnW Reg)
open IGBlueprint.Lib.N40_1Fin (Fresh cut)
open IGBlueprint.Lib.N47_2FinTip
open QuantumZipper (chiC fwdMapInv logDerivFwd)

variable {k : ℝ} {b : Steps} {φ : ℝ} {s : ℝ≥0}

/-- **The chart after the first cut.** -/
theorem cht_cut1 {w₀ w : Word} {ℓ : ℝ} {f : HField} (hr : Reg w ((root w₀ ℓ f).strand k φ))
    (hs : (s : ℝ≥0∞) < ((root w₀ ℓ f).strand k φ).life) {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0)
    (he : ∀ r ∈ Icc (0 : ℝ) s, U r = ((root w₀ ℓ f).strand k φ).toDrive.realDriver r) :
    Cht k (cut (root w₀ ℓ f) k (sw φ s)) (Chart.id.loewner U s) f := by
  set a := (root w₀ ℓ f).strand k φ with ha
  have hT : (0 : ℝ) ≤ s := NNReal.coe_nonneg _
  have hz : fwdMapInv U s = a.unzip s :=
    Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hU hr.drv s.coe_nonneg he
  have hL : logDerivFwd U s = logDerivFwd a.toDrive.realDriver s :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.coe_nonneg he
  have hc := N40_1Fin.conf_unzip hr hs.le
  refine ⟨Chart.isConformal_id.loewner hU hU0 hT,
    Chart.isConformal_id.continuousOn_loewner_lift continuousOn_const hU hU0 hT,
    fun z hzH => ?_, ?_⟩
  · show a.zipChart s (pt z) = pt (fwdMapInv U s z)
    rw [hz, (hr.unzip hs.le).1 z hzH]
  · show a.active k f s = _
    rw [N40_1Fin.active_eq]
    refine N42_1Fin.pullAdd_congr (fun z hzH => ?_) (fun z hzH => ?_) f
    · show a.unzip s z = fwdMapInv U s z
      rw [hz]
    · show chi k * (logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im =
        chi k * ((logDerivFwd U s (fwdMapInv U s z)).im + 0)
      rw [hz, hL, add_zero]

/-- The record of the first paper, as a function of the record of the strand. -/
def rho (s : ℝ≥0) (p : Unit × (Stage × Bool)) : RecData := recOfDriver s p.2.1.W

theorem measurable_rho : Measurable (rho s) :=
  (measurable_recOfDriver s).comp (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp
    (N2_3.measurable_toDrive.comp (measurable_fst.comp measurable_snd)))

/-- The field after the cut, returned to the source at infinity. -/
def hc (k : ℝ) (b : Steps) (φ : ℝ) (s : ℝ≥0) (ω : HField) : HField := returnField (π * chiC k) (chiC k) (fd k b φ s ω)

theorem measurable_hc : Measurable (hc k b φ s) := (measurable_returnField _ _).comp measurable_fd

/-- What holds at one sample on which the first cut is available. -/
structure RecK (k : ℝ) (b : Steps) (φ : ℝ) (s : ℝ≥0) (E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞) (ω : HField) : Prop where
  rc : gb6Rec s (fun t ω => (E ω).1 t) (fun ω => (E ω).2) ω = rho s (ob k b φ s ω)
  tr : IsChartTransport (ownComponentChart (fun r : ℝ => (E ω).1 r.toNNReal) s) (-1) (-(π * chiC k)) (chiC (16 / k)) ω
    (hc k b φ s ω)
  map : ∀ z ∈ IGBlueprint.H, pt ((ownComponentChart (fun r : ℝ => (E ω).1 r.toNNReal) s).2.1 z) =
    (cut (c0 k b ω) k (sw φ s)).chart (pt (-z⁻¹))

theorem rec_key (hk : flowing k) (hb : b.valid) (φ : ℝ) (hs : 0 < s) {E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞} {α : HField → ℝ≥0 → ℂ}
    (hF : IsFlowLineDriver k b.value b.changes φ b.law id (fun t ω => (E ω).1 t) (fun ω => (E ω).2))
    (hα : ∀ᵐ ω ∂b.law, IsGeneratingTrace (E ω).1 (E ω).2 (α ω) ∧ Flo k (c0 k b ω) φ (E ω) (α ω)) :
    ∀ᵐ ω ∂b.law, (c0 k b ω).available k (sw φ s) → RecK k b φ s E ω := by
  filter_upwards [hα, ob_key hk hb φ s, ae_gb6RecGood hF (hα.mono fun ω h => h.1) s, ae_driver_zero_continuousOn hF]
    with ω ⟨a1, a2⟩ a3 a4 a5 ha
  have hsl := ((a2.av hs).1 ha).1
  have hrun := ha.1
  obtain ⟨b1, b2, -⟩ := a3.2 ha
  obtain ⟨⟨-, c2, -⟩, c3, c4⟩ := a4 hsl
  obtain ⟨g1, g2⟩ := a2.reg hrun
  have hW : ∀ r : ℝ≥0, r ≤ s → (E ω).1 r = ((c0 k b ω).strand k φ).W r := fun r hr =>
    (a2.eq hrun r ((ENNReal.coe_le_coe.2 hr).trans_lt hsl)).1
  set r := gb6Rec s (fun t ω => (E ω).1 t) (fun ω => (E ω).2) ω with hr
  have h1 : Cht k (cut (c0 k b ω) k (sw φ s)) (Chart.id.loewner (rdrv r) s) ω := by
    refine cht_cut1 g1 (by rw [← a2.life hrun]; exact hsl) (continuous_rdrv r) (rdrv_zero r) fun x hx => ?_
    refine (rdrv_recOf_cfE s (W := fun t ω => (E ω).1 t) (ζ := fun ω => (E ω).2) a5.1 a5.2 hsl hx.2).trans ?_
    exact hW _ (Real.toNNReal_le_iff_le_coe.2 hx.2)
  have h2 := isChartTransport_recField k r ω
  rw [recChart_eq, c4] at h2
  have h3 := h1.transport h2
  rw [h3, ← b2] at h2
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · refine c3.trans ?_
    rw [← Theorem14.GW2TipSystem.Gm.recOfDriver_eq_recOf]
    show _ = recOfDriver s (ob k b φ s ω).2.1.W
    rw [b1]
    refine Prod.ext (funext fun q => ?_) rfl
    show (E ω).1 (min (q : ℝ).toNNReal s) = ((c0 k b ω).strand k φ).W (min s (min (q : ℝ).toNNReal s))
    rw [min_eq_right (min_le_right _ _), hW _ (min_le_right _ _)]
  · have h4 := isChartTransport_ownComponentChart_returnField hk.1 (continuous_rdrv r) (rdrv_zero r) s.coe_nonneg h2
    rw [c2] at h4
    exact h4
  · rw [← c2, h1.map _ (negInv_mem_H hz)]
    rfl

end IGBlueprint.Lib.N42_3Fin
