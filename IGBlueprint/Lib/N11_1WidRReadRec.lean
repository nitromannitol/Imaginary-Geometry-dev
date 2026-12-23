import IGBlueprint.Lib.N11_1RepReadRec
import IGBlueprint.Lib.N11_1WidRRec
import IGBlueprint.Lib.N11_1WidRBank
import IGBlueprint.Lib.N11_1WidRDefs

/-! # Node 11.1 for wider gates, the law of the field given the record: the record is measurable -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin (half_compact)
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N11_1FinHit
open IGBlueprint.Lib.N11_1FinRec (stops exists_cpl)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe cutE_life tendsto_cutE measurable_limU)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N4_1Kernel (ev_of_good)

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {S : PrefixStop}

section Evolution

variable {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem into_back (hP : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) :
    (e.map P.core).map P.into = e := by
  rw [N17_2Chart.map_map half_compact (kc_compact hP) he (core_cont hP) (mapsTo_image _ _) (into_cont hP)]
  refine (N17_2Chart.map_congr (g := id) he fun q hq => ?_).trans (N1_1.map_id e)
  have h1 := N14_1.inverseOn_spec (f := P.core) (mem_image_of_mem P.core hq)
  exact N11_1FinFin.core_inj hP h1.1 hq h1.2

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

attribute [-instance] curveTopology

/-- **The record is a function of the past of the stops.** -/
theorem exists_past (hk : ordinary k) (hP : P.valid N B δ) (hS : S.Valid) (hG : Good k P.d.w Q F X β) :
    ∃ e : Ω → Curve, Measurable[⨆ i, (stops hk.1 hP.1.1 hG (dec_up hP hS) i).measurableSpace] e ∧
      ∀ᵐ ω ∂Q, e ω = P.read S (X ω).path := by
  have hw : P.d.w.ready := hP.1.1
  have hgen : ∀ᵐ ω ∂Q, (X ω).generated := hG.reg.mono fun _ h => h.2
  choose c hc hc' using fun i => N11_1FinWord.measurable_cut (σ := fun ω => stopN (Dec P S) i (X ω))
    (ev_of_good hG) hG.meas hgen (stops hk.1 hw hG (dec_up hP hS) i)
  have hp : Measurable[⨆ i, (stops hk.1 hw hG (dec_up hP hS) i).measurableSpace] fun ω i => c i ω :=
    @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun i => (hc i).mono (le_iSup (fun i =>
      (stops hk.1 hw hG (dec_up hP hS) i).measurableSpace) i) le_rfl
  refine ⟨fun ω => mapOnTrace (Kc P) P.into (limUnder atTop fun i => c i ω),
    ((measurable_mapOnTrace (kc_compact hP) (into_cont hP)).comp measurable_limU).comp hp, ?_⟩
  filter_upwards [rd_fine hk hw hG] with ω hf
  obtain ⟨h1, -, h2⟩ := read_cut hP hS hf.reg hf.simple.1
  have h3 : limUnder atTop (fun i => c i ω) = (P.read S (X ω).path).map P.core := by
    rw [← h2]
    refine Tendsto.limUnder_eq ((tendsto_cutE hf.reg.gen (stop_le_life (Dec P S) (X ω))).congr fun i => ?_)
    exact (hc' i ω hf.reg.gen).symm
  show mapOnTrace (Kc P) P.into (limUnder atTop fun i => c i ω) = _
  rw [h3, mapOnTrace_apply (show _ ⊆ Kc P from (trace_core hP h1).subset.trans (image_mono h1)),
    into_back hP h1]

end

/-- **The record is almost surely a measurable function of the path.** -/
theorem exists_rd [StandardBorelSpace Ω] (hk : ordinary k) (hP : P.valid N B δ) (hS : S.Valid)
    (hG : Good k P.d.w Q F X β) :
    ∃ r : Curve → Curve, Measurable r ∧ ∀ᵐ c ∂chordal k P.d.w, r c = P.read S c ∧
      ∃ a, Fine P.d.w a ∧ a.path = c := by
  have hw : P.d.w.ready := hP.1.1
  have hQ : IsProbabilityMeasure Q := hG.evol.1
  obtain ⟨e, he, he'⟩ := exists_past hk hP hS hG
  have hle : (⨆ i, (stops hk.1 hw hG (dec_up hP hS) i).measurableSpace) ≤ mΩ :=
    iSup_le fun i => N2_2Integrand.stop_le _
  have hA : ∀ᵐ ω ∂Q, ω ∈ {ω | pth X ω = (X ω).path ∧ e ω = P.read S (X ω).path} := by
    filter_upwards [he', hG.reg] with ω h1 h2
    exact ⟨pth_eq h2.2, h1⟩
  have : Nonempty Curve := ⟨Curve.const (pt 0)⟩
  obtain ⟨r, hr, hr'⟩ := N11_1FinFac.factor (P := Q) (pth_meas hG) (he.mono hle le_rfl) hA
    fun x hx y hy hxy => by rw [hx.2, hy.2, ← hx.1, ← hy.1, hxy]
  refine ⟨r, hr, ?_⟩
  rw [← pth_law hk hw hG]
  filter_upwards [rd_fib (pth_meas hG).aemeasurable (hA.and (hr'.and (rd_fine hk hw hG)))] with c hc
  obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hc
  refine ⟨?_, X ω, h3, h1.1.symm⟩
  rw [← h2, h1.2, h1.1]

end Evolution

/-! ### The confined records -/

/-- The records off the excluded gates. -/
def Dn (P : Partition n) : Set Curve :=
  {e | Disjoint (mapOnTrace (closure half) P.core e).trace P.excluded}

theorem excluded_eq (P : Partition n) : P.excluded = ⋃ p : Fin n × ℕ,
    P.gate p.1 '' (Icc (-(4 - 1 / ((p.2 : ℝ) + 1))) (4 - 1 / ((p.2 : ℝ) + 1)) ×ℂ Icc 0 Hh) := by
  have e : withRails = ⋃ m : ℕ, (Icc (-(4 - 1 / ((m : ℝ) + 1))) (4 - 1 / ((m : ℝ) + 1)) ×ℂ Icc 0 Hh) := by
    ext z
    simp only [mem_iUnion, Complex.mem_reProdIm]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
      exact ⟨m, abs_le.1 (by linarith), h2⟩
    · rintro ⟨m, h1, h2⟩
      have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h4 := abs_le.2 h1
      exact ⟨by linarith, h2⟩
  ext q
  simp only [Partition.excluded, e, image_iUnion, mem_iUnion, Prod.exists]

theorem dn_meas (hP : P.valid N B δ) : MeasurableSet (Dn P) := by
  have h1 : MeasurableSet {c : Curve | Disjoint c.trace P.excluded} := by
    rw [excluded_eq]
    simp only [disjoint_iUnion_right, ofPred_forall]
    refine MeasurableSet.iInter fun p => N19_1Rep.meas_miss ?_
    refine (IsCompact.image_of_continuousOn (isCompact_Icc.reProdIm isCompact_Icc) ?_).isClosed
    refine (hP.2.2.1 p.1).1.mono fun z hz => ?_
    have h3 : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
    have h4 := abs_le.2 hz.1
    exact ⟨by linarith, hz.2⟩
  exact (measurable_mapOnTrace half_compact (core_cont hP)) h1

theorem conf_iff (hP : P.valid N B δ) (hS : S.Valid) {a : Stage} (ha : Fine P.d.w a) :
    P.confined S a.path ↔ P.read S a.path ∈ Dn P := by
  obtain ⟨h1, h2, -⟩ := read_cut hP hS ha.reg ha.simple.1
  show _ ∧ _ ↔ Disjoint _ _
  rw [mapOnTrace_apply h1]
  exact ⟨fun h => h.2, fun h => ⟨h2, h⟩⟩

end IGBlueprint.Lib.Wid.N11_1Rep
