import IGBlueprint.Lib.N78_MotGeo
import IGBlueprint.Lib.N78_MotCnf
import IGBlueprint.Lib.N78_MocFbs
import IGBlueprint.Lib.N43_5FinInB
import IGBlueprint.Lib.N78_McoTwo

/-!
# Node 78.1, `ContThinStep`: the continuation of a seed line is thin

In one fibre of the seed line (`N78_Moc.Fibre`) the continuation is the image of a boundary line of a fixed word under the fixed chart of the slit. Its trace is
thin by `thin_image` and `chordal_point`, up to the slit, which is thin by `SeedThinStep`. `contThinStep_of`: **`ContThinStep`**, from `SeedThinStep` and the
measurable version of the continuation in `ContKernStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mot

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib Conf)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N78_Mco (nearSet ThinIn SeedThinStep)

theorem thinIn_mono {A B : Set ℂ} (h : A ⊆ B) (hB : ThinIn B) : ThinIn A := fun K hK hKH => by
  obtain ⟨α, C, hα, hC⟩ := hB K hK hKH
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show nearSet K A ε ⊆ nearSet K B ε from fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨h hy.1, hy.2⟩⟩)).trans (hC ε hε)⟩

theorem trace_const' (s : Sph) : (Curve.const s).trace = {s} := N7_3Base.curve_trace_const s

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem meas_half : MeasurableSet {c : Curve | c.trace ⊆ closure half} := (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end

/-- The stem of the arrival is the seed line. -/
theorem stem_seed {q : ℝ} {w : Word} {z : ℂ} (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, (arr q w z h).stem = seedCurve q w z 0 h := by
  obtain ⟨hv, -, -⟩ := n43_2 q 0 (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid _ _) hz
  have hs : SeedLine q w z 0 (halfRay q 0 (N7_1H.stepsOf q w) z) := by
    refine ⟨hv.1, ?_⟩
    have hm : (N7_1H.stepsOf q w).mean = w.mean q := by
      show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) (N7_1H.marksF w : Set ℝ)) = _
      rw [N7_1H.coe_marksF]
      rfl
    have h1 := Eq.mp (ite_eq_right (c := (Background.proper hWin (N7_1H.stepsOf q w).mean).U = ⊤) N25_6Fin.hWin_ne_top) hv.2.2.2
    rw [N43_2Fin.law_stepsOf w, hm] at h1
    exact h1
  filter_upwards [N78_Mco.seedLine_unique hq hz hs (N78_Msp.seedLine_all hq w hz 0)] with h h1
  show Ray.limitPath hWin z (halfRay q 0 (N7_1H.stepsOf q w) z h) = _
  rw [h1]; rfl

/-- The boundary line of the field has the law `chordal`. -/
theorem joint_law {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (w.field k).map (fun h => jointGraph ((k, w), h)) = chordal k w := by
  have h1 := N47_2Fin.Wal.jointGraph_spec.2 k w hk hw
  rw [← N4_1.paired_snd' hk hw, ← N15_6.paired_fst hk hw, Measure.map_map h1.1 measurable_snd]
  exact Measure.map_congr h1.2

/-- Conformal maps have holomorphic inverses. -/
theorem conf_inv {U : ℂ → ℂ} (hU : Conf U) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (U '' QuantumZipper.H) ∧ ∀ u ∈ QuantumZipper.H, g (U u) = u :=
  ⟨_, QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H hU.hol hU.inj, fun _ hu =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H hU.hol hU.inj hu⟩

/-- **The image of a boundary line under the chart of a slit is thin.** -/
theorem slit_thin {q : ℝ} (hq : flowing q) {v : Word} (hv : v.ready) (hh : ∀ᵐ c ∂chordal q v, c.trace ⊆ closure half)
    {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (y : ℝ) (hL : ThinIn L.finiteTrace) :
    ∀ᵐ c ∂chordal q v, ThinIn (c.map (Fy L y)).finiteTrace := by
  obtain ⟨a, C, ha, hC, hone⟩ := chordal_point hq.1 hq.2 hv
  have hp : IsProbabilityMeasure (chordal q v) := by
    rw [← joint_law hq.1 hv.1]
    exact (Measure.isProbabilityMeasure_map_iff (N47_2Fin.Wal.jointGraph_spec.2 q v hq.1 hv.1).1.aemeasurable).2 (N78_Moc.prob_word q v)
  have hU := Uy_conf S y
  obtain ⟨g, hg, hgU⟩ := conf_inv hU
  have hVo : IsOpen (Uy L y '' QuantumZipper.H) := hU.isOpen QuantumZipper.isOpen_H subset_rfl
  refine thin_image (V := Uy L y '' QuantumZipper.H) (L := L.finiteTrace) (g := g) ha hC hone hVo hg ?_ hL ?_
  · rintro _ ⟨u, hu, rfl⟩; rw [hgU u hu]; exact hu
  filter_upwards [hh] with c hc x r hb w hw hwb
  obtain ⟨hD, hdis, -, hun⟩ := Dy_facts S y
  have hw' : pt w ∈ (c.map (Fy L y)).trace := hw
  rw [N19_2.trace_map_eq hc (Fy_cont S y)] at hw'
  obtain ⟨s, hs, hsw⟩ := hw'
  have hsh : s ∈ half := by
    by_contra h
    rcases Fy_bdry S y (hc hs) h with h1 | ⟨w', h1, -, h2⟩
    · rw [h1] at hsw; exact OnePoint.coe_ne_infty _ hsw.symm
    · rw [h1] at hsw; exact h2 (OnePoint.coe_injective hsw ▸ hb hwb)
  obtain ⟨u, hu, rfl⟩ := hsh
  rw [Fy_pt S y hu] at hsw
  have e1 : Uy L y u = w := OnePoint.coe_injective hsw
  refine ⟨?_, by rw [← e1, hgU u hu]; exact hs⟩
  refine (convex_ball x r).isPreconnected.subset_left_of_subset_union hVo hD hdis.symm ?_ ⟨w, hwb, u, hu, e1⟩
  rw [union_comm]
  exact hb.trans (le_of_eq hun.symm)

variable {q : ℝ} {w : Word} {z : ℂ}

/-- **The continuation is thin in one fibre.** -/
theorem fibre_thin (hq : flowing q) (hw : w.legal) {h₀ : HField} (F : Fibre q w z h₀) (hL : ThinIn (arr q w z h₀).stem.finiteTrace) :
    ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, ThinIn (contLine q w z h).finiteTrace := by
  by_cases hG : Goes (arr q w z h₀)
  swap
  · filter_upwards [F.same] with h ⟨_, h1, h2⟩
    have e : contLine q w z h = Curve.const (arr q w z h).stem.finish := by
      unfold contLine; exact ite_eq_right fun h3 => hG (h2.1 h3)
    rw [e, h1]
    refine thinIn_mono (fun v hv => ?_) hL
    have h3 : pt v ∈ (Curve.const (arr q w z h₀).stem.finish).trace := hv
    rw [trace_const'] at h3
    show pt v ∈ (arr q w z h₀).stem.trace
    rw [h3]; exact N7_3Fin.finish_mem _
  obtain ⟨S, hc, hlaw, hae⟩ := F.goes hG
  obtain ⟨hv, hcum⟩ := corner_word hq hw S hG
  set L := (arr q w z h₀).stem
  set y := cor q w z h₀
  set v := contWord q w z h₀
  have hU := Uy_conf S y
  have hspec := N47_2Fin.Wal.jointGraph_spec.2 q v hq.1 hv.1
  have hJ : (fib (w.field q) (cod q w z) h₀).map (fun h => jointGraph ((q, v), pullAdd hWin (Uy L y) (my q L y) h)) = chordal q v := by
    rw [← joint_law hq.1 hv.1, ← hlaw, Measure.map_map hspec.1 (hU.meas_pull hc)]; rfl
  have hJm : AEMeasurable (fun h => jointGraph ((q, v), pullAdd hWin (Uy L y) (my q L y) h)) (fib (w.field q) (cod q w z) h₀) :=
    (hspec.1.comp (hU.meas_pull hc)).aemeasurable
  have hh : ∀ᵐ c ∂chordal q v, c.trace ⊆ closure half := by
    have h1 : ∀ᵐ h ∂v.field q, (jointGraph ((q, v), h)).trace ⊆ closure half := by
      filter_upwards [ae_inn hq hv hcum, N47_3Fin.graph_joint hq.1 hv.1] with h h1 h2
      rw [← h2]; exact h1.sub
    rw [← joint_law hq.1 hv.1]
    exact (ae_map_iff hspec.1.aemeasurable meas_half).2 h1
  have h1 := slit_thin hq hv hh S y hL
  rw [← hJ] at h1 hh
  filter_upwards [ae_of_ae_map hJm h1, ae_of_ae_map hJm hh, hae, F.same] with h a1 a2 ⟨b1, b2, b3⟩ ⟨_, c1, c2⟩
  have e : contLine q w z h = ((jointGraph ((q, contWord q w z h), contField q w z h)).map (translate ((cor q w z h : ℝ) : ℂ))).map (arr q w z h).stem.hydroChart := by
    unfold contLine; exact ite_eq_left (c2.2 hG)
  rw [e, b1, b2, b3, c1, Fy_map S y a2]
  exact a1

/-- **`ContThinStep`**, from the thinness of the seed lines and the measurable version of the continuation. -/
theorem contThinStep_of (hS : SeedThinStep) (hK : ContKernStep) : ContThinStep := by
  intro p hp j z hz
  have hq := hp.1
  have hw := moving_legal hp j
  obtain ⟨Cn, -, hCn, hae, -⟩ := hK p.q (movingWord p j) z hq hw hz
  have hP := N78_Moc.prob_word p.q (movingWord p j)
  refine N43_5Fin.ae_of_fib (d := cod p.q (movingWord p j) z) ?_ ?_
  · refine ((hCn measurable_thin).nullMeasurableSet).congr ?_
    filter_upwards [hae] with h h1
    show (ThinIn (Cn h).finiteTrace) = (ThinIn (contLine p.q (movingWord p j) z h).finiteTrace)
    rw [h1.1]
  · filter_upwards [fibres (w := movingWord p j) hq hz, hS p.q hq (movingWord p j) z hz 0, stem_seed (w := movingWord p j) hq hz] with h₀ F h1 h2
    exact fibre_thin hq hw F (by rw [h2]; exact h1)

end IGBlueprint.Lib.N78_Mot
