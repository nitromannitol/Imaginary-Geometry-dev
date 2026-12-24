import IGBlueprint.Lib.N78_MvcReg
import IGBlueprint.Lib.N78_MvcUnm
import IGBlueprint.Lib.N78_KmcFin
import IGBlueprint.Lib.N78_MvpSam
import IGBlueprint.Lib.N78_MocPth
import IGBlueprint.Lib.N78_MvaRec
import IGBlueprint.Lib.N78_Mae
import IGBlueprint.Lib.N40_1FinLaw

/-!
# Node 78.1: `PathWideStep'`

The set of good pairs (`goodSet`) consists of the pairs with a regular run whose means have limits off the path, with a locally integrable `flowMean` and the
values of the word at the walls. It is universally measurable (`um_good`), it has full measure for each ready word (`ae_run`, `ae_loc`, `ae_wall`), and on it
the values at the sides hold for every run (`wide_of`, from `N78_Mvp.wideSides_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N4_5K (offTr)

variable {q : ℝ} {v : Word} {c : Curve} {a : Stage}

/-- A universally measurable condition passes to the image law. -/
theorem UMeas.ae_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {A : Set Y} (hA : UMeas A) {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y}
    (hf : AEMeasurable f μ) (h : ∀ᵐ x ∂μ, f x ∈ A) : ∀ᵐ y ∂μ.map f, y ∈ A := by
  have hn := hA.compl (μ.map f) (Measure.isFiniteMeasure_map μ f)
  show μ.map f Aᶜ = 0
  rw [Measure.map_apply₀ hf hn]
  exact h

/-- The good pairs, seen through a reader `R` of the runs on the set `G`. -/
def goodSet (q : ℝ) (G : Set (Word × Curve)) (R : Word × Curve → Cod) : Set (Word × Curve) :=
  ((G ∩ {p | RegQ p.1 (dcd (R p))}) ∩
    {p | ∀ z : ℂ, z ∈ (offTr p.2 : Set ℂ) → ∃ l : ℝ, Tendsto (fun u : Par => val q ((u : ℚ) : ℝ) (p.1, z, R p)) atTop (𝓝 l)}) ∩
  ({p | LocallyIntegrableOn (flowMean q p.1 p.2) (points hWin)} ∩ {p | WallQ q p.1 p.2})

theorem um_good (hq : flowing q) {G : Set (Word × Curve)} (hG : MeasurableSet G) {R : Word × Curve → Cod} (hR : Measurable R) : UMeas (goodSet q G R) := by
  have h1 : MeasurableSet {p : Word × Curve | LocallyIntegrableOn (flowMean q p.1 p.2) (points hWin)} :=
    N78_KmvR.measurableSet_loc (M := fun p : Word × Curve => flowMean q p.1 p.2) ((flowMeas q hq.1 hq.2).comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (((UMeas.of hG).inter (um_reg hR)).inter (um_lims hR)).inter ((UMeas.of h1).inter (um_wall hq))

/-- **The values on the good set.** -/
theorem wide_of {G : Set (Word × Curve)} {R : Word × Curve → Cod} (hGR : ∀ p ∈ G, IsRunOf p.1 p.2 (dcd (R p))) (hv : v.ready) (h : (v, c) ∈ goodSet q G R) :
    WideGood q v c := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  have hr : IsRunOf v c (dcd (R (v, c))) := hGR _ h1
  obtain ⟨hR, hl⟩ := reg_ofQ hv.1 hr h2
  have hF := facts_of hR
  have hp : (dcd (R (v, c))).path = c := hr.2.2.2
  have hr' : IsRunOf v (dcd (R (v, c))).path (dcd (R (v, c))) := ⟨hr.1, hr.2.1, hr.2.2.1, rfl⟩
  have hL : Lims q v (dcd (R (v, c))) := fun z hz => by
    obtain ⟨l, h6⟩ := h3 z (by rw [hp] at hz; exact hz)
    exact ⟨l, (lim_iff hF hl (N4_5K.offTr_sub _ hz) l).2 h6⟩
  have hH := harm_of hF hr' hl hL
  have hS := N78_Mvp.wideSides_det (env_of hF hR hv.1 hr' hl hL)
  rw [hp] at hH hS
  exact ⟨hH, h4, wall_ofQ hH h5, hS⟩

/-- **Almost every line has a regular run whose means have limits.** -/
theorem ae_run (hq : flowing q) (hv : v.ready) {G : Set (Word × Curve)} (hG : MeasurableSet G) {R : Word × Curve → Cod} (hR : Measurable R)
    (hGi : ∀ p, p ∈ G ↔ ∃ a, IsRunOf p.1 p.2 a) (hGR : ∀ p ∈ G, IsRunOf p.1 p.2 (dcd (R p))) :
    ∀ᵐ h ∂v.field q, (v, graphPath q v h) ∈ (G ∩ {p | RegQ p.1 (dcd (R p))}) ∩
      {p | ∀ z : ℂ, z ∈ (offTr p.2 : Set ℂ) → ∃ l : ℝ, Tendsto (fun u : Par => val q ((u : ℚ) : ℝ) (p.1, z, R p)) atTop (𝓝 l)} := by
  set A := (G ∩ {p : Word × Curve | RegQ p.1 (dcd (R p))}) ∩
      {p | ∀ z : ℂ, z ∈ (offTr p.2 : Set ℂ) → ∃ l : ℝ, Tendsto (fun u : Par => val q ((u : ℚ) : ℝ) (p.1, z, R p)) atTop (𝓝 l)} with hA
  have hU : UMeas ((fun c : Curve => (v, c)) ⁻¹' A) := (((UMeas.of hG).inter (um_reg hR)).inter (um_lims hR)).pre measurable_prodMk_left
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q v (coupled q v) :=
    Classical.epsilon_spec (n2_3.1 q hq.1 v hv.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts v (X ω) := (N78_Kmv.ae_facts ⟨hq.1, hq.2.le⟩ hv hC hXm hfg).mono fun _ h => h.1
  have hreg : ∀ᵐ ω ∂e.law, Reg v (X ω) ∧ 0 < (X ω).life := by
    have h1 := N40_1Fin.ae_reg hq hv
    rw [← N4_5ZN.map_stageLaw hq.1 hv.1 hC hXm hfg] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hω : ∀ᵐ ω ∂e.law, (v, (X ω).path) ∈ A := by
    filter_upwards [hF, hreg, hC.2.1.1.2.2.2.2, N78_Kmc.mean_conv hq.1 hv hC hF] with ω a1 ⟨a2, a3⟩ a4 a5
    have hr := N78_Kmv.run_of a1 a4
    have hg : (v, (X ω).path) ∈ G := (hGi _).2 ⟨_, hr⟩
    have hr2 := hGR _ hg
    have he : dcd (R (v, (X ω).path)) = X ω := run_eq (isRunOf_iff.1 hr2).1 (isRunOf_iff.1 hr).1 hr2.2.2.2
    refine ⟨⟨hg, by show RegQ v (dcd (R (v, (X ω).path))); rw [he]; exact regQ_of hv.1 hr a2 a3⟩, fun z hz => ?_⟩
    obtain ⟨r, m, h1, h2⟩ := a5 z hz
    refine ⟨m z, (lim_iff (by rw [he]; exact a1) (by rw [he]; exact a3) (N4_5K.offTr_sub _ hz) _).1 ?_⟩
    rw [he]
    exact h2.tendsto_at (mem_ball_self h1)
  have h1 := N37_3.aemeasurable_pathPair hq.1 hv.1
  have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
  rw [← hlaw] at h1
  have hZ : AEMeasurable (fun ω => ((X ω).path, h ω)) e.law := h1.comp_measurable hXh
  have h2 : (v.field q).map (graphPath q v) = e.law.map fun ω => (X ω).path := by
    rw [N78_Mae.graph_law hq.1 hv.1, ← N15_6.paired_fst hq.1 hv.1]
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable h1 hXh.aemeasurable]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ
  have h3 := hU.ae_map (measurable_fst.comp_aemeasurable hZ) hω
  exact ae_of_ae_map (N47_3Fin.graph_spec hq.1 hv.1).1.aemeasurable (h2 ▸ h3)

/-- Almost surely the mean is locally integrable and has the values of the word at the walls. -/
theorem ae_wall (hq : flowing q) (hv : v.ready) :
    ∀ᵐ h ∂v.field q, LocallyIntegrableOn (flowMean q v (graphPath q v h)) (points hWin) ∧ WallQ q v (graphPath q v h) := by
  have hG : FieldGraph q v (graphPath q v) := N47_3Fin.graph_spec hq.1 hv.1
  have hst : ∀ᵐ h ∂v.field q, (graphPath q v h).start = pt 0 := (N7_4Fin.ae_line ⟨hq.1, hq.2.le⟩ hv).mono fun _ h => h.zero
  obtain ⟨g, Rg, hW⟩ := N78_Mva.rec_of_kern hG.1 (S := Curve.finiteTrace) (fun O hO => N78_Moc.trace_sets hO)
    (fun y => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) (N78_Moc.path_kern hq hv) (by
      filter_upwards [N78_Mse.graph_thin hq.1 hq.2 hv hG, hst] with h a b
      refine ⟨a, N78_Mse.attached_curve ?_⟩
      rw [b]
      rintro ⟨x, hx, hx'⟩
      have : x = 0 := OnePoint.coe_injective hx'
      rw [this] at hx
      exact lt_irrefl (0 : ℝ) hx)
  have hs := N78_Mvp.same_mean hq hv isClosed_empty (g := g) (by simpa only [N78_Kmn.through_none] using Rg)
  simp only [N78_Kmn.through_none] at hs
  obtain ⟨-, m2, -⟩ := N78_Kme.flowMean_stopped q hq.1 hq.2 v hv ∅ isClosed_empty
  simp only [N78_Kmn.through_none] at m2
  rw [← N78_Moc.graph_law hq hv] at m2
  have m2' := ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable m2
  filter_upwards [hs, hW, m2'] with h a b d
  refine ⟨d.1, wallQ_of fun t ht => (b t ht).congr' ?_⟩
  rw [(ChartChoice.isClosed_finiteTrace _).closure_eq] at ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((ChartChoice.isClosed_finiteTrace _).isOpen_compl.mem_nhds ht)] with u h1 h2
  rw [a ⟨h1, h2⟩]

/-- **`PathWideStep'`.** -/
theorem pathWideStep' : PathWideStep' := fun q hq => by
  obtain ⟨G, R, hG, hR, hGi, hGR⟩ := exists_reader
  refine ⟨goodSet q G R, um_good hq hG hR, fun v hv => ?_, fun v c hv h => wide_of hGR hv h⟩
  filter_upwards [ae_run hq hv hG hR hGi hGR, ae_wall hq hv] with h a b
  exact ⟨a, b⟩

end IGBlueprint.Lib.N78_Mvc
