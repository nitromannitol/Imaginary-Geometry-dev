import IGBlueprint.Lib.N24_2FinSurv
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N21_2FinBase
import IGBlueprint.Lib.N35_2FinCls

/-!
# Node 24.2: the words met along the flow

The words read at positive times stay in the class `Cls a ε` of the initial word, so they are legal,
their radial paths never die, and the conditional laws at a deterministic time satisfy the frozen
`DiskSurvival` at almost every cut word (`kappa_surv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N35_2Fin (Cls Good ae_good)

variable {q μ b C ε : ℝ} {a e : CircleWord} {r : Radial}

theorem legal_of_cls (hε : 0 < ε) (h : Cls a ε e) : e.legal :=
  ⟨h.ord, fun x _ => ⟨by linarith [h.low x], by linarith [h.high x]⟩⟩

/-- The path facts used at a word of the class. -/
structure Rg (q μ : ℝ) (a : CircleWord) (ε : ℝ) (e : CircleWord) (r : Radial) : Prop where
  gp : Gp q μ e r
  good : Good a ε q μ r
  start : r.atCut a 0 = e

theorem ae_rg (hq : 0 < q) (hε : 0 < ε) (h : Cls a ε e) : ∀ᵐ r ∂radial q μ e, Rg q μ a ε e r := by
  have h1 := ae_good (μ := μ) hq hε h
  filter_upwards [h1, ae_gp (μ := μ) hq (legal_of_cls hε h) (h1.mono fun r hr => hr.1.life)] with r h2 h3
  exact ⟨h3, h2.1, h2.2⟩

theorem Rg.tip_cont (h : Rg q μ a ε e r) : Continuous r.tip := by
  have h1 := h.good.valid.1
  rw [h.gp.life] at h1
  exact continuousOn_univ.1 (h1.mono fun t _ => ENNReal.coe_lt_top)

theorem Rg.W_zero (h : Rg q μ a ε e r) : r.W 0 = e.w := by
  rw [← h.start]; rfl

/-- The word read at time `s` is again in the class. -/
theorem ae_wd {P : Measure DiskPair} [IsProbabilityMeasure P] (h : ∀ᵐ x ∂P, Rg q μ a ε e x.1)
    (s : ℝ≥0) : ∀ᵐ z ∂P.map (fun x => cod s x.1), Cls a ε (wd a s z) := by
  refine ae_map_of_ae' (measurable_cod1 s) (stdAe_pair (h.mono fun _ h => h.gp.cset)) (stdAe_std _) ?_
  filter_upwards [h] with x hx
  rw [wd_cod hx.gp.cset hx.gp.life]
  exact hx.good.cut s

/-- **The conditional laws survive.** -/
theorem kappa_surv {L : CircleWord → Measure DiskPair} (hq : 0 < q) (hL : DiskKernels q b C L)
    (hε : 0 < ε) (ha : Cls a ε a) {P : Measure DiskPair} (hP : Core q (b/Real.sqrt q) a (L a) P)
    (s : ℚ≥0) {κ : Kernel RadialCode DiskPair} [IsMarkovKernel κ]
    (hκ : GivenL P (fun x => cod s x.1) (Rm (a.strength q) (chi q) b s) κ) :
    ∀ᵐ z ∂P.map (fun x => cod s x.1), Cls a ε (wd a s z) ∧ DiskSurvival q b C (wd a s z) (κ z) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_fibre hL.1
  have := hP.prob
  have hr := ae_rg (μ := b/Real.sqrt q) hq hε ha
  have hg := hr.mono fun r hr => hr.gp
  filter_upwards [core_rest hL ha.ord hK hg hP s hκ, ae_wd (ae_pair hP.fst hr) s] with z h1 h2
  have hr' := ae_rg (μ := b/Real.sqrt q) hq hε h2
  exact ⟨h2, survival_of_core hq h2.ord hL (hr'.mono fun r hr => hr.gp) (hr'.mono fun r hr => hr.tip_cont) h1⟩

end IGBlueprint.Lib.N24_2Fin
