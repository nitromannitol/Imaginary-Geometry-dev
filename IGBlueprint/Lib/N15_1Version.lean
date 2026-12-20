import IGBlueprint.Lib.N15_1RepeatMeas
import InteractingSLE.Spec.Supplement.SBTail2SidePhys
import InteractingSLE.Spec.Theorem14

/-! Simultaneous versions of both walks. On a conull measurable set the
driver and all force coordinates are live at every finite time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE InteractingSLE.Theorem14

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_good_version [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ f : Ω → Ω, Measurable f ∧ f =ᵐ[P] id ∧ ∀ ω, p (f ω) := by
  classical
  obtain ⟨A,hA,hm,hsub⟩ := h.exists_measurable_mem
  obtain ⟨x,hx⟩ := h.exists
  refine ⟨A.piecewise id (fun _ => x), measurable_id.piecewise hm measurable_const, ?_, ?_⟩
  · filter_upwards [hA] with ω hω using piecewise_eq_of_mem _ _ _ hω
  · intro ω
    by_cases hω : ω ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hω]
      exact hsub _ hω
    · rw [piecewise_eq_of_notMem _ _ _ hω]
      exact hx

theorem measurable_live_comp {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞}
    {V : ℝ≥0 → Ω → ℝ} (hV : AdaptedBefore 𝓕 ζ V) {f : Ω → Ω}
    (hf : Measurable f) (hl : ∀ ω, ζ (f ω) = ⊤) (t : ℝ≥0) :
    Measurable fun ω => V t (f ω) := by
  intro s hs
  have h := hf (𝓕.le t _ (hV t s hs))
  change MeasurableSet {ω | V t (f ω) ∈ s}
  simpa only [preimage_ofPred_eq, hl, ENNReal.coe_lt_top, true_and] using h

theorem walk_code [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    {k : ℝ} {b : Steps} {h : Ω → HField} {E : History Ω} (hb : b.valid)
    (hE : IGHistories k b P h E) (s : Side) :
    let w := boundaryWalkSpec b.value b.changes (-s.sign * Real.pi / 2) (decide (s = .right))
    ∃ F : Ω → SB.Side.PhysIndex w → ℂ, (∀ i, Measurable fun ω => F ω i) ∧
      ∀ᵐ ω ∂P, boundaryWalkSet k b E s ω = closure (range (F ω)) := by
  intro w
  have hθ : -s.sign * Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    cases s <;> simp only [Side.sign, mem_Icc] <;> constructor <;> linarith [Real.pi_pos]
  have hp : IsBoundaryContinuedProgram w.2.2 :=
    isBoundaryContinuedProgram_boundaryWalkSpec _ _ hθ _
  exact SB.Side.exists_measurable_physSet_dense_code hb w (hE w hp).1.1 (hE w hp).2

theorem measurable_eta_live {Y : Ω → Stage} (hw : ∀ t, Measurable fun ω => (Y ω).W t)
    (hc : ∀ ω, Continuous (Y ω).W) (h0 : ∀ ω, (Y ω).W 0 = 0)
    (hg : ∀ ω, IsGeneratingTrace (Y ω).W ⊤ (Y ω).η) (t : ℝ≥0) :
    Measurable fun ω => (Y ω).η t := by
  have h : Measurable fun ω => ((⊤ : ℝ≥0∞), (Y ω).W) :=
    measurable_const.prodMk (Measurable.of_eval hw)
  have e : (fun ω => (Y ω).η t) =
      fun ω => (LP.drivingTrace (⊤, (Y ω).W)).2 t := by
    funext ω
    rw [LP.drivingTrace_eq (hg ω) (hc ω).continuousOn (h0 ω) (fun _ _ => rfl)]
    simp
  rw [e]
  exact (measurable_pi_apply t).comp (measurable_snd.comp (LP.measurable_drivingTrace.comp h))

end IGBlueprint.Lib.N15_1
