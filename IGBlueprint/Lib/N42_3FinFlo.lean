import IGBlueprint.Lib.N42_3FinGB
import IGBlueprint.Lib.N42_3FinAsm
import IGBlueprint.Lib.N47_2FinTipBas
import InteractingSLE.Spec.Supplement.GW2JDetCode
import InteractingSLE.Spec.Supplement.HullDetGenBR4a

/-!
# Node 42.3: the first piece is a flow line of the first paper

`first_flow`: the strand of the initial state at the angle `φ` is the flow line of angle `φ` of the first paper; `av_iff`: the
cut at the time `s` is available exactly if the flow line lives at `s` with an interior tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N42_1Fin (turnW Reg)
open IGBlueprint.Lib.N40_1Fin (Fresh cut)
open IGBlueprint.Lib.N47_2FinTip

variable {k : ℝ} {b : Steps}

/-- The word of the initial state. -/
abbrev wd0 (k : ℝ) (b : Steps) : Word := b.word k 0 0

theorem strt0 (hk : flowing k) (hb : b.valid) :
    Strt b.law k id (fun ω => root (wd0 k b) 0 ω) (wd0 k b) 0 0 := by
  have := N40_1Fin.prob_b hk.1 hb
  exact strt_root hk.1 (N5_2.word_ordered _ _ _ _) (data_root hk.1 hb (N27_4Fin.gff_law hb))

/-- The flow line of angle `φ` exists, with a measurable driver. -/
theorem exists_drv (hk : flowing k) (hb : b.valid) (φ : ℝ) :
    ∃ E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞, Measurable E ∧
      IsFlowLineDriver k b.value b.changes φ b.law id (fun t ω => (E ω).1 t) (fun ω => (E ω).2) := by
  have := N40_1Fin.prob_b hk.1 hb
  have hG := N27_4Fin.gff_law hb
  obtain ⟨c, hcJ, hcb⟩ := Restart.BoundaryWord.exists_fn_eq hb
  have hGc : IsGFFWithBoundaryData b.law id c.fn c.jumps :=
    InteractingSLE.Sec7.StripSysField.isGFFWithBoundaryData_of_subset (by rw [hcJ]) (fun x hx => (hcb x hx).symm) hG
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12' h13'
  have hF := Theorem14.GW2JDet.isFlowLineDriver_wordDrv h12p h13' (θ := φ) hk.1 hGc
  have hF' := (Exist.StagedLaw.isFlowLineDriver_congr_of_eqOn hb c.isPiecewiseConstantBoundaryData b.changes hcb).1 hF
  have hp : Measurable fun ω : HField => (c, id ω) := measurable_prodMk_left
  have hm : Measurable fun ω : HField => Theorem14.GW2Schedule.wordDrv hk.1 h12p φ c (id ω) := by
    have h1 := Theorem14.GW2Schedule.measurable_wordDrv hk.1 h12p φ
    generalize Theorem14.GW2Schedule.wordDrv hk.1 h12p φ = q at h1
    exact h1.comp hp
  exact Exists.intro _ (And.intro hm hF')

theorem map0 (hk : flowing k) (hb : b.valid) (φ : ℝ) :
    b.law.map (fun ω => shift ω (φ * chi k)) = (turnW k (wd0 k b) (φ - 0)).field k := by
  have := N40_1Fin.prob_b hk.1 hb
  have h4 := N42_1Fin.map_turn hk.1 (N42_1Fin.measurable_shift (0 * chi k))
    (dat_map hk.1 (data_root hk.1 hb (N27_4Fin.gff_law hb))) (φ - 0)
  have h5 : (fun ω : HField => shift (shift ω (0 * chi k)) ((φ - 0) * chi k)) = fun ω => shift ω (φ * chi k) := by
    funext ω
    rw [N25_2Pin.shift_shift, ← add_mul, add_sub_cancel]
  rw [← h5]
  exact h4

/-- **The first strand is the flow line of the first paper.** -/
theorem first_flow (hk : flowing k) (hb : b.valid) (φ : ℝ) {E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (hF : IsFlowLineDriver k b.value b.changes φ b.law id (fun t ω => (E ω).1 t) (fun ω => (E ω).2)) :
    ∀ᵐ ω ∂b.law, Agree k (E ω) (turnW k (wd0 k b) (φ - 0)) (shift ω (φ * chi k)) := by
  have := N40_1Fin.prob_b hk.1 hb
  obtain ⟨w, ho, h1, h2, h3⟩ := driver_sample hk hF
  have h0 := map0 hk hb φ
  have hv : (turnW k (wd0 k b) (φ - 0)).ordered := N42_1Fin.turnW_ordered (N5_2.word_ordered _ _ _ _) _
  generalize turnW k (wd0 k b) (φ - 0) = v at h0 hv
  exact coarse_step (v := fun _ => v) hk (N42_1Fin.measurable_shift (φ * chi k)) measurable_const (κ := Kernel.const _ b.law) (by simp)
    (ae_of_all _ fun ω => ⟨hv, ae_of_all _ fun _ => rfl, by rw [Kernel.const_apply]; exact h0⟩) ho h1 h2 h3

/-- What the flow line `E` with its trace `α` has to do with the strand `a` at one sample. -/
structure Flo (k : ℝ) (c : SwitchState) (φ : ℝ) (E : (ℝ≥0 → ℝ) × ℝ≥0∞) (α : ℝ≥0 → ℂ) : Prop where
  no : ¬ c.runs k φ → E.2 = 0
  reg : c.runs k φ → Reg (c.turn k φ) (c.strand k φ) ∧ 0 < (c.strand k φ).life
  life : c.runs k φ → E.2 = (c.strand k φ).life
  eq : c.runs k φ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < E.2 → E.1 t = (c.strand k φ).W t ∧ α t = (c.strand k φ).η t

theorem Flo.av {c : SwitchState} {φ : ℝ} {E : (ℝ≥0 → ℝ) × ℝ≥0∞} {α : ℝ≥0 → ℂ} (h : Flo k c φ E α) {s : ℝ≥0} (hs : 0 < s) :
    c.available k (sw φ s) ↔ (s : ℝ≥0∞) < E.2 ∧ α s ∈ QuantumZipper.H := by
  constructor
  · rintro ⟨h1, -, h2, h3⟩
    have h4 : (s : ℝ≥0∞) < E.2 := by rw [h.life h1]; exact h2
    refine ⟨h4, ?_⟩
    have h5 : (c.strand k φ).η ((s : ℝ≥0∞).toNNReal) ∈ IGBlueprint.H := h3
    rw [ENNReal.toNNReal_coe] at h5
    rw [(h.eq h1 s h4).2]
    exact h5
  · rintro ⟨h1, h2⟩
    have h3 : c.runs k φ := by
      by_contra h3
      rw [h.no h3] at h1
      exact not_lt_zero h1
    rw [(h.eq h3 s h1).2] at h2
    have h5 : (s : ℝ≥0∞) < (c.strand k φ).life := by rw [← h.life h3]; exact h1
    refine ⟨h3, ENNReal.coe_pos.2 hs, h5, ?_⟩
    show (c.strand k φ).η ((s : ℝ≥0∞).toNNReal) ∈ IGBlueprint.H
    rw [ENNReal.toNNReal_coe]
    exact h2

theorem ae_flo (hk : flowing k) (hb : b.valid) (φ : ℝ) {E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (hF : IsFlowLineDriver k b.value b.changes φ b.law id (fun t ω => (E ω).1 t) (fun ω => (E ω).2))
    (hA : ∀ᵐ ω ∂b.law, Agree k (E ω) (turnW k (wd0 k b) (φ - 0)) (shift ω (φ * chi k))) :
    ∀ᵐ ω ∂b.law, IsGeneratingTrace (E ω).1 (E ω).2
        (Theorem14.GW2aSingle.chosenTrace (fun t ω => (E ω).1 t) (fun ω => (E ω).2) ω) ∧
      Flo k (root (wd0 k b) 0 ω) φ (E ω) (Theorem14.GW2aSingle.chosenTrace (fun t ω => (E ω).1 t) (fun ω => (E ω).2) ω) := by
  have := N40_1Fin.prob_b hk.1 hb
  have hS := strt0 hk hb
  have h1 := good_of_fresh (k := k) (P := b.law) (A := univ) (R := fun _ => ()) (v := fun _ => wd0 k b)
    (c := fun ω => root (wd0 k b) 0 ω) (ℓ := 0) hk MeasurableSet.univ (by rw [Measure.restrict_univ]; exact hS.fr)
    (ae_of_all _ fun ω _ => hS.ob ω) φ
  filter_upwards [hA, h1, Theorem14.GW2aSingle.ae_chosenTrace h13' hk.1 hF, Supp8.GB6.ae_driver_zero_continuousOn hF]
    with ω a1 a2 a3 a4
  have o := hS.ob ω
  have o' : Obsd (root (wd0 k b) 0 ω) ((fun _ : Unit => wd0 k b) ()) 0 := o
  have e1 : (root (wd0 k b) 0 ω).runs k φ ↔ (turnW k (wd0 k b) (φ - 0)).ready := o'.runs φ
  have e2 : (root (wd0 k b) 0 ω).strand k φ = sampleStage (k, turnW k (wd0 k b) (φ - 0), shift ω (φ * chi k)) := o'.strand φ
  refine ⟨a3.1, fun h => a1.2 fun h' => h (e1.2 h'), a2 trivial, fun h => ?_, fun h t ht => ?_⟩
  · rw [e2]
    exact (a1.1 (e1.1 h)).1.1
  · obtain ⟨g1, g2⟩ := a2 trivial h
    have h3 := (a1.1 (e1.1 h)).1
    rw [← e2] at h3
    have h4 : ∀ r : ℝ≥0, r ≤ t → (E ω).1 r = ((root (wd0 k b) 0 ω).strand k φ).W r := fun r hr =>
      h3.drives g1.fr.1 g2 (by rw [← h3.1]; exact ((ENNReal.coe_le_coe.2 hr).trans_lt ht).le)
        (a4.2.mono fun x hx => (ENNReal.coe_le_coe.2 (hx.trans hr)).trans_lt ht)
    refine ⟨h4 t le_rfl, ?_⟩
    have h5 := LP.traceAt_eq_of_isGeneratingTrace a3.1 a4.2 a4.1 ht
    have h6 := LP.traceAt_eq_of_isGeneratingTrace (s := t) g1.gen.1 g1.fr.1.continuousOn g1.zero (by rw [← h3.1]; exact ht)
    rw [← h5, ← h6]
    exact LP.traceAt_congr h4

end IGBlueprint.Lib.N42_3Fin
