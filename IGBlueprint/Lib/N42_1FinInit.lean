import IGBlueprint.Lib.N42_1FinLawStep
import IGBlueprint.Lib.N42_1FinWorks
import IGBlueprint.Lib.N37_3CapPath

/-!
# Node 42.1: the invariant along the whole walk

`inv_zero`: the invariant holds at the start, with the empty observation. **`inv_all`**: it holds at every
stage. **`ae_path`**: almost surely all states are good and all launched strands are good.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan}

theorem prob_law (hk : flowing k) (hb : b.valid) : IsProbabilityMeasure b.law := by
  rw [← field_word hk.1 hb]
  exact N7_1F.isProb_word k _

/-- The state at the start without its field. -/
def skel0 (k : ℝ) (b : Steps) : Skel :=
  ⟨translate ((0 : ℝ) : ℂ), b.word k 0 0, .const (realPt 0), false, 0, fun _ => 0, [], 0⟩

theorem pullAdd_zero (h : HField) : pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = h := by
  have h1 : EqOn (fun z : ℂ => z + ((0 : ℝ) : ℂ)) (fun z => z) IGBlueprint.H := fun z _ => by simp
  have ht : ∀ φ : HTest, asTest hWin φ = φ := fun φ => by
    have h2 : ∀ z, asTest hWin φ z = φ z :=
      Classical.epsilon_spec (p := fun ψ : HTest => ∀ z, ψ z = φ z) ⟨φ, fun _ => rfl⟩
    exact DFunLike.ext _ _ h2
  have h3 : ∀ φ : HTest, restrictField hWin h φ = h (asTest hWin φ) :=
    Classical.epsilon_spec (p := fun g : HField => ∀ φ : HTest, g φ = h (asTest hWin φ))
      ⟨h, fun φ => by rw [ht]⟩
  rw [pullAdd_congr h1 (fun _ _ => rfl) h, N37_3.pullAdd_id le_rfl _ (fun _ => rfl)]
  exact N25_2Pin.fld_ext fun φ => by rw [h3, ht]

theorem same_zero (h : HField) : Same (Outward.atStage k b u h 0) ((skel0 k b).out h) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => pullAdd_congr (fun _ _ => rfl) (fun _ _ => rfl) h⟩

theorem inv_zero (hk : flowing k) (hb : b.valid) :
    Inv b.law k b u (fun ω => Outward.atStage k b u ω 0) 0 (fun _ => ()) (fun _ => skel0 k b)
      (fun _ => ()) := by
  have := prob_law hk hb
  have hmap : b.law.map (fun h : HField => h) = (b.word k 0 0).field k := by
    rw [Measure.map_id', field_word hk.1 hb]
  have hG := gaussOn_of_map (P := b.law) measurable_id hmap
  have hY : ∀ ω, Yf k (fun ω => Outward.atStage k b u ω 0) ω = ω := fun ω => by
    show shift (gfld (Outward.atStage k b u ω 0)) (0 * chi k) = ω
    rw [gfld_live rfl, zero_mul, N25_2Pin.shift_zero]
    exact pullAdd_zero ω
  have hoff : ∀ ω, offC (Outward.atStage k b u ω 0).state.past = IGBlueprint.H := fun ω => by
    refine subset_antisymm sdiff_subset fun z hz => ⟨hz, fun h' => ?_⟩
    have h1 : pt z ∈ (Curve.const (realPt 0)).trace := h'
    rw [DefectA06.trace_const] at h1
    exact realPt_not_half 0 ((mem_singleton_iff.1 h1) ▸ ⟨z, hz, rfl⟩)
  have hbot : observed (fun _ : HField => ()) = ⊥ := MeasurableSpace.comap_const ()
  refine ⟨measurable_const, measurable_const, fun φ => ?_, Eventually.of_forall same_zero,
    Eventually.of_forall fun ω => ?_, Eventually.of_forall fun ω => rfl,
    Eventually.of_forall fun ω => ⟨le_rfl, fun _ => rfl⟩, fun φ => ?_, fun φ => ?_, ?_⟩
  · exact (hG.memLp measurable_id QuantumZipper.isOpen_H subset_rfl φ).integrable one_le_two
  · have h1 := (same_zero (k := k) (b := b) (u := u) 0).st (st_initial hk hb)
    exact ⟨h1, continuousOn_const⟩
  · rw [hbot, condExp_bot, condExp_bot]
    refine Eventually.of_forall fun ω => ?_
    simp only [hoff]
    exact hG φ
  · refine Eventually.of_forall fun ω _ => ?_
    have h1 : (fun ω => cis (shift (gfld (Outward.atStage k b u ω 0))
        ((Outward.atStage k b u ω 0).state.last * chi k) φ)) = fun ω : HField => cis (ω φ) :=
      funext fun ω => by rw [show shift _ _ = ω from hY ω]
    rw [h1, hbot, condExp_bot]
    exact char_of_map (κ := b.law) measurable_id hmap φ
  · refine ⟨aemeasurable_const, aemeasurable_const, aemeasurable_const, aemeasurable_const,
      aemeasurable_const, aemeasurable_const, fun p _ => aemeasurable_const, ?_⟩
    have h1 : (fun ω => gfld (Outward.atStage k b u ω 0)) = fun ω => ω := funext fun ω => by
      rw [gfld_live rfl]
      exact pullAdd_zero ω
    rw [h1]
    exact aemeasurable_id

/-- **The invariant at every stage.** -/
theorem inv_all (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (n : ℕ) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (d : HField → C) (Φ : C → Skel)
      (γ : WordLog → C), Inv b.law k b u (fun ω => Outward.atStage k b u ω n) n d Φ γ := by
  have := prob_law hk hb
  induction n with
  | zero => exact ⟨Unit, inferInstance, inferInstance, _, _, _, inv_zero hk hb⟩
  | succ n ih =>
    obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := ih
    have := borel_RC
    obtain ⟨r, h1⟩ := h.step hk hu ha
    have h2 : (fun ω => Outward.atStage k b u ω (n + 1)) = fun ω => (Outward.atStage k b u ω n).step k u :=
      funext fun ω => atStage_succ n
    rw [h2]
    exact ⟨C × RC, inferInstance, StandardBorelSpace.prod, _, _, _, h1⟩

/-- **Almost surely the whole path of states is good.** -/
theorem ae_path (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    ∀ᵐ ω ∂b.law, Path k b u ω := by
  have := prob_law hk hb
  have h1 : ∀ᵐ ω ∂b.law, ∀ n, Launch k u (Outward.atStage k b u ω n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
    exact h.launch hk hu ha
  filter_upwards [h1] with ω h2
  refine ⟨fun n => ?_, h2⟩
  induction n with
  | zero => exact st_initial hk hb
  | succ n ih =>
    rw [atStage_succ n]
    exact ih.step hk hu.2.2 fun i hi hr => (h2 n i hi hr).ok

end IGBlueprint.Lib.N42_1Fin
