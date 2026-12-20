import IGBlueprint.Lib.N1_1Mesh
import IGBlueprint.Lib.N1_1Localization
import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! Stopping a gap at the first downcrossing after an arbitrary deterministic start. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {M X : ℝ≥0 → Ω → ℝ}

theorem stopping_barrier (ha : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (ε : ℝ) (u v : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => ((hittingBtwn X (Iic ε) u v ω : ℝ≥0) : WithTop ℝ≥0)) := by
  let Y (t : ℝ≥0) (ω : Ω) := ((t : ℝ), X t ω)
  have hY : Adapted 𝓕 Y := fun t => measurable_const.prodMk (ha t)
  have hYc (ω : Ω) : Continuous (Y · ω) := NNReal.continuous_coe.prodMk (hc ω)
  let K := Ici (u : ℝ) ×ˢ Iic ε
  have he : hittingBtwn X (Iic ε) u v = hittingBtwn Y K 0 v := by
    funext ω
    have he' (t) : (t ∈ Icc u v ∧ X t ω ∈ Iic ε) ↔ (t ∈ Icc 0 v ∧ Y t ω ∈ K) := by
      simp [Y,K,and_left_comm,and_assoc]
    unfold hittingBtwn
    have hset : Icc u v ∩ {i | X i ω ∈ Iic ε} = Icc 0 v ∩ {i | Y i ω ∈ K} :=
      Set.ext he'
    rw [hset,show (∃ j ∈ Icc u v, X j ω ∈ Iic ε) ↔ (∃ j ∈ Icc 0 v, Y j ω ∈ K)
      from exists_congr he']
  rw [he]
  exact QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hY hYc
    (isClosed_Ici.prod isClosed_Iic) v

theorem martingale_of_barrier (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous (M · ω))
    (C : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ C)
    (hx : Adapted 𝓕 X) (hxc : ∀ ω, Continuous (X · ω)) {ε : ℝ} (hε : 0 < ε)
    (hflat : ∀ᵐ ω ∂P, ∀ u v, u ≤ v → (∀ r ∈ Icc u v, X r ω ≤ 2 * ε) → M u ω = M v ω)
    (hstep : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      (∫ ω in A, M (hittingBtwn X (Iic ε) u v ω) ω ∂P) = ∫ ω in A, M u ω ∂P) :
    Martingale M 𝓕 P := by
  apply martingale_of_small_oscillation ha C (fun t => hb.mono fun _ h => h t)
    (fun ω t => X t ω) (Eventually.of_forall hxc) hε
  intro u v huv
  let τ := hittingBtwn X (Iic ε) u v
  refine ⟨fun ω => M (τ ω) ω,?_,hb.mono (fun ω h => h (τ ω)),hstep u v huv,?_⟩
  · have hh := (adapted_min (stopping_barrier hx hxc ε u v) ha hc v).measurable
    simpa only [min_eq_right (hittingBtwn_le (n := u) (m := v) (u := X) (s := Iic ε) _)] using hh
  filter_upwards [hflat] with ω hf ho
  rcases (hittingBtwn_le (n := u) (m := v) (u := X) (s := Iic ε) ω).eq_or_lt with he|hl
  · exact congrArg (fun t => M t ω) he
  obtain ⟨s,hs,hse⟩ := (hittingBtwn_lt_iff v le_rfl).mp hl
  apply hf _ _ hl.le
  intro r hr
  have hur := (le_hittingBtwn huv ω).trans hr.1
  have he : X s ω ≤ ε := hse
  rcases le_total s r with h|h
  · linarith [(abs_le.mp (ho s r hs.1 h hr.2)).2]
  · linarith [(abs_le.mp (ho r s hur h hs.2.le)).1]

end IGBlueprint.Lib.N1_1.GapCutoff
