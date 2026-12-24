import IGBlueprint.Lib.N78_MxaSam
import IGBlueprint.Lib.N78_MueAsm
import IGBlueprint.Lib.N78_MudOff

/-!
# Node 78.1: `pair_symm` on the sample from its parts (FR78M)

`BareSample`: the law part (`HeldBareStep`, `RunStep`, joined in `N78_Mue.BareStep`), asked on the successes of the sample only.
`sample_of_parts`: with the six deterministic parts of `N78_Mue` it gives `PairSymmSample`. `pair_agree_off` is not used: off the domain of the
pair both descriptions are the constant `N78_Mud.off`, or the point is on a full path, which has no area (`N78_Mud.pair_null`).
`tests_of_parts`: the same parts give `PairSymmTests`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mud

/-- **Open (law).** On almost every success no crossing contains a segment of the bank, and each crossing has a run in the chambers of the
other one. Each half is a property of the MOVING path in one of the two orders (`N78_Mue.moving_noBank`; the law of the pieces in `FlowPart`),
carried to the sample by `N78_Mhd.sample_ae`. -/
def BareSample : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ),
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      N78_Mue.Bare (S.trial δ u D ω).crossing ∧
        ∀ i : Bool, N78_Mue.Runs p (S.trial δ u D ω).data (S.trial δ u D ω).crossing i

/-- **`pair_symm` on the sample from the parts.** -/
theorem sample_of_parts (h0 : BareSample) (h1 : N78_Mue.HarmStep) (h2 : N78_Mue.HeldSideStep) (h3 : N78_Mue.MoveSideStep)
    (h4 : N78_Mue.BankStep) (h5 : N78_Mue.EdgeStep) (h6 : N78_Mue.GrowStep) : PairSymmSample := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae
  have hnull : ∀ᵐ ω ∂S.μ, volume (S.X ω).1.finiteTrace = 0 ∧ volume (S.X ω).2.finiteTrace = 0 := by
    subst hJ
    have h := pair_null hp hP
    rw [← S.law] at h
    exact ae_of_ae_map S.hX h
  filter_upwards [h0 p P hp hP u hu δ hm ht J hJ e S D hae, hnull] with ω a b hT
  obtain ⟨hb, hr⟩ := a hT
  have e1 : (S.trial δ u D ω).full = S.X ω := by
    show (trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)).full = _
    unfold trialMap; split_ifs <;> rfl
  have hI : (S.trial δ u D ω).data.marked := (trial_facts hT false).1
  have o : (S.trial δ u D ω).data.ordered (S.trial δ u D ω).crossing := trial_ordered hT
  have hA1 : HeldCross (S.trial δ u D ω).data false (S.trial δ u D ω).full.1 (S.trial δ u D ω).crossing.1 := (trial_facts hT false).2
  have hA2 : HeldCross (S.trial δ u D ω).data true (S.trial δ u D ω).full.2 (S.trial δ u D ω).crossing.2 := (trial_facts hT true).2
  have R := fun i => N78_Mue.reads_of h1 h2 h3 h4 h5 h6 hp hI o hb i (hr i)
  have n1 : volume {x : ℂ | pt x ∈ inRegion (S.trial δ u D ω).data (S.trial δ u D ω).crossing.1} = 0 :=
    measure_mono_null (fun x hx => cross_sub hI hA1 hx) (by rw [e1]; exact b.1)
  have n2 : volume {x : ℂ | pt x ∈ inRegion (S.trial δ u D ω).data (S.trial δ u D ω).crossing.2} = 0 :=
    measure_mono_null (fun x hx => cross_sub hI hA2 hx) (by rw [e1]; exact b.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 n1, measure_eq_zero_iff_ae_notMem.1 n2] with x x1 x2
  by_cases hx : x ∈ pairDomain ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing)
  · obtain ⟨φ, hφ, he⟩ := N78_Mue.reads_unique hI o (R false) (R true) hx
    have hmem : x ∈ φ '' QuantumZipper.H := by
      rw [hφ.image_eq]
      exact mem_connectedComponentIn hx
    obtain ⟨ζ, hζ, rfl⟩ := hmem
    exact he ζ hζ
  · have hr' : pt x ∉ (S.trial δ u D ω).data.region := fun hr' => hx ⟨hr', by
      rintro (h | h)
      · exact x1 h
      · exact x2 h⟩
    rw [pair_out hI hr', pair_out hI hr']

/-- **`pair_symm` on the tests from the parts**: the law part on the sample, the six deterministic parts, and the measurability of the two
descriptions. -/
theorem tests_of_parts (h0 : BareSample) (h1 : N78_Mue.HarmStep) (h2 : N78_Mue.HeldSideStep) (h3 : N78_Mue.MoveSideStep)
    (h4 : N78_Mue.BankStep) (h5 : N78_Mue.EdgeStep) (h6 : N78_Mue.GrowStep) (hM : PairMeasurable) (hM2 : PairMeasurableSecond) :
    PairSymmTests :=
  tests_of_sample (sample_of_parts h0 h1 h2 h3 h4 h5 h6) hM hM2

/-- **The whole chain**: what the root takes from `pair_symm` (the step `hv` of `means_flow_of_parts`, for the mean by cases), from the law
part on the sample, the six deterministic parts, the measurability of the two descriptions and the first match. -/
theorem split_of_parts (h0 : BareSample) (h1 : N78_Mue.HarmStep) (h2 : N78_Mue.HeldSideStep) (h3 : N78_Mue.MoveSideStep)
    (h4 : N78_Mue.BankStep) (h5 : N78_Mue.EdgeStep) (h6 : N78_Mue.GrowStep) (hM : PairMeasurable) (hM2 : PairMeasurableSecond)
    (hmatch : MatchAe) {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u)
    {δ : Decor} (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) {ρ : Measure Seen}
    {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
        pairMean p Landed (z.1, pairAt j z.2.2 B) x = heldValue p z.1 z.2.2 (!j) x + cellCorr p z.1 z.2.2 (!j) B x :=
  pairMean_split hp hP hu hm ht hJ S D hae j hML (tests_of_parts h0 h1 h2 h3 h4 h5 h6 hM hM2) hmatch

end IGBlueprint.Lib.N78_Mxa
