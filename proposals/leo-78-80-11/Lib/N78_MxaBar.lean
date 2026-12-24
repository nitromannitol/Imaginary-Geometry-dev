import IGBlueprint.Lib.N78_MxaRun
import IGBlueprint.Lib.N78_MueBar

/-!
# Node 78.1: the law part on the sample from the MOVING path alone (FR78M)

On a success the pair is, for each of the two orders, (held, moving) with the moving path drawn by the flow line law of that order
(`CrossLaw`, `HeldFree`). So both facts of `BareSample` are facts of the moving path:

* no segment of the bank: `N78_Mue.moving_noBank`, proved. `N78_Mue.HeldBareStep` is not needed.
* a run in the chambers of the held path: `RunHeld`, the half `i = j` of `N78_Mue.RunStep`. The half `i ≠ j` is not needed.

`BareMeas` is the measurability which the passage from the slices to the sample needs (`N78_Mhd.sample_ae`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- The two facts of the moving path `B`, the path `j` being held. -/
def QBare (p : PairParameters) (j : Bool) (z : Seen) (B : Curve) : Prop :=
  N78_Mue.NoBank B ∧ N78_Mue.Runs p z.1 (pairAt j z.2.2 B) j

/-- **Open (law).** The MOVING path has almost surely a run in each chamber of the held one: the half `i = j` of `N78_Mue.RunStep`,
from the law of the pieces in `FlowPart`. -/
def RunHeld : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), N78_Mue.Runs p z.1 (pairAt j z.2.2 B) j

/-- **Open (measurability).** The event of the two facts is measurable on the successes of the sample, up to a null set. -/
def BareMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool),
    NullMeasurableSet {ω | QBare p j (shown hae j ω).1 (shown hae j ω).2} (S.μ.restrict (won hae))

/-- **The law part on the sample**, from the moving path in the two orders. -/
theorem bareSample_of (hrun : RunHeld) (hmeas : BareMeas) (hG : CrossLaw) (hF : HeldFree) : BareSample := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae0
  have hm' : ∀ e, Measurable (plain δ e) := hm
  have ht' : TrueData p P (plain δ) := ht
  have hf : Measurable (plain δ).field := measurable_const
  have hae : AEMeasurable (S.trial (plain δ) u D) S.μ := trial_measurable p P J hp hP u hu hJ e S (plain δ) hm' hf D
  have hR : IsFiniteMeasure (S.R (plain δ) u D) := by unfold Source.R; infer_instance
  have key : ∀ j : Bool, ∀ᵐ ω ∂S.μ, (S.trial (plain δ) u D ω).test = true →
      QBare p j (seenOf j (S.trial (plain δ) u D ω)) (pr (S.trial (plain δ) u D ω).crossing (!j)) := fun j => by
    obtain ⟨ρ0, κ, hρ, hκ, hκm, hlaw, hflow⟩ := hG p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
    obtain ⟨h, hh, ha, hfree⟩ := hF p P hp hP u hu (plain δ) hm' hf ht' J hJ e S D hae j
    obtain ⟨ρ, hML⟩ := movingLaw_of_cross p (S.R (plain δ) u D) j ρ0 κ hκ hκm hlaw hflow h hh ha hfree
    refine sample_ae hae hML (QBare p j) (hmeas p P hp hP u hu (plain δ) hm' ht' J hJ e S D hae j) ?_
    have hfm : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
    have h2 := ae_of_ae_map hfm.aemeasurable hML.2.2.2.2
    filter_upwards [rho_facts hae hML, h2, hrun p P hp hP u hu (plain δ) hm' ht' J hJ e S D hae j ρ κ hML] with z a1 a2 a3 hpos
    have : IsProbabilityMeasure (κ (z.1, z.2.2)) := hML.2.1 _
    filter_upwards [N78_Mue.moving_noBank hp (a1 hpos).1 (!j) _ (a2 hpos), a3 hpos] with B b1 b2
    exact ⟨b1, b2⟩
  filter_upwards [key false, key true] with ω k1 k2 hT
  have h2 : S.trial (plain δ) u D ω = withField (S.trial (plain δ) u D ω).field (S.trial δ u D ω) := plain_trial e δ u D _ _ _
  have hT' : (S.trial (plain δ) u D ω).test = true := by rw [h2]; exact hT
  have a1 := k1 hT'
  have a2 := k2 hT'
  rw [h2] at a1 a2
  refine ⟨N78_Mue.bare_iff.2 ⟨a2.1, a1.1⟩, fun i => ?_⟩
  cases i
  · exact a1.2
  · exact a2.2

/-- **The whole chain from the smallest parts**: the step `hv` of the root for the mean by cases. -/
theorem split_of_moving (hrun : RunHeld) (hmeas : BareMeas) (hG : CrossLaw) (hF : HeldFree)
    (h1 : N78_Mue.HarmStep) (h2 : N78_Mue.HeldSideStep) (h3 : N78_Mue.MoveSideStep)
    (h4 : N78_Mue.BankStep) (h5 : N78_Mue.EdgeStep) (h6 : N78_Mue.GrowStep) (hM : PairMeasurable) (hM2 : PairMeasurableSecond)
    (hmatch : MatchAe) {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u)
    {δ : Decor} (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) {ρ : Measure Seen}
    {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
        pairMean p Landed (z.1, pairAt j z.2.2 B) x = heldValue p z.1 z.2.2 (!j) x + cellCorr p z.1 z.2.2 (!j) B x :=
  split_of_parts (bareSample_of hrun hmeas hG hF) h1 h2 h3 h4 h5 h6 hM hM2 hmatch hp hP hu hm ht hJ S D hae j hML

end IGBlueprint.Lib.N78_Mxa
