import IGBlueprint.Lib.N78_MhdCel
import IGBlueprint.Lib.N78_MhdSam
import IGBlueprint.Lib.N78_MhdOrd
import IGBlueprint.Lib.N78_1FinRot
import IGBlueprint.Lib.N11_1RepConvWord
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 78.1, `held_diff`: the corrections in the slices of a moving law

`trial_facts`: what a success says about its crossings. `corr_int`: the correction by the moving path is locally integrable. `pair_same`: the two
descriptions of the mean off both paths agree. The proofs are those of `cellCorr_integrable` and `pair_symm` of the other group, but they take the held
data from the success itself (`succ_rho`), so that `held_diff` is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

/-- What a success says about its crossings. -/
theorem trial_facts {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} {v : ℝ} (h : (trialMap e δ u D x γ v).test = true) (j : Bool) :
    (trialMap e δ u D x γ v).data.marked ∧
      HeldCross (trialMap e δ u D x γ v).data j (pr (trialMap e δ u D x γ v).full j) (pr (trialMap e δ u D x γ v).crossing j) := by
  have hS := (trial_test δ u D x γ v).1 h
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dite_eq_left hS]
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hS.2
  obtain ⟨-, -, -, hmk, -, -, hB₀⟩ : cutProp (obs e δ x γ) x _ (cut (obs e δ x γ) x _) := Classical.epsilon_spec hex
  have hB := Classical.epsilon_spec hB₀
  rw [hT]
  refine ⟨hmk, ?_⟩
  cases j
  · exact ⟨⟨_, hB.1.1⟩, hB.2.2.2.1⟩
  · exact ⟨⟨_, hB.1.1⟩, hB.2.2.2.2.1⟩

section Moving

variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  {S : Source p J e} {D : ℝ} (hae : AEMeasurable (S.trial δ u D) S.μ) {j : Bool} {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ)

include hae hML in
theorem rho_facts : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → z.1.marked ∧ HeldCross z.1 j z.2.1 z.2.2 :=
  succ_rho hae hML (fun z => z.1.marked ∧ HeldCross z.1 j z.2.1 z.2.2) (Eventually.of_forall fun _ h => trial_facts h j)

include hae hML in
/-- The two paths of a slice are an ordered pair of arms. -/
theorem slice_ok : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
    z.1.marked ∧ z.1.ordered (pairAt j z.2.2 B) ∧ pole ∉ (pairAt j z.2.2 B).1.trace ∧ pole ∉ (pairAt j z.2.2 B).2.trace := by
  have hm' : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  filter_upwards [rho_facts hae hML, ae_of_ae_map hm'.aemeasurable hML.2.2.2.2] with z h1 h2 hpos
  filter_upwards [(h2 hpos).2.2.2] with B o
  have hI := (h1 hpos).1
  have o' : z.1.ordered (pairAt j z.2.2 B) := by cases j <;> exact o
  obtain ⟨P1, P2⟩ := arms_of (X := (pairAt j z.2.2 B).1) (A := (pairAt j z.2.2 B).2) hI.2.2.2.1 o'
  exact ⟨hI, o', P1.pole, P2.pole⟩

include hp hP hu hm ht hJ hae hML

/-- **The correction by the moving path is locally integrable.** -/
theorem corr_int (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (cellCorr p z.1 z.2.2 (!j) B) := by
  have hT := succ_rho hae hML (fun z => z.2.1.trace ∩ z.1.region = inRegion z.1 z.2.2 ∩ z.1.region) (hC6 p P hp hP u hu δ hm ht J hJ e S D j)
  filter_upwards [rho_facts hae hML, hT, hC1 p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hF hc hpos
  obtain ⟨hI, hA⟩ := hz hpos
  have hF := hF hpos
  obtain ⟨C, ch, hC⟩ := hc hpos
  have := C.countable
  have := hML.2.1 (z.1, z.2.2)
  obtain ⟨M, hM⟩ := hC4 p hp z.1 hI z.2.2 (!j) hA.1
  obtain ⟨K, hK⟩ := hC5 p.q hp.1 M
  have hN := fun i => hK (C.w i) (C.ready i) (hM _ (hC i).1 _ (hC i).2.2.2.2.1) (C.S i) (C.closed i)
  choose N hNm hNae hNb using hN
  refine cells_locallyIntegrable C _ N hNm K (fun i w hw => by rw [C.law i]; exact hNb i w hw) ?_
  have hXa : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, C.X i B = cellPiece z.1 (ch i) B := ae_all_iff.2 fun i => (hC i).2.2.2.2.2
  have hNB : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, ∀ᵐ w ∂volume.restrict QuantumZipper.H,
      N i (C.X i B, w) = flowMean p.q (C.w i) (C.X i B) w - (C.w i).mean p.q w :=
    ae_all_iff.2 fun i => ae_of_ae_map (C.meas i).aemeasurable (by rw [C.law i]; exact hNae i)
  filter_upwards [hC2 p hp _ hI _ _ hA.1 C ch hC, hC3 p hp _ hI j _ _ hA hF z.1.outer C ch hC, hXa, hNB] with B hcell hoff hX hNB
  refine ⟨fun i => ?_, hoff⟩
  filter_upwards [hcell i, ae_chart C i _ (hNB i)] with x h1 h2
  rw [h1, h2, hX i]

/-- **The two descriptions agree.** -/
theorem pair_same (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 true (pairAt j z.2.2 B) x := by
  filter_upwards [slice_ok hae hML, hA1 p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    hA2 p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hoff hbd hpos
  filter_upwards [hz hpos, hoff hpos, hbd hpos] with B hB hoffB hbdB
  obtain ⟨hI, hX, h1, h2⟩ := hB
  filter_upwards [hoffB] with x hx
  by_cases hxV : x ∈ pairDomain (z.1, pairAt j z.2.2 B)
  swap
  · exact hx hxV
  obtain ⟨φ, hφ, ⟨C, hC⟩, E, hE⟩ := hbdB x hxV
  have hu0 := hA3 p hp z.1 hI _ hX h1 h2
  have hu1 := hA4 p hp z.1 hI _ hX h1 h2
  have hmem : x ∈ φ '' QuantumZipper.H := by
    rw [hφ.image_eq]
    exact mem_connectedComponentIn hxV
  obtain ⟨ζ, hζ, hζx⟩ := hmem
  have hmaps : ∀ z' ∈ QuantumZipper.H, φ z' ∈ pairDomain (z.1, pairAt j z.2.2 B) := fun z' hz' =>
    connectedComponentIn_subset _ _ (hφ.image_eq ▸ mem_image_of_mem φ hz')
  have hharm : InnerProductSpace.HarmonicOnNhd (fun ζ => pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
      pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)) QuantumZipper.H := fun z' hz' =>
    IGBlueprint.Lib.N4_1.harmonicAt_comp
      (m := fun x => pairValue p z.1 false (pairAt j z.2.2 B) x - pairValue p z.1 true (pairAt j z.2.2 B) x)
      ((hu0 _ (hmaps z' hz')).sub (hu1 _ (hmaps z' hz'))) (hφ.diffOn.analyticAt (hφ.isOpen.mem_nhds hz'))
  have h0 := IGBlueprint.Lib.N11_1Rep.abs_le_of_data (E := E) (g := fun _ => 0) (M := 0) hharm hC hE (fun _ => by simp) ζ hζ
  have h3 := abs_nonpos_iff.1 h0
  rw [hζx] at h3
  exact sub_eq_zero.1 h3

/-- **In almost every slice the mean off both paths differs from the held one by a locally integrable function.** -/
theorem slice_diff (hC1 : ChambersExist) (hC2 : CorrCell) (hC3 : CorrOff) (hC4 : CumBound) (hC5 : FlowMeanSq) (hC6 : HeldTrace)
    (hA1 : AgreeOff) (hA2 : AgreeBoundary) (hA3 : PairHarmonic) (hA4 : PairHarmonicSecond) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
      LocallyIntegrable fun x => pairValue p z.1 false (pairAt j z.2.2 B) x - heldValue p z.1 z.2.2 (!j) x := by
  filter_upwards [corr_int hp hP hu hm ht hJ hae hML hC1 hC2 hC3 hC4 hC5 hC6, pair_same hp hP hu hm ht hJ hae hML hA1 hA2 hA3 hA4] with z h1 h2 hpos
  filter_upwards [h1 hpos, h2 hpos] with B h3 h4
  refine local_congr ?_ h3
  cases j
  · exact Eventually.of_forall fun x => (add_sub_cancel_left (heldValue p z.1 z.2.2 true x) _).symm
  · filter_upwards [h4] with x hx
    rw [hx]
    exact (add_sub_cancel_left (heldValue p z.1 z.2.2 false x) _).symm

end Moving

end IGBlueprint.Lib.N78_Mhd
