import IGBlueprint.Lib.N78_MyeSet
import IGBlueprint.Lib.N78_MyeEdg
import IGBlueprint.Lib.N78_MuaEnd

/-!
# Node 78.1, the means: `means_flow` from the leaves

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 3139 to 3222). Changes: the mean of the pair is `pairMean p N78_Mxa.Landed`, its
value is read from `N78_Mxa.pairMean_split` (in place of `pair_symm`), `corr_cell` is `N78_Mxd.corr_cell` (it asks that the pairs are ordered).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

open IGBlueprint.Lib.N78_Mxa

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

/-- The mean off both paths, by cases, is harmonic off both paths. -/
theorem pairMean_harmonic (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairMean p N78_Mxa.Landed (I, X)) := by
  by_cases hT : (I, X) ∈ N78_Mxa.Landed
  · have e : pairMean p N78_Mxa.Landed (I, X) = pairValue p I false X := by
      funext x; simp only [pairMean, hT, ↓reduceIte]
    rw [e]; exact N78_Mua.pair_harmonic_end hp I hI X hX h1 h2
  · have e : pairMean p N78_Mxa.Landed (I, X) = pairValue p I true X := by
      funext x; simp only [pairMean, hT, ↓reduceIte]
    rw [e]; exact N78_Mua.pair_harmonic_second_end hp I hI X hX h1 h2

include H in
theorem means_flow_of_parts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (flowMean p.q (C.w i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B)) := by
  obtain ⟨G, GP, hGm, hGPm, hG, hGP, hmm, hmP, hgh, hgp, HD⟩ := means_sets H p P hp hP u hu δ hm ht
  have eh : ∀ j, ∀ z ∈ G j, meanHeld p G j z = heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) :=
    fun j z hz => if_pos hz
  have ep : ∀ w ∈ GP, meanPair p GP w = pairMean p N78_Mxa.Landed w := fun w hw => if_pos hw
  refine ⟨meanHeld p G, meanPair p GP, G, GP, hGm, hGPm, fun j z hz => ?_, fun w hw => ?_, hmm, hmP,
    hgh, hgp, fun J hJ e S D hae j => ?_⟩
  · obtain ⟨-, hI, hA, -⟩ := hG j z hz
    rw [eh j z hz]
    exact ⟨held_admissible _ hI _ z.1, held_harmonic p hp _ hI j _ _ hA z.1⟩
  · obtain ⟨hI, hX, h1, h2⟩ := hGP w hw
    rw [ep w hw]
    exact ⟨pair_admissible _ hI _ hX h1 h2, pairMean_harmonic p hp _ hI _ hX h1 h2⟩
  obtain ⟨ha, hb⟩ := HD J hJ e S D hae j
  refine ⟨ha.mono fun y hy => ?_, fun ρ κ hML => ?_⟩
  · obtain ⟨ho, hI, hA, -⟩ := hG j y hy
    refine ⟨hy, ho, hI, ?_⟩
    rw [eh j y hy]
    exact held_takesRight H p hp _ hI j _ _ hA
  filter_upwards [hb ρ κ hML, pairMean_split hp hP hu hm ht hJ S D hae j hML H.symm H.matched,
    held_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML,
    pair_integrable H p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hsym hint hint' hpos
  obtain ⟨hzG, hzA, hzP⟩ := hz hpos
  obtain ⟨-, hI, hA, hF⟩ := hG j _ hzG
  change z.1.marked at hI
  change HeldCross z.1 j z.2.1 (heldCross z.1 j z.2.1) at hA
  change z.2.1.trace ∩ z.1.region = inRegion z.1 (heldCross z.1 j z.2.1) ∩ z.1.region at hF
  rw [hzA] at hA hF
  have em : meanHeld p G j (z.1.outer, z.1, z.2.1) = heldValue p z.1 z.2.2 (!j) := by
    rw [eh j _ hzG]
    change heldValue p z.1 (heldCross z.1 j z.2.1) (!j) = _
    rw [hzA]
  refine ⟨hzG, hzP, fun C ch hC => ⟨?_, ?_, ?_⟩⟩
  · have := C.countable
    have hXa : ∀ᵐ B ∂κ (z.1, z.2.2), ∀ i, C.X i B = cellPiece z.1 (ch i) B :=
      ae_all_iff.2 fun i => (hC i).2.2.2.2.2
    have hord : ∀ᵐ B ∂κ (z.1, z.2.2), z.1.ordered (if !j then (z.2.2, B) else (B, z.2.2)) := by
      filter_upwards [hzP] with B hB
      have o := (hGP _ hB).2.1
      cases j <;> exact o
    filter_upwards [hzP, hsym hpos, N78_Mxd.corr_cell p hp _ hI _ _ hA.1 C ch hC hord,
      N78_MxpB.corr_off p hp _ hI j _ _ hA hF z.1.outer C ch hC, hXa] with B hB hs hcell hoff hX
    have hv : ∀ᵐ x ∂(volume : Measure ℂ), meanPair p GP (z.1, pairAt j z.2.2 B) x =
        meanHeld p G j (z.1.outer, z.1, z.2.1) x + cellCorr p z.1 z.2.2 (!j) B x := by
      filter_upwards [hs] with x hx
      rw [ep _ hB, em, hx]
    refine ⟨fun i => ?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae hv, hcell i] with x hx hc
      rw [hx, hc, hX i]
    · filter_upwards [hv, hoff] with x hx h0 hxU
      rw [hx, h0 hxU, add_zero]
  · rw [em]
    exact hint hpos
  · filter_upwards [hzP, hint' hpos] with B hB h
    rw [ep _ hB]
    exact h

end IGBlueprint.Lib.N78_Mye
