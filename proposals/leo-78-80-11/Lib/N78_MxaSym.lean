import IGBlueprint.Lib.N78_MhdWrd

/-!
# Node 78.1, the means: `pair_symm` is needed on the tests only (FR78M)

`means_flow` asks for SOME mean `mP` of the pair. The other group takes `pairValue p I false`, the description from the first path, for
every pair; then the description from the second path must agree with it for almost every moving path, tested or not (`pair_symm`).
Here the mean is taken by cases: from the first path where the pair is in a set `T`, from the second path elsewhere (`pairMean`). With
`T = Landed` (the first path lands in its receiver) the two descriptions must agree only for moving paths which pass the tests
(`PairSymmTests`), where the law of the pair is the success law and both conditional rules are known.

* `PairSymmTests`, `MatchAe`: the two open statements, in exact words.
* `pairMean_split`: what `means_flow_of_parts` takes from `pair_symm` (its step `hv`), for `pairMean` instead of `pairValue p I false`.
* `pairMean_integrable`: what `pair_integrable` takes from it.
* `pairSymmTests_of`: the present `pair_symm` (all moving paths) gives `PairSymmTests`, so nothing proved for it is lost.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3

/-! ### Words -/

/-- The pairs whose first path lands in its receiver. -/
def Landed : Set (AnnularCut × DirectedPair) := {w | w.2.1.finish ∈ w.1.receive false}

/-- The mean off both paths by cases: described from the first path on `T`, from the second path off `T`. -/
def pairMean (p : PairParameters) (T : Set (AnnularCut × DirectedPair)) (w : AnnularCut × DirectedPair) (x : ℂ) : ℝ :=
  if w ∈ T then pairValue p w.1 false w.2 x else pairValue p w.1 true w.2 x

/-- **Open.** The words of `pair_symm` with one more hypothesis: the moving path passes the tests. -/
def PairSymmTests : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), B ∈ Tests z.1 z.2.2 (!j) → ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 j (pairAt j z.2.2 B) x

/-- The words of `pair_symm` itself (`MeansFlowRoot.lean`, l. 2332). -/
def PairSymm : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 j (pairAt j z.2.2 B) x

/-- **Open (small).** A moving path which crosses together with the held one passes the first match, almost surely: clause 2 of `FlowPart`
(from the entrance of the last chamber on the path is a chord of that chamber, stopped at the outer edge) and the deterministic
`N79_1Rul.matchStep`. -/
def MatchAe : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), z.1.crossing (pairAt j z.2.2 B) → B ∈ Tests z.1 z.2.2 (!j)

/-! ### Small facts -/

/-- The pair of `Tests` is `pairAt`. -/
theorem tests_pair (A B : Curve) (j : Bool) :
    (if (!j) = true then (A, B) else (B, A)) = pairAt j A B := by
  cases j <;> rfl

theorem pr_held (j : Bool) (A B : Curve) : pr (pairAt j A B) j = A := by cases j <;> rfl

theorem pr_moved (j : Bool) (A B : Curve) : pr (pairAt j A B) (!j) = B := by cases j <;> rfl

/-- The description from the held path is the held mean plus the correction of the moving path. -/
theorem pairValue_held (p : PairParameters) (I : AnnularCut) (j : Bool) (A B : Curve) (x : ℂ) :
    pairValue p I j (pairAt j A B) x = heldValue p I A (!j) x + cellCorr p I A (!j) B x := by
  unfold pairValue
  rw [pr_held, pr_moved]

/-- Where a test is possible, the held path lands in its receiver. -/
theorem held_lands {I : AnnularCut} {A : Curve} {j : Bool} {ν : Measure Curve} (h : 0 < ν (Tests I A (!j))) :
    A.finish ∈ I.receive j := by
  obtain ⟨B, hB⟩ : (Tests I A (!j)).Nonempty := nonempty_of_measure_ne_zero h.ne'
  have hc : I.crossing (pairAt j A B) := by
    have := hB.2
    rwa [tests_pair] at this
  cases j
  · exact hc.2.1
  · exact hc.2.2

/-- The first path held: every pair is in `Landed`. -/
theorem landed_first {I : AnnularCut} {A : Curve} {ν : Measure Curve} (h : 0 < ν (Tests I A (!false))) (B : Curve) :
    (I, pairAt false A B) ∈ Landed := held_lands h

theorem locInt_congr {g g' : ℂ → ℝ} (h : g =ᵐ[volume] g') (hg : LocallyIntegrable g) : LocallyIntegrable g' := by
  intro x
  obtain ⟨s, hs, hi⟩ := hg x
  exact ⟨s, hs, hi.congr_fun_ae (ae_restrict_of_ae h)⟩

/-- The moving path is ordered with the held one, almost surely (clause 4 of `FlowPart`). -/
theorem ordered_ae {p : PairParameters} {R : Measure OuterTrial} {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve}
    (hML : MovingLaw p R j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2), z.1.ordered (pairAt j z.2.2 B) := by
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  filter_upwards [ae_of_ae_map hproj.aemeasurable hML.2.2.2.2] with z hz hpos
  have h := (hz hpos).2.2.2
  filter_upwards [h] with B hB
  rwa [tests_pair] at hB

/-! ### The assembly -/

section
variable {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
  (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) {J : Measure DirectedPair} (hJ : J = P) {e : Exp}
  (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) {ρ : Measure Seen}
  {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ)
include hp hP hu hm ht hJ hae hML

/-- **What the root takes from `pair_symm`** (the step `hv` of `means_flow_of_parts`), for the mean by cases: for almost every held datum
and almost EVERY moving path, tested or not, the mean of the pair is the held mean plus the correction of the moving path. -/
theorem pairMean_split (hsym : PairSymmTests) (hmatch : MatchAe) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ),
        pairMean p Landed (z.1, pairAt j z.2.2 B) x = heldValue p z.1 z.2.2 (!j) x + cellCorr p z.1 z.2.2 (!j) B x := by
  cases j
  · -- the first path is held: it lands in its receiver, the mean is described from it, nothing to compare
    refine Eventually.of_forall fun z hpos => Eventually.of_forall fun B => Eventually.of_forall fun x => ?_
    have hT := landed_first hpos B
    simp only [pairMean, hT, ↓reduceIte]
    exact pairValue_held p z.1 false z.2.2 B x
  filter_upwards [hsym p P hp hP u hu δ hm ht J hJ e S D hae true ρ κ hML, hmatch p P hp hP u hu δ hm ht J hJ e S D hae true ρ κ hML,
    ordered_ae hML] with z hs hmt hord hpos
  filter_upwards [hs hpos, hmt hpos, hord hpos] with B hB hmB hoB
  by_cases hT : (z.1, pairAt true z.2.2 B) ∈ Landed
  · -- both paths land in their receivers: the pair crosses, the moving path passes the tests, the two descriptions agree
    have hcr : z.1.crossing (pairAt true z.2.2 B) := ⟨hoB, hT, held_lands hpos⟩
    filter_upwards [hB (hmB hcr)] with x hx
    simp only [pairMean, hT, ↓reduceIte]
    rw [hx, pairValue_held]
  · -- the first path moves and does not land in its receiver: the mean is described from the second path
    refine Eventually.of_forall fun x => ?_
    simp only [pairMean, hT, ↓reduceIte]
    exact pairValue_held p z.1 true z.2.2 B x

/-- **What `pair_integrable` takes from `pair_symm`**, for the mean by cases. -/
theorem pairMean_integrable (hsym : PairSymmTests) (hmatch : MatchAe)
    (hheld : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → LocallyIntegrable (heldValue p z.1 z.2.2 (!j)))
    (hcorr : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (cellCorr p z.1 z.2.2 (!j) B)) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (pairMean p Landed (z.1, pairAt j z.2.2 B)) := by
  filter_upwards [pairMean_split hp hP hu hm ht hJ S D hae j hML hsym hmatch, hheld, hcorr] with z h1 h2 h3 hpos
  filter_upwards [h1 hpos, h3 hpos] with B hB hc
  have h : LocallyIntegrable (heldValue p z.1 z.2.2 (!j) + cellCorr p z.1 z.2.2 (!j) B) := (h2 hpos).add hc
  refine locInt_congr ?_ h
  filter_upwards [hB] with x hx
  exact hx.symm

end

end IGBlueprint.Lib.N78_Mxa

namespace IGBlueprint.Lib.N78_Mxa

/-- The present `pair_symm` gives the weaker one: nothing proved for it is lost. -/
theorem pairSymmTests_of (h : PairSymm) : PairSymmTests :=
  fun p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML =>
    (h p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML).mono fun _ hz hpos => (hz hpos).mono fun _ hB _ => hB

end IGBlueprint.Lib.N78_Mxa

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3

/-! ### What the mean by cases costs: two statements of measurability (for `means_data`, `means_sets`) -/

/-- **Open.** The words of `pair_aemeasurable` for the description from the second path. -/
def PairMeasurableSecond : Prop := ∀ (p : PairParameters) (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace),
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 true w.1.2 w.2)
      (M.prod volume)

/-- **Open (small).** The set of the cases is measurable up to a null set, under every law of good pairs (as `goodPairs_nullMeasurable`). -/
def LandedMeas : Prop := ∀ (M : Measure (AnnularCut × DirectedPair)) [SFinite M],
    (∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2) → NullMeasurableSet Landed M

/-- With both, the mean by cases is measurable in (pair, point), which is what `means_data` asks of `pairValue p I false`. -/
theorem pairMean_aemeasurable (h1 : N78_Mhd.PairMeasurable) (h2 : PairMeasurableSecond) (h3 : LandedMeas) (p : PairParameters) (hp : p.good)
    (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairMean p Landed w.1 w.2) (M.prod volume) := by
  obtain ⟨T, hT, hTm, hTe⟩ := (h3 M (h.mono fun w hw => ⟨hw.1, hw.2.1⟩)).exists_measurable_subset_ae_eq
  have hf := h1 p hp M h
  have hg := h2 p hp M h
  have hset : MeasurableSet {w : (AnnularCut × DirectedPair) × ℂ | w.1 ∈ T} := measurable_fst hTm
  have hpw : AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ =>
      if w.1 ∈ T then pairValue p w.1.1 false w.1.2 w.2 else pairValue p w.1.1 true w.1.2 w.2) (M.prod volume) := by
    refine ⟨fun w => if w.1 ∈ T then hf.mk _ w else hg.mk _ w, Measurable.ite hset hf.measurable_mk hg.measurable_mk, ?_⟩
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with w e1 e2
    by_cases hw : w.1 ∈ T
    · simp only [hw, ↓reduceIte]; exact e1
    · simp only [hw, ↓reduceIte]; exact e2
  refine hpw.congr ?_
  have hq : ∀ᵐ w ∂M.prod volume, (w.1 ∈ T) = (w.1 ∈ Landed) :=
    (Measure.quasiMeasurePreserving_fst (μ := M) (ν := (volume : Measure ℂ))).ae hTe
  filter_upwards [hq] with w hw
  simp only [pairMean, hw]

end IGBlueprint.Lib.N78_Mxa
