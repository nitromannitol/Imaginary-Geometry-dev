import IGBlueprint.Lib.N79_1HitLowRoot
import IGBlueprint.Lib.N79_1DkxEnd

/-!
# Node 79.1, change of coordinates in a pocket: the pockets with the paste clause

`PocketAt` does not say that the second line follows the pocket. `PokUp`, `PokLow` say it too (`Pasted`, from 5.3); the proofs of `ae_pokUp`, `ae_pokLow`
are those of `ae_pocketAt`, `ae_pocketAtLow` with these words.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open scoped NNReal ENNReal Real Classical

/-- `PocketAt` with the paste clause. -/
def PokUp (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  N5_3Fin.Good (graphPath k wL g) ∧ N5_3Fin.Good (graphPath k wR (shift g (-d))) ∧
  Pasted (graphPath k wR (shift g (-d))) (graphPath k wL g) .left ∧
  ∀ q : ℚ, (q:ℝ) < 0 →
    ∃ P : Pocket, P.ofChord (graphPath k wR (shift g (-d))) ∧ P.side = .left ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wL v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k g) ∧ P.branch (graphPath k wL g) = a.path

/-- `PocketAtLow` with the paste clause. -/
def PokLow (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  N5_3Fin.Good (graphPath k wL g) ∧ N5_3Fin.Good (graphPath k wR (shift g (-d))) ∧
  Pasted (graphPath k wL g) (graphPath k wR (shift g (-d))) .right ∧
  ∀ q : ℚ, 0 < (q:ℝ) →
    ∃ P : Pocket, P.ofChord (graphPath k wL g) ∧ P.side = .right ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wR v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k (shift g (-d))) ∧
        P.branch (graphPath k wR (shift g (-d))) = a.path

theorem pokUp_ae (k d : ℝ) (hk : flowing k) (hd : 0 < d) (wL wR : Word) (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (U : Set (Word × (Curve × HField))) (hU : MeasurableSet U) (hUe : ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) :
    ∀ᵐ g ∂wL.field k, PokUp U k d wL wR g := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hPp : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k _
  obtain ⟨h1, -, h2⟩ := N79_1Dkx.Pok.both hk hd hL hR hw
  filter_upwards [h1, N65_1Fin.pasted_ae h2 (h1.mono fun _ h => h.2 .left), Line2Contacts.pocketUsual k d hk hd wL wR hL hR hw U hU hUe] with g a1 a2 a3
  exact ⟨(a1.1 .left).1, (a1.2 .left).1, a2, fun q hq => (a3.2.2 q hq).2⟩

theorem pokLow_ae (k d : ℝ) (hk : flowing k) (hd : 0 < d) (wL wR : Word) (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (U : Set (Word × (Curve × HField))) (hU : MeasurableSet U) (hUe : ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) :
    ∀ᵐ g ∂wL.field k, PokLow U k d wL wR g := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hPp : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k _
  obtain ⟨h1, h2, -⟩ := N79_1Dkx.Pok.both hk hd hL hR hw
  filter_upwards [h1, N65_1Fin.pasted_ae h2 (h1.mono fun _ h => h.1 .right), Line2Contacts.pocketUsualLow k d hk hd wL wR hL hR hw U hU hUe] with g a1 a2 a3
  exact ⟨(a1.1 .right).1, (a1.2 .right).1, a2, fun q hq => (a3.2.2 q hq).2⟩

/-- For almost every field of `I`, every rational datum has a half-plane field with its pockets. -/
theorem ae_pokUp (p : PairParameters) (hp : p.good)  (I : AnnularCut) (hI : I.marked)
    (U : Set (Word × (Curve × HField))) (hUm : MeasurableSet U)
    (hFull : ∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, XDatum p I c ε x →
      ∃ g : HField, restrictField (halfDisc c ε) g = I.edgeField p h c ε ∧ XLines p I h c ε x g ∧
        PokUp U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g) := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
  by_cases hX : XDatum p I c ε x
  swap
  · exact Eventually.of_forall fun _ h => absurd h hX
  obtain ⟨ok0, ok1, l0, l1⟩ := hX
  obtain ⟨hε, hsmall, hx, -, -⟩ := id ok0
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb := edgeSteps_spec p I c hε'
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have w : ∀ s, ∃ F, I.EdgeVersion p s c ε x F := fun s => by
    refine (edgeWords p I hp s).member c ε x ?_
    cases s
    · exact ⟨ok0.1, ok0.2.1, ok0.2.2.1, Or.inr ⟨x, rfl⟩, ok0.2.2.2.2⟩
    · exact ⟨ok1.1, ok1.2.1, ok1.2.2.1, Or.inr ⟨x, rfl⟩, ok1.2.2.2.2⟩
  have hF := fun s => Classical.epsilon_spec (w s)
  have hlaw := xfield_law p hp I c ε x hε
  have hU := pokUp_ae p.q p.d hk hp.2.1 _ _ l1 l0 (xword_diff p hp I c ε x hε) U hUm hFull
  rw [← hlaw.2] at hU
  have hg := ae_of_ae_map hlaw.1 hU
  have key : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      ∃ g' : HField, restrictField (halfDisc c ε) g' = restrictField (halfDisc c ε) g ∧
        (∀ s : Bool, Classical.epsilon (I.EdgeVersion p s c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p s) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        PokUp U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g') := by
    filter_upwards [hg, (hF false).2, (hF true).2] with g h1 e0 e1
    refine ⟨g, rfl, fun s => ?_, h1⟩
    cases s
    · exact e0
    · exact e1
  have h2ε : 2*(ε:ℝ) ≤ min π I.modulus := hsmall.le
  have := edge_ae p I (edgeFacts_marked p I hI) (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2ε _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun y => ∃ g' : HField, restrictField (halfDisc c ε) g' = y ∧
      (∀ s : Bool, Classical.epsilon (I.EdgeVersion p s c ε x) y =
        ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p s) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
      PokUp U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g')) key
  filter_upwards [this] with h hh _
  obtain ⟨g, hr, hl, hP⟩ := hh
  refine ⟨g, hr, fun s => ?_, hP⟩
  change (Classical.epsilon (I.EdgeVersion p s c ε x) (I.edgeField p h c ε)).map _ = _
  rw [hl s]


/-- For almost every field of `I`, every rational datum of the lower case has a half-plane field with its pockets. -/
theorem ae_pokLow (p : PairParameters) (hp : p.good)  (I : AnnularCut) (hI : I.marked)
    (U : Set (Word × (Curve × HField))) (hUm : MeasurableSet U)
    (hFull : ∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, XDatumLow p I c ε x →
      ∃ g : HField, restrictField (halfDisc c ε) g = I.edgeField p h c ε ∧ XLinesLow p I h c ε x g ∧
        PokLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g) := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
  by_cases hX : XDatumLow p I c ε x
  swap
  · exact Eventually.of_forall fun _ h => absurd h hX
  obtain ⟨ok1, l1, l0⟩ := hX
  obtain ⟨hε, hsmall, hx, -, -⟩ := id ok1
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb := edgeSteps_spec p I c hε'
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hxc : |(-(x:ℝ)) + c| < ε := by
    rw [show (-(x:ℝ)) + c = -((x:ℝ) - c) by ring, abs_neg]; exact hx
  have w : ∀ θ : ℝ, ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) θ).ready → ∃ F, EdgeVersionAt p I θ c ε x F := by
    intro θ hr
    obtain ⟨F, hF, hae⟩ := IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb.1 (-(x:ℝ)) θ c ε hr hxc
    exact ⟨F, hF, hae⟩
  have hF0 := Classical.epsilon_spec (w (lowAngle p) (IGBlueprint.Lib.N5_2.ready_of_legal l0))
  have hF1 := Classical.epsilon_spec (w (pathAngle p true) (IGBlueprint.Lib.N5_2.ready_of_legal l1))
  have hlaw := afield_law p hp I c ε x hε (lowAngle p)
  have hU := pokLow_ae p.q (p.r - p.d) hk (by linarith [hp.2.2]) _ _ l0 l1 (yword_diff p hp I c ε x hε) U hUm hFull
  unfold yword at hU
  rw [← hlaw.2] at hU
  have hg := ae_of_ae_map hlaw.1 hU
  have key : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      ∃ g' : HField, restrictField (halfDisc c ε) g' = restrictField (halfDisc c ε) g ∧
        (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g').through
            (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        PokLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g') := by
    filter_upwards [hg, hF0.2, hF1.2] with g h1 e0 e1
    exact ⟨g, rfl, e0, e1, h1⟩
  have h2ε : 2*(ε:ℝ) ≤ min π I.modulus := hsmall.le
  have := edge_ae p I (edgeFacts_marked p I hI) (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2ε _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun y => ∃ g' : HField, restrictField (halfDisc c ε) g' = y ∧
      (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) y =
        ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
      (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) y =
        ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
      PokLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g')) key
  filter_upwards [this] with h hh _
  obtain ⟨g, hr, e0, e1, hP⟩ := hh
  refine ⟨g, hr, ⟨?_, ?_⟩, hP⟩
  · change (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) (I.edgeField p h c ε)).map _ = _
    rw [e0]
  · rw [lineOf_true_eq]
    change (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) (I.edgeField p h c ε)).map _ = _
    rw [e1]


end IGBlueprint.Lib.N79_1Dlp
