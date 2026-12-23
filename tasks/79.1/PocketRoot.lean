import HitMovedRoot
import IGBlueprint.Lib.N42_1ChartAffine

/-! # Node 79.1: `PocketSample`, root over three stated lemmas (igx-s4)

Line 1 closed the force mark of `I` at a point `p = i tp` of the old edge which is a limit of its earlier contacts.
Take a rational height `x` below `tp`, the edge lines `E1`, `E2` of `I` from `x` (angles `0` and `d/χ`), and the
half-plane field `g` which agrees with the edge field of `I` in the half disc. `E1` is line 1 near `p` and leaves `p`
along one excursion, so the pocket of the line of `g` at a rational point just beyond `p` has its entry at `p`; by
`n5_3` the second line of `g` in that pocket is a usual sample rooted at the entry, and `E2`, which is line 2 near `p`,
is it. Route: ig-max, `ig-79.1-contact-with-line-1`.

Stated lemmas: `LemmaO` (geometry of line 1 at the limit contact and `n5_2` clause 2), `PocketUsual` (half-plane only:
`n5_3` with `ReadsSecond` and the usual sample of a word), `PocketTransfer` (the change of coordinates).

Tests at `r < q λ/2` and weight near `-2`. `PocketUsual` asks only legal words; the word in a pocket takes the value
`d/λ-2 > -2` on the side of line 1 and values of `wL` on the other side, so it is legal. `XDatum` asks both edge words
from `x` legal. This needs the window beyond the force mark (`I.force < c-2ε`: below the mark the word of line 1 has
the weight `-2` exactly); then the weights are `-r/λ`, `r/λ-2` for line 1, and `r < 2λ` whenever the hypotheses are not
null. Contacts of line 1 with the boundary are a perfect set and accumulate at `p` from before; after `p` there is one
excursion, since the tip of `J` is not at its force mark (`separated`) and a first contact beyond a boundary force point
is strictly beyond it. For `r ≥ q λ/2` there is no contact and the hypotheses are null.

Hints. `LemmaO`: `tp ∈ (I.force, I.driver+2π)` (the values of `J` beyond its mark are those of `I` there).
`PocketUsual`: second conjunct of `n5_3`, the usual sample of a word (`N79_1Usual.ae_usual`), a measurable choice of
the pocket at `q`. `PocketTransfer`: choose `q` near `tp` after `g`; the line of `g` is simple, so after the exit from
the half disc it stays away from `p`. `shift (xfield p x g) (-d)` is the field of line 1 read at `x`
(`N42_1ChartAffine.shift_pullAdd`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open scoped NNReal ENNReal Real Classical

/-- The word of the edge line of angle `s` of `I` from the rational root `x`. -/
def xword (p : PairParameters) (I : AnnularCut) (c ε x : ℚ) (s : Bool) : Word :=
  (I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)

/-- The half-plane field read at the root `x`, at the angle of line 2. -/
def xfield (p : PairParameters) (x : ℚ) (g : HField) : HField :=
  pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => pathAngle p true * chi p.q) g

/-- A rational edge datum of `I` with root `x`, both edge words legal. -/
def XDatum (p : PairParameters) (I : AnnularCut) (c ε x : ℚ) : Prop :=
  EdgeOk p I false (c,ε,(x:ℝ)) ∧ EdgeOk p I true (c,ε,(x:ℝ)) ∧ (xword p I c ε x false).legal ∧
    (xword p I c ε x true).legal

/-- What `n5_3` and the usual sample give for one field `g` of the word `wL`: at every rational point left of the root
there is a pocket of the line of `wR`, and in it the line of `wL` is a usual sample. -/
def PocketAt (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  (graphPath k wL g).Simple ∧ (graphPath k wR (shift g (-d))).Simple ∧
  ∀ q : ℚ, (q:ℝ) < 0 → pt (q:ℂ) ∉ (graphPath k wR (shift g (-d))).trace ∧
    ∃ P : Pocket, P.ofChord (graphPath k wR (shift g (-d))) ∧ P.side = .left ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wL v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k g) ∧ P.branch (graphPath k wL g) = a.path

/-- **Stated lemma 3b** (half plane only). -/
def PocketUsual : Prop :=
  ∀ k d : ℝ, flowing k → 0 < d → ∀ wL wR : Word, wL.legal → wR.legal → DiffBy k d wL wR →
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) →
    ∀ᵐ g ∂wL.field k, PocketAt U k d wL wR g

/-- What `LemmaO` says about the datum `(c,ε,x)` at the point `i tp`: the edge line of angle 0 passes once through it and
leaves it along an excursion off the edge; the edge line of angle `d/χ` passes once through it and goes on as line 2. -/
def AtPoint (p : PairParameters) (I J : AnnularCut) (h : Fld I.window) (Φc : ℂ → ℂ) (B C : Curve) (c ε x : ℚ)
    (tp : ℝ) : Prop :=
  XDatum p I c ε x ∧ Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧ (x:ℝ) < tp ∧ |tp - c| < ε ∧
  (∃ s1 ∈ Icc (0:ℝ) 1, (lineOf p I h false (.inr (c,ε,(x:ℝ)))).run s1 = pt ((tp:ℂ)*Complex.I) ∧
    ∀ t ∈ Icc (0:ℝ) 1, (lineOf p I h false (.inr (c,ε,(x:ℝ)))).run t = pt ((tp:ℂ)*Complex.I) → t = s1) ∧
  (∃ q0 > tp, ∀ y ∈ Ioc tp q0, pt ((y:ℂ)*Complex.I) ∉ (lineOf p I h false (.inr (c,ε,(x:ℝ)))).trace) ∧
  ∃ s2 ∈ Ico (0:ℝ) 1, (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run s2 = pt ((tp:ℂ)*Complex.I) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run t = pt ((tp:ℂ)*Complex.I) → t = s2) ∧
    ∀ T₀ ∈ Ico (0:ℝ) 1, B.part T₀ 1 = C.map (fun q => pt (Φc (value q))) → ∀ δ > (0:ℝ),
      ∃ δ1 ∈ Ioc (0:ℝ) δ, ∃ δ2 ∈ Ioc (0:ℝ) δ,
        B.run '' Icc T₀ (T₀+δ1) = (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run '' Icc s2 (s2+δ2)

/-- **Stated lemma 3a** (geometry of line 1 at the limit contact, and `n5_2` clause 2 twice). -/
def LemmaO (p : PairParameters) : Prop :=
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C →
      ∃ (c ε x : ℚ) (tp : ℝ), AtPoint p I J h Φc B C c ε x tp

/-- The edge lines from `x` are the lines of the half-plane field `g`, up to the first exit from the half disc. -/
def XLines (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε x : ℚ) (g : HField) : Prop :=
  ∀ s : Bool, lineOf p I h s (.inr (c,ε,(x:ℝ))) =
    (((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p s) g).through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ).map
      (fun y => pt (-Complex.I*value y))

/-- **Stated lemma 3c** (the change of coordinates: pocket chart, edge coordinates of `I`, `Φ`, edge coordinates
of `J`). -/
def PocketTransfer (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      ∀ c' ε' x : ℚ, ∀ tp : ℝ, AtPoint p I J h Φc B C c' ε' x tp →
        ∀ g : HField, restrictField (halfDisc c' ε') g = I.edgeField p h c' ε' → XLines p I h c' ε' x g →
          PocketAt U p.q p.d (xword p I c' ε' x true) (xword p I c' ε' x false) (xfield p x g) →
            LineSample p U J (restrictField J.window h) C c ε

/-- The two edge words from one root differ by `d`. -/
theorem xword_diff (p : PairParameters) (hp : p.good) (I : AnnularCut) (c ε x : ℚ) (hε : (0:ℚ) < ε) :
    DiffBy p.q p.d (xword p I c ε x true) (xword p I c ε x false) := by
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb := (edgeSteps_spec p I c hε').1
  intro z hz
  rw [mem_union, not_or] at hz
  unfold xword at hz ⊢
  rw [IGBlueprint.Lib.N5_2Fin.word_heights hp.1.1 hb _ _ hz.1,
    IGBlueprint.Lib.N5_2Fin.word_heights hp.1.1 hb _ _ hz.2]
  have hχ : chi p.q ≠ 0 := by
    have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    have hs2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hp.1.1.le
    have : 0 < 2/Real.sqrt p.q - Real.sqrt p.q/2 := by
      rw [sub_pos, div_lt_div_iff₀ two_pos hs]
      nlinarith [hp.1.2]
    exact ne_of_gt this
  have h1 : pathAngle p true * chi p.q = p.d := by
    unfold pathAngle
    rw [if_pos rfl, div_mul_cancel₀ _ hχ]
  have h0 : pathAngle p false * chi p.q = 0 := by
    simp [pathAngle]
  rw [h1, h0, add_zero]

/-- The law of the field read at the root `x` is the field of the word of line 2. -/
theorem xfield_law (p : PairParameters) (hp : p.good) (I : AnnularCut) (c ε x : ℚ) (hε : (0:ℚ) < ε) :
    AEMeasurable (xfield p x) (I.edgeSteps p c ε).law ∧
      (I.edgeSteps p c ε).law.map (xfield p x) = (xword p I c ε x true).field p.q := by
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  set b := I.edgeSteps p c ε with hbdef
  have hb : b.valid := (edgeSteps_spec p I c hε').1
  have hk : 0 < p.q := hp.1.1
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk hb (x := -(x:ℝ)) (θ := pathAngle p true) hB
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = xfield p x := funext fun g => N5_2.translate_eq_pullAdd (hT g)
  have hA : AEMeasurable h' b.law := measurable_snd.aemeasurable.comp_aemeasurable hP.1
  refine ⟨hh' ▸ hA, ?_⟩
  rw [← hh']
  unfold xword
  rw [← hbdef, ← N37_3.paired_snd hk (N5_2.word_ordered b p.q (-(x:ℝ)) (pathAngle p true)), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
  rfl

/-- For almost every field of `I`, every rational datum has a half-plane field with its pockets. -/
theorem ae_pocketAt (p : PairParameters) (hp : p.good) (h2 : PocketUsual) (I : AnnularCut) (hI : I.marked)
    (U : Set (Word × (Curve × HField))) (hUm : MeasurableSet U)
    (hFull : ∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, XDatum p I c ε x →
      ∃ g : HField, restrictField (halfDisc c ε) g = I.edgeField p h c ε ∧ XLines p I h c ε x g ∧
        PocketAt U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g) := by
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
  have hU := h2 p.q p.d hk hp.2.1 _ _ l1 l0 (xword_diff p hp I c ε x hε) U hUm hFull
  rw [← hlaw.2] at hU
  have hg := ae_of_ae_map hlaw.1 hU
  have key : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      ∃ g' : HField, restrictField (halfDisc c ε) g' = restrictField (halfDisc c ε) g ∧
        (∀ s : Bool, Classical.epsilon (I.EdgeVersion p s c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p s) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        PocketAt U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g') := by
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
      PocketAt U p.q p.d (xword p I c ε x true) (xword p I c ε x false) (xfield p x g')) key
  filter_upwards [this] with h hh _
  obtain ⟨g, hr, hl, hP⟩ := hh
  refine ⟨g, hr, fun s => ?_, hP⟩
  change (Classical.epsilon (I.EdgeVersion p s c ε x) (I.edgeField p h c ε)).map _ = _
  rw [hl s]

/-- What holds for almost every field holds for almost every field given the growth. -/
theorem ae_ae_of_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X}
    {K : X → Measure Ω} (hK : Given P F id K) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, Q ω := by
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  obtain ⟨hF, -, hKm, -, hlaw⟩ := hK
  have h := hlaw univ E MeasurableSet.univ hEm
  have h0 : P {ω | F ω ∈ univ ∧ id ω ∈ E} = 0 := measure_mono_null (fun ω hω => hω.2) hE0
  rw [h0, preimage_univ, Measure.restrict_univ] at h
  have hm : AEMeasurable (fun x => K x E) (P.map F) := (Measure.measurable_coe hEm).comp_aemeasurable hKm
  have h1 : ∫⁻ x, K x E ∂(P.map F) = 0 := by
    rw [lintegral_map' hm hF, ← h]
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h1] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

/-- **`PocketSample`** from the three stated lemmas. -/
theorem pocketSample_of (p : PairParameters) (hp : p.good) (h1 : LemmaO p) (h2 : PocketUsual)
    (h3 : PocketTransfer p) : PocketSample p := by
  intro U hUm hFull I good s hs K hKg
  have hfield := ae_ae_of_given hKg (ae_pocketAt p hp h2 I good.1 U hUm hFull)
  filter_upwards [hfield, h1 I good s hs K hKg, h3 U hUm hFull I good s hs K hKg] with J e0 e1 e3
  intro hm hs' hlaw hsep
  filter_upwards [e0, e1 hm hs' hlaw hsep, e3 hm hs' hlaw hsep] with h f0 f1 f3
  intro A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hlim B hB C hC' c ε hok
  obtain ⟨c', ε', x, tp, hat⟩ := f1 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hlim B hB C hC'
  obtain ⟨g, hres, hlines, hpocket⟩ := f0 c' ε' x hat.1
  exact f3 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hlim B hB C hC' c ε hok c' ε' x tp hat g hres hlines hpocket

end IGBlueprint.Root79Line2
