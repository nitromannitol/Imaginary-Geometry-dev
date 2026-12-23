import IGBlueprint.S70RangeData
import IGBlueprint.S66ProperData
import IGBlueprint.Lib.N5_2

/-! Assembly of node 70.2 from nodes 66.3 and 70.1 and the steps of the text that have no
node of their own, all as hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N70_2

open IGBlueprint

/-- The reading of every complementary component, the last clause of `lowRead`. -/
def GapRead (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
    ∀ p ∈ HitProgram.dictionary D,
      let B := W p
      let q := p.pending D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

/-- The programs read in the cover stay in the closed bank region and keep the order of the
common contacts. -/
def Contained (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  ∀ p ∈ lowList D, (W p).trace ⊆ Z.closed ∧
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → (W p).precedes x y

/-- The union of the lifted traces of the programs that reach their tests. -/
def hitUnion (D : HitBook) (u : ℂ) (W : HitProgram → Curve) : Set Sph :=
  ⋃ p ∈ HitProgram.dictionary D,
    ⋃ (_ : D.reached ((W p).map (coverDisk u)) p.tests), (W p).trace

/-- The conclusion of node 70.2 at one field. -/
def Conclusion (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop :=
  ∃ B, lowRead D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = D.ranges W ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached (W p) p.tests), (B p).trace)

/-- The left bank reaches the genuine circle first: the mirror of `lowerFirstGenuine`. -/
def upperFirstGenuine (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop :=
  ((geometricBanks K w u g .left).through (frontier half \ {pt 0})).finish ≠ pole

/-- The strict alphabet seen in the mirror: the letter `θ` becomes `2π - θ`. -/
def mirrorAngles : Set ℝ := (fun θ => 2 * Real.pi - θ) '' rationalAngles

/-- `HitProgram.dictionary` with the alphabet as a parameter. -/
def dictionaryOn (A : Set ℝ) (D : HitBook) : Set HitProgram :=
  {p | (p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ A) ∧ p.last.isSome ∧ p.avoids D (pt 0)}

/-- `lowRead` with the alphabet as a parameter. -/
def lowReadOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ s, W (.extreme s) = Z s) ∧
  (∀ p ∈ dictionaryOn A D ∪ range HitProgram.extreme, let B := W p
    let E := B.map (coverDisk u)
    B.Simple ∧ programLift u E B ∧ E.initialAgreement (p.origin K w u g) ∧
    B.trace ⊆ Z.closed ∧
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → B.precedes x y) ∧
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
    ∀ p ∈ dictionaryOn A D,
      let B := W p
      let q := p.pending D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

/-- The conclusion of node 70.2 at one field, with the alphabet as a parameter. -/
def ConclusionOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop :=
  ∃ B, lowReadOn A D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = closure (⋃ p ∈ dictionaryOn A D,
      ⋃ (_ : D.reached (W p) p.tests), (W p).trace) ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ dictionaryOn A D,
        ⋃ (_ : D.reached (W p) p.tests), (B p).trace)

/-- At the alphabet of the frozen text the parameterised conclusion is the conclusion. -/
theorem conclusionOn_rational (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :
    ConclusionOn rationalAngles D K w u g = Conclusion D K w u g := rfl

private theorem contRun (c : Curve) : ContinuousOn c.run unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine c.rep.continuous.congr fun t => ?_
  simp [Set.domRestrict, Curve.run, t.2]

private theorem compactTrace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image_of_continuousOn (contRun c)

private theorem traceMap {f : Sph → Sph} {c : Curve} (hf : ContinuousOn f c.trace) :
    (c.map f).trace = f '' c.trace := by
  have h : ContinuousOn (f ∘ c.run) unitInterval :=
    hf.comp (contRun c) (mapsTo_image _ _)
  rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl, N5_2.trace_ofFun h, image_comp]
  rfl

private theorem imageClosure {f : Sph → Sph} {S T : Set Sph} (hT : IsCompact T)
    (hf : ContinuousOn f T) (hS : S ⊆ T) : f '' closure S = closure (f '' S) := by
  have hc : closure S ⊆ T := closure_minimal hS hT.isClosed
  refine Subset.antisymm ((hf.mono hc).image_closure) ?_
  exact closure_minimal (image_mono subset_closure)
    ((hT.of_isClosed_subset isClosed_closure hc).image_of_continuousOn (hf.mono hc)).isClosed

/-- The range of the radial path follows from the range of its lift. -/
private theorem radial_range {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField}
    {B : HitProgram → Curve} (hread : lowRead D K w u g B)
    (hX : (fullLift K w u g).liftsFrom u (radialPath K w u g))
    (hr : (fullLift K w u g).trace = closure (hitUnion D u B)) :
    (radialPath K w u g).trace = D.ranges (fun p => (B p).map (coverDisk u)) := by
  obtain ⟨-, -, -, -, hcont, hmap⟩ := hX
  set X := fullLift K w u g
  have hsub : hitUnion D u B ⊆ X.trace := hr ▸ subset_closure
  have hB : ∀ p ∈ HitProgram.dictionary D,
      ((B p).map (coverDisk u)).trace = coverDisk u '' (B p).trace := fun p hp =>
    traceMap (hread.2.1 p (Or.inl hp)).2.1.2.2.2.2.1
  have hU : (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached ((B p).map (coverDisk u)) p.tests),
          ((B p).map (coverDisk u)).trace) = coverDisk u '' hitUnion D u B := by
    simp only [hitUnion, image_iUnion]
    exact iUnion₂_congr fun p hp => iUnion_congr fun _ => hB p hp
  unfold HitBook.ranges
  rw [hU, ← imageClosure (compactTrace X) hcont hsub, ← hr, ← traceMap hcont, hmap]

/-- **Node 70.2, assembled.** `h663` is node 66.3 and `h701` is node 70.1, both in the
words of the frozen text.  In the case where the right bank reaches the genuine circle
first, `hcont`, `hgap`, `hin` and `hex` are the containment, the reading of the gaps and
the two halves of the exhaustion for the journey of node 70.1.  `hint` is the case in which
neither bank reaches the circle.  The case in which the left bank reaches it first is read in
the mirror: `hgen` is the lower case for the mirrored alphabet, which the lemmas of nodes
69.2 to 69.4 give once they carry the alphabet as a parameter, and `hflip` is the transport
of the word, the field and the tests by the reflection. -/
theorem n70_2_of (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (h663 : lowerProper K w u)
    (h701 : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W ∧
        (∀ s, J.assemble D K u g W (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        ∀ p ∈ lowList D, J.assemble D K u g W p = W p)
    (hcont : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) → Contained D K w u g W)
    (hgap : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) → GapRead D K w u g W)
    (hin : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) →
        hitUnion D u W ⊆ (fullLift K w u g).trace)
    (hex : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) →
        (fullLift K w u g).trace ⊆ closure (hitUnion D u W))
    (hint : ∀ᵐ g ∂w.field K, ¬ lowerFirstGenuine K w u g → ¬ upperFirstGenuine K w u g →
      Conclusion D K w u g)
    (hgen : ∀ (D : HitBook) (w : Word) (u : ℂ), w.branching K → u ∈ H → D.forProfile w u →
      ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ConclusionOn mirrorAngles D K w u g)
    (hflip : ∃ (D' : HitBook) (w' : Word) (u' : ℂ) (T : HField → HField),
      w'.branching K ∧ u' ∈ H ∧ D'.forProfile w' u' ∧ AEMeasurable T (w.field K) ∧
      (w.field K).map T ≪ w'.field K ∧
      ∀ᵐ g ∂w.field K, upperFirstGenuine K w u g →
        lowerFirstGenuine K w' u' (T g) ∧
          (ConclusionOn mirrorAngles D' K w' u' (T g) → Conclusion D K w u g)) :
    lowProgramRange D K w u := by
  change ∀ᵐ g ∂w.field K, Conclusion D K w u g
  have href : ∀ᵐ g ∂w.field K, ¬ lowerFirstGenuine K w u g → upperFirstGenuine K w u g →
      Conclusion D K w u g := by
    obtain ⟨D', w', u', T, hw', hu', hD', hT, hac, hback⟩ := hflip
    filter_upwards [hback, ae_of_ae_map hT (hac.ae_le (hgen D' w' u' hw' hu' hD'))]
      with g hb hg
    intro _ hup
    exact (hb hup).2 (hg (hb hup).1)
  filter_upwards [h663.1.2.2, h701, hcont, hgap, hin, hex, hint, href]
    with g hshape h1 h2 h3 h4 h5 h6 h7
  by_cases hlow : lowerFirstGenuine K w u g
  swap
  · by_cases hup : upperFirstGenuine K w u g
    · exact h7 hlow hup
    · exact h6 hlow hup
  obtain ⟨J, W, hJ, hbank, heq⟩ := h1 hlow
  have hext : ∀ s, W (.extreme s) = geometricBanks K w u g s := fun s =>
    (heq _ (Or.inr ⟨s, rfl⟩)).symm.trans (hbank s)
  have hc := h2 hlow J W hJ hext
  have hread : lowRead D K w u g W := by
    refine ⟨hext, fun p hp => ?_, h3 hlow J W hJ hext⟩
    obtain ⟨hs, hl, -, hi⟩ := hJ.1.2.2.1 p hp
    exact ⟨hs, hl, hi, (hc p hp).1, (hc p hp).2⟩
  have hr : (fullLift K w u g).trace = closure (hitUnion D u W) :=
    Subset.antisymm (h5 hlow J W hJ hext)
      (closure_minimal (h4 hlow J W hJ hext) (compactTrace _).isClosed)
  exact ⟨W, hread, radial_range hread hshape.1.1 hr, hr⟩

end IGBlueprint.Lib.N70_2
