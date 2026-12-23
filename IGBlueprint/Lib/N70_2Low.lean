import IGBlueprint.S70RangeData
import IGBlueprint.S66ProperData
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_1Same
import IGBlueprint.Lib.N8_4FarPieces
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N27_1CurveSplit

/-!
Nodes 70.1 and 70.2 from one statement, `HLowOn`, about one journey and one family of programs
chosen for almost every field in which the right bank reaches the genuine circle first.  The
alphabet of the programs is a parameter, because the mirrored case of 70.2 needs the same
statement for the mirrored alphabet; at the alphabet of the frozen text the parameterised
predicates are the frozen ones.  `n70_1_of_low` is node 70.1, by the splicing of the pieces
(the proof of s1).  `n70_2_of_low` is node 70.2 (the assembly and the reading predicates are
those of c5).  `program_trace_subset` is the first step towards the fourth clause of `HLowOn`:
a program is on the radial path as soon as its piece in every slit copy is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N70_2

open IGBlueprint

/-! ### The predicates with the alphabet as a parameter -/

/-- The left bank reaches the genuine circle first: the mirror of `lowerFirstGenuine`. -/
def upperFirstGenuine (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop :=
  ((geometricBanks K w u g .left).through (frontier half \ {pt 0})).finish ≠ pole

/-- The strict alphabet seen in the mirror: the letter `θ` becomes `2π - θ`. -/
def mirrorAngles : Set ℝ := (fun θ => 2 * Real.pi - θ) '' rationalAngles

/-- `HitProgram.dictionary` with the alphabet as a parameter. -/
def dictionaryOn (A : Set ℝ) (D : HitBook) : Set HitProgram :=
  {p | (p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ A) ∧ p.last.isSome ∧ p.avoids D (pt 0)}

/-- `lowList` with the alphabet as a parameter. -/
def lowListOn (A : Set ℝ) (D : HitBook) : Set HitProgram :=
  dictionaryOn A D ∪ range HitProgram.extreme

def passagesOn (A : Set ℝ) (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :=
  ∀ p ∈ lowListOn A D, ∀ i,
    let C := J.copies i
    let q := J.atCopy D u W p i
    let B := J.piece D K u g W p i
    (W p).precedes C.source C.closing ∧
      (C.run D K u q g).state.done = true ∧ B.start = C.source ∧ B.finish = C.closing ∧
      B = (W p).between C.source C.closing

def junctionsOn (A : Set ℝ) (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let k := dual K
  let a := outwardArrival K w u (Side.right.θ+π) g
  ∀ p ∈ lowListOn A D, ∀ i j, i.val+1 = j.val →
    let C := J.copies i
    let X := J.piece D K u g W p i
    let Y := J.piece D K u g W p j
    let θ := (J.atCopy D u W p j).first - π
    let h := (θ + π/2)*chi k
    let b := if J.orient = .right then j.val*period k-h else (j.val-1 : ℕ)*period k+h
    let A := X.map (coverOut u)
    let B := Y.map (coverOut u)
    (C.run D K u (J.atCopy D u W p i) g).state.last = θ ∧
    X.finish = Y.start ∧
    if p = HitProgram.extreme .right ∧ X.finish = J.stem.finish then
      a.marked J.letter ∧ a.stem = J.stem.map (coverOut u) ∧
        J.resumes u a (W p) ∧ B.initialAgreement (((W p).after J.stem).map (coverOut u))
    else
      (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < J.orient.sign*(z-v) ∧
        (A.part r 1).join (B.part 0 t) = linePiece v z) ∨
      (0 < b ∧ a.witness J.orient b A B)

def precedingReadOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) (x : Sph) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ p ∈ dictionaryOn A D,
    let T := W p
    let B := T.through {x}
    x ∈ T.trace ∧ B.start = pt 0 ∧ B.finish = x ∧
    (x ≠ pt 0 → B.Simple ∧ B.openTrace ⊆ half ∧
      ContinuousOn (coverDisk u) B.trace ∧
      (B.map (coverDisk u)).initialAgreement (p.origin K w u g))) ∧
  ∀ C ∈ Z.disks, X.firstTime {x} ≤ C.first X →
    ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
      ∀ p ∈ dictionaryOn A D,
        let B := (W p).through {x}
        let q := p.pending D u (B.through {C.leave})
        let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
        let v := q.result D (coverDisk u ∘ d.f) k c
        B.precedes C.leave C.enter ∧ v.state.done = true ∧
          B.between C.leave C.enter = v.state.past.map d.f

def seedSeamOn (A : Set ℝ) (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let P := dictionaryOn A D
  C.source ∈ Z.contacts ∧ (C.source = pt 0 ∨ C.source ∈ commonInterior Z) ∧
  precedingReadOn A D K w u g W C.source ∧
  (∀ p ∈ P ∪ {HitProgram.extreme .left},
    let Y := W p
    let V := Y.through {C.source}
    let q := p.pending D u V
    C.source ∈ Y.trace ∧
    (Y.after V).initialAgreement (C.out D K u q g) ∧
    (C.source = pt 0 → ((C.out D K u q g).map (coverDisk u)).initialAgreement (p.origin K w u g)) ∧
    ∀ B ∈ Z.disks, X.firstTime {C.source} ≤ B.first X →
      V.precedes B.leave B.enter ∧ (V.between B.leave B.enter).trace ⊆ closure B.U) ∧
  closure (⋃ p ∈ P, ((W p).through {C.source}).trace) =
    (X.after (X.through {C.source})).trace

def gatesOn (A : Set ℝ) (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  J.ofAccess K w u g ∧ J.stem.StrictPrefix (W (.extreme .right)) ∧
  (∀ p ∈ lowListOn A D,
    let B := W p
    let E := B.map (coverDisk u)
    B.Simple ∧ programLift u E B ∧ C.source ∈ B.trace ∧
      E.initialAgreement (p.origin K w u g)) ∧
  passagesOn A J D K u g W ∧
    junctionsOn A J D K w u g W

def realizedOn (A : Set ℝ) (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  gatesOn A J D K w u g W ∧ seedSeamOn A J D K w u g W

/-- The reading of every complementary component, the last clause of `lowRead`. -/
def GapReadOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
    ∀ p ∈ dictionaryOn A D,
      let B := W p
      let q := p.pending D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

/-- The programs read in the cover stay in the closed bank region and keep the order of the
common contacts. -/
def ContainedOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  ∀ p ∈ lowListOn A D, (W p).trace ⊆ Z.closed ∧
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → (W p).precedes x y

/-- The union of the lifted traces of the programs that reach their tests. -/
def hitUnionOn (A : Set ℝ) (D : HitBook) (u : ℂ) (W : HitProgram → Curve) : Set Sph :=
  ⋃ p ∈ dictionaryOn A D,
    ⋃ (_ : D.reached ((W p).map (coverDisk u)) p.tests), (W p).trace

/-- `lowRead` with the alphabet as a parameter. -/
def lowReadOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) : Prop :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ s, W (.extreme s) = Z s) ∧
  (∀ p ∈ lowListOn A D, let B := W p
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

/-- The conclusion of node 70.2 at one field. -/
def Conclusion (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop :=
  ∃ B, lowRead D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = D.ranges W ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached (W p) p.tests), (B p).trace)

/-- At the alphabet of the frozen text the parameterised conclusion is the conclusion. -/
theorem conclusionOn_rational (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :
    ConclusionOn rationalAngles D K w u g = Conclusion D K w u g := rfl

/-- At the alphabet of the frozen text the parameterised realization is the frozen one. -/
theorem realizedOn_rational (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (W : HitProgram → Curve) :
    realizedOn rationalAngles J D K w u g W = J.realized D K w u g W := rfl

/-- At the alphabet of the frozen text the parameterised reading is the frozen one. -/
theorem lowReadOn_rational (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :
    lowReadOn rationalAngles D K w u g W = lowRead D K w u g W := rfl

/-- **The journey of the lower case**, the one statement behind nodes 70.1 and 70.2. For almost
every field in which the right bank reaches the genuine circle first there are one journey and
one family of programs: the journey is realized, the two constant programs are the geometric
banks, and the programs satisfy the containment, the reading of the gaps and the two halves of
the exhaustion. -/
def HLowOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) : Prop :=
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
    ∃ (J : SlitJourney) (W : HitProgram → Curve), realizedOn A J D K w u g W ∧
      (∀ s, W (.extreme s) = geometricBanks K w u g s) ∧
      ContainedOn A D K w u g W ∧ GapReadOn A D K w u g W ∧
      hitUnionOn A D u W ⊆ (fullLift K w u g).trace ∧
      (fullLift K w u g).trace ⊆ closure (hitUnionOn A D u W)

/-! ### Curves -/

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

private theorem trace_part_le (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) :
    (c.part s 1).trace ⊆ c.trace := by
  rw [N15_1.trace_part c hs.1 hs.2 le_rfl]
  exact image_mono (Icc_subset_Icc hs.1 le_rfl)

/-- What is left after a piece is a part of the curve. -/
private theorem trace_after_through (X : Curve) (A : Set Sph) (hA : X.firstTime A ∈ unitInterval) :
    (X.after (X.through A)).trace ⊆ X.trace := by
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, X.part 0 t = X.through A ∧ X.part t 1 = c :=
    ⟨_, X.firstTime A, hA, rfl, rfl⟩
  obtain ⟨t, ht, -, he⟩ := Classical.epsilon_spec hex
  change (Classical.epsilon fun c : Curve =>
    ∃ t ∈ unitInterval, X.part 0 t = X.through A ∧ X.part t 1 = c).trace ⊆ X.trace
  rw [← he]
  exact trace_part_le X ht

private theorem firstTime_unit (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hbdd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, ?_⟩
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hbdd (mem_insert _ _)⟩
  rintro t (rfl | ht)
  exacts [zero_le_one, ht.1.1]

/-- Consecutive intervals which end at `1` cover everything after the first left end. -/
private theorem cover_intervals {n : ℕ} (s e : Fin (n+1) → ℝ)
    (hnext : ∀ i j : Fin (n+1), i.val+1 = j.val → e i = s j)
    (hlast : e (Fin.last n) = 1) {t : ℝ} (h0 : s 0 ≤ t) (h1 : t ≤ 1) :
    ∃ i, t ∈ Icc (s i) (e i) := by
  let F : Finset (Fin (n+1)) := Finset.univ.filter fun i => s i ≤ t
  have hF : F.Nonempty := ⟨0, by simp [F, h0]⟩
  let i := F.max' hF
  have hi : s i ≤ t := (Finset.mem_filter.1 (F.max'_mem hF)).2
  refine ⟨i, hi, ?_⟩
  by_cases hin : i.val < n
  · let j : Fin (n+1) := ⟨i.val+1, Nat.succ_lt_succ hin⟩
    rw [hnext i j rfl]
    by_contra h
    have hj : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h).le⟩
    have hle : j.val ≤ i.val := F.le_max' j hj
    change i.val + 1 ≤ i.val at hle
    omega
  · have : i = Fin.last n := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_last]
      omega)
    rw [this, hlast]
    exact h1

/-- Every program of the dictionary which realizes the journey stays on the lifted radial path,
as soon as its piece in every slit copy does. -/
theorem program_trace_subset {A : Set ℝ} {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ}
    {g : HField} {W : HitProgram → Curve} (h : realizedOn A J D K w u g W)
    {p : HitProgram} (hp : p ∈ dictionaryOn A D)
    (hcopy : ∀ i, (J.piece D K u g W p i).trace ⊆ (fullLift K w u g).trace) :
    (W p).trace ⊆ (fullLift K w u g).trace := by
  obtain ⟨⟨hacc, -, hprog, hpass, -⟩, -, -, -, -, hseam⟩ := h
  have hlow : p ∈ lowListOn A D := Or.inl hp
  obtain ⟨hsimple, hlift, -, -⟩ := hprog p hlow
  have hfinish : (W p).run 1 = pole := hlift.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hcopies, hnext⟩ := hacc
  set n := J.letter.natAbs with hn
  let s : Fin (n+1) → ℝ := fun i => (W p).firstTime {(J.copies i).source}
  let e : Fin (n+1) → ℝ := fun i => (W p).firstTime {(J.copies i).closing}
  have hlink : ∀ i j : Fin (n+1), i.val+1 = j.val → e i = s j := by
    intro i j hij
    simp only [e, s, (hnext i j hij).2]
  have hlast : e (Fin.last n) = 1 := by
    have hc : (J.copies (Fin.last n)).closing = pole :=
      (hcopies (Fin.last n)).2.2.2.2.2.2.2.1 (by simp [hn])
    simp only [e, hc, ← hfinish]
    exact N15_1.firstTime_run hsimple ⟨zero_le_one, le_rfl⟩
  rintro x ⟨t, ht, rfl⟩
  by_cases h0 : t ≤ s 0
  · have hx : (W p).run t ∈ ((W p).through {(J.copies 0).source}).trace := by
      change _ ∈ ((W p).part 0 (s 0)).trace
      rw [N15_1.trace_part (W p) le_rfl (firstTime_unit _ _).1 (firstTime_unit _ _).2]
      exact ⟨t, ⟨ht.1, h0⟩, rfl⟩
    have hcl : (W p).run t ∈ closure (⋃ q ∈ dictionaryOn A D,
        ((W q).through {(J.copies 0).source}).trace) :=
      subset_closure (mem_iUnion₂.2 ⟨p, hp, hx⟩)
    rw [show (J.copies 0) = J.copies ⟨0, Nat.zero_lt_succ _⟩ from rfl] at hcl
    rw [hseam] at hcl
    exact trace_after_through _ _ (firstTime_unit _ _) hcl
  · obtain ⟨i, hi⟩ := cover_intervals s e hlink hlast (not_le.1 h0).le ht.2
    obtain ⟨hprec, -, -, -, hbetween⟩ := hpass p hlow i
    apply hcopy i
    rw [hbetween]
    change _ ∈ ((W p).part (s i) (e i)).trace
    rw [N15_1.trace_part (W p) (firstTime_unit _ _).1 hprec.2.2 (firstTime_unit _ _).2]
    exact ⟨t, hi, rfl⟩

/-- The range of the radial path follows from the range of its lift. -/
private theorem radial_range {A : Set ℝ} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField}
    {B : HitProgram → Curve} (hread : lowReadOn A D K w u g B)
    (hX : (fullLift K w u g).liftsFrom u (radialPath K w u g))
    (hr : (fullLift K w u g).trace = closure (hitUnionOn A D u B)) :
    (radialPath K w u g).trace = closure (⋃ p ∈ dictionaryOn A D,
      ⋃ (_ : D.reached ((B p).map (coverDisk u)) p.tests),
        ((B p).map (coverDisk u)).trace) := by
  obtain ⟨-, -, -, -, hcont, hmap⟩ := hX
  set X := fullLift K w u g
  have hsub : hitUnionOn A D u B ⊆ X.trace := hr ▸ subset_closure
  have hB : ∀ p ∈ dictionaryOn A D,
      ((B p).map (coverDisk u)).trace = coverDisk u '' (B p).trace := fun p hp =>
    traceMap (hread.2.1 p (Or.inl hp)).2.1.2.2.2.2.1
  have hU : (⋃ p ∈ dictionaryOn A D,
        ⋃ (_ : D.reached ((B p).map (coverDisk u)) p.tests),
          ((B p).map (coverDisk u)).trace) = coverDisk u '' hitUnionOn A D u B := by
    simp only [hitUnionOn, image_iUnion]
    exact iUnion₂_congr fun p hp => iUnion_congr fun _ => hB p hp
  rw [hU, ← imageClosure (compactTrace X) hcont hsub, ← hr, ← traceMap hcont, hmap]

/-- The lower case for one alphabet: from `HLowOn` and the lift of the radial path. -/
theorem lowerCaseOn (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (h663 : liftedGeometry K w u) (hlow : HLowOn A D K w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ConclusionOn A D K w u g := by
  filter_upwards [h663.2.2, hlow] with g hshape h1 hfirst
  obtain ⟨J, W, hJ, hext, hc, hgap, hin, hex⟩ := h1 hfirst
  have hread : lowReadOn A D K w u g W := by
    refine ⟨hext, fun p hp => ?_, hgap⟩
    obtain ⟨hs, hl, -, hi⟩ := hJ.1.2.2.1 p hp
    exact ⟨hs, hl, hi, (hc p hp).1, (hc p hp).2⟩
  have hr : (fullLift K w u g).trace = closure (hitUnionOn A D u W) :=
    Subset.antisymm hex (closure_minimal hin (compactTrace _).isClosed)
  exact ⟨W, hread, radial_range hread hshape.1.1 hr, hr⟩

/-- **Node 70.2, assembled from the lower case.** `h663` is the first part of node 66.3 and
`hlow` the lower case at the alphabet of the frozen text. `hint` is the case in which neither
bank reaches the circle. The case in which the left bank reaches it first is read in the
mirror: `hgen` is the lower case for the mirrored alphabet and `hflip` is the transport of the
word, the field and the tests by the reflection. -/
theorem n70_2_of_low (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (h663 : liftedGeometry K w u)
    (hlow : HLowOn rationalAngles D K w u)
    (hint : ∀ᵐ g ∂w.field K, ¬ lowerFirstGenuine K w u g → ¬ upperFirstGenuine K w u g →
      ConclusionOn rationalAngles D K w u g)
    (hgen : ∀ (D : HitBook) (w : Word) (u : ℂ), w.branching K → u ∈ H → D.forProfile w u →
      ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ConclusionOn mirrorAngles D K w u g)
    (hflip : ∃ (D' : HitBook) (w' : Word) (u' : ℂ) (T : HField → HField),
      w'.branching K ∧ u' ∈ H ∧ D'.forProfile w' u' ∧ AEMeasurable T (w.field K) ∧
      (w.field K).map T ≪ w'.field K ∧
      ∀ᵐ g ∂w.field K, upperFirstGenuine K w u g →
        lowerFirstGenuine K w' u' (T g) ∧
          (ConclusionOn mirrorAngles D' K w' u' (T g) →
            ConclusionOn rationalAngles D K w u g)) :
    lowProgramRange D K w u := by
  change ∀ᵐ g ∂w.field K, ConclusionOn rationalAngles D K w u g
  have href : ∀ᵐ g ∂w.field K, ¬ lowerFirstGenuine K w u g → upperFirstGenuine K w u g →
      ConclusionOn rationalAngles D K w u g := by
    obtain ⟨D', w', u', T, hw', hu', hD', hT, hac, hback⟩ := hflip
    filter_upwards [hback, ae_of_ae_map hT (hac.ae_le (hgen D' w' u' hw' hu' hD'))]
      with g hb hg
    intro _ hup
    exact (hb hup).2 (hg (hb hup).1)
  filter_upwards [lowerCaseOn rationalAngles D K w u h663 hlow, hint, href] with g h1 h2 h3
  by_cases hfirst : lowerFirstGenuine K w u g
  · exact h1 hfirst
  · by_cases hup : upperFirstGenuine K w u g
    · exact h3 hfirst hup
    · exact h2 hfirst hup

/-- `hgen` of `n70_2_of_low` is the lower case at the mirrored alphabet. -/
theorem hgen_of_low (K : ℝ)
    (h663 : ∀ (w : Word) (u : ℂ), w.branching K → u ∈ H → liftedGeometry K w u)
    (hlow : ∀ (D : HitBook) (w : Word) (u : ℂ), w.branching K → u ∈ H → D.forProfile w u →
      HLowOn mirrorAngles D K w u) :
    ∀ (D : HitBook) (w : Word) (u : ℂ), w.branching K → u ∈ H → D.forProfile w u →
      ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ConclusionOn mirrorAngles D K w u g :=
  fun D w u hw hu hD => lowerCaseOn _ D K w u (h663 w u hw hu) (hlow D w u hw hu hD)

/-! ### Node 70.1: the pieces splice to the programs -/

/-- Two consecutive pieces of a simple curve from the seed. -/
private theorem join_step {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (c.part 0 a).join (c.part a b) = c.part 0 b := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · have e : c.part 0 0 = Curve.const (pt 0) := by
      rw [Lib.N7_4.part_self_eq_const]
      exact congrArg _ h0
    rw [e]
    refine Lib.N7_3Geometry.const_join_eq ?_
    rw [Lib.N1_1J.part_start]
    exact h0
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have e : c.part a a = Curve.const (c.part 0 a).finish := by
      rw [Lib.N7_4.part_self_eq_const, Lib.N1_1J.part_finish]
    rw [e, Lib.N8_4.join_const_finish]
  have haI : a ∈ unitInterval := ⟨ha, hlt.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab, hb⟩
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  have hL : 0 < Lib.N1_1.Lc (c.part 0 b) := by
    refine Lib.N1_1.Lc_pos_of_ne ?_
    rw [Lib.N1_1J.part_start, Lib.N1_1J.part_finish]
    exact fun h => (ha0.trans hlt).ne (hs h0I hbI h)
  have h1 : c.run a ≠ c.run b := fun h => hlt.ne (hs haI hbI h)
  rw [← Lib.N1_1J.joinC_eq_join (by rw [Lib.N1_1J.part_finish, Lib.N1_1J.part_start])]
  exact Lib.N27_1.CurveSplit.joinC_prefix_split c ha0 hlt hb hL h1

private theorem join_pieces {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) (τ : ℕ → ℝ) (m : ℕ)
    (h00 : 0 ≤ τ 0) (hmono : ∀ i < m, τ i ≤ τ (i+1)) (h1 : ∀ i ≤ m, τ i ≤ 1) :
    (List.ofFn fun i : Fin m => c.part (τ i) (τ (i+1))).foldl Curve.join (c.part 0 (τ 0)) =
      c.part 0 (τ m) := by
  have key : ∀ k ≤ m, 0 ≤ τ k ∧
      (List.ofFn fun i : Fin k => c.part (τ i) (τ (i+1))).foldl Curve.join (c.part 0 (τ 0)) =
        c.part 0 (τ k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h00, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hk0, e⟩ := ih (Nat.le_of_succ_le hk)
      have hm := hmono k hk
      refine ⟨hk0.trans hm, ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
      rw [e]
      exact join_step hs h0 hk0 hm (h1 _ hk)
  exact (key m le_rfl).2

private theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ Icc (0 : ℝ) 1 := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  refine ⟨le_csInf (insert_nonempty _ _) fun t ht => ?_, csInf_le hb (mem_insert _ _)⟩
  rcases ht with rfl | ht
  · exact zero_le_one
  · exact ht.1.1

private theorem firstTime_end {c : Curve} (hs : c.Simple) {x : Sph} (h1 : c.finish = x) :
    c.firstTime {x} = 1 := by
  have e : insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ ({x} : Set Sph)} = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
    rintro t (rfl | ⟨ht, h⟩)
    · rfl
    · exact hs ht (show (1 : ℝ) ∈ unitInterval by simp) ((h : c.run t = x).trans h1.symm)
  unfold Curve.firstTime
  rw [e, csInf_singleton]

private theorem assemble_eq (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) (h : J.realized D K w u g W) (p : HitProgram) (hp : p ∈ lowList D) :
    J.assemble D K u g W p = W p := by
  obtain ⟨⟨hacc, _, hprog, hpass, _⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, hcop, hlink⟩ := hacc
  obtain ⟨hs, hlift, _, _⟩ := hprog p hp
  have h0 : (W p).start = pt 0 := hlift.1
  have h1 : (W p).finish = pole := hlift.2.1
  set n := J.letter.natAbs with hn
  set τ : ℕ → ℝ := fun i =>
    if h : i < n+1 then (W p).firstTime {(J.copies ⟨i, h⟩).source} else 1 with hτ
  have hlast : (J.copies ⟨n, Nat.lt_succ_self _⟩).closing = pole :=
    (hcop ⟨n, Nat.lt_succ_self _⟩).2.2.2.2.2.2.2.1 rfl
  have hclose : ∀ i : Fin (n+1),
      (W p).firstTime {(J.copies i).closing} = τ (i.val+1) := by
    intro i
    by_cases hi : i.val+1 < n+1
    · have h2 := hlink i ⟨i.val+1, hi⟩ rfl
      rw [h2.2]
      simp only [hτ, dif_pos hi]
    · have hin : i = ⟨n, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; simp only; omega)
      simp only [hτ, dif_neg hi]
      rw [hin, hlast]
      exact firstTime_end hs h1
  have hτ1 : ∀ i, τ i ≤ 1 := by
    intro i
    simp only [hτ]
    split_ifs
    · exact (firstTime_mem _ _).2
    · exact le_rfl
  have hτi : ∀ i : Fin (n+1), τ i.val = (W p).firstTime {(J.copies i).source} := by
    intro i
    exact dif_pos i.isLt
  have hmono : ∀ i < n+1, τ i ≤ τ (i+1) := by
    intro i hi
    have h2 := (hpass p hp ⟨i, hi⟩).1.2.2
    rw [hclose ⟨i, hi⟩, ← hτi ⟨i, hi⟩] at h2
    exact h2
  have hpiece : (J.piece D K u g W p) =
      fun i : Fin (n+1) => (W p).part (τ i.val) (τ (i.val+1)) := by
    funext i
    rw [(hpass p hp i).2.2.2.2]
    unfold Curve.between
    rw [hclose i, hτi i]
  have hτ0 : (W p).through {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source} = (W p).part 0 (τ 0) := by
    show (W p).part 0 ((W p).firstTime {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source}) = _
    rw [← hτi ⟨0, Nat.zero_lt_succ _⟩]
  have hτ00 : 0 ≤ τ 0 := by
    exact le_of_le_of_eq (firstTime_mem _ _).1 (hτi ⟨0, Nat.zero_lt_succ _⟩).symm
  have hend : τ (n+1) = 1 := by simp [hτ]
  show (List.ofFn (J.piece D K u g W p)).foldl Curve.join
    ((W p).through {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source}) = W p
  rw [hpiece, hτ0, join_pieces hs h0 τ (n+1) hτ00 hmono fun i _ => hτ1 i, hend,
    Lib.N1_1.part_zero_one]

/-- **Node 70.1** from the journey of the lower case: the statement of the frozen node. -/
theorem n70_1_of_low (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hlow : HLowOn rationalAngles D K w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W ∧
        (∀ s, J.assemble D K u g W (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        ∀ p ∈ lowList D, J.assemble D K u g W p = W p := by
  filter_upwards [hlow] with g hg hfirst
  obtain ⟨J, W, hr, hext, -⟩ := hg hfirst
  refine ⟨J, W, hr, fun s => ?_, fun p hp => assemble_eq J D K w u g W hr p hp⟩
  rw [assemble_eq J D K w u g W hr _ (Or.inr ⟨s, rfl⟩), hext s]

end IGBlueprint.Lib.N70_2
