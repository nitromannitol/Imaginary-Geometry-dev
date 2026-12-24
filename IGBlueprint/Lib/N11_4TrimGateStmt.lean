import IGBlueprint.Lib.N11_4TrimFirstF

/-!
# Node 11.4: the corrected first gates, split into the gates and the alternative chord

`TrimGateStmt` speaks of the path's own chord only: the two physical gates near the first end, what
they cut off, and what they keep away from.  `TrimAltStmt` gives, for any such gates, the
alternative chord.  `TrimTipStmt` is the tip clause of the path's chord.  The root
`trimAltPicturesF_of_parts` derives `TrimAltPicturesF` from the three.

The three statements are open: written here, not proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The two gates at one path, as far as the path's chord sees them. -/
structure TrimGateAt (J₀ J₁ : Junction) (κ : Shape)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x : MidChord) : Prop where
  same : ∀ i, EqOn (W (trim J₀ J₁ κ x) i) (phys (x.key J₀ J₁ κ) i) withRails
  clear : ∀ i, ClearPic x.d (phys (x.key J₀ J₁ κ) i)
  disj : Disjoint (phys (x.key J₀ J₁ κ) 0 '' withRails) (phys (x.key J₀ J₁ κ) 1 '' withRails)
  /-- both gates are seen from the base point off the hull of the other end -/
  first : ∀ i, phys (x.key J₀ J₁ κ) i ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x
  /-- the side `z.re < 0` of each gate is the part cut off -/
  sides : ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
    connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ↔ w.re < 0)
  arcs : ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆
    connectedComponentIn (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ∧ Disjoint m.trace (⋃ j, phys (x.key J₀ J₁ κ) j '' withRails)
  short₀ : ∀ t, closure (connectedComponentIn
      (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse) (basePt J₀ J₁ κ phys x))
      ∩ (x.c t).trace ⊆
    ((trim J₀ J₁ κ x).2.1 t).trace ∪ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace
  /-- the rails are on the trimmed flanks or on the crossing of the first box -/
  rails : ∀ i, ∀ w ∈ withRails \ rect, phys (x.key J₀ J₁ κ) i w ∈
    (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∪
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace
  /-- what lies at the first end is behind the gates -/
  behind : Disjoint (closure (firstPart J₀ J₁ κ phys x))
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' vMid (J₀.box κ).F.box)
  /-- of the path only the crossing of the first box is seen -/
  pathOnly : closure (firstPart J₀ J₁ κ phys x) ∩ x.P.trace ⊆
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace
  away : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (window J₁ x.D₁)
  /-- the gates are between the two hulls, and beyond the middle of `v` -/
  offHull : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails)
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' vMid (J₀.box κ).F.box ∪
      hull J₁ κ x.D₁)
  /-- the gates do not reach the path before the crossing of the first box -/
  offPast : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails)
    (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
      ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace)
  near₀ : ∀ᶠ w in 𝓝[half] (pt 0), x.d.f w ∈ firstPart J₀ J₁ κ phys x
  far₀ : ∀ᶠ w in 𝓝[half] pole, x.d.f w ∈
    connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)

/-- The gates stay within the levels `14L` of the first end, and they meet each flank only before its first visit of the level `20L`.  A hypothesis
beside `TrimGateAt`, on the same gates: the near stretch of the alternative chord needs it. -/
structure GateNear (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop where
  low : ∀ i, phys (x.key J₀ J₁ κ) i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L)
  early : ∀ i t, phys (x.key J₀ J₁ κ) i '' withRails ∩ (x.c t).trace ⊆
    dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace

/-- **The gates**: a Borel picture of the trimmed record with uniform bounds.

Asked only for `.redraw`.  The curve of `LabelRoom` misses the broad tubes of the crossed box and of both flanks, and ends on a face of the box of
the flank; a gate still has to go on from that face along the box to the actual flank. -/
def TrimGateStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x

/-- The closed gates miss the first hull and the path before the crossing. -/
def GatesClosed (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop :=
  ∀ i, Disjoint (closure (phys (x.key J₀ J₁ κ) i '' withRails))
    (hull J₀ κ x.D₀ ∪ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace)

/-- `TrimGateStmt` with closed gates which miss the first hull and the path before the crossing. -/
def TrimGateClosedStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimGateAt J₀ J₁ κ phys W x ∧ GatesClosed J₀ J₁ κ phys x

/-- The gates of half the width are closed. -/
theorem trimGate_closed {κ : Shape} (h : TrimGateStmt κ) : TrimGateClosedStmt κ := by
  sorry

/-- The clauses which speak of the alternative chord. -/
structure TrimAltAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₁ : (alt (trim J₀ J₁ κ x)).bounded N B
  clearAlt : ∀ i, ClearPic (alt (trim J₀ J₁ κ x)) (phys (x.key J₀ J₁ κ) i)
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
    Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
    Tendsto (fun n => InverseOn (alt (trim J₀ J₁ κ x)).f half (phys (x.key J₀ J₁ κ) i (inner n z)))
      atTop (𝓝 v) →
    x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  sidesAlt : ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
    connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ↔ w.re < 0)
  same : connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ firstCut J₀ J₁ κ phys x)
    (basePt J₀ J₁ κ phys x) = firstPart J₀ J₁ κ phys x
  start₁ : (alt (trim J₀ J₁ κ x)).launch = x.d.launch
  tip₁ : ∀ u ∈ closure half, (alt (trim J₀ J₁ κ x)).f u = x.d.launch → u = pt 0
  near₁ : ∀ᶠ w in 𝓝[half] (pt 0), (alt (trim J₀ J₁ κ x)).f w ∈ firstPart J₀ J₁ κ phys x
  goal₁ : (alt (trim J₀ J₁ κ x)).goal = J₁.e.turn (pt 0)
  far₁ : ∀ᶠ w in 𝓝[half] pole, (alt (trim J₀ J₁ κ x)).f w ∈
    connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)
  reads : ∀ (l : Filter Sph) [NeBot l], l ≤ 𝓟 (firstPart J₀ J₁ κ phys x) →
    ∀ u ∈ closure half \ half, ∀ v ∈ closure half \ half, ∀ p ∉ hull J₁ κ x.D₁,
    Tendsto id l (𝓝 p) → Tendsto (InverseOn x.d.f half) l (𝓝 u) →
      Tendsto (InverseOn (alt (trim J₀ J₁ κ x)).f half) l (𝓝 v) →
        x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  clean : ∀ u ∈ (alt (trim J₀ J₁ κ x)).w.marks, u ≠ 0 →
    (alt (trim J₀ J₁ κ x)).f (realPt u) ∉ window J₁ x.D₁

/-- **The alternative chord**, for any gates as above with a Borel picture. -/
def TrimAltStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∀ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) →
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GatesClosed J₀ J₁ κ phys x) →
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData),
      Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
      (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
        (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
        ∀ z ∈ R, (alt z).good) ∧
      (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        HalfFlanks x → HalfFlanks y →
        x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
          (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
      (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        HalfFlanks x → HalfFlanks y →
        x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
          (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
          InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        TrimAltAt J₀ J₁ κ alt phys x N B

/-- The tip of the path has one preimage. -/
def TrimTipStmt (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∀ u ∈ closure half, x.d.f u = x.d.launch → u = pt 0

theorem trim_bounded_mono {d : ChordData} {N N' : ℕ} {B B' : ℝ} (h : d.bounded N B) (hN : N ≤ N')
    (hB : B ≤ B') : d.bounded N' B' :=
  fun s => ⟨(h s).1.trans hN, fun r hr => ((h s).2 r hr).trans hB⟩

theorem trimAltPicturesF_of_parts {κ : Shape} (hG : TrimGateStmt κ) (hA : TrimAltStmt κ)
    (hT : TrimTipStmt κ) : TrimAltPicturesF κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨phys, W, hW, ⟨R₁, hR₁, hOK₁, hc₁⟩, hgb, hgl, hat⟩ :=
    trimGate_closed hG J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨N, B, hB, alt, halt, haltf, ⟨R₂, hR₂, hOK₂, hc₂⟩, hloc, hord, haa⟩ :=
    hA J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ phys W hW ⟨R₁, hR₁, hOK₁, hc₁⟩
      (fun x ok hs => (hat x ok hs).1) (fun x ok hs => (hat x ok hs).2)
  have htip := hT J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  refine ⟨max N N₀, max B B₀, lt_of_lt_of_le hB (le_max_left _ _), alt, phys, W, halt, haltf, hW,
    ⟨R₁ ∩ R₂, hR₁.inter hR₂, fun x ok hs => ⟨hOK₁ x ok hs, hOK₂ x ok hs⟩,
      fun z hz => ⟨hc₂ z hz.2, hc₁ z hz.1⟩⟩,
    fun x ok hs i => ?_, hloc, hord, hgb, hgl, fun x ok hs => ?_⟩
  · have e := (hat x ok hs).1.same i
    have h := (haa x ok hs).clearAlt i
    have hsub : rect ⊆ withRails := fun w (hw : |w.re| < 4 ∧ w.im ∈ Ioo (0:ℝ) 1) =>
      (⟨hw.1, Ioo_subset_Icc_self hw.2⟩ : |w.re| < 4 ∧ w.im ∈ Icc (0:ℝ) 1)
    exact ⟨h.cont.congr e, h.inj.congr e.symm,
      h.maps.congr (e.symm.mono hsub), fun z hz => by rw [e hz.1]; exact h.off z hz⟩
  · have g := (hat x ok hs).1
    have a := haa x ok hs
    refine ⟨?_, ?_⟩
    · exact
        { bounded₀ := trim_bounded_mono ok.bounded (le_max_right _ _) (le_max_right _ _)
          bounded₁ := trim_bounded_mono a.bounded₁ (le_max_left _ _) (le_max_left _ _)
          same := g.same, clear := g.clear, disj := g.disj, rails := a.rails
          part := ⟨_, _, rfl, rfl, fun i w hw => ⟨g.sides i w hw, a.sidesAlt i w hw⟩, g.arcs⟩
          short₀ := g.short₀ }
    · exact
        { away := g.away, same := a.same, start₁ := a.start₁, tip₀ := htip x ok hs
          tip₁ := a.tip₁, near₀ := g.near₀, near₁ := a.near₁, goal₁ := a.goal₁, far₀ := g.far₀
          far₁ := a.far₁, reads := a.reads, clean := a.clean }

end IGBlueprint.Lib.N11_4
