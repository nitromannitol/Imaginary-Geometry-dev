import IGBlueprint.Lib.N11_4MiddleDesign
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N37_4FinBnkB
import IGBlueprint.Lib.N11_4Shields
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N27_5ExitIdent

/-!
# The middle comparison of 11.4: the design in three statements

`middleDesign_of_parts` gives `MiddleDesign` from

* `MidFirstGates` (A): the alternative chord as a function of the record, and the two gates at the
  first end, from the crossing to the flanks;
* `MidFarGate` (B): from these, the whole frames: the third gate, from flank to flank at the other
  end, and the cores;
* `MidChoice` (D): the measurable choice of the unstopped chord, the stopped chord and the test
  from the record.

The constants are uniform in (A) and (B).  The gates enter `δ` only through their physical
pictures `place key i`, which depend on the key alone: `GateBounds` asks of these pictures the
free length of `Partition.validW` and the lower bound of the derivative.

The stop, the kept set, the confinement of an arc and the comparison of the two readings are proved
here for every chord of the closed half plane, so for every `κ` and every weight.  The members are:
`alt z = midAlt` (Lib/N11_4MiddleChord); `core z` the chart of the part cut off by the gates, read
in the coordinates of `alt z`; `gate z i` the gate `place key i` read in the same coordinates;
`Φ z = (alt z).f ∘ core z`; `into z m` the lift of `m` by `Φ z`; `out z y = y.map (Φ z)`; the stop
is the first hit of `Φ z ⁻¹' v`.
-/

noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib

/-! ## The uniform `δ` -/

theorem isOpen_rect' : IsOpen rect :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem rCenter_rect : rCenter ∈ rect :=
  ⟨by simp [rCenter], by simp [rCenter]; norm_num⟩

/-- The rectangle of half length `4 * a`. -/
def rectA (a : ℝ) : Set ℂ := {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1}

theorem isOpen_rectA (a : ℝ) : IsOpen (rectA a) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem stretch_rectA {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ rectA a) : stretch a z ∈ rect := by
  refine ⟨?_, hz.2⟩
  show |z.re / a| < 4
  rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
  exact hz.1

theorem rCenter_rectA {a : ℝ} (ha : 0 < a) : rCenter ∈ rectA a :=
  ⟨by simp [rCenter, ha], by simp [rCenter]; norm_num⟩

/-- The physical pictures of the gates `place k i`, `k ∈ s`, are conformal rectangles of free
length with one lower bound for the length and for the derivative at the centre. -/
def GateBounds {K : Type} {n : ℕ} (place : K → Fin n → ℂ → Sph) (s : Set K) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k ∈ s, ∀ i, ∃ a ∈ Icc δ 1,
    DifferentiableOn ℂ (value ∘ place k i ∘ stretch a) (rectA a) ∧
    δ ≤ ‖deriv (value ∘ place k i ∘ stretch a) rCenter‖ /
      ‖(value ∘ place k i ∘ stretch a) rCenter‖

/-! ## The frame of the middle comparison -/

/-- The data of the middle comparison: the alternative chord, the cores and the gates of both
partitions, and the gates seen from the strip. -/
structure MidFrame where
  alt : (ℝ × ℝ) × Key → ChordData
  core : (ℝ × ℝ) × Key → SphereMap
  gate : (ℝ × ℝ) × Key → Fin 3 → Gate
  core₀ : MidChord → SphereMap
  gate₀ : MidChord → Fin 3 → Gate
  place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph

/-- The partition of the path's chord. -/
def MidFrame.old (F : MidFrame) (x : MidChord) : Partition 3 := ⟨x.d, F.core₀ x, F.gate₀ x⟩

/-- The partition of the alternative chord. -/
def MidFrame.new (F : MidFrame) (z : (ℝ × ℝ) × Key) : Partition 3 :=
  ⟨F.alt z, F.core z, F.gate z⟩

/-- The common chart, in the strip. -/
def MidFrame.phi (F : MidFrame) (z : (ℝ × ℝ) × Key) : SphereMap := (F.alt z).f ∘ F.core z

/-- What a gate is, but for the constant `δ`. -/
structure Rails (g : Gate) (d : ChordData) : Prop where
  cont : ContinuousOn g withRails
  inj : InjOn g withRails
  maps : MapsTo g rect half
  rails : ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray, g z = realPt x ∧ x ∉ d.w.marks

/-- A gate whose physical picture is a conformal rectangle of length `a` is clear. -/
theorem clearW_of_rails {g : Gate} {d : ChordData} {δ a : ℝ} (h : Rails g d) (hd : d.good)
    {P : ℂ → Sph} (hP : EqOn (d.f ∘ g) P withRails) (ha : a ∈ Icc δ 1) (ha0 : 0 < a)
    (hPd : DifferentiableOn ℂ (value ∘ P ∘ stretch a) (rectA a))
    (hδ : δ ≤ ‖deriv (value ∘ P ∘ stretch a) rCenter‖ / ‖(value ∘ P ∘ stretch a) rCenter‖) :
    clearW g d δ := by
  have hsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hV : ∀ z ∈ rectA a, stretch a z ∈ rect := fun z hz => stretch_rectA ha0 hz
  have he : EqOn (value ∘ d.f ∘ g ∘ stretch a) (value ∘ P ∘ stretch a) (rectA a) := fun z hz =>
    congrArg value (hP (hsub (hV z hz)))
  have he' : value ∘ d.f ∘ g ∘ stretch a =ᶠ[𝓝 rCenter] value ∘ P ∘ stretch a := by
    filter_upwards [(isOpen_rectA a).mem_nhds (rCenter_rectA ha0)] with z hz
    exact he hz
  refine ⟨h.cont, h.inj, h.maps, h.rails, a, ⟨(min_le_left _ _).trans ha.1, ha.2⟩, ?_, ?_⟩
  · -- the chart of the chord has a holomorphic inverse
    obtain ⟨-, hf, hΩ⟩ := hd
    set G : ℂ → ℂ := fun w => value (d.f (pt w)) with hG
    set U : Set ℂ := {w : ℂ | 0 < w.im} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hmemH : ∀ w ∈ U, pt w ∈ IGBlueprint.half := fun w hw => ⟨w, hw, rfl⟩
    have hGf : ∀ w ∈ U, d.f (pt w) = pt (G w) := fun w hw => by
      obtain ⟨y, -, hy⟩ := hΩ (hf.1.2.2.1.mapsTo (hmemH w hw))
      rw [hG]
      dsimp only
      rw [← hy]
      rfl
    have hGd : DifferentiableOn ℂ G U := fun w hw => by
      refine (hf.1.2.2.2.2 w (hmemH w hw) fun e => ?_).differentiableWithinAt
      rw [hGf w hw] at e
      exact OnePoint.coe_ne_infty _ e
    have hGi : InjOn G U := fun w hw v hv e => by
      have : d.f (pt w) = d.f (pt v) := by rw [hGf w hw, hGf v hv, e]
      exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hmemH w hw) (hmemH v hv) this)
    have hGinv := Lib.N27_5.exit_differentiableOn_inv hUo hGd hGi
    have hpre : ∀ z ∈ rectA a, (value ∘ P ∘ stretch a) z ∈ G '' U ∧
        (value ∘ g ∘ stretch a) z = Function.invFunOn G U ((value ∘ P ∘ stretch a) z) := by
      intro z hz
      obtain ⟨w, hw, e⟩ := h.maps (hV z hz)
      have hw' : w ∈ U := hw
      have hGw : G w = (value ∘ P ∘ stretch a) z := by
        rw [← he hz]
        show value (d.f (pt w)) = value (d.f (g (stretch a z)))
        rw [e]
      have hm : (value ∘ P ∘ stretch a) z ∈ G '' U := ⟨w, hw', hGw⟩
      refine ⟨hm, ?_⟩
      have h2 := Function.invFunOn_eq (f := G) (s := U) (b := (value ∘ P ∘ stretch a) z) hm
      rw [hGi (Function.invFunOn_mem (f := G) (s := U) hm) hw' (h2.trans hGw.symm)]
      show value (g (stretch a z)) = w
      rw [← e]
      rfl
    exact (hGinv.comp hPd fun z hz => (hpre z hz).1).congr fun z hz => (hpre z hz).2
  · show δ ≤ ‖deriv (value ∘ d.f ∘ g ∘ stretch a) rCenter‖ /
      ‖(value ∘ d.f ∘ g ∘ stretch a) rCenter‖
    rw [he'.deriv_eq, he'.eq_of_nhds]
    exact hδ

/-- What a partition is, but for the constant `δ`. -/
structure PartOK (P : Partition 3) (N : ℕ) (B : ℝ) : Prop where
  good : P.d.good
  bounded : P.d.bounded N B
  gates : ∀ i, Rails (P.gate i) P.d
  disj : ∀ i j, i ≠ j → Disjoint (P.gate i '' withRails) (P.gate j '' withRails)
  strip : StripChart P.core P.common (pt 0) (P.core pole)
  comp : IsComp (half \ P.wall) P.common
  left : ∀ i, ∀ z ∈ rect, P.gate i z ∈ P.common ↔ z.re < 0

/-- A chord from the launch point stays in the common part until it hits a wall. -/
def Enclosed (P : Partition 3) : Prop :=
  ∀ c : Curve, c.trace ⊆ closure half → c.start = pt 0 →
    (c.through P.wall).trace ⊆ P.core '' closure half

/-- Everything asked of a frame at one chord of the path. -/
structure FrameAt (J₀ J₁ : Junction) (κ : Shape) (F : MidFrame) (x : MidChord) (N : ℕ)
    (B : ℝ) : Prop where
  part₀ : PartOK (F.old x) N B
  part₁ : PartOK (F.new (x.record J₀ κ)) N B
  enclosed₀ : Enclosed (F.old x)
  enclosed₁ : Enclosed (F.new (x.record J₀ κ))
  common : EqOn (x.d.f ∘ F.core₀ x) (F.phi (x.record J₀ κ)) (closure half)
  boundary : ∀ z ∈ closure half \ half, F.core₀ x z ∉ (F.old x).wall →
    x.d.sameReading (F.alt (x.record J₀ κ)) (F.core₀ x z) (F.core (x.record J₀ κ) z)
  goalSide : (∃ z ∈ closure half, F.core₀ x z = pole ∧ F.core (x.record J₀ κ) z = pole) ∨
    ∃ i, (F.old x).inCap i pole ∧ (F.new (x.record J₀ κ)).inCap i pole
  place₀ : ∀ i, EqOn (x.d.f ∘ F.gate₀ x i) (F.place (x.key J₀ J₁ κ) i) withRails
  place₁ : ∀ i, EqOn ((F.alt (x.record J₀ κ)).f ∘ F.gate (x.record J₀ κ) i)
    (F.place (x.key J₀ J₁ κ) i) withRails
  rails : ∀ i, ∀ z ∈ withRails \ rect,
    x.d.sameReading (F.alt (x.record J₀ κ)) (F.gate₀ x i z) (F.gate (x.record J₀ κ) i z)
  -- every arc is one curve in the common coordinates, off the gates of both partitions
  arcs : ∀ m, x.Arc J₀ J₁ κ m → ∃ a : Curve, a.trace ⊆ closure half ∧
    a.map (x.d.f ∘ F.core₀ x) = m ∧
    m.map (InverseOn x.d.f (closure half)) = a.map (F.core₀ x) ∧
    m.map (InverseOn (F.alt (x.record J₀ κ)).f (closure half)) =
      a.map (F.core (x.record J₀ κ)) ∧
    Disjoint (a.map (F.core₀ x)).trace (F.old x).excluded ∧
    Disjoint (a.map (F.core (x.record J₀ κ))).trace (F.new (x.record J₀ κ)).excluded ∧
    ∀ w : Curve, w.trace ⊆ closure half → w.map x.d.f = m → w = a.map (F.core₀ x)

/-! ## The statements -/

/-- The setting of `MiddleStmt`. -/
def MidSetup (P : Junction → Junction → Shape → (Side → ℝ) → (Side → ℝ) → (Side → Sph → ℝ) →
    ℕ → ℝ → Prop) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → ∀ κ, J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
    (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ), P J₀ J₁ κ r₀ r₁ ρ N₀ B₀

/-- The keys of the chords. -/
def midKeys (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ)
    (B₀ : ℝ) : Set ((ℝ × ℝ) × Key × Key) :=
  {k | ∃ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ ∧ x.key J₀ J₁ κ = k}

/-- The two gates at the first end at one chord.  The arcs lie in the part of both domains which
these two gates cut off, on the side `z.re < 0`. -/
structure FirstAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₀ : x.d.bounded N B
  good₁ : (alt (x.record J₀ κ)).good
  bounded₁ : (alt (x.record J₀ κ)).bounded N B
  gates₀ : ∀ i, Rails (g₀ x i) x.d
  gates₁ : ∀ i, Rails (g₁ (x.record J₀ κ) i) (alt (x.record J₀ κ))
  disj₀ : Disjoint (g₀ x 0 '' withRails) (g₀ x 1 '' withRails)
  disj₁ : Disjoint (g₁ (x.record J₀ κ) 0 '' withRails) (g₁ (x.record J₀ κ) 1 '' withRails)
  place₀ : ∀ i, EqOn (x.d.f ∘ g₀ x i) (phys (x.key J₀ J₁ κ) i) withRails
  place₁ : ∀ i, EqOn ((alt (x.record J₀ κ)).f ∘ g₁ (x.record J₀ κ) i)
    (phys (x.key J₀ J₁ κ) i) withRails
  rails : ∀ i, ∀ z ∈ withRails \ rect,
    x.d.sameReading (alt (x.record J₀ κ)) (g₀ x i z) (g₁ (x.record J₀ κ) i z)
  part : ∃ U : Set Sph,
    U = connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    U = connectedComponentIn
      ((alt (x.record J₀ κ)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    (∀ i, ∀ w ∈ rect, phys (x.key J₀ J₁ κ) i w ∈ U ↔ w.re < 0) ∧
    ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆ U ∧
      Disjoint m.trace (⋃ i, phys (x.key J₀ J₁ κ) i '' withRails)

/-- (A) The alternative chord and the two gates at the first end. -/
def MidFirstGates : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.record J₀ κ ∈ R) ∧
      ∀ z ∈ R, ContinuousOn (alt z).f (closure half) ∧ InjOn (alt z).f half ∧
        ∀ i, ContinuousOn (g₁ z i) withRails) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
        (alt (x.record J₀ κ)).agrees (alt (y.record J₀ κ)) Z) ∧
    GateBounds phys (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → FirstAt J₀ J₁ κ alt phys g₀ g₁ x N B

/-- The alternative chord and the cores are measurable in the record, and near a region the
alternative chord depends only on the key and on the chord there. -/
structure Coherent (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (F : MidFrame) : Prop where
  meas_alt : Measurable F.alt
  meas_core : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => F.core p.1 p.2
  meas_phi : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => F.phi p.1 p.2
  meas_gate : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => F.gate p.1 i p.2
  -- a measurable set of records on which the common chart is a chart
  records : ∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.record J₀ κ ∈ R) ∧
    ∀ z ∈ R, ContinuousOn (F.phi z) (closure half) ∧ InjOn (F.phi z) half ∧
      ContinuousOn (F.core z) (closure half) ∧ InjOn (F.core z) (closure half) ∧
      ∀ i, ContinuousOn (F.gate z i) withRails
  locality : ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
      (F.alt (x.record J₀ κ)).agrees (F.alt (y.record J₀ κ)) Z

/-- The frames. -/
def MidFrames : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ F : MidFrame,
    Coherent J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F ∧
    GateBounds F.place (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → FrameAt J₀ J₁ κ F x N B

/-- (B) The third gate and the cores. -/
def MidFarGate : Prop := MidFirstGates → MidFrames

/-- The set at whose first hit the chord is stopped: `v` of the second box, at the recorded
height. -/
def midV (J₁ : Junction) (κ : Shape) (z : (ℝ × ℝ) × Key) : Set Sph :=
  dilation (Real.exp (-(J₁.e.sign * (z.1.2 + (J₁.box κ).off)))) ⁻¹' (J₁.box κ).F.box.v

/-- The same set in the common coordinates. -/
def midStopSet (J₁ : Junction) (κ : Shape) (F : MidFrame) (z : (ℝ × ℝ) × Key) : Set Sph :=
  closure (closure half ∩ F.phi z ⁻¹' midV J₁ κ z)

/-- The stop of the comparison. -/
def midStop (J₁ : Junction) (κ : Shape) (F : MidFrame) (z : (ℝ × ℝ) × Key) : PrefixStop :=
  Lib.N4_6ClosedHit.closedHit (midStopSet J₁ κ F z)

/-- The stopped chords which are kept. -/
def midKeep (J₀ J₁ : Junction) (κ : Shape) (out : ((ℝ × ℝ) × Key) × Curve → Curve)
    (z : (ℝ × ℝ) × Key) : Set Curve :=
  {y | y.trace ⊆ closure half ∧ midGood J₀ J₁ κ z (out (z, y)) ∧
    midRead J₁ κ (z, out (z, y)) = out (z, y)}

/-- What measurability asks of a frame. -/
structure Chosen (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (F : MidFrame) (into out g : ((ℝ × ℝ) × Key) × Curve → Curve)
    (T : Set (((ℝ × ℝ) × Key) × Curve)) : Prop where
  meas_into : Measurable into
  meas_out : Measurable out
  meas_g : Measurable g
  meas_T : MeasurableSet T
  out_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ y : Curve, y.trace ⊆ closure half →
    out (x.record J₀ κ, y) = y.map (F.phi (x.record J₀ κ))
  into_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ κ m →
    ∀ a : Curve, a.trace ⊆ closure half → a.map (F.phi (x.record J₀ κ)) = m →
      into (x.record J₀ κ, m) = a
  g_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ c : Curve,
    g (x.record J₀ κ, c) =
      (F.new (x.record J₀ κ)).read (midStop J₁ κ F (x.record J₀ κ)) c
  T_iff : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ c : Curve,
    ((x.record J₀ κ, c) ∈ T ↔
      (F.new (x.record J₀ κ)).confined (midStop J₁ κ F (x.record J₀ κ)) c ∧
      (F.new (x.record J₀ κ)).read (midStop J₁ κ F (x.record J₀ κ)) c ∈
        midKeep J₀ J₁ κ out (x.record J₀ κ))
  meas_old : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    Measurable ((F.old x).read (midStop J₁ κ F (x.record J₀ κ)))
  meas_oldT : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    MeasurableSet {c | (F.old x).confined (midStop J₁ κ F (x.record J₀ κ)) c}

/-- (D) The measurable choice. -/
def MidChoice : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) (F : MidFrame), Coherent J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → FrameAt J₀ J₁ κ F x N B) →
    ∃ into out g T, Chosen J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F into out g T

/-! ## Charts -/

theorem chart_facts {P : Partition 3} {N : ℕ} {B : ℝ} (h : PartOK P N B) :
    ContinuousOn P.core (closure half) ∧ InjOn P.core (closure half) ∧
    MapsTo P.core (closure half) (closure half) ∧ ContinuousOn P.d.f (closure half) ∧
    IsClosed P.wall ∧ P.wall ⊆ P.excluded := by
  have hc : ContinuousOn P.core (closure half) := h.strip.1.1.2
  refine ⟨hc, h.strip.2, fun z hz => ?_, h.good.2.1.2, ?_, ?_⟩
  · have h1 : P.core z ∈ closure P.common := hc.image_closure ⟨z, hz, rfl⟩
    obtain ⟨y, -, e⟩ := h.comp
    have h2 : P.common ⊆ half := by
      rw [e]
      exact (connectedComponentIn_subset _ _).trans diff_subset
    exact closure_mono h2 h1
  · exact isClosed_iUnion_of_finite fun i => (isCompact_transverse.image_of_continuousOn
      ((h.gates i).cont.mono fun z hz => hz.1)).isClosed
  · exact iUnion_mono fun i => image_mono fun z hz => hz.1

theorem map_id_self (c : Curve) : c.map id = c := N42_1Fin.ofFun_run c

/-- Lifting through a chart of the closed half plane. -/
theorem map_inv_map {χ : SphereMap} (hc : ContinuousOn χ (closure half))
    (hi : InjOn χ (closure half)) {a : Curve} (ha : a.trace ⊆ closure half) :
    (a.map χ).map (InverseOn χ (closure half)) = a := by
  have hL : IsCompact (χ '' closure half) := N6_4Fin.cpt_half.image_of_continuousOn hc
  have hinv := N14_1.continuousOn_inverseOn N6_4Fin.cpt_half hc hi
  rw [N17_2Chart.map_map N6_4Fin.cpt_half hL ha hc (mapsTo_image _ _) hinv]
  refine (N17_2Chart.map_congr ha fun z hz => ?_).trans (map_id_self a)
  have h := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ χ x = χ z) ⟨z, hz, rfl⟩
  exact hi h.1 hz h.2

theorem map_map_inv {χ : SphereMap} (hc : ContinuousOn χ (closure half))
    (hi : InjOn χ (closure half)) {d : Curve} (hd : d.trace ⊆ χ '' closure half) :
    (d.map (InverseOn χ (closure half))).trace ⊆ closure half ∧
      (d.map (InverseOn χ (closure half))).map χ = d := by
  have hL : IsCompact (χ '' closure half) := N6_4Fin.cpt_half.image_of_continuousOn hc
  have hinv := N14_1.continuousOn_inverseOn N6_4Fin.cpt_half hc hi
  have hsp : ∀ y ∈ χ '' closure half, InverseOn χ (closure half) y ∈ closure half ∧
      χ (InverseOn χ (closure half) y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ χ x = y) hy
  refine ⟨?_, ?_⟩
  · rw [N11_4F.trace_map_on (hinv.mono hd)]
    rintro _ ⟨y, hy, rfl⟩
    exact (hsp y (hd hy)).1
  · rw [N17_2Chart.map_map hL N6_4Fin.cpt_half hd hinv (fun y hy => (hsp y hy).1) hc]
    exact (N17_2Chart.map_congr hd fun y hy => (hsp y hy).2).trans (map_id_self d)

theorem finish_map_cont {g : SphereMap} (hg : Continuous g) (c : Curve) :
    (c.map g).finish = g c.finish := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ c.trace) hg.continuousOn,
    N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg g (N17_2Chart.run_coe c 1).symm

/-- A prefix which ends in a closed set is cut where the curve is cut. -/
theorem through_of_prefix {b c : Curve} {V : Set Sph} (hV : IsClosed V) (h : b.Prefix c)
    (hb : b.finish ∈ V) : c.through V = b.through V := by
  obtain ⟨t, ht, rfl⟩ := h
  have hrun : c.run t ∈ V := by
    have e : (c.part 0 t).finish = c.run t := by
      show (c.part 0 t).run 1 = c.run t
      have := N1_1.part_run c ht (s := 1) ⟨zero_le_one, le_rfl⟩
      rwa [mul_one] at this
    rwa [e] at hb
  have hfirst : c.firstTime V ≤ t := N4_1.firstTime_le ht hrun
  have hmem : c.run (c.firstTime V) ∈ V := by
    rcases (N5_4Fin.firstTime_hit hV c).2 with h | h
    · exact h
    · have ht1 : t = 1 := le_antisymm ht.2 (h ▸ hfirst)
      rw [h, ← ht1]
      exact hrun
  exact (Lib.N4_6ClosedHit.through_part ht hfirst hmem).symm

theorem read_midStop (J₁ : Junction) (κ : Shape) (F : MidFrame) (z : (ℝ × ℝ) × Key)
    (P : Partition 3) (c : Curve) :
    P.read (midStop J₁ κ F z) c =
      ((c.through P.wall).map P.into).through (midStopSet J₁ κ F z) := by
  unfold Partition.read
  dsimp only
  split_ifs with h
  · rfl
  · exact (N12_1Fin.through_eq_self (not_not.1 h)).symm

theorem measurableSet_midCurveEq {α : Type} [MeasurableSpace α] {f g : α → Curve}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | f a = g a} := by
  have e : {a | f a = g a} = {a | (f a).rep = (g a).rep} := by
    ext a
    refine ⟨fun h => congrArg Curve.rep h, fun h => ?_⟩
    have h' := congrArg Curve.ofRaw h
    rwa [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at h'
  rw [e]
  exact measurableSet_eq_fun (CurveRepMeasurable.measurable_rep.comp hf)
    (CurveRepMeasurable.measurable_rep.comp hg)

/-! ## The root -/

theorem middleDesign_of_frames (hF' : MidFrames) (hD : MidChoice) : MiddleDesign := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, F, hcoh, hcg, hfr⟩ := hF' J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨into, out, g, T, hch⟩ :=
    hD J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B F hcoh hfr
  obtain ⟨δ, hδ, -, hgates⟩ := hcg
  have hJ₀ := hE.ok₀
  have hJ₁ := hE.ok₁
  have hbox := (box_valid hJ₁ hκ₁).1
  have hv : IsClosed (J₁.box κ).F.box.v := N11_3Fin.v_closed hbox
  have hVc : ∀ z, IsClosed (midV J₁ κ z) := fun z =>
    hv.preimage (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  have hread : ∀ z m, midRead J₁ κ (z, m) = m.through (midV J₁ κ z) := fun _ _ => rfl
  -- a chord which passes the test ends in `v`
  have hfin : ∀ z b, midGood J₀ J₁ κ z b → b.finish ∈ midV J₁ κ z := by
    intro z b hb
    have h := hb.2.2.2.1
    have e : (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) b).finish =
        dilation (Real.exp (-(J₁.e.sign * (z.1.2 + (J₁.box κ).off)))) b.finish :=
      finish_map_cont (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous b
    rw [e] at h
    exact h
  set keep := midKeep J₀ J₁ κ out with hkeep
  set E : Set (((ℝ × ℝ) × Key) × Curve) :=
    {p | out (p.1, into p) = p.2 ∧ into p ∈ keep p.1} with hEdef
  have hEm : MeasurableSet E := by
    have hi := hch.meas_into
    have hm : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => out (p.1, into p) :=
      hch.meas_out.comp (measurable_fst.prodMk hi)
    refine (measurableSet_midCurveEq hm measurable_snd).inter ?_
    refine ((Lib.N42_2.measurableSet_trace_closed isClosed_closure).preimage hi).inter
      ((measurableSet_midGood hJ₀ hJ₁ hκ₀ hκ₁ measurable_fst hm).inter ?_)
    exact measurableSet_midCurveEq
      ((measurable_midRead J₁ κ hbox).comp (measurable_fst.prodMk hm)) hm
  have hkm : ∀ z, MeasurableSet (keep z) := by
    intro z
    have hm : Measurable fun y : Curve => out (z, y) :=
      hch.meas_out.comp measurable_prodMk_left
    refine (Lib.N42_2.measurableSet_trace_closed isClosed_closure).inter
      ((measurableSet_midGood hJ₀ hJ₁ hκ₀ hκ₁ (z := fun _ => z) measurable_const hm).inter ?_)
    exact measurableSet_midCurveEq
      ((measurable_midRead J₁ κ hbox).comp (measurable_const.prodMk hm)) hm
  refine ⟨N, B, δ, hB, hδ, F.alt, F.core, F.gate, midStop J₁ κ F, keep, F.place, F.core₀,
    F.gate₀, into, out, g, E, T, hcoh.meas_alt, hch.meas_into, hch.meas_out, hch.meas_g, hEm,
    hch.meas_T, fun x ok => ?_, hcoh.locality⟩
  intro z C
  have hx := hfr x ok
  obtain ⟨hχ₀c, hχ₀i, hχ₀m, hf₀, hw₀, hw₀e⟩ := chart_facts hx.part₀
  obtain ⟨hχc, hχi, hχm, hf₁, hw₁, hw₁e⟩ := chart_facts hx.part₁
  change ContinuousOn (F.core₀ x) (closure half) at hχ₀c
  change InjOn (F.core₀ x) (closure half) at hχ₀i
  change MapsTo (F.core₀ x) (closure half) (closure half) at hχ₀m
  change ContinuousOn x.d.f (closure half) at hf₀
  change ContinuousOn (F.core z) (closure half) at hχc
  change InjOn (F.core z) (closure half) at hχi
  change MapsTo (F.core z) (closure half) (closure half) at hχm
  change ContinuousOn (F.alt z).f (closure half) at hf₁
  have hΦ : ContinuousOn (F.phi z) (closure half) := hf₁.comp hχc hχm
  have hcm : EqOn (x.d.f ∘ F.core₀ x) (F.phi z) (closure half) := hx.common
  have hK : midStopSet J₁ κ F z = closure half ∩ F.phi z ⁻¹' midV J₁ κ z :=
    (hΦ.preimage_isClosed_of_isClosed isClosed_closure (hVc z)).closure_eq
  -- maps of curves of the common coordinates
  have hmapΦ : ∀ a : Curve, a.trace ⊆ closure half →
      (a.map (F.core₀ x)).map x.d.f = a.map (F.phi z) := by
    intro a ha
    rw [N17_2Chart.map_map N6_4Fin.cpt_half N6_4Fin.cpt_half ha hχ₀c hχ₀m hf₀]
    exact N17_2Chart.map_congr ha hcm
  have htr₀ : ∀ a : Curve, a.trace ⊆ closure half →
      (a.map (F.core₀ x)).trace ⊆ closure half := by
    intro a ha
    rw [N11_4F.trace_map_on (hχ₀c.mono ha)]
    exact (image_mono ha).trans hχ₀m.image_subset
  -- what an arc is in the common coordinates
  have harc : ∀ m, x.Arc J₀ J₁ κ m → ∃ a : Curve, a.trace ⊆ closure half ∧
      a.map (F.phi z) = m ∧ into (z, m) = a ∧ a ∈ keep z ∧
      a.through (midStopSet J₁ κ F z) = a ∧
      m.map (InverseOn x.d.f (closure half)) = a.map (F.core₀ x) ∧
      m.map (InverseOn (F.alt z).f (closure half)) = a.map (F.core z) ∧
      Disjoint (a.map (F.core₀ x)).trace (F.old x).excluded ∧
      Disjoint (a.map (F.core z)).trace (F.new z).excluded ∧
      (∀ w : Curve, w.trace ⊆ closure half → w.map x.d.f = m → w = a.map (F.core₀ x)) := by
    intro m hm
    obtain ⟨a, ha, e1, e2, e3, d0, d1, huniq⟩ := hx.arcs m hm
    have eΦ : a.map (F.phi z) = m := (N17_2Chart.map_congr ha hcm).symm.trans e1
    have hmr : m.through (midV J₁ κ z) = m := midRead_arc hbox hm
    have hgood : midGood J₀ J₁ κ z m := by
      have h := midTest_of_arc hbox ok.region hm
      change midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) at h
      rwa [hread, hmr] at h
    have hout : out (z, a) = m := (hch.out_eq x ok a ha).trans eΦ
    refine ⟨a, ha, eΦ, hch.into_eq x ok m hm a ha eΦ, ⟨ha, ?_, ?_⟩, ?_, e2, e3, d0, d1,
      huniq⟩
    · rw [hout]
      exact hgood
    · rw [hout, hread, hmr]
    · rw [hK]
      set w := a.through (closure half ∩ F.phi z ⁻¹' midV J₁ κ z) with hw
      have hwp : w.Prefix a := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
      have hwt : w.trace ⊆ closure half := (Lib.N2_3.trace_prefix hwp).trans ha
      have hwm : w.map (F.phi z) = m := by
        rw [hw, ← (N11_3Fin.through_map ha hΦ (hVc z)).1, eΦ, hmr]
      have h1 : w.map (F.core₀ x) = a.map (F.core₀ x) :=
        huniq _ (htr₀ w hwt) ((hmapΦ w hwt).trans hwm)
      have h2 := congrArg (fun b : Curve => b.map (InverseOn (F.core₀ x) (closure half))) h1
      simpa only [map_inv_map hχ₀c hχ₀i hwt, map_inv_map hχ₀c hχ₀i ha] using h2
  have hready : x.d.w.ordered := ok.good.1.1
  refine ⟨fun c => ⟨?_, ?_⟩, ?_, fun i => ?_, fun m hm => ?_,
    fun a ha => ha.1, hch.meas_old x ok, hch.meas_oldT x ok, fun k hk => ?_⟩
  · exact hch.g_eq x ok c
  · exact hch.T_iff x ok c
  -- the comparison
  · have hpart : ∀ (P : Partition 3), PartOK P N B →
        (∀ i, EqOn (P.d.f ∘ P.gate i) (F.place (x.key J₀ J₁ κ) i) withRails) →
        Partition.validW P N B δ := by
      intro P hP hpl
      refine ⟨hP.good, hP.bounded, fun i => ?_, hP.disj, hP.strip, hP.comp, hP.left⟩
      obtain ⟨a, ha, hPd, hr⟩ := hgates _ ⟨x, ok, rfl⟩ i
      exact clearW_of_rails (hP.gates i) hP.good (hpl i) ha (hδ.trans_le ha.1) hPd hr
    refine ⟨Lib.N4_6ClosedHit.closedHit_valid isClosed_closure, hkm z,
      ⟨hcm, hx.boundary, hx.goalSide⟩, fun t => ?_, fun i w hw => ?_, hx.rails⟩
    · cases t
      · exact hpart (F.old x) hx.part₀ hx.place₀
      · exact hpart (F.new z) hx.part₁ hx.place₁
    · exact (hx.place₀ i hw).trans (hx.place₁ i hw).symm
  · exact hx.place₀ i
  -- the arcs
  · obtain ⟨a, ha, eΦ, hinto, hak, hstop, e2, e3, d0, d1, -⟩ := harc m hm
    have hout : out (z, a) = m := (hch.out_eq x ok a ha).trans eΦ
    refine ⟨⟨?_, ?_⟩, fun t => ?_⟩
    · show out (z, into (z, m)) = m
      rw [hinto]
      exact hout
    · show into (z, m) ∈ keep z
      rw [hinto]
      exact hak
    have key : ∀ (P : Partition 3), ContinuousOn P.core (closure half) →
        InjOn P.core (closure half) → P.wall ⊆ P.excluded →
        m.map (InverseOn P.d.f (closure half)) = a.map P.core →
        Disjoint (a.map P.core).trace P.excluded → EqOn (P.d.f ∘ P.core) (F.phi z) (closure half) →
        let c := m.map (InverseOn P.d.f (closure half))
        P.confined (midStop J₁ κ F z) c ∧ P.read (midStop J₁ κ F z) c ∈ keep z ∧
          P.physical (P.read (midStop J₁ κ F z) c) = m := by
      intro P hPc hPi hPw he hd heq
      intro c
      have hc : c = a.map P.core := he
      have hr : P.read (midStop J₁ κ F z) c = a := by
        rw [read_midStop, hc, N12_1Fin.through_eq_self (hd.mono_right hPw)]
        show ((a.map P.core).map (InverseOn P.core (closure half))).through _ = a
        rw [map_inv_map hPc hPi ha, hstop]
      refine ⟨?_, ?_, ?_⟩
      · show ((P.read (midStop J₁ κ F z) c).map P.core).Prefix c ∧
          Disjoint ((P.read (midStop J₁ κ F z) c).map P.core).trace P.excluded
        rw [hr, hc]
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, Lib.N1_1.part_zero_one _⟩, hd⟩
      · rw [hr]
        exact hak
      · show (P.read (midStop J₁ κ F z) c).map (P.d.f ∘ P.core) = m
        rw [hr]
        exact (N17_2Chart.map_congr ha heq).trans eΦ
    cases t
    · exact key (F.old x) hχ₀c hχ₀i hw₀e e2 d0 hcm
    · exact key (F.new z) hχc hχi hw₁e e3 d1 fun _ _ => rfl
  -- the two readings agree almost surely
  · have hcont : ContinuousOn x.d.f (closure half) := hf₀
    have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half ∧ c.start = pt 0 :=
      N7_4Fin.ae_start hk.1 hready
    have hφ := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont (htr.mono fun _ h => h.1)
    have harcs := ae_of_ae_map hφ
      (midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk ok.good ok.goal ok.region ok.off_flanks)
    filter_upwards [htr, harcs] with c hc hA
    change (x.record J₀ κ, c.map x.d.f) ∈ midTest J₀ J₁ κ →
      x.Arc J₀ J₁ κ (midRead J₁ κ (z, c.map x.d.f)) at hA
    set cp := c.map x.d.f with hcp
    set y0 := (c.through (F.old x).wall).map (InverseOn (F.core₀ x) (closure half)) with hy0
    have hr : (C.A false).read C.S c = y0.through (midStopSet J₁ κ F z) :=
      read_midStop J₁ κ F z (F.old x) c
    have hdp : (c.through (F.old x).wall).Prefix c := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
    have hdt : (c.through (F.old x).wall).trace ⊆ F.core₀ x '' closure half :=
      hx.enclosed₀ c hc.1 hc.2
    obtain ⟨hy0t, hy0m⟩ := map_map_inv hχ₀c hχ₀i hdt
    change y0.trace ⊆ closure half at hy0t
    change y0.map (F.core₀ x) = c.through (F.old x).wall at hy0m
    have hct : ContinuousOn x.d.f c.trace := hcont.mono hc.1
    have hconf : ∀ u : Curve, (C.A false).read C.S c = u →
        ((C.A false).confined C.S c ↔ (u.map (F.core₀ x)).Prefix c ∧
          Disjoint (u.map (F.core₀ x)).trace (F.old x).excluded) := by
      intro u hu
      show ((((C.A false).read C.S c).map (F.core₀ x)).Prefix c ∧
        Disjoint (((C.A false).read C.S c).map (F.core₀ x)).trace (F.old x).excluded) ↔ _
      rw [hu]
    have hfwd : (C.A false).confined C.S c → (C.A false).read C.S c ∈ C.keep →
        (z, cp) ∈ midKept J₀ J₁ κ E ∧
          (C.A false).read C.S c = into (z, midRead J₁ κ (z, cp)) := by
      intro hcf hck
      set y := y0.through (midStopSet J₁ κ F z) with hy
      have hyk : y ∈ keep z := by
        rw [hr] at hck
        exact hck
      have hyp := ((hconf y hr).1 hcf).1
      obtain ⟨hyt, hg, hgr⟩ := hyk
      rw [hch.out_eq x ok y hyt] at hg hgr
      set b := y.map (F.phi z) with hb
      have hbc : b.Prefix cp := by
        have h := Lib.N11_1Rep.prefix_map hyp hct
        rwa [hmapΦ y hyt] at h
      have hbr : b.through (midV J₁ κ z) = b := hgr
      have hmr : midRead J₁ κ (z, cp) = b := by
        rw [hread, through_of_prefix (hVc z) hbc (hfin z b hg), hbr]
      have htest : (z, cp) ∈ midTest J₀ J₁ κ := by
        show midGood J₀ J₁ κ z (midRead J₁ κ (z, cp))
        rw [hmr]
        exact hg
      have hArc : x.Arc J₀ J₁ κ b := hmr ▸ hA htest
      obtain ⟨a, ha, eΦ, hinto, hak, -, -, -, -, -, huniq⟩ := harc b hArc
      have h1 : y.map (F.core₀ x) = a.map (F.core₀ x) :=
        huniq _ (htr₀ y hyt) (hmapΦ y hyt)
      have h2 : y = a := by
        have h := congrArg (fun u : Curve => u.map (InverseOn (F.core₀ x) (closure half))) h1
        simpa only [map_inv_map hχ₀c hχ₀i hyt, map_inv_map hχ₀c hχ₀i ha] using h
      refine ⟨⟨htest, ?_⟩, ?_⟩
      · show (z, midRead J₁ κ (z, cp)) ∈ E
        rw [hmr]
        refine ⟨?_, ?_⟩
        · show out (z, into (z, b)) = b
          rw [hinto]
          exact (hch.out_eq x ok a ha).trans eΦ
        · show into (z, b) ∈ keep z
          rw [hinto]
          exact hak
      · rw [hr, hmr, hinto]
        exact h2
    have hbwd : (z, cp) ∈ midKept J₀ J₁ κ E →
        (C.A false).confined C.S c ∧ (C.A false).read C.S c ∈ C.keep := by
      intro hmk
      have htest : (z, cp) ∈ midTest J₀ J₁ κ := hmk.1
      have hArc := hA htest
      set b := midRead J₁ κ (z, cp) with hb
      obtain ⟨a, ha, eΦ, -, hak, hstop, -, -, d0, -, huniq⟩ := harc b hArc
      have hbV : b.finish ∈ midV J₁ κ z := hfin z b htest
      set w := c.through (closure half ∩ x.d.f ⁻¹' midV J₁ κ z) with hw
      have hwp : w.Prefix c := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
      have hwt : w.trace ⊆ closure half := (Lib.N2_3.trace_prefix hwp).trans hc.1
      have hwm : w.map x.d.f = b := by
        rw [hw, ← (N11_3Fin.through_map hc.1 hcont (hVc z)).1, ← hcp, ← hread z cp]
      have hwa : w = a.map (F.core₀ x) := huniq w hwt hwm
      have hwd : Disjoint w.trace (F.old x).wall := by
        rw [hwa]
        exact d0.mono_right hw₀e
      have hwq : w.Prefix (c.through (F.old x).wall) :=
        Lib.N37_4Fin.prefix_through hw₀ hwd
      have haq : a.Prefix y0 := by
        have hinv := N14_1.continuousOn_inverseOn N6_4Fin.cpt_half hχ₀c hχ₀i
        have h := Lib.N11_1Rep.prefix_map hwq (hinv.mono hdt)
        rwa [hwa, map_inv_map hχ₀c hχ₀i ha] at h
      have haf : a.finish ∈ midStopSet J₁ κ F z := by
        rw [hK]
        refine ⟨ha ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
        show F.phi z a.finish ∈ midV J₁ κ z
        rw [← N15_4Fin.finish_map_on hΦ ha, eΦ]
        exact hbV
      have hya : y0.through (midStopSet J₁ κ F z) = a :=
        (through_of_prefix isClosed_closure haq haf).trans hstop
      have hra : (C.A false).read C.S c = a := hr.trans hya
      refine ⟨(hconf a hra).2 ⟨?_, d0⟩, ?_⟩
      · rw [← hwa]
        exact hwp
      · rw [hra]
        exact hak
    exact ⟨⟨fun h => (hfwd h.1 h.2).1, hbwd⟩, fun h1 h2 => (hfwd h1 h2).2⟩

theorem middleDesign_of_parts (hA : MidFirstGates) (hB : MidFarGate) (hD : MidChoice) :
    MiddleDesign :=
  middleDesign_of_frames (hB hA) hD

end IGBlueprint.Lib.N11_4
