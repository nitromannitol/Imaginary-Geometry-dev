import IGBlueprint.Lib.N11_4MiddleRoot
import IGBlueprint.Lib.N11_4Rdm2Wish
import IGBlueprint.Lib.N30_2Trace

/-!
# The middle comparison of 11.4 with a reference which sees only the record of the flanks

`MiddleTrimAt κ` (N11_4Rdm2Wish) from three statements at the shape `κ`:

* `TrimFirstGates κ`: the alternative chord as a function of the trimmed record, and the two gates
  at the first end, from the crossing to the flanks;
* `TrimFarGate κ`: from these, the whole frames;
* `TrimChoice κ`: the measurable choice of the unstopped chord, the stopped chord and the test.

They replace `MidFirstGates`, `MidFarGate`, `MidChoice`: `x.trim` for `x.record`; the alternative
chart and the gates are Borel in the point too; chords with one key whose flanks match near an end
have the accesses of their alternative chords in one order; the gates lie within a uniform distance
of the level of one end; and the common part sees the flanks only between the cuts.
`middleStmt_of_trimAt` gives `MiddleStmt` from the same for all shapes.
-/

noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2

/-! ## The trimmed flanks are parts of the flanks -/

theorem trace_part_sub (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part a b).trace ⊆ c.trace := by
  have hmaps : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := fun s hs => by
    have h := (convex_Icc (0 : ℝ) 1) ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
    have e : (1 - s) • a + s • b = a + (b - a) * s := by
      simp only [smul_eq_mul]
      ring
    rwa [e] at h
  have hf : ContinuousOn (fun s : ℝ => c.run (a + (b - a) * s)) unitInterval :=
    (N1_2.continuousOn_run c).comp
      (by fun_prop : Continuous fun s : ℝ => a + (b - a) * s).continuousOn hmaps
  unfold Curve.part
  rw [N30_2Trace.trace_ofFun hf]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hmaps hs, rfl⟩

theorem trim_flank_sub (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) (t : Side) :
    ((trim J₀ J₁ κ x).2.1 t).trace ⊆ (x.c t).trace :=
  trace_part_sub _ (Lib.N4_1.firstTime_mem _ _) (Lib.N4_1.firstTime_mem _ _)

/-- A chord which passes the test of the whole flanks passes the one of the trimmed flanks. -/
theorem midGood_trim {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {a : Curve}
    (h : midGood J₀ J₁ κ (x.record J₀ κ) a) : midGood J₀ J₁ κ (trim J₀ J₁ κ x) a :=
  ⟨h.1, h.2.1, fun t => (h.2.2.1 t).mono_right (trim_flank_sub J₀ J₁ κ x t), h.2.2.2⟩

/-! ## The statements -/

/-- The setting of `MiddleStmt` at one shape. -/
def MidSetupAt (κ : Shape) (P : Junction → Junction → (Side → ℝ) → (Side → ℝ) →
    (Side → Sph → ℝ) → ℕ → ℝ → Prop) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
    (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ), P J₀ J₁ r₀ r₁ ρ N₀ B₀

/-- The gates lie within a uniform distance of the level of one of the two ends. -/
def GateLevels {n : ℕ} (J₀ J₁ : Junction) (place : (ℝ × ℝ) × Key × Key → Fin n → ℂ → Sph)
    (s : Set ((ℝ × ℝ) × Key × Key)) : Prop :=
  ∃ H : ℝ, ∀ k ∈ s, ∀ i, |level (place k i rCenter) - J₀.e.sign * k.1.1| ≤ H ∨
    |level (place k i rCenter) - J₁.e.sign * k.1.2| ≤ H

/-- The two gates at the first end at one chord.  The arcs lie in the part of both domains which
these two gates cut off, on the side `z.re < 0`. -/
structure TrimFirstAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₀ : x.d.bounded N B
  good₁ : (alt (trim J₀ J₁ κ x)).good
  bounded₁ : (alt (trim J₀ J₁ κ x)).bounded N B
  gates₀ : ∀ i, Rails (g₀ x i) x.d
  gates₁ : ∀ i, Rails (g₁ (trim J₀ J₁ κ x) i) (alt (trim J₀ J₁ κ x))
  disj₀ : Disjoint (g₀ x 0 '' withRails) (g₀ x 1 '' withRails)
  disj₁ : Disjoint (g₁ (trim J₀ J₁ κ x) 0 '' withRails) (g₁ (trim J₀ J₁ κ x) 1 '' withRails)
  place₀ : ∀ i, EqOn (x.d.f ∘ g₀ x i) (phys (x.key J₀ J₁ κ) i) withRails
  place₁ : ∀ i, EqOn ((alt (trim J₀ J₁ κ x)).f ∘ g₁ (trim J₀ J₁ κ x) i)
    (phys (x.key J₀ J₁ κ) i) withRails
  rails : ∀ i, ∀ z ∈ withRails \ rect,
    x.d.sameReading (alt (trim J₀ J₁ κ x)) (g₀ x i z) (g₁ (trim J₀ J₁ κ x) i z)
  -- each domain has its own part: at the other end the alternative chord does not see the flanks
  -- beyond their cuts, so the two parts differ there until a third gate
  part : ∃ U V : Set Sph,
    U = connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    V = connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    (∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈ U ↔ w.re < 0) ∧
      (phys (x.key J₀ J₁ κ) i w ∈ V ↔ w.re < 0)) ∧
    ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆ U ∧
      Disjoint m.trace (⋃ i, phys (x.key J₀ J₁ κ) i '' withRails)
  -- the part cut off meets a flank beyond its trimmed part only at the other end
  short₀ : ∀ t, closure (connectedComponentIn
      (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩)) ∩ (x.c t).trace ⊆
    ((trim J₀ J₁ κ x).2.1 t).trace ∪ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace

/-- (A) The alternative chord and the two gates at the first end. -/
def TrimFirstGates (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ContinuousOn (alt z).f (closure half) ∧ InjOn (alt z).f half ∧
        ∀ i, ContinuousOn (g₁ z i) withRails) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
        (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
    GateBounds phys (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → TrimFirstAt J₀ J₁ κ alt phys g₀ g₁ x N B

/-- The alternative chord and the cores are measurable in the record, and near a region the
alternative chord depends only on the key and on the chord there. -/
structure TrimCoherent (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (F : MidFrame) : Prop where
  meas_alt : Measurable F.alt
  meas_altf : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => (F.alt p.1).f p.2
  meas_core : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => F.core p.1 p.2
  meas_phi : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => F.phi p.1 p.2
  meas_gate : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => F.gate p.1 i p.2
  -- a measurable set of records on which the common chart is a chart
  records : ∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → trim J₀ J₁ κ x ∈ R) ∧
    ∀ z ∈ R, ContinuousOn (F.phi z) (closure half) ∧ InjOn (F.phi z) half ∧
      ContinuousOn (F.core z) (closure half) ∧ InjOn (F.core z) (closure half) ∧
      ∀ i, ContinuousOn (F.gate z i) withRails
  locality : ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
      (F.alt (trim J₀ J₁ κ x)).agrees (F.alt (trim J₀ J₁ κ y)) Z
  order : ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
      (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
      InOrder (F.alt (trim J₀ J₁ κ x)) (F.alt (trim J₀ J₁ κ y)) (J.e.near a)

/-- Everything asked of a frame at one chord of the path. -/
structure TrimFrameAt (J₀ J₁ : Junction) (κ : Shape) (F : MidFrame) (x : MidChord) (N : ℕ)
    (B : ℝ) : Prop where
  part₀ : PartOK (F.old x) N B
  part₁ : PartOK (F.new (trim J₀ J₁ κ x)) N B
  enclosed₀ : Enclosed (F.old x)
  enclosed₁ : Enclosed (F.new (trim J₀ J₁ κ x))
  common : EqOn (x.d.f ∘ F.core₀ x) (F.phi (trim J₀ J₁ κ x)) (closure half)
  boundary : ∀ z ∈ closure half \ half, F.core₀ x z ∉ (F.old x).wall →
    x.d.sameReading (F.alt (trim J₀ J₁ κ x)) (F.core₀ x z) (F.core (trim J₀ J₁ κ x) z)
  goalSide : (∃ z ∈ closure half, F.core₀ x z = pole ∧ F.core (trim J₀ J₁ κ x) z = pole) ∨
    ∃ i, (F.old x).inCap i pole ∧ (F.new (trim J₀ J₁ κ x)).inCap i pole
  place₀ : ∀ i, EqOn (x.d.f ∘ F.gate₀ x i) (F.place (x.key J₀ J₁ κ) i) withRails
  place₁ : ∀ i, EqOn ((F.alt (trim J₀ J₁ κ x)).f ∘ F.gate (trim J₀ J₁ κ x) i)
    (F.place (x.key J₀ J₁ κ) i) withRails
  rails : ∀ i, ∀ z ∈ withRails \ rect,
    x.d.sameReading (F.alt (trim J₀ J₁ κ x)) (F.gate₀ x i z) (F.gate (trim J₀ J₁ κ x) i z)
  -- every arc is one curve in the common coordinates, off the gates of both partitions
  arcs : ∀ m, x.Arc J₀ J₁ κ m → ∃ a : Curve, a.trace ⊆ closure half ∧
    a.map (x.d.f ∘ F.core₀ x) = m ∧
    m.map (InverseOn x.d.f (closure half)) = a.map (F.core₀ x) ∧
    m.map (InverseOn (F.alt (trim J₀ J₁ κ x)).f (closure half)) =
      a.map (F.core (trim J₀ J₁ κ x)) ∧
    Disjoint (a.map (F.core₀ x)).trace (F.old x).excluded ∧
    Disjoint (a.map (F.core (trim J₀ J₁ κ x))).trace (F.new (trim J₀ J₁ κ x)).excluded ∧
    ∀ w : Curve, w.trace ⊆ closure half → w.map x.d.f = m → w = a.map (F.core₀ x)
  -- the common part sees the flanks only between the cuts
  short : ∀ t, F.phi (trim J₀ J₁ κ x) '' closure half ∩ (x.c t).trace ⊆
    ((trim J₀ J₁ κ x).2.1 t).trace

/-- The frames. -/
def TrimFrames (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ F : MidFrame,
    TrimCoherent J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F ∧
    GateBounds F.place (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ F.place (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → TrimFrameAt J₀ J₁ κ F x N B

/-- (B) The third gate and the cores. -/
def TrimFarGate (κ : Shape) : Prop := TrimFirstGates κ → TrimFrames κ

/-- What measurability asks of a frame. -/
structure TrimChosen (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (F : MidFrame) (into out g : ((ℝ × ℝ) × Key) × Curve → Curve)
    (T : Set (((ℝ × ℝ) × Key) × Curve)) : Prop where
  meas_into : Measurable into
  meas_out : Measurable out
  meas_g : Measurable g
  meas_T : MeasurableSet T
  out_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ y : Curve, y.trace ⊆ closure half →
    out (trim J₀ J₁ κ x, y) = y.map (F.phi (trim J₀ J₁ κ x))
  into_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ κ m →
    ∀ a : Curve, a.trace ⊆ closure half → a.map (F.phi (trim J₀ J₁ κ x)) = m →
      into (trim J₀ J₁ κ x, m) = a
  g_eq : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ c : Curve,
    g (trim J₀ J₁ κ x, c) =
      (F.new (trim J₀ J₁ κ x)).read (midStop J₁ κ F (trim J₀ J₁ κ x)) c
  T_iff : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ c : Curve,
    ((trim J₀ J₁ κ x, c) ∈ T ↔
      (F.new (trim J₀ J₁ κ x)).confined (midStop J₁ κ F (trim J₀ J₁ κ x)) c ∧
      (F.new (trim J₀ J₁ κ x)).read (midStop J₁ κ F (trim J₀ J₁ κ x)) c ∈
        midKeep J₀ J₁ κ out (trim J₀ J₁ κ x))
  meas_old : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    Measurable ((F.old x).read (midStop J₁ κ F (trim J₀ J₁ κ x)))
  meas_oldT : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    MeasurableSet {c | (F.old x).confined (midStop J₁ κ F (trim J₀ J₁ κ x)) c}

/-- (D) The measurable choice. -/
def TrimChoice (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) (F : MidFrame), TrimCoherent J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → TrimFrameAt J₀ J₁ κ F x N B) →
    ∃ into out g T, TrimChosen J₀ J₁ κ r₀ r₁ ρ N₀ B₀ F into out g T

/-- **The design of the middle comparison.** -/
def TrimDesign (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (alt : (ℝ × ℝ) × Key → ChordData) (core : (ℝ × ℝ) × Key → SphereMap)
          (gate : (ℝ × ℝ) × Key → Fin 3 → Gate) (S : (ℝ × ℝ) × Key → PrefixStop)
          (keep : (ℝ × ℝ) × Key → Set Curve) (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph)
          (core₀ : MidChord → SphereMap) (gate₀ : MidChord → Fin 3 → Gate)
          (into out g : ((ℝ × ℝ) × Key) × Curve → Curve)
          (E T : Set (((ℝ × ℝ) × Key) × Curve)),
          Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
          Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => ((alt p.1).f ∘ core p.1) p.2) ∧
          (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => (alt p.1).f (gate p.1 i p.2)) ∧
          Measurable into ∧ Measurable out ∧ Measurable g ∧
          MeasurableSet E ∧ MeasurableSet T ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            let z := trim J₀ J₁ κ x
            let C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x)
            (∀ c, g (z, c) = (C.A true).read C.S c ∧
              ((z, c) ∈ T ↔ (C.A true).confined C.S c ∧ (C.A true).read C.S c ∈ C.keep)) ∧
            Comparison.validW C N B δ ∧
            (∀ i, EqOn (C.before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            (∀ i, EqOn (C.before.place i) (fun w => (alt z).f (gate z i w)) withRails) ∧
            (∀ i, |level (C.before.place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
              |level (C.before.place i rCenter) - J₁.e.sign * x.D₁| ≤ H) ∧
            EqOn (x.d.f ∘ C.before.core) ((alt z).f ∘ core z) (closure half) ∧
            (∀ e : Curve, e.trace ⊆ closure half → out (z, e) = e.map ((alt z).f ∘ core z)) ∧
            (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ E ∧ ∀ t,
              let P := C.A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined C.S c ∧ P.read C.S c ∈ C.keep ∧ P.physical (P.read C.S c) = m) ∧
            (∀ a, (z, a) ∈ E → out (z, into (z, a)) = a) ∧
            (∀ b, (z, b) ∈ E → midGood J₀ J₁ κ z b → midGood J₀ J₁ κ (x.record J₀ κ) b) ∧
            Measurable ((C.A false).read C.S) ∧
            MeasurableSet {c | (C.A false).confined C.S c} ∧
            ∀ k, ordinary k → ∀ᵐ c ∂chordal k x.d.w,
              ((C.A false).confined C.S c ∧ (C.A false).read C.S c ∈ C.keep ↔
                (z, c.map x.d.f) ∈ midKept J₀ J₁ κ E) ∧
              ((C.A false).confined C.S c → (C.A false).read C.S c ∈ C.keep →
                (C.A false).read C.S c = into (z, midRead J₁ κ (z, c.map x.d.f)))) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ →
              (∀ Z : Region, x.d.agrees y.d Z →
                (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
              ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
                (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
                InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)

theorem trimDesign_of_frames {κ : Shape} (hF' : TrimFrames κ) (hD : TrimChoice κ) : TrimDesign κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, F, hcoh, hcg, ⟨H, hlev⟩, hfr⟩ := hF' J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨into, out, g, T, hch⟩ :=
    hD J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B F hcoh hfr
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
  refine ⟨N, B, δ, H, hB, hδ, F.alt, F.core, F.gate, midStop J₁ κ F, keep, F.place, F.core₀,
    F.gate₀, into, out, g, E, T, hcoh.meas_alt, hcoh.meas_altf,
    hcoh.meas_phi, fun i => hcoh.meas_altf.comp (measurable_fst.prodMk (hcoh.meas_gate i)),
    hch.meas_into, hch.meas_out, hch.meas_g, hEm,
    hch.meas_T, fun x ok => ?_, fun x y hx' hy' hk =>
      ⟨fun Z hZ => hcoh.locality x y hx' hy' hk Z hZ,
        fun J hJ a h => hcoh.order x y hx' hy' hk J hJ a h⟩⟩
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
      change midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (x.record J₀ κ, m)) at h
      have e : midRead J₁ κ (x.record J₀ κ, m) = m.through (midV J₁ κ z) := rfl
      rw [e, hmr] at h
      exact midGood_trim h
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
  -- the common part sees the flanks only between the cuts
  have widen : ∀ b : Curve, b.trace ⊆ F.phi z '' closure half → midGood J₀ J₁ κ z b →
      midGood J₀ J₁ κ (x.record J₀ κ) b := fun b hb h =>
    ⟨h.1, h.2.1, fun t => disjoint_left.2 fun p hp hc => disjoint_left.1 (h.2.2.1 t) hp
      (hx.short t ⟨hb (image_mono Ioo_subset_Icc_self hp), hc⟩), h.2.2.2⟩
  have hrange : ∀ b, (z, b) ∈ E → b.trace ⊆ F.phi z '' closure half := by
    intro b hb
    have h1 : out (z, into (z, b)) = b := hb.1
    have h2 : (into (z, b)).trace ⊆ closure half := hb.2.1
    rw [← h1, hch.out_eq x ok _ h2, N11_4F.trace_map_on (hΦ.mono h2)]
    exact image_mono h2
  refine ⟨fun c => ⟨?_, ?_⟩, ?_, fun i => ?_, fun i => ?_, fun i => ?_, hx.common,
    fun e he => hch.out_eq x ok e he, fun m hm => ?_,
    fun a ha => ha.1, fun b hb => widen b (hrange b hb), hch.meas_old x ok, hch.meas_oldT x ok, fun k hk => ?_⟩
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
  · exact fun w hw => (hx.place₀ i hw).trans (hx.place₁ i hw).symm
  · have e : (F.old x).place i rCenter = F.place (x.key J₀ J₁ κ) i rCenter :=
      hx.place₀ i ⟨rCenter_rect.1, Ioo_subset_Icc_self rCenter_rect.2⟩
    show |level ((F.old x).place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
      |level ((F.old x).place i rCenter) - J₁.e.sign * x.D₁| ≤ H
    rw [e]
    exact hlev _ ⟨x, ok, rfl⟩ i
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
      have htest' : (x.record J₀ κ, cp) ∈ midTest J₀ J₁ κ := by
        show midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (z, cp))
        rw [hmr]
        refine widen b ?_ hg
        rw [hb, N11_4F.trace_map_on (hΦ.mono hyt)]
        exact image_mono hyt
      have hArc : x.Arc J₀ J₁ κ b := hmr ▸ hA htest'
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
      have htest' : (x.record J₀ κ, cp) ∈ midTest J₀ J₁ κ :=
        widen _ (hrange _ hmk.2) htest
      have hArc : x.Arc J₀ J₁ κ (midRead J₁ κ (z, cp)) := hA htest'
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

theorem middleTrimAt_of_design {κ : Shape} (h : TrimDesign κ) : MiddleTrimAt κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, alt, core, gate, S, keep, place, core₀, gate₀, into, out, g, E, T,
    halt, haltf, hphi, hpic, hinto, hout, hgm, hEm, hTm, hx, hloc⟩ := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hJ₀ := hE.ok₀
  have hJ₁ := hE.ok₁
  have hF := (box_valid hJ₁ hκ₁).1
  refine ⟨N, B, δ, H, hB, hδ,
    fun x => midCmp alt core gate S keep (trim J₀ J₁ κ x) x.d (core₀ x) (gate₀ x), alt, place,
    fun z => (alt z).f ∘ core z, fun z i w => (alt z).f (gate z i w),
    halt, haltf, hphi, hpic, fun k hk => ?_, fun x ok => ?_, hloc⟩
  · have hs := N7_3Base.sampler_sampleStage
    have hw : Measurable fun z => (alt z).w :=
      ((comap_measurable fun d : ChordData => (d.w, d.f)).comp halt).fst
    let K : Kernel ((ℝ × ℝ) × Key) Curve :=
      ⟨fun z => N7_4.chordalCode k hk.1 (alt z).w,
        (N7_4.measurable_chordalCode hk.1 hs).comp hw⟩
    have : IsMarkovKernel K := ⟨fun z => N7_4.isProbabilityMeasure_chordalCode hk.1 hs (alt z).w⟩
    have hrd : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (p.1, midRead J₁ κ p) :=
      measurable_fst.prodMk (measurable_midRead J₁ κ hF)
    refine ⟨((Kernel.id ×ₖ K).restrict hTm).map g, fun p => into (p.1, midRead J₁ κ p), out,
      midKept J₀ J₁ κ E, inferInstance, hinto.comp hrd, hout,
      (measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm), fun x ok => ?_⟩
    intro z
    obtain ⟨hgT, hv, hplace, -, -, -, hphys, harc, hback, hwide, hRm, hcm, hae⟩ := hx x ok
    set C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x) with hC
    have hgz : Measurable fun c => g (z, c) := hgm.comp measurable_prodMk_left
    have hBm : MeasurableSet {c | (z, c) ∈ T} := measurable_prodMk_left hTm
    have hready : (C.A true).d.w.ready := (hv.2.2.2.1 true).1.1
    have hkm : MeasurableSet C.keep := hv.2.1
    have law : C.law k true =
        ((chordal k (C.A true).d.w).restrict {c | (z, c) ∈ T}).map (fun c => g (z, c)) := by
      have e1 : (C.A true).read C.S = fun c => g (z, c) := funext fun c => (hgT c).1.symm
      have e2 : (fun c => g (z, c)) ⁻¹' C.keep ∩ {c | (C.A true).confined C.S c} =
          {c | (z, c) ∈ T} := by
        ext c
        show g (z, c) ∈ C.keep ∧ (C.A true).confined C.S c ↔ (z, c) ∈ T
        rw [(hgT c).1, (hgT c).2, and_comm]
      unfold Comparison.law Partition.records
      rw [e1, Measure.restrict_map hgz hkm, Measure.restrict_restrict (hgz hkm), e2]
    set R := (C.A false).read C.S with hR
    set B₀' : Set Curve := R ⁻¹' C.keep ∩ {c | (C.A false).confined C.S c} with hB₀
    have hB₀m : MeasurableSet B₀' := (hRm hkm).inter hcm
    have law₀ : C.law k false = ((chordal k x.d.w).restrict B₀').map R := by
      unfold Comparison.law Partition.records
      rw [Measure.restrict_map hRm hkm, Measure.restrict_restrict (hRm hkm)]
      rfl
    refine ⟨?_, ?_, fun m hm => ?_, hphys, fun m hm => ?_, ?_, fun m c hm hpre => ?_⟩
    · rw [law, Kernel.map_apply _ hgm, Kernel.restrict_apply, Kernel.prod_apply,
        Kernel.id_apply, Measure.dirac_prod, Measure.restrict_map measurable_prodMk_left hTm,
        Measure.map_map hgm measurable_prodMk_left]
      have e3 : K z = chordal k (C.A true).d.w :=
        N7_4.chordalCode_eq hk hs hready
      rw [e3]
      rfl
    · have hcont : ContinuousOn x.d.f (closure half) := ok.good.2.1.2
      have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half :=
        (N7_4Fin.ae_start hk.1 ok.good.1.1).mono fun c hc => hc.1
      have hφ := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont htr
      have hψ : Measurable fun m => into (z, midRead J₁ κ (z, m)) :=
        (hinto.comp hrd).comp measurable_prodMk_left
      have hAm : MeasurableSet {m | (z, m) ∈ midKept J₀ J₁ κ E} :=
        measurable_prodMk_left ((measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm))
      have hlaw : x.d.law k = (chordal k x.d.w).map (hφ.mk _) :=
        Measure.map_congr hφ.ae_eq_mk
      have hset : B₀' =ᵐ[chordal k x.d.w]
          (hφ.mk _ ⁻¹' {m | (z, m) ∈ midKept J₀ J₁ κ E} : Set Curve) := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hae k hk, hφ.ae_eq_mk] with c hc he
        show R c ∈ C.keep ∧ (C.A false).confined C.S c ↔ (z, hφ.mk _ c) ∈ midKept J₀ J₁ κ E
        rw [← he, and_comm]
        exact hc.1
      rw [law₀, hlaw, Measure.restrict_map hφ.measurable_mk hAm,
        Measure.map_map hψ hφ.measurable_mk, ← Measure.restrict_congr_set hset]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hB₀m, ae_restrict_of_ae (hae k hk),
        ae_restrict_of_ae hφ.ae_eq_mk] with c hc h1 h2
      show R c = into (z, midRead J₁ κ (z, hφ.mk _ c))
      rw [← h2]
      exact h1.2 hc.2 hc.1
    · have h1 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h2 : (z, m) ∈ E := (harc m hm).1
      refine ⟨⟨midGood_trim (midTest_of_arc hF ok.region hm), ?_⟩, ?_⟩
      · show (z, midRead J₁ κ (z, m)) ∈ E
        rw [h1]
        exact h2
      · show out (z, into (z, midRead J₁ κ (z, m))) = m
        rw [h1]
        exact hback m h2
    · show (out (z, into (z, midRead J₁ κ (z, m)))).Prefix m
      rw [hback _ hm.2]
      exact midRead_initial J₁ κ z m
    · filter_upwards [midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk ok.good ok.goal ok.region ok.off_flanks]
        with m h1 hm
      show x.Arc J₀ J₁ κ (out (z, into (z, midRead J₁ κ (z, m))))
      rw [hback _ hm.2]
      exact h1 (hwide _ hm.2 hm.1)
    · have h1 : midRead J₁ κ (z, c) = m := midRead_of_prefix hF hm hpre
      have h2 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h3 : midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) := midGood_trim (midTest_of_arc hF ok.region hm)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show midGood J₀ J₁ κ z (midRead J₁ κ (z, c))
        rw [h1, ← h2]
        exact h3
      · show (z, midRead J₁ κ (z, c)) ∈ E
        rw [h1]
        exact (harc m hm).1
      · show into (z, midRead J₁ κ (z, c)) = into (z, midRead J₁ κ (z, m))
        rw [h1, h2]
  · obtain ⟨-, hv, hplace, hpl, hlev, hcom, -, harc, -⟩ := hx x ok
    exact ⟨hv, rfl, rfl, hplace, hpl, hlev, hcom, fun m hm t => (harc m hm).2 t⟩

theorem middleTrimAt_of_parts {κ : Shape} (hA : TrimFirstGates κ) (hB : TrimFarGate κ)
    (hD : TrimChoice κ) : MiddleTrimAt κ :=
  middleTrimAt_of_design (trimDesign_of_frames (hB hA) hD)

/-! ## The frozen statement of the middle -/

/-- The trimmed record is a measurable function of the record. -/
def MidTrimMeasurable : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∃ τ : (ℝ × ℝ) × Key → (ℝ × ℝ) × Key, Measurable τ ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → trim J₀ J₁ κ x = τ (x.record J₀ κ)

theorem middleStmt_of_trimAt (hm : MidTrimMeasurable) (h : ∀ κ, MiddleTrimAt κ) : MiddleStmt := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨τ, hτm, hτ⟩ := hm J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, halt, -, -, -, hlaw, hx, hloc⟩ :=
    h κ J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  refine ⟨N, B, δ, hB, hδ, C, fun z => alt (τ z), place, halt.comp hτm, fun k hk => ?_,
    fun x ok => ?_, fun x y ox oy hkey Z hZ => (hloc x y ox oy hkey).1 Z hZ⟩
  · obtain ⟨R, rd, phys, Kp, hR, hrd, hphys, hKp, hR'⟩ := hlaw k hk
    have hpm : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (τ p.1, p.2) :=
      (hτm.comp measurable_fst).prodMk measurable_snd
    refine ⟨R.comap τ hτm, fun p => rd (τ p.1, p.2), fun p => phys (τ p.1, p.2),
      (fun p => (τ p.1, p.2)) ⁻¹' Kp, inferInstance, hrd.comp hpm, hphys.comp hpm, hpm hKp,
      fun x ok => ?_⟩
    have h' := hR' x ok
    dsimp only at h'
    rw [hτ x ok] at h'
    obtain ⟨h1, h2, h3, -, h4, h5, h6⟩ := h'
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨hv, hd, ha, hp, -, -, -, harc⟩ := hx x ok
    exact ⟨hv, hd, ha.trans (by rw [hτ x ok]), hp, harc⟩

end IGBlueprint.Lib.N11_4
