import IGBlueprint.Lib.N11_4FirstQuads
import IGBlueprint.Lib.N11_4MiddleChord
import IGBlueprint.Lib.N11_4MiddleNormal

/-!
# Node 11.4: the two gates at the first end, split into three statements

`midFirstQuads_of_split` proves `MidFirstQuads`, hence `MidFirstGates`, from

* `MidAltChords`: the alternative chord.  It is a function of the record only, its region is the one
  cut out by the flanks, the completion `midRef x₀` of one chord `x₀` of the path and the crossing,
  and it reads `ρ` on the flanks and nothing on the rest of its boundary.
* `MidQuadGeometry`: the two quadrilaterals.  Given such an alternative chord there are physical
  pictures of the two gates, Borel in the record, which are clear for both chords, carry the same
  readings on their rails and cut off the arcs.
* `MidClearBorel`: the records at which a picture is clear for a chord form a Borel set.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F

/-- The key of a record: the two heights, and the near arcs of the flanks with the crossing. -/
def midKeyOf (J₀ J₁ : Junction) (z : (ℝ × ℝ) × Key) : (ℝ × ℝ) × Key × Key :=
  (z.1, (fun s => J₀.nearArc (J₀.deep z.1.1) (z.2.1 s), z.2.2),
    (fun s => J₁.nearArc (J₁.deep z.1.2) (z.2.1 s), default))

theorem midKeyOf_record (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) :
    midKeyOf J₀ J₁ (x.record J₀ κ) = x.key J₀ J₁ κ := rfl

/-- The completion taken from the chord `x`: its path so far, up to the last visit of `v` before the
crossing, in the coordinates of the first box. -/
def midRef (J₀ : Junction) (κ : Shape) (x : MidChord) : Curve :=
  (J₀.box κ).F.box.toV (x.past J₀ κ)

/-- What the alternative chord is at one chord of the path, with the completion `R`. -/
structure MidAltAt (J₀ J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (B₀ : ℝ)
    (alt : (ℝ × ℝ) × Key → ChordData) (R : Curve) (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  good : (alt (x.record J₀ κ)).good
  bounded : (alt (x.record J₀ κ)).bounded N B
  region : (alt (x.record J₀ κ)).region =
    dilation (Real.exp (-midS J₁ κ (x.record J₀ κ))) '' midU J₀ J₁ κ R (x.record J₀ κ)
  launch : (alt (x.record J₀ κ)).f (pt 0) =
    dilation (Real.exp (-midS J₁ κ (x.record J₀ κ))) (midTip J₀ J₁ κ (x.record J₀ κ))
  first : (alt (x.record J₀ κ)).f (pt 1) =
    dilation (Real.exp (-midS J₁ κ (x.record J₀ κ))) (J₀.e.turn (pt 0))
  goal : (alt (x.record J₀ κ)).f pole =
    dilation (Real.exp (-midS J₁ κ (x.record J₀ κ))) (J₁.e.turn (pt 0))
  -- `ρ` on the flanks where it is within the bound of the path's readings, nothing off the flanks
  reads : ∃ E : Finset ℝ, ∀ s : Side, ∀ u ∈ s.ray, |u| ∉ E →
    ((alt (x.record J₀ κ)).f (realPt u) ∈ ⋃ t, (x.c t).trace →
      |ρ s ((alt (x.record J₀ κ)).f (realPt u))| ≤ B₀ →
      (alt (x.record J₀ κ)).w.cum s |u| = ρ s ((alt (x.record J₀ κ)).f (realPt u))) ∧
    ((alt (x.record J₀ κ)).f (realPt u) ∉ ⋃ t, (x.c t).trace →
      (alt (x.record J₀ κ)).w.cum s |u| = 0)

/-- (A1) The alternative chord. -/
def MidAltChords : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∀ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    ∃ (N : ℕ) (B : ℝ) (alt : (ℝ × ℝ) × Key → ChordData), 0 < B ∧ Measurable alt ∧
      Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
      (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
        (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.record J₀ κ ∈ R) ∧
        ∀ z ∈ R, (alt z).good) ∧
      (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
          (alt (x.record J₀ κ)).agrees (alt (y.record J₀ κ)) Z) ∧
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        MidAltAt J₀ J₁ κ ρ B₀ alt (midRef J₀ κ x₀) x N B

/-- The geometry of the two quadrilaterals at one chord of the path. -/
structure MidQuadAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop where
  clear₀ : ∀ i, ClearPic x.d (phys (x.key J₀ J₁ κ) i)
  clear₁ : ∀ i, ClearPic (alt (x.record J₀ κ)) (phys (x.key J₀ J₁ κ) i)
  disj : Disjoint (phys (x.key J₀ J₁ κ) 0 '' withRails) (phys (x.key J₀ J₁ κ) 1 '' withRails)
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
    Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
    Tendsto (fun n => InverseOn (alt (x.record J₀ κ)).f half (phys (x.key J₀ J₁ κ) i (inner n z)))
      atTop (𝓝 v) →
    x.d.sameReading (alt (x.record J₀ κ)) u v
  part : ∃ U : Set Sph,
    U = connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    U = connectedComponentIn
      ((alt (x.record J₀ κ)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    (∀ i, ∀ w ∈ rect, phys (x.key J₀ J₁ κ) i w ∈ U ↔ w.re < 0) ∧
    ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆ U ∧
      Disjoint m.trace (⋃ i, phys (x.key J₀ J₁ κ) i '' withRails)

/-- (A2) The two quadrilaterals. -/
def MidQuadGeometry : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∀ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    ∀ (N : ℕ) (B : ℝ) (alt : (ℝ × ℝ) × Key → ChordData), 0 < B → Measurable alt →
      Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) →
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        MidAltAt J₀ J₁ κ ρ B₀ alt (midRef J₀ κ x₀) x N B) →
      ∃ phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph,
        (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => phys (midKeyOf J₀ J₁ p.1) i p.2) ∧
        (∃ Q : Set ((ℝ × ℝ) × Key), MeasurableSet Q ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.record J₀ κ ∈ Q) ∧
          ∀ z ∈ Q, ∀ i, ContinuousOn (phys (midKeyOf J₀ J₁ z) i) withRails) ∧
        GateBounds phys (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
        ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → MidQuadAt J₀ J₁ κ alt phys x

/-- (A3) Clearness of a picture is a Borel condition. -/
def MidClearBorel : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (d : X → ChordData) (W : X → ℂ → Sph) (R : Set X),
    MeasurableSet R → Measurable d → Measurable (fun p : X × Sph => (d p.1).f p.2) →
    Measurable (fun p : X × ℂ => W p.1 p.2) → (∀ x ∈ R, (d x).good) →
    (∀ x ∈ R, ContinuousOn (W x) withRails) → MeasurableSet {x | x ∈ R ∧ ClearPic (d x) (W x)}

theorem bounded_mono {d : ChordData} {N N' : ℕ} {B B' : ℝ} (h : d.bounded N B) (hN : N ≤ N')
    (hB : B ≤ B') : d.bounded N' B' := fun s =>
  ⟨(h s).1.trans hN, fun r hr => ((h s).2 r hr).trans hB⟩

theorem midFirstQuads_of_split (hA : MidAltChords) (hG : MidQuadGeometry) (hM : MidClearBorel) :
    MidFirstQuads := by
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  by_cases hx : ∃ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀
  swap
  · refine ⟨0, 1, one_pos, fun _ => ⟨default, fun _ => pt 0⟩, fun _ _ _ => pt 0,
      fun _ _ _ => pt 0, measurable_const, measurable_const, fun _ => measurable_const,
      ⟨∅, MeasurableSet.empty, fun x ok => absurd ⟨x, ok⟩ hx, fun z hz => hz.elim⟩,
      fun x _ ok => absurd ⟨x, ok⟩ hx,
      ⟨1, one_pos, le_rfl, fun k ⟨x, ok, _⟩ => absurd ⟨x, ok⟩ hx⟩,
      fun x ok => absurd ⟨x, ok⟩ hx⟩
  obtain ⟨x₀, ok₀⟩ := hx
  obtain ⟨N, B, alt, hB, ha, haf, ⟨R, hR, hRok, hRg⟩, hloc, hat⟩ :=
    hA J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x₀ ok₀
  obtain ⟨phys, hpm, ⟨Q, hQ, hQok, hQc⟩, hgb, hq⟩ :=
    hG J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x₀ ok₀ N B alt hB ha haf hat
  have hclear : ∀ i, MeasurableSet
      {z | z ∈ R ∩ Q ∧ ClearPic (alt z) (phys (midKeyOf J₀ J₁ z) i)} := fun i =>
    hM ((ℝ × ℝ) × Key) alt (fun z => phys (midKeyOf J₀ J₁ z) i) (R ∩ Q) (hR.inter hQ) ha haf
      (hpm i) (fun z hz => hRg z hz.1) (fun z hz => hQc z hz.2 i)
  refine ⟨max N N₀, max B B₀, lt_of_lt_of_le hB (le_max_left _ _), alt, phys,
    fun z i => phys (midKeyOf J₀ J₁ z) i, ha, haf, hpm,
    ⟨{z | z ∈ R ∩ Q ∧ ∀ i, ClearPic (alt z) (phys (midKeyOf J₀ J₁ z) i)}, ?_, ?_, ?_⟩, hloc,
    hgb, fun x ok => ?_⟩
  · have e : {z | z ∈ R ∩ Q ∧ ∀ i, ClearPic (alt z) (phys (midKeyOf J₀ J₁ z) i)} =
        (R ∩ Q) ∩ ⋂ i, {z | z ∈ R ∩ Q ∧ ClearPic (alt z) (phys (midKeyOf J₀ J₁ z) i)} := by
      ext z
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
    rw [e]
    exact (hR.inter hQ).inter (MeasurableSet.iInter hclear)
  · intro x ok
    exact ⟨⟨hRok x ok, hQok x ok⟩, (hq x ok).clear₁⟩
  · intro z hz
    exact ⟨hRg z hz.1.1, hz.2⟩
  have h := hq x ok
  exact ⟨bounded_mono ok.bounded (le_max_right _ _) (le_max_right _ _),
    bounded_mono (hat x ok).bounded (le_max_left _ _) (le_max_left _ _), fun _ _ _ => rfl,
    h.clear₀, h.disj, h.rails, h.part⟩

theorem midFirstGates_of_split (hA : MidAltChords) (hG : MidQuadGeometry) (hM : MidClearBorel) :
    MidFirstGates :=
  midFirstGates_of_quads (midFirstQuads_of_split hA hG hM)

end IGBlueprint.Lib.N11_4
