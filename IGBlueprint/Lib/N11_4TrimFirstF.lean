import IGBlueprint.Lib.N11_4TrimFirstQuads
import IGBlueprint.Lib.N11_4TfgDefs

/-!
# Node 11.4: the corrected first gates from their physical pictures

`TrimAltPicturesF` is `TrimAltPictures` with the ten clauses of `FirstAtF` asked of the alternative
chord and the physical pictures; none of them speaks of a gate in chart coordinates, so
`firstGatesF_of_pictures` reads the gates as before and passes the clauses on word for word.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The clauses of `FirstAtF` which are not in `TrimFirstAt`, word for word. -/
structure TrimExtraF (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop where
  away : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (window J₁ x.D₁)
  same : connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ firstCut J₀ J₁ κ phys x)
    (basePt J₀ J₁ κ phys x) = firstPart J₀ J₁ κ phys x
  start₁ : (alt (trim J₀ J₁ κ x)).launch = x.d.launch
  tip₀ : ∀ u ∈ closure half, x.d.f u = x.d.launch → u = pt 0
  tip₁ : ∀ u ∈ closure half, (alt (trim J₀ J₁ κ x)).f u = x.d.launch → u = pt 0
  near₀ : ∀ᶠ w in 𝓝[half] (pt 0), x.d.f w ∈ firstPart J₀ J₁ κ phys x
  near₁ : ∀ᶠ w in 𝓝[half] (pt 0), (alt (trim J₀ J₁ κ x)).f w ∈ firstPart J₀ J₁ κ phys x
  goal₁ : (alt (trim J₀ J₁ κ x)).goal = J₁.e.turn (pt 0)
  far₀ : ∀ᶠ w in 𝓝[half] pole, x.d.f w ∈
    connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)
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

/-- `TrimAltPictures` with the ten further clauses. -/
def TrimAltPicturesF (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ → J₀.FarArc κ →
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, (alt z).good ∧ ∀ i, ContinuousOn (W z i) withRails) ∧
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ i, ClearPic (alt (trim J₀ J₁ κ x)) (W (trim J₀ J₁ κ x) i)) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
        (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimQuadAt J₀ J₁ κ alt phys W x N B ∧ TrimExtraF J₀ J₁ κ alt phys x

theorem firstGatesF_of_pictures {κ : Shape} (h : TrimAltPicturesF κ) (hM : ClearPicBorel) :
    FirstGatesF κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ hK
  obtain ⟨N, B, hB, alt, phys, W, halt, haltf, hW, ⟨R, hR, hOKR, hRa⟩, hcl, hloc, hord, hgb, hgl,
    hat⟩ := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ hK
  have hclear : ∀ i, MeasurableSet {z | z ∈ R ∧ ClearPic (alt z) (W z i)} := fun i =>
    hM ((ℝ × ℝ) × Key) alt (fun z => W z i) R hR halt haltf (hW i) (fun z hz => (hRa z hz).1)
      (fun z hz => (hRa z hz).2 i)
  set R' := R ∩ ⋂ i, {z | z ∈ R ∧ ClearPic (alt z) (W z i)} with hR'
  have hR'm : MeasurableSet R' := hR.inter (MeasurableSet.iInter hclear)
  have hOKR' : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R' :=
    fun x ok hsim => ⟨hOKR x ok hsim, mem_iInter.2 fun i => ⟨hOKR x ok hsim, hcl x ok hsim i⟩⟩
  obtain ⟨g₀, g₁, hm₁, hc, hfirst⟩ := gates_of_pictures (J₀ := J₀) (J₁ := J₁) (κ := κ) (N := N)
    (B := B) (alt := alt) (phys := phys) (W := W) haltf hW hR'm hOKR'
    (fun z hz => ⟨(hRa z hz.1).1, fun i => (mem_iInter.1 hz.2 i).2⟩) (fun x ok hsim => (hat x ok hsim).1)
  refine ⟨N, B, hB, alt, phys, g₀, g₁, halt, haltf, hm₁, ⟨R', hR'm, hOKR', hc⟩, hloc, hord, hgb,
    hgl, fun x ok hsim => ?_⟩
  have e := (hat x ok hsim).2
  exact
    { toTrimFirstAt := hfirst x ok hsim, away := e.away, same := e.same, start₁ := e.start₁,
      tip₀ := e.tip₀, tip₁ := e.tip₁, near₀ := e.near₀, near₁ := e.near₁, goal₁ := e.goal₁,
      far₀ := e.far₀, far₁ := e.far₁, reads := e.reads, clean := e.clean }

/-- The new words contain the old ones, for junctions which have the room clause. -/
theorem trimAltPictures_of_F {κ : Shape} (h : TrimAltPicturesF κ)
    (hroom : ∀ J : Junction, J.OK → J.LabelRoom κ) (hK : ∀ J : Junction, J.OK → J.FarArc κ) :
    TrimAltPictures κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, W, halt, haltf, hW, hR, hcl, hloc, hord, hgb, hgl, hat⟩ :=
    h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ (hroom J₀ hE.ok₀) (hroom J₁ hE.ok₁) (hK J₀ hE.ok₀)
  exact ⟨N, B, hB, alt, phys, W, halt, haltf, hW, hR, hcl, hloc, hord, hgb, hgl,
    fun x ok hsim => (hat x ok hsim).1⟩

end IGBlueprint.Lib.N11_4
