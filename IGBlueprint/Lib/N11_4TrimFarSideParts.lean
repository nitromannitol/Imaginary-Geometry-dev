import IGBlueprint.Lib.N11_4TrimCommonChart
import IGBlueprint.Lib.N11_4TrimFarStmt

/-!
# Node 11.4: the parts of the far side of the alternative chord

`FarSideAt` with `re = farRe` (the first hit of the closed cap after `rg`) and `U = farU` (beyond which the chord's own side is in the cap),
cut into stand-alone lemmas over the record `FarGate` of what the near side and the gate give.  The assembly of `TrimFarSideStep` is at the end.
The lemmas are open (`sorry`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The closed cap at the far end, which is cut out of `capPart`. -/
def farCap (J₁ : Junction) (x : MidChord) : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))

/-- **`re`**: the first time after `rg` at which the side of the alternative chord is in the closed cap. -/
def farRe (J₀ J₁ : Junction) (κ : Shape) (Φ : MidRec → SphereMap) (x : MidChord) (s : Side) (rg : ℝ) : ℝ :=
  sInf {r | rg ≤ r ∧ midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farCap J₁ x}

/-- **`U`**: one more than the last time at which the side of the chord itself is off the closed cap. -/
def farU (J₁ : Junction) (x : MidChord) (s : Side) : ℝ :=
  sSup {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ farCap J₁ x} + 1

/-- What the near side and the gate give beyond `rg`. -/
structure FarGate (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) (rg : ℝ) : Prop where
  pos : 0 < rg
  moved : ∀ r, rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)
  on : ∀ᶠ r in 𝓝[>] rg, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x)
  near : ∀ᶠ r in 𝓝[>] rg, ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x
  offGate : ∀ r, rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farCap J₁ x →
    midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) →
    ∀ i, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ phys (x.key J₀ J₁ κ) i '' transverse

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {c : SphereMap} {V : Region} {rc rg : ℝ} {F : Finset ℝ}

/-! ### The record -/

theorem farGate_of_near (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (arc : CompletionArc J₀ J₁ κ R x) (foot : GateFoot J₀ J₁ κ phys x) (hfar : TrimAltFarStep κ)
    (first : FirstChartAt J₀ J₁ κ phys Φ x s c V) (near : NearSideAt J₀ J₁ κ phys Φ x s rc rg F) :
    FarGate J₀ J₁ κ phys Φ x s rg := by
  sorry

/-! ### `rg ≤ re` and the common stretch -/

/-- The side of the alternative chord ends in the closed cap. -/
theorem far_reach (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    ∀ᶠ r in atTop, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farCap J₁ x := by
  sorry

theorem far_le (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) (rg : ℝ) :
    rg ≤ farRe J₀ J₁ κ Φ x s rg := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (far_reach E hκ₀ hroom h ok hs s)
  exact le_csInf ⟨max a rg, le_max_right _ _, ha _ (le_max_left _ _)⟩ fun r hr => hr.1

/-- The common stretch is on the closure of the capped part, and near it the chart of the alternative chord is in the capped part. -/
theorem far_stretch (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farCap J₁ x ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) ∧
      ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x := by
  sorry

/-- Off the path so far. -/
theorem far_off_past (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ x.P.trace := by
  sorry

/-! ### Beyond `re`, and `U` -/

theorem far_beyond (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∀ r, farRe J₀ J₁ κ Φ x s rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) := by
  sorry

theorem far_mark (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    0 < farU J₁ x s ∧ x.d.f (realPt (s.sign * farU J₁ x s)) ∈ farWin J₁ (trim J₀ J₁ κ x) := by
  sorry

theorem far_mark_le (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    ∀ w, 0 ≤ w → x.d.f (realPt (s.sign * w)) ∉ farCap J₁ x → w ≤ farU J₁ x s := by
  sorry

/-! ### Seen through `c`, and the flank clause -/

theorem far_seen (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (first : FirstChartAt J₀ J₁ κ phys Φ x s c V) (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ Seen c (midF J₁ κ Φ (trim J₀ J₁ κ x)) (s.sign * t) (s.sign * r) ∧
        Seen c x.d.f (s.sign * t) (s.sign * w) := by
  sorry

theorem far_flank (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, (x.c t).trace →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∨
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace := by
  sorry

/-! ### The assembly -/

theorem trimFarSideStep_of_parts {κ : Shape} (hfar : TrimAltFarStep κ) : TrimFarSideStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s c V first rc rg F near
  have G := farGate_of_near hE hκ₀ room setup ok hs hg arc foot hfar first near
  obtain ⟨F₁, h1⟩ := far_off_past hE hκ₀ room setup ok hs G
  obtain ⟨F₂, h2⟩ := far_seen hE hκ₀ room setup ok hs first G
  obtain ⟨F₃, h3⟩ := far_flank hE hκ₀ room setup ok hs hg G
  have U := far_mark (κ := κ) hE ok hs s
  refine ⟨farRe J₀ J₁ κ Φ x s rg, farU J₁ x s, F₁ ∪ F₂ ∪ F₃, far_le hE hκ₀ room setup ok hs s rg, fun r a b f => ?_,
    fun r a _ => far_beyond hE hκ₀ room setup ok hs G r a, U.1, U.2⟩
  simp only [Finset.mem_union, not_or] at f
  obtain ⟨off, clos, -⟩ := far_stretch hE hκ₀ room setup ok hs G r a b
  refine ⟨h1 r a b f.1.1, G.moved r a, h3 r a b f.2, ?_⟩
  obtain ⟨t, w, t0, w0, sa, sd⟩ := h2 r a b f.1.2
  refine ⟨t, w, t0, w0, far_mark_le hE ok hs s w w0.le ?_, sa, sd⟩
  -- the two readings of the same point of `c`
  obtain ⟨hc, -, ha, Vh, capV, -⟩ := first
  have hd := ok.good
  have capd : capPart J₀ J₁ κ phys x ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨F1, -, -, -, k1⟩ := seen_change hc ha Vh capV
  obtain ⟨F2, -, -, -, k2⟩ := seen_change hc hd.2.1 hd.2.2 capd
  rw [(k2 _ _ sd).2, ← (k1 _ _ sa).2]
  exact off

end IGBlueprint.Lib.N11_4
