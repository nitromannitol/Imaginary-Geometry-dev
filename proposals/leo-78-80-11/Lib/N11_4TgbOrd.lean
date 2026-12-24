import IGBlueprint.Lib.N11_4TgbLan
import IGBlueprint.Lib.N11_4TgbTxt
import IGBlueprint.Lib.N11_4Rdm2Trm

/-! # The order of the accesses (`TrimAltOrderStep`, node 11.4) from four parts

`TrimAltOrderStep κ` (the corrected text of `N11_4TgbTxt`) from

* `TrimBankStep κ`: what the alternative chord sees on its two sides;
* `TrimLaneStep κ`: two alternative chords with the same key lie in a common lane, over the window which is compared;
* `LaneAgree`, `LaneOrder`: plane topology (`N11_4TgbLan`).

The four are open; the assembly is proved here. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4F

/-- The part of a flank from the end of `J` up to its first hit of the level `10 L` before the shields, in the strip. After that hit the flank does
not come back to the levels within `6 L`. -/
def lowPart (J : Junction) (D : ℝ) (c : Curve) : Set Sph :=
  dilation (Real.exp (J.e.sign * J.deep D)) ''
    ((J.e.outward (zoomEnd J.e (J.deep D) c)).through (extendedLevel J.e (-(10 * J.L)))).trace

/-- The slit of the alternative chord, in the strip: the completion, the piece of `v` and the crossing of the first box. -/
def slitSet (J₀ : Junction) (κ : Shape) (R : Curve) (x : MidChord) : Set Sph :=
  dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (R.trace ∪
    vSeg (J₀.box κ).F.box (vHeight (J₀.box κ).F.box R.finish) (vHeight (J₀.box κ).F.box (x.cross J₀ κ).start) ∪ (x.cross J₀ κ).trace)

/-- What the alternative chord `a` of `x` sees. At the first end: the slit, the closings and the first parts of both flanks, and the wall up to the height of
the shields. Farther on: only the flank of its own side, closed up at the other end, or the wall there if that side has no label. -/
def BanksAt (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (a : ChordData) (x : MidChord) : Prop :=
  ∀ s : Side, let t := departSide J₀.e s; let c := (trim J₀ J₁ κ x).2.1
    bank a.f s ⊆
      (slitSet J₀ κ R x ∪ (⋃ t' : Side, (closing J₀ κ (x₀.c t') x₀.D₀ x.D₀ t' (c t') ∪ lowPart J₀ x.D₀ (x.c t'))) ∪
        halfᶜ ∩ J₀.e.near (J₀.deep x.D₀ - J₀.L)) ∪
      ((c t).trace ∪ closing J₁ κ (x₀.c t) x₀.D₁ x.D₁ t (c t)) ∪
      {p | J₁.flank κ t = none ∧ p ∈ closure t.physicalRay ∧ p ∈ J₁.e.near (J₁.deep x.D₁ - J₁.L)}

/-- **What the alternative chord sees.** -/
def TrimBankStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) →
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x →
      BanksAt J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x

/-- **The common lane** of two alternative chords with the same key, over the window in which their flanks match. -/
def TrimLaneStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, NearSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) ∧
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x ∧
      BanksAt J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x) →
    ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        ∃ (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph),
          J.e.near a ⊆ J₀.e.near h₀ ∪ J₁.e.near h₁ ∧
          Lane (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ y)) J₀.e J₁.e h₀ h₁ K₀ K₁ m n

/-- **`TrimAltOrderStep` from the four parts.** -/
theorem trimAltOrderStep_of_parts {κ : Shape} (hB : TrimBankStep κ) (hL : TrimLaneStep κ) (hA : LaneAgree) (hO : LaneOrder) :
    N11_4Tgb.TrimAltOrderStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S both x y okx oky hx hy e J hJ a hm
  have all := fun u oku hu => And.intro (both u oku hu).1 (And.intro (both u oku hu).2
    (hB J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S u oku hu (both u oku hu).1 (both u oku hu).2))
  obtain ⟨h₀, h₁, K₀, K₁, m, n, hsub, lane⟩ :=
    hL J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ S all x y okx oky hx hy e J hJ a hm
  exact InOrder.mono hsub (hO _ _ _ _ _ _ _ _ _ _ lane (hA _ _ _ _ _ _ _ _ _ _ lane))

end IGBlueprint.Lib.N11_4Tgb
