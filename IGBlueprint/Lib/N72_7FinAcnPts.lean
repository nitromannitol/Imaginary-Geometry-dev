import IGBlueprint.Lib.N72_7FinAcnDefs
import IGBlueprint.Lib.N72_5FinTpc

/-!
# Node 72.7, `CutFam`: the parts

First take the chord from the tip to a point beyond the half disc, at the angle `e` after the tip. The half-plane is the one of `opb b e`; there `y` is the point `px > 0`.
Then change the target of this chord to `px`, and scale by `pc`.

* `WinStep` (disc, random word): countably many windows; in the window the path is the chord to the far point, and the field near `y` is the field of the domain.
* `SwStep` (half-plane, random word): the change of the target and the scale.
* `WordStep` (one word): the word of the chord to `y`: measurable, legal, clean.
* `FldStep` (no probability): the field of the chord to `y` near `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS)
open IGBlueprint.Lib.N72_7Fin.Abf (ph ad mu)

/-- The point `y` in the half-plane of `opb b e`; `w` is the tip. -/
def px (y e w : ℝ) : ℝ := Real.sin ((y - w) / 2) / Real.sin ((w + e - y) / 2)

/-- The scale. -/
def pc (y e w : ℝ) : ℝ := Real.sin ((y - w) / 2) ^ 2 / Real.sin (e / 2)

/-- The change of the target to `x`, after the scale `c`. -/
def sm (x c : ℝ) (ζ : ℂ) : ℂ := x * (c * ζ) / (x + c * ζ)

/-- The argument of its derivative. -/
def sa (x c : ℝ) (ζ : ℂ) : ℝ := -2 * ((x : ℂ) + c * ζ).arg

/-- The field after the change. -/
def sw (K x c : ℝ) (g : HField) : HField := coordField hWin (sm x c) (sa x c) (chi K) g

/-- The word after the change. -/
def ws (K x c : ℝ) (w : Word) : Word := N61_1.wdil c⁻¹ (w.retarget K x)

/-- The word of the chord from the tip to `y`, by way of the far point. -/
def wf (K y e : ℝ) (b : CircleWord) : Word := ws K (px y e b.w) (pc y e b.w) (opb b e).word

/-- The far point lies beyond the half disc and before the tip. -/
structure Far (p : ConeProfile) (y ρ e : ℝ) (b : CircleWord) : Prop where
  wd : Wd p y ρ b
  lo : y + ρ < b.w + e
  hi : e < 2 * π

/-- The path up to `s` is an initial part of the chord to the far point, and this part does not meet the arc from `y` to the far point before its end. -/
def Sees (K y e : ℝ) (b : CircleWord) (r : Radial) (s : ℝ≥0) (g : HField) : Prop :=
  ∃ σ ∈ Icc (0 : ℝ) 1, r.arc s = ((crd K (opb b e).word g).part 0 σ).map (chS (opb b e)) ∧
    ∀ t ∈ Ico 0 σ, (crd K (opb b e).word g).run t ≠ pole ∧ ∀ u : ℝ, (crd K (opb b e).word g).run t = realPt u → u < px y e b.w

/-- Near `y` the field `g` of the half-plane is the field `h` of the disc, with the change of the mean. `d` is an argument of the derivative of the chart. -/
def FldAt (p : ConeProfile) (y ρ e : ℝ) (b : CircleWord) (h : DiskField) (g : HField) : Prop :=
  ∃ d : ℂ → ℝ, ContinuousOn d (points cap) ∧ (∀ z ∈ points cap, ArgOf (d z) (deriv (opb b e).f ((opb b e).inv (ph y ρ z)))) ∧ ∃ c : ℝ,
    pullAdd cap (fun z => (opb b e).inv (ph y ρ z)) (fun _ => 0) g =
      pullAdd cap (ph y ρ) (fun z => p.circular.strength p.K * (ρ * (mu z).re) + p.b * (ρ * (mu z).im) - chi p.K * d z + c) h

/-- **The windows.** -/
def WinStep : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ y ρ : ℚ, 0 < ρ → ρ < 1 →
  ∃ (e : ℕ → ℝ) (Φ : ℕ → CircleWord × DiskField → HField) (V : ℕ → Set CircleWord), (∀ n, Measurable (Φ n)) ∧ (∀ n, MeasurableSet (V n)) ∧
    (∀ n, ∀ b ∈ V n, Far p y ρ (e n) b ∧ (diskK p.K (-p.b) p.C b).map (fun r => Φ n (b, r.2)) ≪ (opb b (e n)).word.field p.K) ∧
    ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (ν : Measure Ω) (F : Ω → X) (G : Ω → DiskPair) (β : X → CircleWord), IsProbabilityMeasure ν → Measurable β →
      Given ν F G (fun z => diskK p.K (-p.b) p.C (β z)) → ∀ᵐ x ∂ν, Wd p y ρ (β (F x)) → ∀ s, Live (G x).1 (β (F x)).w y ρ s →
        ∃ n, β (F x) ∈ V n ∧ Sees p.K y (e n) (β (F x)) (G x).1 s (Φ n (β (F x), (G x).2)) ∧ FldAt p y ρ (e n) (β (F x)) (G x).2 (Φ n (β (F x), (G x).2))

/-- The parts of the chord of `w` which do not meet the half-line from `x` before their end are initial parts of the chord to `x`. -/
def Turns (K : ℝ) (q : (Word × ℝ × ℝ) × HField) : Prop :=
  (crd K q.1.1 q.2).trace ⊆ closure half ∧ (crd K (ws K q.1.2.1 q.1.2.2 q.1.1) (sw K q.1.2.1 q.1.2.2 q.2)).trace ⊆ closure half ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
    (∀ t ∈ Ico 0 σ, (crd K q.1.1 q.2).run t ≠ pole ∧ ∀ u : ℝ, (crd K q.1.1 q.2).run t = realPt u → u < q.1.2.1) →
      ∃ σ' ∈ Icc (0 : ℝ) 1, (crd K q.1.1 q.2).part 0 σ =
        ((crd K (ws K q.1.2.1 q.1.2.2 q.1.1) (sw K q.1.2.1 q.1.2.2 q.2)).part 0 σ').map (targetMap q.1.2.1 ∘ dilation q.1.2.2)

/-- **The change of the target.** -/
def SwStep : Prop := ∀ K : ℝ, 4 < K →
  (∀ (w : Word) (x c : ℝ), w.legal → 0 < x → 0 < c → (ws K x c w).legal → (w.field K).map (sw K x c) = (ws K x c w).field K) ∧
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (a : X → Word × ℝ × ℝ), IsFiniteMeasure μ → Measurable a →
      (∀ᵐ z ∂μ, (a z).1.legal ∧ 0 < (a z).2.1 ∧ 0 < (a z).2.2 ∧ (ws K (a z).2.1 (a z).2.2 (a z).1).legal) →
        ∀ᵐ q ∂(μ.map a ⊗ₘ N40_1Fin.fk K Prod.fst measurable_fst), Turns K q

/-- **The word.** -/
def WordStep : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ y ρ e : ℝ, 0 < ρ → ρ < 1 →
  Measurable (fun b : CircleWord => (opb b e).word) ∧ Measurable (wf p.K y e) ∧
    ∀ b, Far p y ρ e b → (opb b e).word.legal ∧ (wf p.K y e b).legal ∧ Clean p (wf p.K y e b) ρ (tp y b.w)

/-- **The field near `y`.** -/
def FldStep : Prop := ∀ p, Fit p → ∀ y ρ e : ℝ, 0 < ρ → ρ < 1 → ∀ b, Far p y ρ e b → ∀ (h : DiskField) (g : HField), FldAt p y ρ e b h g →
  ∃ c : ℝ, rd (dual p.K) ρ (tp y b.w) (centeredOut (dual p.K) (sw p.K (px y e b.w) (pc y e b.w) g)) = shift (pullAdd cap (ph y ρ) (ad p y ρ 0 0) (-h)) c

end IGBlueprint.Lib.N72_7Fin.Acn
