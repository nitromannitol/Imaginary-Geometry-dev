import IGBlueprint.Lib.N72_8FinWryPar
import IGBlueprint.Lib.N72_8FinWlrCor

/-!
# Node 72.8, `DiskRay`: the parts

The fields of the plane are known modulo `p.r` only. So the way from the plane gives a listed ray of SOME angle `lat p m n / chi` of the sheets: `DiskRayL`. The angle `0` is `PinStep`.

* `LineRay` (plane): a wall line runs along a listed ray of a half-plane field which agrees with the field of a sheet on a small disc.
* `PastChart` (plane): near each point the map from the turns to the plane has inverses which depend on the past only, and the field on the disc is absolutely continuous given the past.
* `SheetAc`, `DflAc`: the laws of the two fields on a disc against the law of a half-plane field.
* `FieldFit` (one field): the field of a sheet in such a chart is `dfl`, with the constant known up to `lat p m n`.
* `WallPic` (one field): the walls of the disk are the images of the wall lines.
* `ChartAc`: `ChartRay` for a chart and a field whose joint law is absolutely continuous against a product.
* `PlaneToDisk`: from the first full turn of the plane ray to `one p 0`, with a coupled field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt)
open IGBlueprint.Lib.N72_3Fin (Fit Root)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr)
open IGBlueprint.Lib.N72_4Fin (one dfl srcP xc)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-! ### The weaker text -/

/-- The constants which the plane does not see. -/
def lat (p : ConeProfile) (m n : ℤ) : ℝ := -m * p.r + n * period (dual p.K)

/-- `WallsRun` with some angle of the sheets in place of `0`. -/
def WallsRunL (p : ConeProfile) (b : Steps) (z : ℕ → ℂ) (h : HField) (W : ℝ≥0 → ℝ) (s : Side) (B : Set ℂ) : Prop :=
  ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) (Lst.bar W) Y Z q V → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ B, (Z s).run t = pt w →
    ∃ m n : ℤ, ∃ i, ∃ τ ∈ Lv (dual p.K) (lat p m n / chi (dual p.K)) b (z i) h,
      Germ (fun r => value ((Z s).run r)) (Xr (dual p.K) (lat p m n / chi (dual p.K)) b (z i) h) t τ

/-- **`DiskRay` with some angle of the sheets.** -/
def DiskRayL : Prop := ∀ p, Fit p → ∀ (s : Side) (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H →
  ∃ b : Steps, b.valid ∧ ∃ P : Measure (DiskPair × HField), IsProbabilityMeasure P ∧ P.map Prod.fst = one p 0 ∧ P.map Prod.snd ≪ b.law ∧
    (∀ᵐ y ∂P, restrictField (win (ball z₀ r)) y.2 = dfl p 0 y.1.2 s (win (ball z₀ r))) ∧
    ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ y ∂P, AllGen y.1.1.W → Tendsto (Lst.bar y.1.1.W).tip atTop (𝓝 0) → WallsRunL p b z y.2 y.1.1.W s (ball z₀ r)

/-- **The angle is `0`.** The heights of the banks in the disk; the content is that of `InnerOpen`. -/
def PinStep : Prop := DiskRayL → DiskRay

/-! ### The plane at the first full turn -/

/-- The seed of the plane ray. -/
def xs (p : ConeProfile) : Seed := (srcP p).exteriorSeed p.K

/-- The field of the plane ray. -/
def yo (p : ConeProfile) (x : WPField (srcP p).r) : WPField (xs p).r := exteriorCoordinate (srcP p) p.K x

/-- The ray of the plane. -/
def ry (p : ConeProfile) (x : WPField (srcP p).r) : PlaneRay := planeVersion (xs p) (yo p x)

/-- **`u` is the pair in the disk at the first full turn `t` of the plane ray of `x`.** The field of `u` is known modulo the period. -/
structure AtTurn (p : ConeProfile) (x : WPField (srcP p).r) (u : DiskPair) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  turn : (ry p x).X t = fullTurn
  first : ∀ s, 0 ≤ s → s < t → (ry p x).X s ≠ fullTurn
  path : u.1 = (ry p x).inward t
  fld : reduceField (xs p).r (restrictField punctured u.2) = (ry p x).rechart (xs p) t (yo p x)
  near : Nr u.1

/-- The map from the turns to the plane. -/
def pl (p : ConeProfile) (x : WPField (srcP p).r) (u : DiskPair) (t : ℝ) (w : ℂ) : ℂ := (xc (ry p x) t (u.1.W 0) w)⁻¹

/-- The line of the wall `s`. Its angle is `s.θ + π`. -/
def wln (p : ConeProfile) (f : PlaneField) (s : Side) : Passage := s.select (wc (srcP p) f) (wa (srcP p) f)

/-! ### Discs of the plane, moved to the half-plane -/

/-- The disc of the half-plane. -/
def uB : Set ℂ := ball (2 * Complex.I) 1

/-- A sheet, a centre, a radius. -/
abbrev Dsc := (Fin 2 × ℤ) × ℂ × ℝ

/-- The disc is in the window of its sheet. -/
def Dsc.ok (j : Dsc) : Prop := 0 < j.2.2 ∧ closedBall j.2.1 j.2.2 ⊆ points (sheetWin j.1.1)

/-- From `uB` to the disc. -/
def Dsc.to (j : Dsc) (z : ℂ) : ℂ := j.2.1 + j.2.2 * (z - 2 * Complex.I)

/-- Back. -/
def Dsc.back (j : Dsc) (y : ℂ) : ℂ := (y - j.2.1) / j.2.2 + 2 * Complex.I

/-- The field of the sheet on the disc, moved to `uB`. -/
def sfl (p : ConeProfile) (j : Dsc) (x : WPField (srcP p).r) : Fld (win uB) :=
  coordField (win uB) j.to (fun _ => 0) (chi (dual p.K)) ((sheetAt j.1.1 j.1.2).field (sheetWin j.1.1) (srcP p) x.rep)

/-! ### The parts in the plane -/

/-- **A wall line runs along a listed ray, at each time**, also where the line meets itself. -/
def LineRay : Prop := ∀ p, Fit p → ∀ (s : Side) (j : Dsc), j.ok → ∀ b : Steps, b.valid → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → WPField (srcP p).r) (G : Ω → HField),
    AEMeasurable x P → AEMeasurable G P → P.map x ≪ wpField (srcP p).r → P.map G ≪ b.law → (∀ᵐ ω ∂P, restrictField (win uB) (G ω) = sfl p j (x ω)) →
    ∀ᵐ ω ∂P, ∀ τ : ℝ, Complex.exp ((wln p (x ω).rep s).pos τ) ∈ ball j.2.1 j.2.2 → ∃ m n : ℤ, ∃ i,
      ∃ σ ∈ Lv (dual p.K) (s.θ + π + lat p m n / chi (dual p.K)) b (z i) (G ω),
        Germ (fun v => j.back (Complex.exp ((wln p (x ω).rep s).pos v))) (Xr (dual p.K) (s.θ + π + lat p m n / chi (dual p.K)) b (z i) (G ω)) τ σ

/-- **Charts from the past.** `ρ` is the past up to the first full turn, `F n (ρ x)` an inverse of `pl` on the disc `J n`. On `E n` the field on the disc is absolutely continuous
given the past. Each point of the ball is in the image of a chart. -/
def PastChart : Prop := ∀ p, Fit p → ∀ (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H →
  ∃ (X : Type) (_ : MeasurableSpace X) (ρ : WPField (srcP p).r → X) (J : ℕ → Dsc) (E : ℕ → Set X) (F : ℕ → X → ℂ → ℂ) (A : ℕ → X → ℂ → ℝ),
    AEMeasurable ρ (wpField (srcP p).r) ∧
    (∀ n, (J n).ok ∧ MeasurableSet (E n) ∧ (∀ w ∈ uB, Measurable fun y => F n y w) ∧
      (∀ y ∈ E n, DifferentiableOn ℂ (F n y) uB ∧ InjOn (F n y) uB ∧ MapsTo (F n y) uB (ball z₀ r) ∧ Lift uB (F n y) (A n y)) ∧
      ((wpField (srcP p).r).restrict (ρ ⁻¹' E n)).map (fun x => (ρ x, sfl p (J n) x)) ≪ ((wpField (srcP p).r).map ρ).prod ((wpField (srcP p).r).map (sfl p (J n)))) ∧
    ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → (∀ n, ρ x ∈ E n → ∀ w ∈ uB, pl p x u t (F n (ρ x) w) = (J n).to w) ∧
      ∀ w ∈ ball z₀ r, ∃ n, ρ x ∈ E n ∧ ∃ w' ∈ uB, F n (ρ x) w' = w

/-- **The field of a sheet on a disc against a half-plane field.** -/
def SheetAc : Prop := ∀ p, Fit p → ∀ j : Dsc, j.ok → ∀ b : Steps, b.valid →
  AEMeasurable (sfl p j) (wpField (srcP p).r) ∧ (wpField (srcP p).r).map (sfl p j) ≪ b.law.map (restrictField (win uB))

/-- **The constant between the two fields**, up to `lat`. For almost every field, no other randomness. -/
def FieldFit : Prop := ∀ p, Fit p → ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → ∀ (s : Side) (j : Dsc), j.ok → ∀ (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → ball z₀ r ⊆ H →
  ∀ (F : ℂ → ℂ) (A : ℂ → ℝ), DifferentiableOn ℂ F uB → InjOn F uB → MapsTo F uB (ball z₀ r) → Lift uB F A → (∀ w ∈ uB, pl p x u t (F w) = j.to w) →
    ∃ m n : ℤ, sfl p j x = coordField (win uB) F A (chi (dual p.K)) (shift (dfl p (u.1.W 0) u.2 s (win (ball z₀ r))) (lat p m n - chi (dual p.K) * (s.θ + π)))

/-- **The walls of the disk are images of the wall lines.** -/
def WallPic : Prop := ∀ p, Fit p → ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) u.1 Y Z q V →
  ∀ σ : Side, ∃ ω : ℝ → ℝ, ContinuousOn ω (Ioo 0 1) ∧ StrictMonoOn ω (Ioo 0 1) ∧
    ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w ∈ H, (Z σ).run v = pt w → pl p x u t w = Complex.exp ((wln p x.rep σ).pos (ω v))

/-- **`ChartRay` when the chart is not independent of the field**: the joint law is absolutely continuous against a product.
The relation of the two fields is only asked at the sample. -/
def ChartAc : Prop := ∀ k, flowing k → ∀ (θ θ₀ : ℝ) (b b₀ : Steps), b.valid → b₀.valid → ∀ z z₀ : ℕ → ℂ, denseList hWin z → denseList hWin z₀ →
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure X) [IsProbabilityMeasure ν] (ρ : Ω → X) (g h : Ω → HField),
    AEMeasurable ρ P → AEMeasurable g P → AEMeasurable h P → P.map (fun ω => (ρ ω, g ω)) ≪ ν.prod b.law → P.map h ≪ b₀.law →
    ∀ (c : ℂ) (r : ℝ) (V : Window) (E : Set X) (F : X → ℂ → ℂ) (A : X → ℂ → ℝ), 0 < r → ball c r ⊆ H → points V ⊆ H → MeasurableSet E →
      (∀ w ∈ ball c r, Measurable fun x => F x w) →
      (∀ x ∈ E, DifferentiableOn ℂ (F x) (ball c r) ∧ InjOn (F x) (ball c r) ∧ MapsTo (F x) (ball c r) (points V) ∧ Lift (ball c r) (F x) (A x)) →
      ∀ᵐ ω ∂P, ρ ω ∈ E → restrictField (win (ball c r)) (g ω) =
          coordField (win (ball c r)) (F (ρ ω)) (A (ρ ω)) (chi k) (shift (h ω) ((θ₀ - θ) * chi k)) → ∀ i, ∀ τ ∈ Lv k θ b (z i) (g ω), Xr k θ b (z i) (g ω) τ ∈ ball c r →
        ∃ j, ∃ σ ∈ Lv k θ₀ b₀ (z₀ j) (h ω), Germ (fun t => F (ρ ω) (Xr k θ b (z i) (g ω) t)) (Xr k θ₀ b₀ (z₀ j) (h ω)) τ σ

/-! ### The two statements in the middle -/

/-- **At the first full turn of the plane ray the walls run along listed rays** of every half-plane field `h` which agrees with `dfl` on the ball. -/
def PlaneMeet : Prop := ∀ p, Fit p → ∀ (s : Side) (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H → ∀ b : Steps, b.valid → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → WPField (srcP p).r) (u : Ω → DiskPair) (t : Ω → ℝ) (h : Ω → HField),
    AEMeasurable x P → AEMeasurable h P → P.map x ≪ wpField (srcP p).r → P.map h ≪ b.law → (∀ᵐ ω ∂P, AtTurn p (x ω) (u ω) (t ω)) →
    (∀ᵐ ω ∂P, ∃ m n : ℤ, restrictField (win (ball z₀ r)) (h ω) = shift (dfl p ((u ω).1.W 0) (u ω).2 s (win (ball z₀ r))) (lat p m n)) →
    ∀ᵐ ω ∂P, WallsRunL p b z (h ω) (u ω).1.W s (ball z₀ r)

/-- **The same in the disk**, for every coupling. -/
def DiskMeet : Prop := ∀ p, Fit p → ∀ (s : Side) (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H → ∀ b : Steps, b.valid → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ (P : Measure (DiskPair × HField)) [IsProbabilityMeasure P], P.map Prod.fst = one p 0 → P.map Prod.snd ≪ b.law →
    (∀ᵐ y ∂P, restrictField (win (ball z₀ r)) y.2 = dfl p 0 y.1.2 s (win (ball z₀ r))) →
    ∀ᵐ y ∂P, AllGen y.1.1.W → Tendsto (Lst.bar y.1.1.W).tip atTop (𝓝 0) → WallsRunL p b z y.2 y.1.1.W s (ball z₀ r)

/-- **From the plane to the disk**, with the coupled field. -/
def PlaneToDisk : Prop := PlaneMeet → DiskMeet

/-- **The field after the collision on a ball against a half-plane field.** -/
def DflAc : Prop := ∀ p, Fit p → ∀ (s : Side) (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H → ∃ b : Steps, b.valid ∧
  AEMeasurable (fun u : DiskPair => dfl p 0 u.2 s (win (ball z₀ r))) (one p 0) ∧
    (one p 0).map (fun u => dfl p 0 u.2 s (win (ball z₀ r))) ≪ b.law.map (restrictField (win (ball z₀ r)))

end IGBlueprint.Lib.N72_8Fin.Dry
