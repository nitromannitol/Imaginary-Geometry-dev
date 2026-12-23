import IGBlueprint.Lib.Stm34_5
import IGBlueprint.S36JordanData
import IGBlueprint.Lib.N33_1RepDefs
import IGBlueprint.Lib.N34_5FinAsm

/-!
# Node 36.2: definitions and steps

`Repaired36_2`, `Open35_3` are the statements of 36.2 and 35.3.

The steps live on the space of plane fields with the law `plaw (sd k)`, `k = dual K`. `Two k z L R`: the two rays from `z`. `Fit k L R l`:
`l` is a scaled disk of the future at `z`. `trv k z l h` is the contour in the coordinates of this disk, `fld k z L l h` is minus the
unsigned field of the disk. `Rule K v w g`: the target branch at `v` separates `w` while the closing mark is apart from the tip.

The steps, each a `def … : Prop`.
* Deterministic: `BlockStep`, `GapStep`, `MarkStep`, `RuleStep`, `OrderStep`, `ChordStep`.
* Laws of the disks: `LawStep`, `RadStep`, `FubStep`.
* The graph: `PoleStep`, `TargetStep`, `VisitStep`, `RealizeStep`, `FieldStep`, `ScaleStep`, `PhysStep`, `WideStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

export IGBlueprint (targetBranch FillingGraph physicalFilling intrinsicPlain plainFill)

export IGBlueprint (radialTarget interiorTarget interiorGraph)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin

/-! ### The statements -/

section Rep

/-- **36.2**. -/
def Repaired36_2 : Prop := ∀ K : ℝ, 4 < K →
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K)

/-- **35.3**. -/
def Open35_3 : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.branching K →
    ∀ (U : Region) (x y : Sph) (f : SphereMap), StripChart f U x y →
    FieldGraph K w (graphPath K w) ∧
    (∀ u ∈ H, interiorGraph K w u ∧
      (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
        Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u)))) ∧
    (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
    ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
      ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u)
        ((targetBranch K w v h).map f) ((targetBranch K w u h).map f)

/-- 34.5 -/
def Open34_5 : Prop := IGBlueprint.Lib.Stm.n34_5

end Rep

/-! ### The disks of the future -/

section Disk

/-- The law of the field of the half-plane. -/
abbrev J (K : ℝ) : Measure HField := Word.bare.field K

/-- The two rays from `z`. -/
def Two (k : ℝ) (z : ℂ) (L R : PlaneField → Ray) : Prop := Smp k z (π/2) L ∧ Smp k z (-π/2) R

/-- `l` is a scaled disk of the future. -/
def Fit (k : ℝ) (L R : Ray) (l : Lens) : Prop := l.atWalls k (wls L R) .right ∧ l.scaled

/-- The contour in the coordinates of the disk. -/
def trv (k : ℝ) (z : ℂ) (l : Lens) (h : PlaneField) : Curve := l.traversalOf z ((ctr k h).side z .right)

/-- The unsigned field of the disk. -/
def raw (k : ℝ) (z : ℂ) (L : PlaneField → Ray) (l : Lens) (h : PlaneField) : HField := l.unsigned k z (wallSection k L id h)

/-- The signed field of the disk. -/
def fld (k : ℝ) (z : ℂ) (L : PlaneField → Ray) (l : Lens) (h : PlaneField) : HField := -raw k z L l h

/-- The point `y` of the half-plane is the coordinate of the point `u`. -/
def At (l : Lens) (z u y : ℂ) : Prop := y ∈ H ∧ l.chartAt z (pt y) = pt u

/-- **The contour in each disk is the value of `G` at the field of the disk.** -/
def LensEq (K : ℝ) (G : HGraph) : Prop := ∀ z L R, Two (dual K) z L R → ∀ᵐ h ∂plaw (sd (dual K)),
  ∀ l, Fit (dual K) (L h) (R h) l → trv (dual K) z l h = G (fld (dual K) z L l h)

/-- The clauses of `FillingGraph` for one curve. -/
def Shape (A : Curve) : Prop := A.start = pt 0 ∧ A.finish = pole ∧ A.times pole = {1} ∧
  A.trace = closure half ∧ A.blocks half ∧ A.fillsBefore half pole

/-- The clauses of `FillingGraph` for one curve which hold for each contour. The end point may be visited before the end. -/
def Frame (A : Curve) : Prop := A.start = pt 0 ∧ A.finish = pole ∧ A.trace = closure half ∧ A.blocks half ∧
  (A.times pole = {1} → A.fillsBefore half pole)

/-- `A` is at `v` exactly once. -/
def Once (A : Curve) (v : ℂ) : Prop := ∃! t, t ∈ A.times (pt v)

/-- `A` is at `w` before it is at `v`. -/
def Prior (A : Curve) (w v : ℂ) : Prop := A.firstTime {pt w} < A.firstTime {pt v}

/-- The time at which `ζ` leaves the domain. -/
def swl (r : Radial) (ζ : ℂ) : ℝ≥0 := sInf {t | ζ ∉ r.dom t}

/-- **The order rule**: the branch to `v` separates `w`, and at this time the closing mark is apart from the tip. -/
def Rule (K : ℝ) (v w : ℂ) (g : HField) : Prop := let r := radialTarget K .bare v g
  ∃ ζ ∈ D, diskToHalf v (pt ζ) = pt w ∧ (∃ t, ζ ∉ r.dom t) ∧ r.V 1 (swl r ζ) - r.W (swl r ζ) ∈ Ioo 0 (2*π)

/-- The area of the half-plane. -/
abbrev HA : Measure ℂ := volume.restrict H

/-- The order of almost every pair of points is given by the rule. -/
def Sorted (K : ℝ) (A : Curve) (g : HField) : Prop := ∀ᵐ p ∂HA.prod HA, Prior A p.2 p.1 ↔ Rule K p.1 p.2 g

/-- Almost every point is visited once, and such visits are dense in time. -/
def Sparse (A : Curve) : Prop := (∀ᵐ v ∂HA, Once A v) ∧ unitInterval ⊆ closure {t | ∃ v ∈ H, A.times (pt v) = {t}}

/-- The chain of the contour before the target, from 34.5. -/
structure Chn (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) (e : Inward) (X : PlaneRay) : Prop where
  mark : c.atMark u
  contour : e.fromContour u c
  projects : e.projects X
  strict : 8 ≤ dual k → StrictMonoOn e.A e.I
  ident : ∀ i, c.through (q i) < c.through u → ∀ l, Fit k (L i) (R i) l → u ∈ points (l.window (q i)) →
    e.identifies (e.A (c.through (q i))) (q i) u l

/-- **The chain after the level `s` is the radial path to `y` in the field `g`**, in the coordinates of the disk `l` at `z`. -/
def Match (K : ℝ) (e : Inward) (s : ℝ) (z u y : ℂ) (l : Lens) (g : HField) : Prop := let r := radialTarget K .bare y g
  ∃ c : ℝ, (∀ t : ℝ≥0, r.W t = e.w (s+t) + c ∧ r.V 1 t = e.v (s+t) + c + 2*π) ∧
    ∀ ζ ∈ D, l.chartAt z (diskToHalf y (pt ζ)) = pt (u + localCoord (e.f s) (ζ * cis (-c)))

end Disk

/-! ### Deterministic steps -/

section Det

/-- **The contour in a disk**: its shape, and its visits to the marks. -/
def BlockStep : Prop := ∀ k u q L R c, flowing k → Sites q u → Geo k q L R c → ∀ i l, Fit k (L i) (R i) l →
  let A := l.traversalOf (q i) (c.side (q i) .right)
  Frame A ∧ (k ≤ 2 → A.noHoles) ∧
    (∀ m y, At l (q i) (q m) y → c.through (q i) < c.through (q m) ∧ Once A y ∧ ∀ y', At l (q i) (q m) y' → y' = y) ∧
    (∀ m n y y', At l (q i) (q m) y → At l (q i) (q n) y' → (Prior A y y' ↔ c.through (q m) < c.through (q n))) ∧
    H ⊆ closure {y | ∃ m, At l (q i) (q m) y} ∧
    unitInterval ⊆ closure {t | ∃ m y, At l (q i) (q m) y ∧ t ∈ A.times (pt y)}

/-- **The order of two marks from the chain of one of them.** -/
def GapStep : Prop := ∀ k u q L R c e X, flowing k → Sites q u → Geo k q L R c → Chn k u q L R c e X → ∀ m, q m ≠ u →
  let S := {s | q m - u ∉ points (e.U s)}
  (c.through (q m) < c.through u ↔ S.Nonempty ∧ e.w (sInf S) - e.v (sInf S) ∈ Ioo 0 fullTurn)

/-- **The projection at a mark.** -/
def MarkStep : Prop := ∀ K k u q L R c e X, 4 < K → k = dual K → Sites q u → Geo k q L R c → Chn k u q L R c e X →
  ∀ i l y g, c.through (q i) < c.through u → Fit k (L i) (R i) l → At l (q i) u y →
    Match K e (e.A (c.through (q i))) (q i) u y l g →
      (l.traversalOf (q i) (c.side (q i) .right)).projectsTo half (pt y) (targetBranch K .bare (pt y) g)

/-- **The order rule at a pair of marks.** -/
def RuleStep : Prop := ∀ K k u q L R c e X, 4 < K → k = dual K → Sites q u → Geo k q L R c → Chn k u q L R c e X →
  ∀ i m l y y' g, c.through (q i) < c.through u → Fit k (L i) (R i) l → At l (q i) u y → At l (q i) (q m) y' → q m ≠ u →
    Match K e (e.A (c.through (q i))) (q i) u y l g → (c.through (q m) < c.through u ↔ Rule K y y' g)

/-- **The order of almost every pair of points determines the curve.** -/
def OrderStep : Prop := ∀ A B : Curve, A.trace = closure half → B.trace = closure half → Sparse A → Sparse B →
  (∀ᵐ p ∂HA.prod HA, Prior A p.2 p.1 ↔ Prior B p.2 p.1) → A = B

/-- **A curve without holes is its projection to the end point.** -/
def ChordStep : Prop := ∀ a b : Curve, Shape a → Sparse a → a.noHoles → a.projectsTo half pole b → a = b

end Det

/-! ### The laws of the disks -/

section Law

/-- **The field of a disk has the law of the half-plane field**, and the contour in the disk is read from the chart and the field. -/
def LawStep : Prop := Open34_3 → Open34_4 → ∀ K, 4 < K → ∀ z L R, Two (dual K) z L R →
  (∀ Φ : HField → Prop, (∀ᵐ g ∂J K, Φ g) → ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l → Φ (fld (dual K) z L l h)) ∧
  ∃ w : ℂ, (∃ T : (Window × SphereMap × ℝ) × HField → Curve, Measurable T ∧ ∀ᵐ h ∂plaw (sd (dual K)),
      ∀ l, Fit (dual K) (L h) (R h) l → w - z ∈ l.physical → trv (dual K) z l h = T (l.chartCode, fld (dual K) z L l h)) ∧
    ∀ Φ : Lens → HField → Prop, (∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l → w - z ∈ l.physical →
      Φ l (fld (dual K) z L l h)) → ∃ l, ∀ᵐ g ∂J K, Φ l g

/-- **The chain after a mark is the radial path of the field of the disk.** -/
def RadStep : Prop := Open34_3 → Open34_4 → Open34_5 → ∀ K, 4 < K →
  ∀ (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray), Sites q u → (∀ i, Two (dual K) (q i) (L i) (R i)) →
  ∃ (e : PlaneField → Inward) (X : PlaneField → PlaneRay), ∀ᵐ h ∂plaw (sd (dual K)),
    Chn (dual K) u q (L · h) (R · h) (ctr (dual K) h) (e h) (X h) ∧
    ∀ i l y, (ctr (dual K) h).through (q i) < (ctr (dual K) h).through u → Fit (dual K) (L i h) (R i h) l → At l (q i) u y →
      Match K (e h) ((e h).A ((ctr (dual K) h).through (q i))) (q i) u y l (fld (dual K) (q i) (L i) l h)

/-- The order rule at the marks. -/
def RuleAt (K : ℝ) : Prop := ∀ (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray), Sites q u → (∀ i, Two (dual K) (q i) (L i) (R i)) → ∀ᵐ h ∂plaw (sd (dual K)),
  ∀ i m l y y', Fit (dual K) (L i h) (R i h) l → At l (q i) u y → At l (q i) (q m) y' → q m ≠ u →
    (Prior (trv (dual K) (q i) l h) y' y ↔ Rule K y y' (fld (dual K) (q i) (L i) l h))

/-- **From the marks to almost every pair of points** (theorem of Fubini). `BlockStep` is available. -/
def FubStep : Prop := BlockStep → Open34_3 → Open34_4 → ∀ K, 4 < K → RuleAt K → ∀ z L R, Two (dual K) z L R →
  ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l →
    Sorted K (trv (dual K) z l h) (fld (dual K) z L l h) ∧ Sparse (trv (dual K) z l h)

end Law

/-! ### The graph -/

section Graph

/-- **The end point is visited once**: each branch to a fixed point is separated from the end point at a finite time. -/
def PoleStep : Prop := Open35_3 → ∀ K, 4 < K → ∀ S : Set ℂ, S ⊆ H → S.Countable → H ⊆ closure S → ∀ᵐ g ∂J K, ∀ A : Curve,
  Frame A → Sparse A → (∀ y ∈ S, Once A y ∧ A.projectsTo half (pt y) (targetBranch K .bare (pt y) g)) → A.times pole = {1}

/-- **From the marks to each target.** -/
def TargetStep : Prop := Open35_3 → ∀ K, 4 < K → ∀ G : HGraph, Measurable G → (∀ᵐ g ∂J K, Shape (G g) ∧ Sparse (G g)) →
  ∀ S : Set ℂ, S ⊆ H → S.Countable → H ⊆ closure S →
    (∀ᵐ g ∂J K, ∀ y ∈ S, (G g).projectsTo half (pt y) (targetBranch K .bare (pt y) g) ∧ Once (G g) y) →
      ∀ v ∈ closure half, ∀ᵐ g ∂J K, (G g).projectsTo half v (targetBranch K .bare v g)

/-- **Each fixed point is visited once.** -/
def VisitStep : Prop := BlockStep → Open34_3 → Open34_4 → ∀ K, 4 < K → ∀ G : HGraph, Measurable G → LensEq K G →
  ∀ v ∈ H, ∀ᵐ g ∂J K, Once (G g) v

/-- **The rays from fixed points of the disk join the inherited rays.** -/
def RealizeStep : Prop := BlockStep → Open34_3 → Open34_4 → ∀ K, 4 < K → ∀ G : HGraph, Measurable G → LensEq K G →
  (∀ v ∈ H, ∀ᵐ g ∂J K, Once (G g) v) → ∀ z L R, WholeTrees (dual K) (plaw (sd (dual K))) z id L R → ∀ i q, inHalf q →
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h i) (R h i) l →
      Graft.realizes ⟨dual K, raw (dual K) (z i) (L · i) l h, l.chartAt (z i), z, L h, R h⟩ q
        ((trv (dual K) (z i) l h).visitOrder q)

/-- **The curve determines the field.** -/
def FieldStep : Prop := Open34_3 → Open34_4 → ∀ K, 4 < K → ∀ G : HGraph, Measurable G → LensEq K G → Recovers (J K) G id

/-- **The change of the scale.** -/
def ScaleStep : Prop := ∀ K, 4 < K → ∀ G : HGraph, Measurable G →
  (∀ᵐ g ∂J K, (G g).trace = closure half ∧ Sorted K (G g) g ∧ Sparse (G g)) → ∀ s : ℝ, 0 < s →
    ∀ᵐ g ∂J K, (G (scaleField s g)).map (dilation s) = G g

/-- **The filling of a bounded domain.** -/
def PhysStep : Prop := ∀ K, 4 < K → ∀ G : HGraph, FillingGraph K .bare G → ∀ (U : Window) (x y : Sph) (f : SphereMap),
  Bornology.IsBounded (points U) → StripChart f (onSphere U) x y → physicalFilling K .bare G f U

/-- **The two sides of a wide contour.** -/
def WideStep : Prop := Open34_3 → Open34_4 → ∀ K, 8 ≤ K → LensEq K (graphPath K .bare) → wideBlocks K

end Graph

end IGBlueprint.Lib.N36_2Fin
