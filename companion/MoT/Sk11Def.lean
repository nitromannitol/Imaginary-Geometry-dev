import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.Anc_11_4Def
import MoT.Anc3Def
import MoT.S11JDef

/-!
# Words for the of Sections 10 and 11 (text §10, §11, §14)

The words of the numbered statements (`Anc11Def`, `Anc11Slit`: zooms, gauges, `SlitSample`, `slitMap`, `fieldS` = `H`, `fieldJ` = `J`) are used
unchanged. New here:
* `lawS`: the law of `H` in `eq:prezip`;
* `SlitGeom`, `SlitLen`: what is known almost surely about the slit and about the lengths of `H` and `J`;
* `offBump`: the plane without the ball of the bump in the proof of 11.3; `rooted`: the field seen from a point chosen by length;
* `slitTime`, `zoomEta`, `zoomLeft`, `zoomRight`: the slit in the zoom at `0`, and its two charts (text: `F_N`, `G_N`);
* `beadLaw`, `PiecesOf`, `pieceField`, `PieceMatch`, `FirstCut`: 11.6 for one bead, before it is written in chains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc

/-! ## The law of `H` -/

/-- The law of `Ĝ + (2/γ) log|z| - α log|z+1|`, `Ĝ` the free field on `ℍ` pinned at the density `σ` (`eq:prezip`). -/
def lawS (γ w : ℝ) (σ : Test hWin) : Measure HField :=
  (gaussField hWin (S03F1.pinT S03F1.kerH σ)).map fun G => G + regular hWin (meanS γ w)

/-- `ℝ` without the two accesses `-1`, `0` of the logarithms of `H`. -/
abbrev offTwo : Set ℝ := {-1, 0}ᶜ

/-! ## The slit -/

/-- The chord of a stage as a function on the real line (constant before time zero), as Section 11.J wants it. -/
def etaLine (a : Stage) (t : ℝ) : ℂ := a.η t.toNNReal

/-- **The geometry of the slit** `η[0,T]`, `T = lastVisit a`, and of the map `f = slitMap a : ℍ → ℍ ∖ η[0,T]`; `y` is the second access of
its root. -/
structure SlitGeom (a : Stage) (y : ℝ) : Prop where
  /-- the whole chord is simple, goes from `0` to `∞` and does not touch the real line after its start -/
  chord : QuantumZipper.IsSimpleChord (etaLine a)
  pos : 0 < lastVisit a
  diff : DifferentiableOn ℂ (slitMap a) H
  bij : BijOn (slitMap a) H (H \ etaLine a '' Icc 0 (lastVisit a))
  infty : Tendsto (slitMap a) (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ)
  /-- boundary values at all real points -/
  lim : ∀ x : ℝ, Tendsto (slitMap a) (𝓝[H] (x : ℂ)) (𝓝 (bdry (slitMap a) x))
  y_pos : 0 < y
  /-- `[-1,0]` runs along the slit from the root to the tip, `[0,y]` back to the root -/
  left : ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (-1) 0) ∧ StrictMonoOn τ (Icc (-1) 0) ∧ τ (-1) = 0 ∧ τ 0 = lastVisit a ∧
    ∀ x ∈ Icc (-1 : ℝ) 0, bdry (slitMap a) x = etaLine a (τ x)
  right : ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 y) ∧ StrictAntiOn τ (Icc 0 y) ∧ τ 0 = lastVisit a ∧ τ y = 0 ∧
    ∀ x ∈ Icc (0 : ℝ) y, bdry (slitMap a) x = etaLine a (τ x)
  /-- the outer rays go increasingly onto the two real rays -/
  outerL : ∃ g : ℝ → ℝ, StrictMonoOn g (Iio (-1)) ∧ g '' Iio (-1) = Iio 0 ∧ ∀ x < -1, bdry (slitMap a) x = (g x : ℂ)
  outerR : ∃ g : ℝ → ℝ, StrictMonoOn g (Ioi y) ∧ g '' Ioi y = Ioi 0 ∧ ∀ x > y, bdry (slitMap a) x = (g x : ℂ)

/-- **The lengths of `H` and `J`.** The rule of 3.1 for `H` off its two logarithms and for `J` off `0`, for all charts and all continuous
additions at once; no interval of finite size has infinite length, also through the logarithms. -/
structure SlitLen (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) : Prop where
  limH : QuantumZipper.IsVagueLimitOnR offTwo (lenSeq γ (fieldS γ w σ a G)) (qLenOn γ offTwo (fieldS γ w σ a G))
  diffH : diffuseSupport offTwo (qLenOn γ offTwo (fieldS γ w σ a G))
  ruleH : EdgeRule γ hWin offTwo (fieldS γ w σ a G)
  finH : ∀ x x' : ℝ, qLenOn γ offTwo (fieldS γ w σ a G) (Icc x x') < ⊤
  limJ : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (fieldJ γ w σ a G)) (qLen γ (fieldJ γ w σ a G))
  diffJ : diffuseSupport {0}ᶜ (qLen γ (fieldJ γ w σ a G))
  ruleJ : EdgeRule γ hWin {0}ᶜ (fieldJ γ w σ a G)
  finJ : ∀ x x' : ℝ, qLen γ (fieldJ γ w σ a G) (Icc x x') < ⊤

/-- The forward driver up to the last visit, constant after it, and the time of the last visit. -/
def stoppedDrive (a : Stage) : (ℝ≥0 → ℝ) × ℝ≥0 := (fun v => a.W (min v (lastVisit a)), lastVisit a)

/-! ## The zoom at the second access (11.3) -/

/-- `ℍ` without the closed disk of radius `1/10` about `-1/2`, in which the bump of the text lives. -/
def offBump : Window := win (H \ Metric.closedBall (-1 / 2 : ℂ) (1 / 10))

/-- The field `h` of law `lawS`, seen from a point `u` chosen by its length (Campbell, `eq:camp` with `λ = γ/2`): `h` plus `γ/2` times its
covariance with `u`, that is `-γ log|z-u|` plus a function which is smooth near `u` and near `-1`. -/
def rooted (γ : ℝ) (σ : Test hWin) (u : ℝ) (h : HField) : HField :=
  h + regular hWin fun z => γ / 2 * S03F1.pinT S03F1.kerH σ z (u : ℂ)

/-! ## The slit in the zoom (11.6) -/

/-- The zoomed chord `η/ε₀` in its own capacity time. -/
def zoomEta (a : Stage) (ε : ℝ) (t : ℝ) : ℂ := etaLine a (ε ^ 2 * t) / ε

/-- The scales at `-1` (gauge: the ray on its left) and at `y` (gauge: the ray on its right). -/
def scaleL (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) : ℝ :=
  zoomScale γ (.len .left) 1 b (atRoot γ (-1) (fieldS γ w σ a G))
def scaleR (γ w : ℝ) (σ : Test hWin) (y : ℝ) (a : Stage) (G : HField) (b : ℝ) : ℝ :=
  zoomScale γ (.len .right) y b (atRoot γ y (fieldS γ w σ a G))

/-- The three zoomed fields of the text: `h_L`, `h_R`, `h_0`. -/
def zoomL (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) : HField :=
  zoom γ (.len .left) 1 b (atRoot γ (-1) (fieldS γ w σ a G))
def zoomR (γ w : ℝ) (σ : Test hWin) (y : ℝ) (a : Stage) (G : HField) (b : ℝ) : HField :=
  zoom γ (.len .right) y b (atRoot γ y (fieldS γ w σ a G))
def zoomJ (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) : HField :=
  zoom γ (.len .left) 1 b (fieldJ γ w σ a G)

/-- The text's `F_N(z) = f(x + ε_L z)/ε₀`, with `x = -1`, and `G_N(z) = f(y + ε_R z)/ε₀`. -/
def mapL (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) (z : ℂ) : ℂ :=
  slitMap a (-1 + scaleL γ w σ a G b * z) / scaleJ γ w σ a G b
def mapR (γ w : ℝ) (σ : Test hWin) (y : ℝ) (a : Stage) (G : HField) (b : ℝ) (z : ℂ) : ℂ :=
  slitMap a (y + scaleR γ w σ y a G b * z) / scaleJ γ w σ a G b

/-- **The exact identities at a finite height** (text `eq:3fields`, `eq:outer`, `eq:shared`). `F_N`, `G_N` are the two slit charts of 11.J for
the zoomed chord at its time `T/ε₀²`; the left one is normalized by `-1 ↦ -1`, the right one by `1 ↦ p`, where `p` is the point at length
one on the positive ray of the zoomed `J`; the zooms at `-1` and `y` are the pullbacks of the zoom of `J`; equal lengths from
the tip side: the points at the distances `x` on the right of `-1` and `x'` on the left of `y` lie over the same point of the slit exactly when
they are at the same length from the root. The lengths are read between the root and the next logarithm. -/
structure ZoomExact (γ w : ℝ) (σ : Test hWin) (y : ℝ) (a : Stage) (G : HField) (b p : ℝ) : Prop where
  scale0 : 0 < scaleJ γ w σ a G b
  scale1 : 0 < scaleL γ w σ a G b
  scale2 : 0 < scaleR γ w σ y a G b
  p_pos : 0 < p
  p_len : qLen γ (zoomJ γ w σ a G b) (Ioc 0 p) = 1
  chartL : S11J.SlitChart (zoomEta a (scaleJ γ w σ a G b)) (lastVisit a / scaleJ γ w σ a G b ^ 2) .left 1 (mapL γ w σ a G b)
  chartR : S11J.SlitChart (zoomEta a (scaleJ γ w σ a G b)) (lastVisit a / scaleJ γ w σ a G b ^ 2) .right p (mapR γ w σ y a G b)
  fieldL : zoomL γ w σ a G b = chg γ hWin (mapL γ w σ a G b) (zoomJ γ w σ a G b)
  fieldR : zoomR γ w σ y a G b = chg γ hWin (mapR γ w σ y a G b) (zoomJ γ w σ a G b)
  seam : ∀ x ∈ Ioo 0 (scaleL γ w σ a G b)⁻¹, ∀ x' ∈ Ioo 0 (y / scaleR γ w σ y a G b),
    (bdry (mapL γ w σ a G b) x = bdry (mapR γ w σ y a G b) (-x') ↔
      qLenOn γ (Ioo 0 (scaleL γ w σ a G b)⁻¹) (zoomL γ w σ a G b) (Ioc 0 x) =
        qLenOn γ (Ioo (-(y / scaleR γ w σ y a G b)) 0) (zoomR γ w σ y a G b) (Ico (-x') 0))

/-! ## 11.6 for one bead -/

/-- The law of the thick wedge as a law on marked disks. -/
def beadLaw (γ W : ℝ) : Measure (Bead γ) := (thickField γ W).map (Bead.of γ)

/-- `q .left`, `q .right` are pieces of `ℍ ∖ c` on the left and on the right of the chord `c`. -/
def PiecesOf (c : Curve) (q : Side → Piece) : Prop := ∀ s, IsPiece half (walls (sideOf s) fun _ => c) (q s)

/-- The field in the chart of a piece. -/
def pieceField (γ : ℝ) (h : HField) (p : Piece) : HField := chg γ hWin (localCoord p.F) h

/-- The lengths of the two pieces along the chord: equal, finite on initial parts, diffuse with full support. (The clauses of "the cut matches" on
the outer rays, on the contacts and on the area hold for every independent chord: `S13O.n13_O`.) -/
structure PieceMatch (γ : ℝ) (h : HField) (q : Side → Piece) : Prop where
  seam : ∀ x > 0, ∀ x' > 0, ((q .left).u .right x = (q .right).u .left x' ↔
    bankLen γ (pieceField γ h (q .left)) .right (Ioc 0 x) = bankLen γ (pieceField γ h (q .right)) .left (Ioc 0 x'))
  finL : ∀ x : ℝ, bankLen γ (pieceField γ h (q .left)) .right (Ioc 0 x) < ⊤
  finR : ∀ x : ℝ, bankLen γ (pieceField γ h (q .right)) .left (Ioc 0 x) < ⊤
  diffuseL : diffuseSupport (Ioi 0) (bankLen γ (pieceField γ h (q .left)) .right)
  diffuseR : diffuseSupport (Ioi 0) (bankLen γ (pieceField γ h (q .right)) .left)

/-- The wedge of weight `a + b` in its first-hit chart with an independent `SLE_k(a-2; b-2)`. -/
def cutLaw (γ a b : ℝ) : Measure (HField × Curve) := (thickField γ (a + b)).prod (adjLaw (γ ^ 2) (a - 2) (b - 2))

/-- **11.6 for one bead**: the two pieces, whatever charts are taken, are independent wedges of weights `a` and `b`, and their lengths match. -/
structure FirstCut (γ a b : ℝ) : Prop where
  law : ∃ Φ : HField × Curve → Bead γ × Bead γ, HasLawOn (cutLaw γ a b) Φ ((beadLaw γ a).prod (beadLaw γ b)) ∧
    ∀ᵐ p ∂cutLaw γ a b, ∀ q, PiecesOf p.2 q → Φ p = (Bead.of γ (pieceField γ p.1 (q .left)), Bead.of γ (pieceField γ p.1 (q .right)))
  rules : ∀ᵐ p ∂cutLaw γ a b, ∀ q, PiecesOf p.2 q → PieceMatch γ p.1 q

end MoT.Sk11
