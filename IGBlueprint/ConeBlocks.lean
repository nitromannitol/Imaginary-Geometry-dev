import IGBlueprint.S48ClosingData
import IGBlueprint.LowConcat
import IGBlueprint.S46Visits
import IGBlueprint.S49FillData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Interpolation in the same packed log plane as the critical
chords. The prescribed label in an open cell is a logarithm.
Resolve its position before taking any physical projection. -/

def Lens.pairedBlock (l : Lens) (K : ℝ) (p : Seed) (h : PlaneField) :=
  (pairedFill K (l.signedGap p h)).map (l.chart ∘ exchange)

def interpolates (K : ℝ) (p : Seed) (h : PlaneField) (X : Curve) :=
  let d := sectorWalls p h
  sectorFrontiers p d X ∧ tiledLifts p d X ∧ X.trace = packedSector p d ∧
    ∀ l : Lens, l.occupied p d → l.scaled → l.inward X = l.pairedBlock K p h

def lowInterpolation (K : ℝ) (p : Seed) (h : PlaneField) :=
  Classical.epsilon (interpolates K p h)

def cellLift (p : Seed) (h : PlaneField) (z : ℂ) :=
  Classical.epsilon fun j : ℤ => deck j z.log ∈ sectorInterior p (sectorWalls p h)

def lowVisits (K : ℝ) (p : Seed) (z : SeedList) : ConeVisits p (WPField p.r) :=
  ⟨id,fun h => (lowInterpolation K p h.rep).map expPacked,z,
    fun h i => cellLift p h.rep (z i)⟩

def Curve.loses (X : Curve) (q : ℂ) :=
  sInf {t ∈ unitInterval | pt q ∉ X.survivor half pole t}

structure ThinCut where
  K : ℝ
  p : Seed
  h : PlaneField
  u : ℂ

namespace ThinCut

def d (c : ThinCut) := sectorWalls c.p c.h
def l (c : ThinCut) :=
  Classical.epsilon fun L : Lens => L.occupied c.p c.d ∧ L.scaled ∧ c.u ∈ points L.dom
def z (c : ThinCut) := Complex.exp c.u
def C (c : ThinCut) := c.l.chart ∘ exchange
def q (c : ThinCut) := value (InverseOn c.C half (packed c.u))

def X (c : ThinCut) := lowStrip c.K c.p c.h
def Y (c : ThinCut) := lowInterpolation c.K c.p c.h
def chord (c : ThinCut) := (c.l.gapGraph c.K c.p c.h).1
def stop (c : ThinCut) := c.chord.loses c.q
def cut (c : ThinCut) := c.chord.part 0 c.stop
def raw (c : ThinCut) := (c.X.through {c.l.exit}).join (c.cut.map c.C)
def passed (c : ThinCut) := (c.Y.through {packed c.u}).map expPacked
def U (c : ThinCut) := win (pt ⁻¹' zeroComponent c.passed.trace)
def Q (c : ThinCut) := c.l.physical
def V (c : ThinCut) := localCoord (expPacked ∘ c.C) '' (c.cut.halfCut.exterior 1)
def arms (c : ThinCut) := regularArms c.p c.h c.u

def valid (c : ThinCut) :=
  c.l.occupied c.p c.d ∧ c.l.scaled ∧ c.u ∈ points c.l.dom ∧ c.q ∈ H ∧
  c.stop ∈ Ioo 0 1 ∧ pt c.q ∉ c.chord.trace ∧
  c.cut.detachedAt c.q ∧ c.chord.born (c.cut.atPoint c.q) c.stop ∧
  c.raw.Prefix c.X ∧ c.V = c.Q ∩ points c.U ∧
  zeroComponent (c.raw.map expPacked).trace = onSphere c.U ∧
  (Bornology.IsBounded (points c.U) ↔ c.p.r < 2*lam c.p.q) ∧
  let B := c.arms.1.physical.trace ∪ c.arms.2.physical.trace
  frontier c.passed.trace ⊆ B ∧ B ⊆ c.passed.trace ∧
    zeroComponent B = onSphere c.U

end ThinCut

end IGBlueprint
