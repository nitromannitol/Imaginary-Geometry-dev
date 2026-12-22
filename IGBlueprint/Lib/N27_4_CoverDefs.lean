import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N27_4CapBoundary
import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4_TurnRead
import IGBlueprint.Lib.N27_4_TurnLock
import IGBlueprint.Lib.N27_4_CalShift
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_4_ClearNull
import IGBlueprint.Lib.N27_4_RefSample
import IGBlueprint.Lib.N27_4RefData
import QuantumZipper.Proofs.Loewner.CaraRZ
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import QuantumZipper.Proofs.Complex.KoebeCovering
import QuantumZipper.Proofs.Complex.KoebeDistortion
import SmallGammaGeodesics.CC.Pullback

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4HeldCut
open IGBlueprint.N27_4LandingBank IGBlueprint.N27_4CapBoundary
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)
local notation "ZH" => QuantumZipper.H
open QuantumZipper.CA.Koebe

def capRatio : ℝ :=
  min (1 / 2) ((koebeCovConst / 64) / ((1 / 2 : ℝ) ^ (-koebeDistExp)))

structure CapInverse (J G : ℂ → ℂ) (ε : ℝ) (q : ℚ) : Prop where
  diff : DifferentiableOn ℂ G (ball 0 4)
  into : MapsTo G (ball 0 4) (ball 0 ε)
  eq : ∀ z ∈ ball (0 : ℂ) 4, J (G z) = (q : ℂ)*z + J 0
  upper : MapsTo G (halfDisk 4) H
  real : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0
  inj : InjOn G (ball 0 4)

open QuantumZipper.RS (shiftDrive)
structure CoverParam {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (e : Side) (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) : Prop where
  pre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)
  cont : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2))
  inj : InjOn (localRec_Fext Ψ j w) (closure (halfDisk 2))
  first : localRec_Fext Ψ j w 0 = value ((Ψ w).1.run (localRec_sRec Ψ j w))
  second : localRec_Fext Ψ j w 0 = value ((Ψ w).2.run (localRec_tRec Ψ j w))
  front : ∃ x : ℝ → ℝ, Tendsto x (𝓝[>] (localRec_sRec Ψ j w)) (𝓝 0) ∧
    ∀ᶠ u in 𝓝[>] (localRec_sRec Ψ j w),
      x u ∈ e.opp.ray ∧ localRec_Fext Ψ j w (x u) = value ((Ψ w).1.run u)
  back : ∃ y : ℝ → ℝ, Tendsto y (𝓝[<] (localRec_tRec Ψ j w)) (𝓝 0) ∧
    ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      y v ∈ e.ray ∧ localRec_Fext Ψ j w (y v) = value ((Ψ w).2.run v)

def diskCode {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ} (j : LocalRecSpec p) :=
  rotMobiusDiskToH j.D (pythUnit j.u)

def diskBack {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ} (j : LocalRecSpec p) :=
  rotMobiusHToDisk j.D (pythUnit j.u)

structure DiskReading {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) {Q : Stage} {P f : ℂ → ℂ} {S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    (h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁)
    (K' : Set ℂ) (U : ℂ → ℂ) (ε : ℝ) : Prop where
  pre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)
  pos : 0 < ε
  compact : IsCompact K'
  small : K' ⊆ j.D.ball
  maps : MapsTo U (shoreDisk (2*ε)) K'
  cont : ContinuousOn U (shoreDisk (2*ε))
  diff : DifferentiableOn ℂ U (halfDisk (2*ε))
  eq : ∀ z ∈ shoreDisk (2*ε), f (U z) = h.shore z
  tip : U 0 = value ((Ψ w).2.run (localRec_tRec Ψ j w))
  live : MapsTo (diskCode j ∘ U) (halfDisk (2*ε)) (H \ fillH (localRec_Kpre Ψ j w))
  bank : ∀ z ∈ H \ fillH (localRec_Kpre Ψ j w), ∀ x : ℝ, f (diskBack j z) ≠ h.shore x

def scaleSpec {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (j : LocalRecSpec p) (q : ℚ) (hq : 0 < (q : ℝ)) : LocalRecSpec p :=
  {j with q_scale := q, hq_scale := hq}

structure CoverPacket {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (e : Side) (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin)
    (s t : ℝ) : Prop where
  param : CoverParam e Ψ j w
  sr : 0 < localRec_sRec Ψ j w ∧ localRec_sRec Ψ j w ≤ s
  tr : (j.q_inc : ℝ) < localRec_tRec Ψ j w ∧ localRec_tRec Ψ j w ≤ t
  first : ∃ d ∈ Ioo s 1, ∀ v ∈ Icc (localRec_sRec Ψ j w) d,
    dist (value ((Ψ w).1.run v)) j.D.center < (j.D.rad : ℝ)
  tail : ∃ m : ℕ, ∀ i : ℕ, denseHPt i ∈ halfDisk 4 → ∀ q : ℚ,
    localRec_uEx Ψ j w ≤ (q : ℝ) → (q : ℝ) ≤ 1 →
      1 / ((m : ℝ) + 1) < dist (localRec_F Ψ j w (denseHPt i)) (value ((Ψ w).1.run q))
  second : ∃ d ∈ Ioo t 1, ∀ v ∈ Icc (localRec_tRec Ψ j w) d,
    dist (value ((Ψ w).2.run v)) j.D.center < (j.D.rad : ℝ) ∧
    ‖localRec_invExt Ψ j w (value ((Ψ w).2.run v))‖ ≤ 1/2
  near : dist (value ((Ψ w).2.run (localRec_tRec Ψ j w))) j.D.center < (j.D.rad : ℝ) * 3 / 4
  poleGap : ∀ v ∈ Icc (0 : ℝ) 1, (j.D.δ : ℝ) < dist (value ((Ψ w).1.run v)) (rotPole j.D (pythUnit j.u)) ∧
    (v ≤ t → (j.D.δ : ℝ) < dist (value ((Ψ w).2.run v)) (rotPole j.D (pythUnit j.u)))
  small : MapsTo (localRec_F Ψ j w) (halfDisk 4) (ball j.D.center ((j.D.rad : ℝ) * 7 / 8))
  outside : (j.D.rad : ℝ) < dist (value ((Ψ w).1.run 1)) j.D.center ∧
    (j.D.rad : ℝ) < dist (value ((Ψ w).2.run 1)) j.D.center ∧
    (j.D.rad : ℝ) < dist (value ((Ψ w).2.run 0)) j.D.center
  target : value ((Ψ w).1.run s) ∈ localRec_Fext Ψ j w '' (Complex.ofReal '' Ioo (-1) 1)

def addCalibration {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (j : LocalRecSpec p) (n : ℤ) : LocalRecSpec p := { j with n_cal := j.n_cal + n }

def repole {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (j : LocalRecSpec p) (u : PythDir) (q : ℚ)
    (hv : ({j.D with δ := q} : SepDisk).valid) : LocalRecSpec p :=
  {j with D := {j.D with δ := q}, u := u, hDv := hv, hD_sub := j.hD_sub}

/-- Strengthen to every interior contact in the observation window. -/
def uncovered {δ : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ)
    (Ψ : Fld p.obsWin → Curve × Curve) (E : Set HField) (f₀ : HField → ℂ → ℂ)
    (a₀ : HField → ℂ → ℝ) : Set HField :=
  {h | h ∈ E ∧
    let w := refVisible k e g p f₀ a₀ h
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, a.pos s = b.pos t ∧
      a.pos s ∈ points p.obsWin ∧
      ¬ ∃ j, h ∈ clearEvent k e g p Ψ f₀ a₀ j ∧ (localRec_Robs Ψ j w).covers a b s t}

end IGBlueprint.Lib.N27_4
