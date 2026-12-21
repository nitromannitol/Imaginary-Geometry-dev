import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N24_1Assembly

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Shrinking transverse averages. The n-th test only needs to be
supported in the cap for all sufficiently large n. -/
def smoothReal (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

def bumpIn (A : Set ℝ) :=
  Classical.epsilon fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ A ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

def bankTest (U : Window) (ψ : ℝ → ℝ) (n : ℕ) :=
  let d := (2 : ℝ)^n
  asTest U (fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d*z.im))

namespace Opening

def interval (o : Opening) :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
    ∀ y ∈ Icc (o.x-d) (o.x+d), |y| ∈ Ioo (3*o.R/2) (2*o.R) ∧ y ∉ o.word.marks
  Ioo (o.x-δ) (o.x+δ)

def reads (o : Opening) (q : ℝ) (h : Fld (hCap (2*o.R))) :=
  Tendsto (fun n => h (bankTest _ (bumpIn o.interval) n)) atTop (𝓝 (o.word.heights q o.x))

def quotient (o : Opening) (p : Seed) (h : ModField punctured p.r) :=
  h.inChart (hCap (2*o.R)) o.f (o.correction p.q p.b)

def anchored (o : Opening) (p : Seed) (h : ModField punctured p.r) :=
  Classical.epsilon fun k => reduceField p.r k = o.quotient p h ∧ o.reads p.q k

def planeGraph (o : Opening) (p : Seed) (J : Measure (Radial × ModField punctured p.r)) :=
  o.calibration p.q p.b p.C = 0 ∧
  (∀ᵐ x ∂J, ‖o.inv (x.1.tip (o.time x.1))‖ = o.R ∧
    ∃! k, reduceField p.r k = o.quotient p x.2 ∧ o.reads p.q k) ∧
  o.Law p.q (J.map fun x => (o.cut x.1,o.anchored p x.2))

end Opening

def PlaneWindows (p : Seed) :=
  ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
    Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
      (fun z J => ∀ o : Opening, o.a = z.2.2 → o.valid → o.unforced → o.planeGraph p J)

/-- 24.1. The graph reads the actual 2R cap. The disk equation
subtracts the difference with the chordal calibration on the anchor. -/
theorem n24_1 :
    (∀ p : Seed, p.good → PlaneWindows p) ∧
    ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      o.graph q b C (diskK q b C o.a) ∧
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J := by
  have hGraph : ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J :=
    fun _ _ _ _ hq hv _ hDS => Lib.N24_1.diskGraph_of_diskSurvival hq hv hDS
  have hψv := Classical.epsilon_spec
    (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (1 / 2 : ℝ) 1 ∧
      (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    (Lib.N24_1.exists_smooth_bump_in_Ioo (by norm_num : (1 / 2 : ℝ) < 1))
  have hψh : ∀ o : Opening, o.valid → ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpIn o.interval) ∧
      HasCompactSupport (bumpIn o.interval) ∧ tsupport (bumpIn o.interval) ⊆ Ioo (o.x - δ) (o.x + δ) ∧
      (∀ x, 0 ≤ bumpIn o.interval x) ∧ (∫ x, bumpIn o.interval x) = 1 := by
    intro o hv
    let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks
    have hδ : 0 < δ ∧ ∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks :=
      Classical.epsilon_spec (Lib.N24_1.exists_opening_halfWidth hv)
    have hbm := Classical.epsilon_spec
      (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧ tsupport f ⊆ o.interval ∧
        (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
      (Lib.N24_1.exists_smooth_bump_in_Ioo (by linarith [hδ.1] : o.x - δ < o.x + δ))
    exact ⟨δ, hδ.1, hδ.2, hbm⟩
  refine ⟨fun p hp => Lib.N24_1.planeWindows_of_diskGraph_param hGraph hp
      (fun o => bumpIn o.interval) (bumpIn (Ioo (1 / 2) 1))
      (fun o n => bankTest (hCap (2 * o.R)) (bumpIn o.interval) n)
      (fun _ _ => rfl) hψv hψh,
    fun q b C o hq hv => ⟨hGraph q b C o hq hv (diskK q b C o.a)
      (Lib.N24_1.diskSurvival_of_diskKernels hq (Classical.epsilon_spec (n21_1 q b C hq).2) hv.1),
      hGraph q b C o hq hv⟩⟩

/-- 24.2. Both the driven trace and the full coupled law are identified. -/
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  sorry

end IGBlueprint
