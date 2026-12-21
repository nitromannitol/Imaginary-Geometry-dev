import IGBlueprint.S36Incident

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 37.1. The origin is the conical source after translation. -/
theorem n37_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hk : flowing p.q)
    (hp : p.good) (hu : properData U m) :
    ∀ᵐ x ∂maximal p U m, Ray.escapes U 0 x.1 := by
  sorry

/-- Both rays are in the same absolute height section. -/
structure ConeSample (p : Seed) (U : Window) (Ω : Type) where
  h : Ω → Fld U
  γ : Ω → Fin 2 → Ray
  θ : Fin 2 → ℝ

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]

namespace ConeSample

variable (d : ConeSample p U Ω)

def valid (P : Measure Ω) (m : ℂ → ℝ) :=
  p.good ∧ flowing p.q ∧ properData U m ∧
    0 ≤ d.θ 0 ∧ d.θ 0 < d.θ 1 ∧ d.θ 1 < p.r/p.σ ∧
    RayFamily (.proper U m) p P (fun _ => 0) d.θ d.h d.γ

def first (x : Ω) := d.γ x 0
def second (x : Ω) := d.γ x 1
def seen (x : Ω) := Ray.geometry U 0 (d.first x)

def past (x : Ω) (c : RayCut) :=
  let a := d.second x
  let i := c.index U a
  (d.first x,(c.sample a).addIndex (-i))

def stop (P : Measure Ω) (S : Ω → RayCut) :=
  AEMeasurable S P ∧ (∀ᵐ x ∂P, (S x).valid U (d.second x)) ∧
  Known P (observed d.first) {x | S x = .seed} ∧
  ∀ t, Known P (observed (fun x => d.past x (.cut t)))
    {x | (S x).byTime U (d.second x) t}

def Z (S : Ω → RayCut) (x : Ω) := (S x,d.past x (S x))

def remains (S : Ω → RayCut) (x : Ω) :=
  win (points U \ (Ray.rangeAt U 0 (d.first x) ∪ (S x).pointsSeen U 0 (d.second x)))

def free (x : Ω) (t : ℝ) :=
  let v := Ray.atPoint U 0 (d.second x)
  Ray.live U (d.second x) t ∧ v t ∉ insert 0 (v '' Iio t ∪ Ray.rangeAt U 0 (d.first x))

def tip (S : Ω → RayCut) (x : Ω) (t : ℝ) (M : Fld U) :=
  let γ := d.second x
  let e := Ray.atClock U γ t
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart p t R
    let C := e.capField p t R 0 (d.θ 1)
    o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    MapsTo (e.capMap p t R) (halfDisk (2*R)) (points (d.remains S x)) ∧
    oddAcross (2*R) (hvalue (C M) - Word.bare.mean p.q) ∧
    ∃ s > t, Ray.live U γ s ∧
      let b := (Ray.atClock U γ s).inward t
      o.time b = (s-t).toNNReal ∧
      o.cut b = capGraph p.q (.bare,R,⟨hCap (2*R),C (d.h x)⟩)

end ConeSample

/-- 37.2. The second bank is recoverable from the stopped
geometry and the real first bank, even with a marked first history
in the stopping rule. -/
theorem n37_2 (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω)
    (hd : d.valid P m) (S : Ω → RayCut) (hs : d.stop P S) :
    Recovers P (d.Z S) (fun x => (S x).sample (d.second x)) ∧
    ∃ M : Ω → Fld U, Recovers P (d.Z S) M ∧
      GreenGiven P (readSigma P (d.Z S)) d.h M (points ∘ d.remains S) ∧
      ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) ∧
        ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x) := by
  sorry

end IGBlueprint
