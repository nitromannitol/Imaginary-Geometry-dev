import IGBlueprint.S27Order
import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Genuine original bank in an incident half-disk. The chart need
only have a boundary access. On exit we ask for continuous landing
in that access. The seed is at zero in physical coordinates. -/

structure WallCollar where
  r : ℝ
  f : ℂ → ℂ
  arg : ℂ → ℝ
  turn : ℂ → ℂ → ℝ
  branch : ℂ → ℝ
  value : ℝ

namespace WallCollar

def correction (W : WallCollar) (p : Seed) (z : ℂ) :=
  -p.A * W.branch z - p.b * Real.log ‖W.f z‖ - p.σ*W.arg z

def good (W : WallCollar) (p : Seed) (U : Window) (m : ℂ → ℝ) :=
  bankChart (points U) W.r W.f ∧ Lift (halfDisk W.r) W.f W.arg ∧
  PairLift (halfDisk W.r) W.f W.turn ∧
  (∀ z ∈ halfDisk W.r, Tendsto (W.turn z) (𝓝[≠] z) (𝓝 (W.arg z))) ∧
  ContinuousOn W.branch (halfDisk W.r) ∧
  (∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) ∧
  oddAcross W.r (fun z => m (W.f z) + W.correction p z - W.value)

def inv (W : WallCollar) (w : ℂ) :=
  Classical.epsilon fun z => z ∈ halfDisk W.r ∧ W.f z = w

def arm (W : WallCollar) (U : Window) (p : Seed) (γ : Ray) (j : ℤ) :=
  let a := Passage.fromRay U 0 γ p 0 j
  let v := W.inv ∘ a.pos
  Passage.mk a.I v (fun s t => a.arg s t - W.turn (v s) (v t)) a.offset

def lands (W : WallCollar) (U : Window) (p : Seed) (γ : Ray) (j : ℤ) (x : ℝ) :=
  let a := W.arm U p γ j
  x ∈ Ioo (-W.r) W.r ∧
  (∃ w ∈ frontier (onSphere U), Ray.lands U 0 γ w) ∧
  Tendsto a.pos (late a.I) (𝓝 (x : ℂ)) ∧
  ∀ᶠ t in late a.I, Ray.atPoint U 0 γ t ∈ W.f '' halfDisk W.r ∧
    (deck j (Ray.logPath (around U 0) γ t)).im = W.branch (a.pos t)

/-- A common sector containing a buffered 2-cap. The negative
input for a right landing is the genuine wall. Normalize the
argument change to zero along that input. -/
def sector (W : WallCollar) (U : Window) (p : Seed) (γ : Ray) (j : ℤ)
    (x : ℝ) (e : Side) (S : Sector) (α : ℂ → ℝ) :=
  let a := W.arm U p γ j
  let K := closure (halfDisk S.r)
  2 < S.r ∧ S.withLift α ∧ PairLift K S.f S.turn ∧
  InjOn S.f K ∧ ContinuousOn S.f K ∧ S.f 0 = x ∧
  DifferentiableOn ℂ S.f (halfDisk S.r) ∧
  MapsTo S.f (halfDisk S.r) (halfDisk W.r) ∧
  Disjoint ((W.f ∘ S.f) '' halfDisk S.r) (Ray.rangeAt U 0 γ) ∧
  (∀ y ∈ e.opp.ray, |y| < S.r →
    (S.f y).im = 0 ∧ ‖S.f y‖ < W.r ∧ S.turn 0 y = 0) ∧
  ∃ s ∈ a.I, Ray.fresh U 0 γ s ∧
    S.f '' (Complex.ofReal '' {y ∈ e.ray | |y| < S.r}) = a.pos '' (a.I ∩ Ioi s) ∧
    ∀ t ∈ a.I, s < t → a.pos t ∈ halfDisk W.r ∧ W.f (a.pos t) = Ray.atPoint U 0 γ t

def reflectedField (W : WallCollar) (p : Seed) {U : Window} (d : ℝ)
    (e : Side) (S : Sector) (α : ℂ → ℝ) (h : Fld U) :=
  pullAdd (hCap 2) (W.f ∘ S.f) (fun z => W.correction p (S.f z) -
    p.σ*α z + e.sign * lam p.q - d - W.value) h

end WallCollar

def uniqueLocalGraph (k : ℝ) (w : Word) (ν : Measure (Fld (hCap 2))) :=
  let L := localReference k w
  let valid := fun G : Fld (hCap 2) → Curve =>
    Measurable G ∧ ∀ᵐ x ∂L, G x.2 = x.1
  Equivalent ν (L.map Prod.snd) ∧ ∃ G, valid G ∧ ∀ G', valid G' → G' =ᵐ[ν] G

def WallCollar.landingRule (W : WallCollar) (p : Seed) {U : Window}
    (γ : Ray) (ν : Measure (Fld U)) :=
  ∀ j x, W.lands U p γ j x → ∀ e : Side,
    let a := W.arm U p γ j
    (∃ d, a.wallGap p.q x W.value e d) ∧
    (∃ S α, W.sector U p γ j x e S α) ∧
    ∀ d, a.wallGap p.q x W.value e d →
      let Δ := e.sign*d
      let w := Word.one e.opp 0 (Δ/lam p.q-2)
      Δ ∈ Ioo (-π*p.σ) (2*lam p.q-π*p.σ) ∧
      (Δ ≤ 0 → ¬w.ready) ∧
      (0 < Δ → w.legal ∧ ∀ S α, W.sector U p γ j x e S α →
        uniqueLocalGraph p.q w (ν.map (W.reflectedField p d e S α)))

/-- 27.6. Both incident sectors, with the terminal marked history
held fixed. A zero wall gap already stops this stage. -/
theorem n27_6 (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar)
    (hp : p.good) (hk : p.q < 4) (hu : properData U m) (hw : W.good p U m) :
    Conditional (maximal p U m) Prod.fst Prod.snd (W.landingRule p) := by
  sorry

end IGBlueprint
