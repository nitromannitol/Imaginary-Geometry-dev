import IGBlueprint.S30MarkedData
import IGBlueprint.RegularStarts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A single chordal graph in all cap coordinates. The actual
incoming exterior access is read through the reciprocal disk inverse.
Keep a separated force, with its side, in the comparison word. -/

abbrev CapGraph := Word × ℝ × Patch → Curve

def CapVersion (k : ℝ) (G : CapGraph) :=
  Measurable G ∧ ∀ w : Word, w.legal → ∀ R : ℝ, 0 < R →
    ∀ᵐ x ∂paired k w, let U := hCap (2*R)
      G (w,R,⟨U,restrictField U x.2⟩) = x.1.through (outerCircle R)

def capGraph (k : ℝ) := Classical.epsilon (CapVersion k)

namespace PlaneRay

def tipChart (e : PlaneRay) (p : Seed) (s R : ℝ) : Opening :=
  let a := e.lifted p.ρ s
  let v := cis (-e.V s)
  let z := if 1 ≤ ‖v + cis a.w‖ then Complex.I else 1 + Complex.I
  let o : Opening := ⟨a,z,R,0⟩
  {o with x := if fullTurn - e.X s < o.pivot then -7*R/4 else 7*R/4}

def capMap (e : PlaneRay) (p : Seed) (s R : ℝ) :=
  localCoord (e.inv s) ∘ (e.tipChart p s R).f

def capField {U : Window} (e : PlaneRay) (p : Seed) (s R : ℝ) (z : ℂ) (θ : ℝ)
    (h : Fld U) :=
  let o := e.tipChart p s R
  let F := e.capMap p s R
  pullAdd (hCap (2*R)) (fun w => F w + z)
    (fun w => θ*p.σ + o.correction p.q p.b w - e.chartTerm p s (F w)) h

end PlaneRay

variable {n m : ℕ} {Ω : Type} {d : Survey n}

namespace SurveyRun

variable (r : SurveyRun d m Ω)

def others (x : Ω) (i : Fin n) :=
  ⋃ j, ⋃ (_ : (r.s x j).label ≠ i), (r.s x j).seen d.b.U d.z (r.γ x)

def advancing (x : Ω) (i : Fin n) (s : ℝ) :=
  ∀ j, (r.s x j).label = i →
    (r.s x j).atCut = .seed ∨ ∃ t ≤ s, (r.s x j).atCut = .cut t

def unstarted (x : Ω) (i : Fin n) :=
  ∀ j, (r.s x j).label = i → (r.s x j).atCut = .seed

def current (x : Ω) (i : Fin n) (s : ℝ) :=
  r.advancing x i s ∧ ∃ j, (r.s x j).label = i ∧ (r.s x j).atCut = .cut s

def position (x : Ω) (i : Fin n) := Ray.atPoint d.b.U (d.z i) (r.γ x i)

def precontact (x : Ω) (i : Fin n) (s : ℝ) :=
  Ray.live (around d.b.U (d.z i)) (r.γ x i) s ∧ r.advancing x i s ∧
    ∀ v ≤ s, r.advancing x i v → r.position x i v ∉ r.others x i

def resumeCode (x : Ω) := fun (i : Fin n) (q : ℚ) =>
  if r.precontact x i q then some (Ray.front d.b.U (d.z i) (r.γ x i) q) else none

def outgoing (x : Ω) (i : Fin n) (s : ℝ) :=
  let V := around d.b.U (d.z i)
  let γ := (r.γ x i).addIndex (-r.origin x)
  let e := Ray.atClock V γ s
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart d.p s R
    let a := e.capField d.p s R (d.z i) (d.θ i) (r.field x)
    o.valid ∧ o.unforced ∧ o.calibration d.p.q d.p.b d.p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap d.p s R w + d.z i ∈ points (r.complement x)) ∧
    ∃ t > s, r.precontact x i t ∧
      let b := (Ray.atClock V γ t).inward s
      o.time b = (t-s).toNNReal ∧
      o.cut b = capGraph d.p.q (o.word,R,⟨hCap (2*R),a⟩)

def initialGraph (x : Ω) (i : Fin n) :=
  let z := d.z i
  ∀ᶠ j : ℕ in atTop,
    let D : TravelDisk := ⟨z,(1/2 : ℝ)^j⟩
    let g := moveField (around D.collar z) z (d.θ i*d.p.σ) (r.field x)
    let c := D.graph d.p.q z (reduceField (Seed.flow d.p.q 0 0).r g)
    insideCompactly D.outer d.b.U ∧ Disjoint (points D.outer) (r.others x i) ∧
    ∃ t, r.precontact x i t ∧ Ray.front d.b.U z (r.γ x i) t = c.map (translate z)

def resumes [MeasurableSpace Ω] (P : Measure Ω) :=
  CapVersion d.p.q (capGraph d.p.q) ∧
  Recovers P (fun x => (r.R x, (⟨r.complement x, restrictField (r.complement x)
    (r.field x)⟩ : Patch))) r.resumeCode ∧
  ∀ᵐ x ∂P, ∀ i,
    (r.unstarted x i → d.z i ∉ r.others x i → r.initialGraph x i) ∧
    ∀ s, r.precontact x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) → r.outgoing x i s

end SurveyRun

end IGBlueprint
