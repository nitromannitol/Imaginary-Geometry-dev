import IGBlueprint.S40ProgramsData
import IGBlueprint.PlaneSwitches
import IGBlueprint.Targets
import IGBlueprint.Lib.JointDiskSpec
import IGBlueprint.Lib.N40_2CorDict

/-!
# Node 40.2: the radial path for any choice

`HeldRay.change` reads the radial path from `jointDisk`, one jointly measurable choice in the constant, the word and the field.
`changeF`, `stepF`, `runF` are the same constructions for an arbitrary choice `F` of the radial path; `StrictPlan.run` is the
instance `F a h = jointDisk p.q p.b ((p.C,a),h)`. `Choice p F` is all that the proof uses about the choice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Rep

export IGBlueprint.HeldRay (change step)
export IGBlueprint.StrictPlan (run localGraph)
export IGBlueprint.PlaneDictionary (dense)

/-- The author's statement of node 40.2. -/
def Repaired40_2 : Prop :=
  ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
    (∀ u ∈ C, localGraph u p) ∧ strictGerm p C ∧
    (∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (originRay p u.first h.rep).aligned p (shift h.rep (u.first*p.σ)) ∧
      (run u p h.rep).proper p u.first) ∧
    ∀ q : ℕ → ℚ, Function.Surjective q → ∀ A ⊆ strictAngles,
      dense (PlaneDictionary.rational q) p A

/-! ### An arbitrary choice -/

/-- What the proof uses about a choice of radial paths. -/
structure Choice (p : Seed) (F : CircleWord → DiskField → Radial) : Prop where
  meas : Measurable fun x : CircleWord × DiskField => F x.1 x.2
  ver : ∀ a : CircleWord, a.legal → DiskVersion p.q p.b p.C a (F a)

theorem choice_jointDisk {p : Seed} (hq : 0 < p.q) :
    Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) :=
  ⟨(jointDisk_spec hq).1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),
    (jointDisk_spec hq).2 p.C⟩

theorem choice_diskVersion' {p : Seed} (hq : 0 < p.q) :
    Choice p (RepDisk.diskVersion' p.q p.b p.C) :=
  ⟨RepDisk.measurable_diskVersion'.comp
      ((measurable_const (a := (p.q, p.b, p.C))).prodMk (measurable_id (α := CircleWord × DiskField))),
    fun _ ha => N40_2Cor.version_legal hq ha⟩

variable (F : CircleWord → DiskField → Radial)

/-- `change` for the choice `F`. -/
def changeF (c : HeldRay) (p : Seed) (h : PlaneField) (s θ : ℝ) : HeldRay :=
  let e := c.e
  let a := (c.marks s).turn ((θ-c.angle)*p.σ/lam p.q)
  let b := e.inDisk p s (shift h (θ*p.σ))
  let d := F a b
  let u := fun t : ℝ => (t-s).toNNReal
  let j := c.stages.length+1
  let W := fun t => if t < s then e.U t else -d.W (u t)
  let X := fun t => if t < s then e.X t else d.W (u t) - d.V j (u t)
  let y := fun t => if t < s then e.η t else value (e.inv s (pt (d.tip (u t))))
  ⟨⟨W,X,y⟩, c.stages ++ [(c.angle,s)],
    fun t => if t < s then c.marks t else d.atCut a (u t),θ,false⟩

def stepF (p : Seed) (h : PlaneField) (c : HeldRay) (j : PlaneStop × ℝ) :=
  if c.done then c else
    match j.1 c.stages c.e with
    | none => {c with done := true}
    | some s => changeF F c p h s j.2

def runF (u : StrictPlan) (p : Seed) (h : PlaneField) :=
  u.changes.foldl (stepF F p h) (HeldRay.start p h u.first)

theorem run_eq (u : StrictPlan) (p : Seed) (h : PlaneField) :
    run u p h = runF (fun a h => jointDisk p.q p.b ((p.C,a),h)) u p h := rfl

theorem run'_eq (u : StrictPlan) (p : Seed) (h : PlaneField) :
    N40_2Cor.run' u p h = runF (RepDisk.diskVersion' p.q p.b p.C) u p h := rfl

/-- The rational dictionary. The proof does not look at the choice. -/
theorem rational_dense (p : Seed) {q : ℕ → ℚ} (hq : Function.Surjective q) (A : Set ℝ) :
    dense (PlaneDictionary.rational q) p A := by
  refine ⟨fun θ _ n => N40_2Cor.rational_valid q θ n, ae_of_all _ fun h u _ => ?_⟩
  intro c _ a b hab hs
  obtain ⟨x, hax, hxb⟩ := exists_rat_btwn hab
  obtain ⟨n, rfl⟩ := hq x
  exact ⟨n, (q n : ℝ), ⟨hax, hxb⟩, ite_eq_left fun i hi => (hs i hi).trans_lt hax⟩

end IGBlueprint.Lib.N40_2Rep
