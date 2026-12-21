import IGBlueprint.Walk

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! The update of IG II Definition 8.3. Retain both walks. A pass
pair is stored as (upward path, downward path), in traversal order.
The final exposed boundary is oriented upward for the central chart. -/

abbrev WalkPair := Curve × Curve
abbrev Walks := WalkPair × WalkPair
abbrev Shields := Curve × Curve
abbrev Update := Curve × Walks × Curve

def shield (x : WalkPair) := x.2.rev

def shields (s : Walks) : Shields := (shield s.1,shield s.2)

def WalkSide (s : Side) (w : Walks) := s.select w.1 w.2

def Middle (c : Curve) := halfChord c ∧ c.Simple ∧ c.openTrace ⊆ half

def IsBetween (L R : Curve) (U : Region) (f : SphereMap) : Prop :=
  StripChart f U L.start L.finish ∧ R.start = L.start ∧ R.finish = L.finish ∧
  bank f .left = L.openTrace ∧ bank f .right = R.openTrace

def betweenChart (L R : Curve) : SphereMap :=
  Classical.epsilon fun f => ∃ U, IsBetween L R U f

def betweenLaw (L R : Curve) (μ : Measure Curve) := inChart (betweenChart L R) μ

def Wall.inSide (u : Wall) (p : Pocket) : Wall :=
  ⟨u.bottom, u.steps.map fun m => (|p.realInv (p.side.sign*m.1)|,m.2)⟩

def upPass (k : ℝ) (s : Side) (u : Wall) (h : HField) : Pass :=
  ⟨k,s,u,h⟩

def bothPasses (k : ℝ) (s : Side) (u : Wall) (h : HField) : WalkPair :=
  let A := upPass k s u h
  (A.arc,A.downArc)

def directWalkLaw (k : ℝ) (s : Side) (u : Wall) : Measure WalkPair :=
  ((passWord k s u).field k).map (bothPasses k s u)

def bufferedWalks (k : ℝ) (s : Side) (u : Wall) (M : Curve) : Measure WalkPair :=
  let p := incident M s.sign
  (directWalkLaw k s (u.inSide p)).map fun ab => (ab.1.map p.chart,ab.2.map p.chart)

def shieldLaw (k : ℝ) (s : Side) (u : Wall) (M : Curve) :=
  (bufferedWalks k s u M).map shield

def SafeWalks (s : Side) (M : Curve) (W : WalkPair) : Prop :=
  halfChord W.1 ∧ halfChord W.2.rev ∧ W.1.Simple ∧ W.2.Simple ∧
  Disjoint (W.1.trace ∪ W.2.trace) M.openTrace ∧
  W.1.trace ⊆ closure (onSphere (incident M s.sign).dom) ∧
  W.2.trace ⊆ closure (onSphere (incident M s.sign).dom)

def Update.old (u : Update) := u.1
def Update.draws (u : Update) := u.2.1
def Update.new (u : Update) := u.2.2

namespace Profile

def isMiddle (p : Profile) (M : Curve) : Prop := halfChord M ∧ M.Simple ∧ p.avoids M

def sideKernel (p : Profile) (k : ℝ) (s : Side) (M : Curve) : Measure WalkPair :=
  if p.required s then bufferedWalks k s (p.wall s) M
  else Measure.dirac (alongRay s,(alongRay s).rev)

def K (p : Profile) (k : ℝ) (M : Curve) : Measure Walks :=
  (p.sideKernel k .left M).prod (p.sideKernel k .right M)

def redrawWeight (p : Profile) (k : ℝ) (s : Side) :=
  if p.required s then avoid k else p.r

def redraw (p : Profile) (k : ℝ) (S : Shields) : Measure Curve :=
  betweenLaw S.1 S.2 (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right))

def stepLaw (p : Profile) (k : ℝ) (μ : Measure Curve) (J : Measure Update) : Prop :=
  IsProbabilityMeasure J ∧ J.map Update.old = μ ∧
  (∀ᵐ x ∂μ, p.isMiddle x) ∧ Given J Update.old Update.draws (p.K k) ∧
  Given J (fun u => (u.old,u.draws)) Update.new (fun xs => p.redraw k (shields xs.2))

/-- Only impose the marginal fixed point. -/
def stationary (p : Profile) (k : ℝ) (μ : Measure Curve) : Prop :=
  ∃ J, p.stepLaw k μ J ∧ J.map Update.new = μ

/-- A separate and stronger assertion about the *input* conditional on
the exposed walks, or conditional on just the pair of shields. -/
def balanced (p : Profile) (k : ℝ) (μ : Measure Curve) : Prop :=
  ∃ J : Measure (Curve × Walks), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
    Given J Prod.fst Prod.snd (p.K k) ∧
    Given J Prod.snd Prod.fst (p.redraw k ∘ shields) ∧
    Given J (shields ∘ Prod.snd) Prod.fst (p.redraw k)

end Profile

end IGBlueprint
