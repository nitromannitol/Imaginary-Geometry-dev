import IGBlueprint.Story

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Two-sided time. The fields used to draw the two sides are included
so that a test on the unexposed pieces has a literal random variable. -/

abbrev StripRow := Curve × HField × HField
abbrev Chain := ℤ → StripRow
abbrev Site := ℤ × ℕ
abbrev Visible := Curve × Shields × Curve

def Profile.run (p : Profile) (k : ℝ) (s : Side) (M : Curve) : SideRun :=
  ⟨k,s,p.wall s,M⟩

def Profile.freshFields (p : Profile) (k : ℝ) (M : Curve) :=
  (p.run k .left M).law.prod (p.run k .right M).law

def StripRow.walks (r : StripRow) (p : Profile) (k : ℝ) : Walks :=
  ((p.run k .left r.1).all r.2.1,(p.run k .right r.1).all r.2.2)

def Chain.old (X : Chain) (j : ℤ) := (X j).1

def Chain.shift (X : Chain) (j : ℤ) : Chain := fun i => X (i+j)

def Chain.past (X : Chain) (j : ℤ) :=
  (X.old j, fun n : ℕ => X (j-1-(n : ℤ)))

def Chain.current (X : Chain) (j : ℤ) := (X j, fun n : ℕ => X (j-1-(n : ℤ)))

def Chain.visible (X : Chain) (p : Profile) (k : ℝ) (j : ℤ) : Visible :=
  (X.old j,shields ((X j).walks p k),X.old (j+1))

def Chain.hidden (X : Chain) (p : Profile) (k : ℝ) (j : ℤ) (e : End) (d : ℝ) : Prop :=
  ∀ s : Side, (p.run k s (X.old j)).simpleEnd e d (s.select (X j).2.1 (X j).2.2)

def StripChain (p : Profile) (k : ℝ) (P : Measure Chain) : Prop :=
  IsProbabilityMeasure P ∧
  ∀ j, P.map (fun X => X.shift j) = P ∧ (∀ᵐ X ∂P, Middle (X.old j)) ∧
    Given P (fun X => X.past j) (fun X => (X j).2) (p.freshFields k ∘ Prod.fst) ∧
    Given P (fun X => X.current j) (fun X => X.old (j+1))
      (fun z => p.redraw k (shields (z.1.walks p k)))

/-- Zoom by subtracting h in the log chart. -/
def moveHeight (h : ℝ) (c : Curve) := c.map (dilation (Real.exp (-h)))

def Visible.map (F : Curve → Curve) (v : Visible) : Visible :=
  (F v.1,(F v.2.1.1,F v.2.1.2),F v.2.2)

def Visible.swap (v : Visible) : Visible := (v.2.2,v.2.1,v.1)

/-- Collapse each of the two exterior components to its own endpoint.
The directed quotient still records every internal visit and the end labels. -/
def clipBand (b : ℝ) (z : Sph) : Sph :=
  if low (-b) z ∨ z ∈ atLevel (-b) then pt 0
  else if high b z ∨ z ∈ atLevel b then pole
  else pt (((level z + b)/(b - level z) : ℝ) * cis (value z).arg)

def Visible.localView (h b : ℝ) (v : Visible) :=
  Visible.map (fun c => (moveHeight h c).map (clipBand b)) v

def subarcIn (K : Set Curve) (b margin : ℝ) (c : Curve) : Prop :=
  ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ c.part u t ∈ K ∧
    (∀ i ∈ Icc 0 u, low (-b-margin) (c.run i)) ∧
    (∀ i ∈ Icc t 1, high (b+margin) (c.run i))

def noReturn (a d : ℝ) (c : Curve) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
    high (a+d) (c.run u) → ¬ low (a-d) (c.run v)

def inBand (b : ℝ) (c : Curve) := inStrip c ∩ {z | |z.re| ≤ b}

def Visible.separated (v : Visible) (b δ : ℝ) : Prop :=
  let m := v.1
  let n := v.2.2
  let l := v.2.1.1
  let r := v.2.1.2
  separation (inBand b l) (inBand b r) δ ∧
    ∀ c ∈ ({m,n} : Set Curve),
      separation (inBand b c) (inBand b l ∪ inBand b r) δ ∧
        ∀ z ∈ inBand b c, δ ≤ z.im ∧ z.im ≤ π-δ

def WallShape (p : Profile) (e : End) (s : Side) (c : Curve) :=
  if e.displacement (p.wall s) = 0 then c.trace ⊆ s.physicalRay
  else Disjoint c.trace s.opp.physicalRay ∧ noRealInterval c s

end IGBlueprint
