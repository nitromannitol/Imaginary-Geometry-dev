import IGBlueprint.Lib.N28_2ClosureJump
import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N29_2Opening

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At a circular collision the force remains in the word on its
actual side of the cut. In a genuine finite opening the force
coordinate is zero, with exactly the original weight. -/
theorem closure_opening_word {a : PlaneRay} {p : Seed} {s : ℝ} {z : ℂ} {R x : ℝ}
    (hz : 0<z.im) (hs : a.X s=0∨a.X s=fullTurn) :
    let o := PlaneTurn.before (-a.U s) (-a.V s) p.ρ z R x
    let e := if a.X s=0 then Side.left else Side.right
    o.word=Word.one e 0 p.ρ := by
  intro o e
  let i : o.a.Idx := (0:Fin 1)
  have hgap : o.a.gap i=fullTurn-a.X s := by
    change -(a.U s+a.X s)+2*π*((1:ℤ):ℝ)-(-a.U s)=_
    unfold fullTurn
    push_cast
    ring
  have hcis : cis (-a.V s)=cis (-a.U s) := by
    unfold PlaneRay.V
    rcases hs with h|h
    · rw [h,add_zero]
    · rw [h,show -(a.U s+fullTurn)= -a.U s-2*π by unfold fullTurn;ring]
      exact PlaneTurn.cis_sub_two_pi _
  have hf : o.f 0=cis (-a.U s) := by
    change cis (-a.U s)*star z/z*(0-z)/(0-star z)=_
    have hz0 : z≠0 := fun h=>by simp [h] at hz
    field_simp [hz0,star_ne_zero.2 hz0]
    ring
  have hloc : o.location i=0 := by
    change (o.inv (cis (-a.V s))).re=0
    rw [hcis,←hf,(N29_1.opening_inv_f_real o hz 0).2]
    simp
  have hpivot := (N29_1.opening_pivot_spec (-a.U s) (-a.V s) p.ρ z R x hz).1
  have hlist : List.ofFn (fun j : o.a.Idx=>j)=[i] := by
    change List.ofFn (fun j : Fin 1=>j)=[0]
    simp [List.ofFn_succ]
  have hρ : o.a.ρ i=p.ρ := rfl
  unfold Opening.word
  change Word.mk ((List.ofFn (fun j : o.a.Idx=>j)).reverse.filter _ |>.map _)
    ((List.ofFn (fun j : o.a.Idx=>j)).filter _ |>.map _) = _
  rw [hlist,List.reverse_singleton]
  rcases hs with h|h
  · have hl : o.pivot<o.a.gap i := by rw [hgap,h,sub_zero];exact hpivot.2
    have hr : ¬o.a.gap i<o.pivot := not_lt_of_ge hl.le
    simp [hl,hr,hloc,hρ,e,h,Word.one,Side.select]
  · have hpos : fullTurn≠0 := by unfold fullTurn;positivity
    have hr : o.a.gap i<o.pivot := by rw [hgap,h,sub_self];exact hpivot.1
    have hl : ¬o.pivot<o.a.gap i := not_lt_of_ge hr.le
    simp [hl,hr,hloc,hρ,e,h,hpos,Word.one,Side.select]

/-- The gate-arrival orientation is opposite the charged side of
the reciprocal collision opening, giving exactly the record-window
one-force reference word in 27.4. -/
theorem closure_gate_reference_word {a : PlaneRay} {p : Seed} {s : ℝ} {z : ℂ} {R x : ℝ}
    (hz : 0<z.im) (hs : a.X s=0∨a.X s=fullTurn) :
    let o := PlaneTurn.before (-a.U s) (-a.V s) p.ρ z R x
    let e := if a.X s=0 then Side.right else Side.left
    o.word=Word.one e.opp 0 p.ρ := by
  intro o e
  have h := closure_opening_word (a:=a) (p:=p) (s:=s) (R:=R) (x:=x) hz hs
  by_cases he : a.X s=0
  · simpa [o,e,he,Side.opp] using h
  · simpa [o,e,he,Side.opp] using h

end IGBlueprint.Lib.N28_2
