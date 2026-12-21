import IGBlueprint.Lib.N28_2ClosureWord
import IGBlueprint.Lib.N28_2ReturnRecordTests
import IGBlueprint.Lib.N29_2OpeningChoice

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every sufficiently high target gives a unit-radius normalized
closure opening with the same adjacent force and a fixed unforced
anchoring strip. Hence its actual reference measure is the ordered
gate record reference, independent of how small the physical cap is. -/
theorem normalized_closure_opening {a : PlaneRay} {p : Seed} {s : ℝ} {z : ℂ}
    (hlegal : (a.lifted p.ρ s).legal) (hz : 8<z.im)
    (hs : a.X s=0∨a.X s=fullTurn) :
    let x : ℝ := if a.X s=0 then 7/4 else -(7/4)
    let o := PlaneTurn.before (-a.U s) (-a.V s) p.ρ z 1 x
    let e := if a.X s=0 then Side.right else Side.left
    o.valid ∧ o.unforced ∧ o.word=Word.one e.opp 0 p.ρ ∧
      HEq (o.reference p.q) (localReference p.q (Word.one e.opp 0 p.ρ)) := by
  intro x o e
  let i : o.a.Idx := (0:Fin 1)
  have hpivot := (N29_1.opening_pivot_spec (-a.U s) (-a.V s) p.ρ z 1 x (by linarith)).1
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
  have hInv := N29_1.opening_inv_f_real o (by change 0<z.im;linarith) 0
  have hloc : o.location i=0 := by
    change (o.inv (cis (-a.V s))).re=0
    rw [hcis,←hf,hInv.2]
    simp
  have hPole : cis (-a.V s)≠o.poleImage := by rw [hcis,←hf];exact hInv.1
  have hReady : N29_2.openingReady (-a.U s) (-a.V s) p.ρ z 1 x := by
    refine ⟨hPole,?_,?_⟩
    · rw [show o.location (0:Fin 1)=0 from hloc]
      norm_num
    · change (o.a.gap i<o.pivot→x<0)∧(o.pivot<o.a.gap i→0<x)
      rw [hgap]
      rcases hs with h|h
      · rw [h,sub_zero]
        exact ⟨fun hn=>False.elim (hpivot.2.not_gt hn),fun _=>by simp [x,h]⟩
      · have hn : a.X s≠0 := by rw [h];unfold fullTurn;positivity
        rw [h,sub_self]
        exact ⟨fun _=>by simp [x,hn],fun hn=>False.elim (hpivot.1.not_gt hn)⟩
  have hx : |x|∈Ioo (3*(1:ℝ)/2) (2*1) := by
    dsimp [x];split_ifs <;> norm_num
  obtain ⟨hv,hu,_⟩ := N29_2.openingReady_spec hlegal zero_lt_one (by simpa using hz) hx hReady
  have hw := closure_gate_reference_word (a:=a) (p:=p) (s:=s) (R:=1) (x:=x) (by linarith) hs
  exact ⟨hv,hu,hw,return_opening_reference (p:=p) (e:=e) (o:=o) rfl hw⟩

end IGBlueprint.Lib.N28_2
