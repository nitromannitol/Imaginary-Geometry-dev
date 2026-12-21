import IGBlueprint.Meetings
import IGBlueprint.Lib.N29_1ArgExp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A continuous homotopy of nonzero symmetric divided differences
from a fixed nonzero complex constant gives the global symmetric
argument lift required of an oriented topological flattening. -/
theorem pairLift_of_ratio_homotopy {f : ℂ→ℂ} {c : ℂ} (hc : c≠0)
    (H : C(unitInterval × {p : ℂ×ℂ // p.1≠p.2},{z : ℂ // z≠0}))
    (h0 : ∀ p,(H (0,p) : ℂ)=c)
    (h1 : ∀ p,(H (1,p) : ℂ)=(f p.1.2-f p.1.1)/(p.1.2-p.1.1))
    (hsym : ∀ t p,(H (t,⟨(p.1.2,p.1.1),Ne.symm p.2⟩) : ℂ)=(H (t,p) : ℂ)) :
    ∃ L : ℂ→ℂ→ℝ,PairLift univ f L := by
  let S := {p : ℂ×ℂ | p.1≠p.2}
  let C : C(S,ℂ) := ⟨fun _ => Complex.log c,continuous_const⟩
  have hC (p : S) : H (0,p)=⟨Complex.exp (C p),Complex.exp_ne_zero _⟩ := by
    apply Subtype.ext
    rw [h0]
    exact (Complex.exp_log hc).symm
  let G := Complex.isCoveringMap_exp.liftHomotopy H C hC
  have hG (t : unitInterval) (p : S) : Complex.exp (G (t,p))=(H (t,p):ℂ) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H C hC) (t,p))
  let sw (p : S) : S := ⟨(p.1.2,p.1.1),Ne.symm p.2⟩
  have hSw : ∀ t p,G (t,sw p)=G (t,p) := by
    have hSwap : (fun q : unitInterval × S => G (q.1,sw q.2)) = G := by
      apply (Complex.isCoveringMap_exp.eq_liftHomotopy_iff (H:=H) (f:=C) (H_0:=hC)
        (fun q => G (q.1,sw q.2))).2
      refine ⟨fun p => G.continuous.comp (continuous_id.prodMk continuous_const),?_,?_⟩
      · funext q
        apply Subtype.ext
        exact (hG q.1 (sw q.2)).trans (hsym q.1 q.2)
      · intro p
        rw [show G (0,sw p)=C (sw p) from Complex.isCoveringMap_exp.liftHomotopy_zero H C hC (sw p)]
        rfl
    intro t p
    exact congrFun hSwap (t,p)
  let L (u v : ℂ) := if h : u≠v then (G (1,⟨(u,v),h⟩)).im else 0
  have hLc : ContinuousOn (Function.uncurry L) S := by
    rw [continuousOn_iff_continuous_restrict]
    have hCont : Continuous (fun p : S => (G (1,p)).im) :=
      Complex.continuous_im.comp (G.continuous.comp (continuous_const.prodMk continuous_id))
    refine hCont.congr ?_
    intro p
    simp [L,p.2]
  refine ⟨L,?_,?_⟩
  · simpa only [S,mem_univ,true_and] using hLc
  · intro u hu v hv hne
    let p : S := ⟨(u,v),hne⟩
    have he := (hG 1 p).trans (h1 p)
    have harg : ArgOf (G (1,p)).im ((f v-f u)/(v-u)) := by
      rw [← he]
      exact N29_1.argOf_exp_im _
    refine ⟨by simpa [L,hne,p] using harg,?_⟩
    have hh := congrArg Complex.im (hSw 1 p)
    simpa [L,hne,hne.symm,p,sw] using hh.symm

end IGBlueprint.Lib.N28_2
