import IGBlueprint.Lib.N28_2ActualClosureSigned
import IGBlueprint.Lib.N28_2ActualLocalArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- The signed closure theorem uses the literal frozen maximal ray
logPath, its normalized logSecants and its two actual projected
Passage.fromRay deck indices. The compact exit containing the
closed loop determines all of these prefix reads. -/
theorem actual_ray_closure_signed {V : Window} {γ : Ray} {p : Seed} {θ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s≤Ray.endTime (around V 0) γ N) (hc : (γ N).closes u s)
    (hEarly : let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))))
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s)
    {F : Flattening} (hF : F.straight (Passage.fromRay V 0 γ p θ i) u)
    (hIn : let e := if (γ N).X s=0 then Side.left else Side.right
      ∀ᶠ w in 𝓝[<] s,0<F.height e.opp (Passage.fromRay V 0 γ p θ m) w) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  let U := around V 0
  let I := {t|Ray.live U γ t}
  let ell := Ray.logPath U γ
  let A := logSecants I ell
  let a := Passage.fromRay V 0 γ p θ i
  let b := Passage.fromRay V 0 γ p θ m
  have hgeo := N30_1PastGeometry.geometricTo_mono (hG N) hs
  have hV (i : ℕ) : points (exhauster U i)⊆points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  have hsub : Icc u s⊆I := fun v hv=>⟨N,hv.2.trans hs⟩
  have hu : u∈I := hsub ⟨le_rfl,hc.1.le⟩
  have hs' : s∈I := hsub ⟨hc.1.le,le_rfl⟩
  have hEllc := continuousOn_logPath_live hE hC hG hL
  have hElli := injOn_logPath_live hE hC hG hL
  have hI : IsOpen I := isOpen_live_clock hE hC hG
  have hDown : ∀ v∈I,Iic v⊆I := by
    rintro v ⟨k,hk⟩ w hw
    exact ⟨k,hw.trans hk⟩
  have hSec := (logSecants_spec_on_initial hI hDown ⟨s,hs'⟩ hEllc hElli (logPath_re_atBot hE hC hG hL)).1
  have hSec' : liftedSecants (Icc u s) ell A := by
    have hSub : secantDomain (Icc u s)⊆secantDomain I := fun q hq=>⟨hsub hq.1,hsub hq.2.1,hq.2.2⟩
    exact ⟨hSec.1.mono hSub,fun q hq=>hSec.2 q (hSub hq)⟩
  have hExp (v : ℝ) (hv : v∈Icc u s) : Complex.exp (ell v)=(γ N).η v := by
    rw [show ell v=(γ N).tipLog v from logPath_eq_later_exit hV hC (hv.2.trans hs)]
    obtain ⟨f,_,_,hf⟩ := hL N
    exact exp_tipLog ((hG N).2.2.2 v (hv.2.trans hs)).2.1
      (by rw [←hf v (hv.2.trans hs)];exact Complex.exp_ne_zero _)
  have hPos (k : ℤ) (v : ℝ) : (Passage.fromRay V 0 γ p θ k).pos v=Complex.exp (deck k (ell v)) := by
    change Complex.exp (deck k (ell v))+0=_
    rw [add_zero]
  have hArg (k : ℤ) (v w : ℝ) :
      (Passage.fromRay V 0 γ p θ k).arg v w=A v w+expTurn (deck k (ell v)) (deck k (ell w)) := by
    change logSecants I (deck k ∘ ell) v w+_=_
    rw [logSecants_deck]
  have hPair : a.pairedAt b u s := by
    refine ⟨localArc_of_live_exit i hE hC hG hL hu,localArc_of_live_exit m hE hC hG hL hs',?_⟩
    rw [hPos i,hPos m]
    exact congrArg Complex.exp hMark
  exact actual_closure_signed hgeo hc hEarly (hEllc.mono hsub) hExp hSec' hMark
    (fun v _=>hPos i v) (fun v _=>hPos m v)
    (fun v _ w _ _=>hArg i v w) (fun v _ w _ _=>hArg m v w)
    rfl rfl hPair hF hIn

end IGBlueprint.Lib.N28_2
