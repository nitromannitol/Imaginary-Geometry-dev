import IGBlueprint.Lib.N28_2ActualClosureSide
import IGBlueprint.Lib.N28_2ActualRayClosureSigned

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1
open InteractingSLE.WangWu (jordanIn)

/-- At a clean actual maximal-ray closure, charged early access
and a common marked logarithmic sheet determine the actual
incoming side and the full real signed return height. The
flattening and all local-arc/absolute-secants data are constructed
from the actual ray. -/
theorem actual_return_jump_of_approach {V : Window} {γ : Ray} {p : Seed} {θ r₀ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s≤Ray.endTime (around V 0) γ N)
    (hru : r₀<u) (hc : (γ N).closes u s)
    (hBefore : ∀ v∈Ico r₀ u,(γ N).η v∈jordanIn ((γ N).η '' Icc u s))
    (hEarly : let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))))
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  let U := around V 0
  let a := γ N
  let ell := Ray.logPath U γ
  let A := Passage.fromRay V 0 γ p θ i
  let B := Passage.fromRay V 0 γ p θ m
  let e := if a.X s=0 then Side.left else Side.right
  have hgeo := N30_1PastGeometry.geometricTo_mono (hG N) hs
  have hV (i : ℕ) : points (exhauster U i)⊆points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  have hsub : Icc u s⊆{v|Ray.live U γ v} := fun v hv=>⟨N,hv.2.trans hs⟩
  have hEllc := (continuousOn_logPath_live hE hC hG hL).mono hsub
  have hExp (v : ℝ) (hv : v≤s) : Complex.exp (ell v)=a.η v := by
    rw [show ell v=a.tipLog v from logPath_eq_later_exit hV hC (hv.trans hs)]
    obtain ⟨f,_,_,hf⟩ := hL N
    exact exp_tipLog ((hG N).2.2.2 v (hv.trans hs)).2.1
      (by rw [←hf v (hv.trans hs)];exact Complex.exp_ne_zero _)
  have hPos (k : ℤ) (v : ℝ) (hv : v≤s) :
      (Passage.fromRay V 0 γ p θ k).pos v=a.η v := by
    change Complex.exp (deck k (ell v))+0=a.η v
    rw [add_zero,exp_deck,hExp v hv]
  obtain ⟨x,hxc,hX,hM,hRead⟩ := increasing_old_circle_clock hgeo hc hEarly
  obtain ⟨X,n,hXc,hXm,hXu,hXs,_,hLog⟩ := closure_closed_log_read hgeo hc e hxc hX hM hRead
    hEllc (fun v hv=>hExp v hv.2)
  have hArc := localArc_of_live_exit i hE hC hG hL (show Ray.live U γ u from ⟨N,hc.1.le.trans hs⟩)
  obtain ⟨F,hF⟩ := exists_flattening_of_localArc hArc
  have hIn := actual_closure_side_of_approach (hG N) hs hru hc hBefore e hXc hXm hXu hXs hLog
    (fun v hv=>hExp v hv.2) hArc (hPos i) (fun v hv=>hPos m v hv.2) hF
  exact actual_ray_closure_signed hE hC hG hL hs hc hEarly hMark hF hIn


/-- The initial clean closure is a special case of the interior approach theorem. -/
theorem actual_clean_return_jump {V : Window} {γ : Ray} {p : Seed} {θ r₀ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s≤Ray.endTime (around V 0) γ N)
    (hru : r₀<u) (hc : (γ N).closes u s)
    (hD : Disjoint ((γ N).η '' Icc u s) ((γ N).trace r₀))
    (hI : InjOn (γ N).η (Icc r₀ u))
    (hLoop : Disjoint ((γ N).η '' Ioo u s) ((γ N).trace u))
    (hEarly : let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))))
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  exact actual_return_jump_of_approach hE hC hG hL hs hru hc
    (fun v hv=>clean_approach_inside (hG N) hs hru hc hD hI hLoop v hv.2) hEarly hMark

end IGBlueprint.Lib.N28_2
