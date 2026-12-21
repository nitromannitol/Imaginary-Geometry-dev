import IGBlueprint.Lib.N28_2OpeningTimeShrinks
import IGBlueprint.Lib.N28_2ActualCleanReturnJump

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1
open InteractingSLE.WangWu (jordanIn)

/-- The countable genuine normalized opening records at an actual
clean return supply the entire charged-flank hypothesis. A high
target ensures the record's first radius cut is still within the
selected live compact exit. Thus terminal radius and canonical
early contact of the record suffice for the exact signed height. -/
theorem return_jump_of_opening_mesh_of_approach {V : Window} {γ : Ray} {p : Seed} {θ r₀ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s<Ray.endTime (around V 0) γ N)
    (hru : r₀<u) (hc : (γ N).closes u s)
    (hBefore : ∀ v∈Ico r₀ u,(γ N).η v∈jordanIn ((γ N).η '' Icc u s))
    (hOpening : ∀ᶠ k : ℕ in atTop,
      let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      let b : ℝ := if a.X s=0 then 7/4 else -(7/4)
      let o := PlaneTurn.before (a.w s) (a.v s) p.ρ ((((k:ℝ)+9):ℂ)*Complex.I) 1 b
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 ∧
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay)
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  let U := around V 0
  let a := γ N
  let T := Ray.endTime U γ N
  let e := if a.X s=0 then Side.left else Side.right
  let b : ℝ := if a.X s=0 then 7/4 else -(7/4)
  let A := Passage.fromRay V 0 γ p θ i
  have hsT : s<T := hs
  have hw : cis (a.w s)=cis (a.w s) := rfl
  have hv (i : ℕ) : points (exhauster U i)⊆points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  have hSub : Icc u T⊆A.I := fun t ht=>⟨N,ht.2⟩
  have hA := continuousOn_passage_live i hE hC hG hL
  have hPos : EqOn A.pos a.η (Icc u T) := by
    intro t ht
    change Complex.exp (deck i (Ray.logPath U γ t))+0=a.η t
    rw [add_zero,exp_deck,logPath_eq_later_exit hv hC ht.2]
    obtain ⟨l,_,_,hl⟩ := hL N
    exact exp_tipLog ((hG N).2.2.2 t ht.2).2.1 (by rw [←hl t ht.2];exact Complex.exp_ne_zero _)
  have hArc := localArc_of_live_exit i hE hC hG hL (show Ray.live U γ s from ⟨N,hs.le⟩)
  have hTime := actual_opening_high_target_time (hG N) hsT hArc
    (hPos.mono (Icc_subset_Icc hc.1.le le_rfl)) (v := a.v s) (ρ := p.ρ) (b := b) hw
  obtain ⟨k,hTk,hEk⟩ := (hTime.and hOpening).exists
  have hz : 8*(1:ℝ)<((((k:ℝ)+9):ℂ)*Complex.I).im := by simp [Complex.mul_im];positivity
  have hEarly := actual_opening_early_flank (hG N) hc hsT hSub hA hPos hArc
    one_pos hz hw hTk hEk.1 hEk.2
  exact actual_return_jump_of_approach hE hC hG hL hs.le hru hc hBefore hEarly hMark


/-- The first clean closure uses its entire clean history. -/
theorem clean_return_jump_of_opening_mesh {V : Window} {γ : Ray} {p : Seed} {θ r₀ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s<Ray.endTime (around V 0) γ N)
    (hru : r₀<u) (hc : (γ N).closes u s)
    (hD : Disjoint ((γ N).η '' Icc u s) ((γ N).trace r₀))
    (hI : InjOn (γ N).η (Icc r₀ u))
    (hLoop : Disjoint ((γ N).η '' Ioo u s) ((γ N).trace u))
    (hOpening : ∀ᶠ k : ℕ in atTop,
      let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      let b : ℝ := if a.X s=0 then 7/4 else -(7/4)
      let o := PlaneTurn.before (a.w s) (a.v s) p.ρ ((((k:ℝ)+9):ℂ)*Complex.I) 1 b
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 ∧
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay)
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  exact return_jump_of_opening_mesh_of_approach hE hC hG hL hs hru hc
    (fun v hv=>clean_approach_inside (hG N) hs.le hru hc hD hI hLoop v hv.2) hOpening hMark

/-- Each later first-repeat closure uses simplicity since the preceding
closure, allowing arbitrary older multiply visited history. -/
theorem nextLoop_return_jump_of_opening_mesh {V : Window} {γ : Ray} {p : Seed} {θ r₀ u s : ℝ}
    (hE : Exhausts (around V 0) (exhauster (around V 0)))
    (hC : Ray.consistent (exhauster (around V 0)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V 0) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V 0) γ n))
    {N : ℕ} (hs : s<Ray.endTime (around V 0) γ N)
    (hru : r₀<u) (hc : (γ N).closes u s)
    (hSimple : InjOn (γ N).η (Ico r₀ s))
    (hOpening : ∀ᶠ k : ℕ in atTop,
      let a := γ N
      let e := if a.X s=0 then Side.left else Side.right
      let b : ℝ := if a.X s=0 then 7/4 else -(7/4)
      let o := PlaneTurn.before (a.w s) (a.v s) p.ρ ((((k:ℝ)+9):ℂ)*Complex.I) 1 b
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=1 ∧
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay)
    {i m : ℤ}
    (hMark : (Passage.logLine (around V 0) γ p θ i).pos u=
      (Passage.logLine (around V 0) γ p θ m).pos s) :
    let e := if (γ N).X s=0 then Side.left else Side.right
    (Passage.fromRay V 0 γ p θ i).signed (Passage.fromRay V 0 γ p θ m)
      p.q u s e.opp (e.opp.sign*p.r) := by
  exact return_jump_of_opening_mesh_of_approach hE hC hG hL hs hru hc
    (nextLoop_approach_inside (hG N) hs.le hru hc hSimple) hOpening hMark

end IGBlueprint.Lib.N28_2
