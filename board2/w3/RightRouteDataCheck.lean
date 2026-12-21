import IGBlueprint.Lib.N23_1RightStepComplete
import IGBlueprint.Lib.N23_1RightFrontier

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib InteractingSLE.Foundations.ThetaCurve

/-- Actual last-contact geometry, physical trace order, and the lifted
force reading provide all local route inputs for the rightward induction. -/
theorem rightStepData_of_last_contact {W g : Angle} {s t τ : ℝ≥0}
    (hW : Continuous W) (hgen : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (hτ : 0 < τ) (hτt : τ < t)
    (hc : ContinuousOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hL : ContinuousOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t))
    (hi : InjOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hτreal : (radialCoverTip (RadSew.shiftW W s) τ).im = 0)
    (hτright : W s < (radialCoverTip (RadSew.shiftW W s) τ).re)
    (hcap : ∀ r ≤ t, |(radialCoverTip (RadSew.shiftW W s) r).re-W s| < π/4)
    (hreal : ∀ r ≤ τ, (radialCoverTip (RadSew.shiftW W s) r).im = 0 →
      (radialCoverTip (RadSew.shiftW W s) r).re ∈ Icc (W s) (radialCoverTip (RadSew.shiftW W s) τ).re)
    (hTail : ∀ r ∈ Ioc τ t, 0 < (radialCoverTip (RadSew.shiftW W s) r).im)
    (hphys : ∀ r ≤ τ, dist (radialTip (RadSew.shiftW W s) r) (cis (W s)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv (RadSew.shiftW W s) t z-z‖ ≤ ε)
    (haccess : RightAccess W g s t) (hendgap : g (s+t) ∈ Ioo (0 : ℝ) (2*π))
    (hforce : radialCoverInv (RadSew.shiftW W s) t (W (s+t)+g (s+t) : ℝ) =
      radialCoverTip (RadSew.shiftW W s) τ) :
    RightStepData W g s t (radialCoverTip (RadSew.shiftW W s) τ).re := by
  let U := RadSew.shiftW W s
  let L := radialCoverTip U
  let a := (L τ).re
  let γ := InteractingSLE.Sec7.segArc L 0 τ
  let η := InteractingSLE.Sec7.segArc L τ t
  let B := rightSpine γ (W s) a
  let G := radialCoverInv U t
  have hUc := RadSew.continuous_shiftW hW s
  have hU0 : U 0 = W s := by simp [U,RadSew.shiftW]
  have hLi : InjOn L (Icc 0 t) := by
    intro r hr v hv he
    apply hi hr hv
    change L r = L v at he
    rw [← radialCoverTip_exp hUc (hgen r hr.2),← radialCoverTip_exp hUc (hgen v hv.2)]
    change Complex.exp (Complex.I*L r) = Complex.exp (Complex.I*L v)
    rw [he]
  have hlast_ge : W s+g s ≤ a := (haccess τ ⟨hτ,hτt.le⟩ hτreal).1.le
  have hlast_lt : a < W s+2*π := (haccess τ ⟨hτ,hτt.le⟩ hτreal).2
  have hbound (r : ℝ≥0) (hr : r ∈ Ioc 0 t) (hh : (L r).im = 0) : (L r).re ≤ a := by
    by_cases hrτ : r ≤ τ
    · exact (hreal r hrτ hh).2
    · exact ((hTail r ⟨lt_of_not_ge hrτ,hr.2⟩).ne' hh).elim
  have hγ := InteractingSLE.Sec7.isArcFrom_segArc hτ (hL.mono (Icc_subset_Icc_right hτt.le))
    (hLi.mono (Icc_subset_Icc_right hτt.le))
  have hη := InteractingSLE.Sec7.isArcFrom_segArc hτt (hL.mono (Icc_subset_Icc_left zero_le))
    (hLi.mono (Icc_subset_Icc_left zero_le))
  change IsArcFrom γ (L 0) (L τ) at hγ
  change IsArcFrom η (L τ) (L t) at hη
  have hzero : L 0 = (W s : ℂ) := by rw [show L 0 = (U 0 : ℂ) from radialCoverTip_zero hUc (hgen 0 zero_le),hU0]
  have hτa : L τ = (a : ℂ) := Complex.ext (by simp [a]) (by simpa [L] using hτreal)
  rw [hzero,hτa] at hγ
  -- Reuse the actual short-window route proven from the periodic spine.
  have hroute (j : ℤ) := radialCoverInv_right_frontier_route hUc hgen hτ hτt hc hL hi hτreal
    (by simpa [RadSew.shiftW] using hτright) (by simpa [RadSew.shiftW] using hcap) (by simpa [RadSew.shiftW] using hreal)
    hTail (by simpa [RadSew.shiftW] using hphys) hε hnear j
  have hγimg : arc γ = L '' Icc 0 τ := InteractingSLE.Sec7.arc_segArc hτ.le
  have hηimg : arc η = L '' Icc τ t := InteractingSLE.Sec7.arc_segArc hτt.le
  have hγK (j : ℤ) : arc (deckArc γ j) ⊆ liftedStrand U t j := by
    rintro z ⟨r,hr,rfl⟩
    have hmem : γ r ∈ arc γ := ⟨r,hr,rfl⟩
    rw [hγimg] at hmem
    obtain ⟨q,hq,he⟩ := hmem
    exact ⟨q,⟨hq.1,hq.2.trans hτt.le⟩,by change L q + _ = _; rw [he]; rfl⟩
  have hηK (j : ℤ) : deckArc η j '' Icc 0 1 ⊆ liftedStrand U t j := by
    rintro z ⟨r,hr,rfl⟩
    have hmem : η r ∈ arc η := ⟨r,hr,rfl⟩
    rw [hηimg] at hmem
    obtain ⟨q,hq,he⟩ := hmem
    exact ⟨q,⟨zero_le,hq.2⟩,by change L q + _ = _; rw [he]; rfl⟩
  have hroute' (j : ℤ) :
      let F := fun r : ℝ => G r
      let x := liftedDriver W (s+t) j
      let z := liftedDriver W (s+t) (j+1)
      let A := deckArc η j '' Icc 0 1
      let C := deckArc η (j+1) '' Icc 0 1
      let S := B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)
      InjOn F (Icc x z) ∧ MapsTo F (Icc x z) (S ∪ A ∪ C) ∧
        ∀ v ∈ Ioo x z, F v = deckArc η j 0 →
          MapsTo F (Ico x v) (A \ (S ∪ C)) ∧ MapsTo F (Ioc v z) ((S ∪ C) \ A) := by
    simpa only [liftedDriver,U,B,L,η,γ,G,RadSew.shiftW,add_zero,a] using hroute j
  have hSpine (j : ℤ) : B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2) =
      Complex.ofReal '' Icc (a+2*π*j) (liftedDriver W s (j+1)) ∪ arc (deckArc γ (j+1)) := by
    simpa only [B,liftedDriver,Int.cast_add,Int.cast_one] using rightSpine_segment_eq hγ (by simpa [liftedDriver] using hlast_lt) j
  have hroot (j : ℤ) : G (liftedForce W g (s+t) j) = deckArc η j 0 := by
    have hroot0 : η 0 = L τ := hη.2.2.1
    rw [deckArc,hroot0]
    have he : (liftedForce W g (s+t) j : ℂ) = ((W (s+t)+g (s+t) : ℝ) : ℂ)+(2*π*(j : ℝ) : ℝ) := by
      dsimp [liftedForce,liftedDriver]; push_cast; ring
    rw [he]
    change radialCoverInv U t (_+_) = _
    push_cast
    rw [(radialCoverInv_spec hUc (hgen t le_rfl)).2.2.2.2.2.2]
    change G _ + _ = _
    have hf : G ((W (s+t)+g (s+t) : ℝ) : ℂ) = L τ := hforce
    push_cast at hf
    rw [hf]
  have hvI (j : ℤ) : liftedForce W g (s+t) j ∈ Ioo (liftedDriver W (s+t) j) (liftedDriver W (s+t) (j+1)) := by
    dsimp [liftedForce,liftedDriver]
    push_cast
    exact ⟨by linarith [hendgap.1],by linarith [hendgap.2]⟩
  refine ⟨hLi,hcap,haccess,hlast_ge,hlast_lt,hbound,fun j => (hroute' j).1,?_,?_,?_⟩
  · intro j r hr
    have hh := (hroute' j).2.1 hr
    change G r ∈ (B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)) ∪
      deckArc η j '' Icc 0 1 ∪ deckArc η (j+1) '' Icc 0 1 at hh
    rw [hSpine j] at hh
    rcases hh with ((⟨u,hu,he⟩ | hγ') | hη') | hη'
    · exact Or.inl (Or.inr ⟨u,⟨by dsimp [liftedDriver]; linarith [hu.1,hτright],hu.2⟩,he⟩)
    · exact Or.inr (hγK (j+1) hγ')
    · exact Or.inl (Or.inl (hηK j hη'))
    · exact Or.inr (hηK (j+1) hη')
  · intro j r hr
    have hh := ((hroute' j).2.2 _ (hvI j) (hroot j)).1 hr
    change G r ∈ (deckArc η j '' Icc 0 1) \ ((B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)) ∪ deckArc η (j+1) '' Icc 0 1) at hh
    obtain ⟨hA,hnot⟩ := hh
    apply Or.inl
    refine ⟨hηK j hA,?_⟩
    obtain ⟨v,hv,he⟩ := hA
    have hv0 : v ≠ 0 := by
      intro hv0
      subst v
      apply hnot
      apply Or.inl
      rw [hSpine j]
      apply Or.inl
      refine ⟨a+2*π*j,⟨le_rfl,by dsimp [liftedDriver]; push_cast; linarith [hlast_lt]⟩,?_⟩
      rw [←he,deckArc,hη.2.2.1,hτa,Complex.ofReal_add]
    have hparam : InteractingSLE.Sec7.segParam τ t v ∈ Ioc τ t := by
      have hh := InteractingSLE.Sec7.segParam_mem_Icc hτt.le hv
      refine ⟨lt_of_le_of_ne hh.1 ?_,hh.2⟩
      intro heq
      have he' := InteractingSLE.Sec7.injOn_segParam hτt (left_mem_Icc.2 (by norm_num)) hv
        (by rwa [InteractingSLE.Sec7.segParam_zero])
      exact hv0 he'.symm
    change 0 < (G r).im
    rw [←he]
    have hpos := hTail _ hparam
    simpa [deckArc,η,InteractingSLE.Sec7.segArc] using hpos
  · intro j r hr
    have hh := ((hroute' j).2.2 _ (hvI j) (hroot j)).2 hr
    change G r ∈ ((B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)) ∪ deckArc η (j+1) '' Icc 0 1) \ deckArc η j '' Icc 0 1 at hh
    rw [hSpine j] at hh
    rcases hh.1 with (⟨u,hu,he⟩ | hγ') | hη'
    · apply Or.inr
      refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,hu.2⟩,he⟩
      intro hh'
      apply hh.2
      refine ⟨0,by norm_num,?_⟩
      rw [deckArc,hη.2.2.1,hτa,←Complex.ofReal_add,hh',he]
    · exact Or.inl (hγK (j+1) hγ')
    · exact Or.inl (hηK (j+1) hη')

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.rightStepData_of_last_contact
