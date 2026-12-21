import IGBlueprint.Lib.N23_1NoContactFrontier
import IGBlueprint.Lib.N23_1RightStepComplete

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- A contact-free actual short window gives the oriented route data with
its unchanged force coordinate as separator. -/
theorem rightStepData_of_no_contact {W g : Angle} {s t : ℝ≥0}
    (hW : Continuous W) (hgen : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (ht : 0 < t)
    (hc : ContinuousOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hL : ContinuousOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t))
    (hi : InjOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hcap : ∀ r ≤ t, |(radialCoverTip (RadSew.shiftW W s) r).re-W s| < π/4)
    (hTail : ∀ r ∈ Ioc 0 t, 0 < (radialCoverTip (RadSew.shiftW W s) r).im)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv (RadSew.shiftW W s) t z-z‖ ≤ ε)
    (hgap : g s ∈ Ioo (0 : ℝ) (2*π)) (hendgap : g (s+t) ∈ Ioo (0 : ℝ) (2*π))
    (hforce : radialCoverInv (RadSew.shiftW W s) t (W (s+t)+g (s+t) : ℝ) =
      ((W s+g s : ℝ) : ℂ)) :
    RightStepData W g s t (W s+g s) := by
  let U := RadSew.shiftW W s
  let L := radialCoverTip U
  let η := InteractingSLE.Sec7.segArc L 0 t
  let G := radialCoverInv U t
  have hUc := RadSew.continuous_shiftW hW s
  have hLi : InjOn L (Icc 0 t) := by
    intro r hr v hv he
    apply hi hr hv
    change L r = L v at he
    rw [← radialCoverTip_exp hUc (hgen r hr.2),← radialCoverTip_exp hUc (hgen v hv.2)]
    change Complex.exp (Complex.I*L r) = Complex.exp (Complex.I*L v)
    rw [he]
  have hηimg : η '' Icc 0 1 = L '' Icc 0 t := InteractingSLE.Sec7.arc_segArc ht.le
  have hηK (j : ℤ) : deckArc η j '' Icc 0 1 = liftedStrand U t j := by
    ext z
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hm : η r ∈ η '' Icc 0 1 := ⟨r,hr,rfl⟩
      rw [hηimg] at hm
      obtain ⟨q,hq,he⟩ := hm
      exact ⟨q,hq,by change L q + _ = _; rw [he]; rfl⟩
    · rintro ⟨q,hq,rfl⟩
      have hm : L q ∈ L '' Icc 0 t := ⟨q,hq,rfl⟩
      rw [←hηimg] at hm
      obtain ⟨r,hr,he⟩ := hm
      exact ⟨r,hr,by change η r + _ = _; rw [he]⟩
  have hroot (j : ℤ) : G (liftedForce W g (s+t) j) = (liftedForce W g s j : ℂ) := by
    have he : (liftedForce W g (s+t) j : ℂ) = ((W (s+t)+g (s+t) : ℝ) : ℂ)+(2*π*(j : ℝ) : ℝ) := by
      dsimp [liftedForce,liftedDriver]; push_cast; ring
    rw [he]
    change radialCoverInv U t (_+_) = _
    push_cast
    rw [(radialCoverInv_spec hUc (hgen t le_rfl)).2.2.2.2.2.2]
    change G _ + _ = _
    have hf : G ((W (s+t)+g (s+t) : ℝ) : ℂ) = ((W s+g s : ℝ) : ℂ) := hforce
    push_cast at hf
    rw [hf]
    dsimp [liftedForce,liftedDriver]; push_cast; ring
  have hvI (u : ℝ≥0) (hu : g u ∈ Ioo (0 : ℝ) (2*π)) (j : ℤ) :
      liftedForce W g u j ∈ Ioo (liftedDriver W u j) (liftedDriver W u (j+1)) := by
    dsimp [liftedForce,liftedDriver]
    push_cast
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hroute (j : ℤ) := radialCoverInv_no_contact_frontier_route hUc hgen ht hc hL hi
    (by simpa [RadSew.shiftW] using hcap) hTail hε hnear j
  have hroute' (j : ℤ) :
      let F := fun r : ℝ => G r
      let x := liftedDriver W (s+t) j
      let z := liftedDriver W (s+t) (j+1)
      let u := liftedDriver W s j
      let v := liftedDriver W s (j+1)
      let A := liftedStrand U t j
      let C := liftedStrand U t (j+1)
      InjOn F (Icc x z) ∧ MapsTo F (Icc x z) (A ∪ Complex.ofReal '' Icc u v ∪ C) ∧
        ∀ f₀ ∈ Ioo u v, ∀ f₁ ∈ Ioo x z, F f₁ = (f₀ : ℂ) →
          MapsTo F (Ico x f₁) ((A ∩ {z : ℂ | 0 < z.im}) ∪ Complex.ofReal '' Ico u f₀) ∧
          MapsTo F (Ioc f₁ z) (C ∪ Complex.ofReal '' Ioc f₀ v) := by
    have hh := hroute j
    dsimp only at hh
    change _ ∧ MapsTo _ _ ((deckArc η j '' Icc 0 1) ∪ _ ∪ (deckArc η (j+1) '' Icc 0 1)) ∧ _ at hh
    simpa only [liftedDriver,U,L,η,G,RadSew.shiftW,add_zero,hηK j,hηK (j+1)] using hh
  refine ⟨hLi,hcap,?_,le_rfl,by linarith [hgap.2],?_,fun j => (hroute' j).1,?_,?_,?_⟩
  · intro r hr he
    exact ((hTail r hr).ne' he).elim
  · intro r hr he
    exact ((hTail r hr).ne' he).elim
  · exact fun j => (hroute' j).2.1
  · intro j
    exact ((hroute' j).2.2 _ (hvI s hgap j) _ (hvI (s+t) hendgap j) (hroot j)).1
  · intro j
    have h := ((hroute' j).2.2 _ (hvI s hgap j) _ (hvI (s+t) hendgap j) (hroot j)).2
    have he : liftedForce W g s j = W s+g s+2*π*(j : ℝ) := by
      dsimp [liftedForce,liftedDriver]; ring
    rwa [he] at h

end IGBlueprint.Lib.N23_1
