import IGBlueprint.Lib.N20_1ControlledPreimages
import IGBlueprint.Lib.N20_1ArcEvent

/-! Q011 A. Preserve avoidance of the original circle throughout a
controlled hold or turn, including all intermediate times. -/

set_option autoImplicit false
noncomputable section
open Set Metric Topology Filter
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1HoldInterior

open N20_1 N20_1J N20_1W

/-- Control of every old boundary preimage rules out an original-circle
contact throughout the segment. Restrict the same separated ODE to each
intermediate time. -/
theorem tip_interior_of_control {W : Angle} (hW : Continuous W) {s T : ℝ≥0}
    (hg : diskGenerated W s) (hrest : ∀ t≤T,diskGenerated (RadSew.shiftW W s) t)
    {J : Set ℝ} (hstart : ∀ z∈closure D, radialInv W s z∉D →
      ∃ x∈J,z=cis (x+W s)) {δ : ℝ} (hδ : δ∈Ioo 0 Real.pi)
    (htraj : ∀ x∈J,∃ θ : ℝ→ℝ,θ 0=x+W s ∧
      (∀ r∈Icc 0 (T:ℝ),HasDerivWithinAt θ
        (Real.cot ((θ r-W (s+r.toNNReal))/2)) (Icc 0 (T:ℝ)) r) ∧
      ∀ r∈Icc 0 (T:ℝ),θ r-W (s+r.toNNReal)∈Icc δ (2*Real.pi-δ)) :
    ∀ t≤T,radialTip W (s+t)∈D := by
  intro t ht
  have hsub : Icc (0:ℝ) t⊆Icc 0 (T:ℝ) := Icc_subset_Icc_right (by exact_mod_cast ht)
  let N : Set ℂ := {cis (W (s+t))}ᶜ
  have hN := preimages_after_angle_control hW hg (hrest t ht) (J:=J) (N:=N) hstart hδ
    (fun x hx=>by
      obtain ⟨θ,hθ0,hθd,hθb⟩ := htraj x hx
      refine ⟨θ,hθ0,?_,fun r hr=>(hθd r (hsub hr)).mono hsub,fun r hr=>hθb r (hsub hr)⟩
      intro he
      change cis (θ t)=cis (W (s+t)) at he
      have hAng := hθb t (hsub ⟨t.coe_nonneg,le_rfl⟩)
      rw [Real.toNNReal_coe] at hAng
      have hcis : cis (W (s+t))*cis (θ t-W (s+t))=cis (W (s+t))*1 := by
        rw [cis_mul_cis,show W (s+t)+(θ t-W (s+t))=θ t by ring,mul_one,he]
      have hn : cis (W (s+t))≠0 := by
        intro h;have hh:=norm_cis (W (s+t));rw [h,norm_zero] at hh;norm_num at hh
      have hEq := mul_left_cancel₀ hn hcis
      have hsep := sep_of_gap hδ.1 hAng
      rw [hEq,sub_self,norm_zero] at hsep
      have hp := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2,Real.pi_pos])
      linarith)
  by_contra hbad
  exact hN (cis (W (s+t))) (RadSew.mem_closure_D_cis _) hbad (mem_singleton _)

/-- The same hold trajectories give both the terminal small antipodal
arc and interior tips at every intermediate time. -/
theorem held_preimages_and_interior {δ η : ℝ} (hδ : δ∈Ioo 0 Real.pi) (hη : 0<η) :
    ∃ L : ℝ≥0,0<L ∧ (∀ x,|holdGap x L-Real.pi|<η/2) ∧
      ∃ ε>0,∀ W : Angle,Continuous W→∀ s : ℝ≥0,
        diskGenerated W s→(∀ t≤L,diskGenerated (RadSew.shiftW W s) t)→
        (∀ t≤L,|W (s+t)-W s|≤ε)→
        (∀ z∈closure D,radialInv W s z∉D→
          ∃ x∈Icc δ (2*Real.pi-δ),z=cis (x+W s))→
        (∀ t≤L,radialTip W (s+t)∈D) ∧
        (∀ z∈closure D,radialInv W (s+L) z∉D→
          ∃ x∈Ioo (Real.pi-η) (Real.pi+η),z=cis (x+W (s+L))) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (eventually_holdGap_near_pi (half_pos hη))
  let L : ℝ≥0 := 1+N.toNNReal
  have hL : 0<L := by dsimp [L]; positivity
  have hNL : N≤(L:ℝ) := (Real.le_coe_toNNReal N).trans (by dsimp [L];push_cast;linarith)
  let a := min (η/2) (δ/2)
  have ha : 0<a := lt_min (half_pos hη) (half_pos hδ.1)
  obtain ⟨ε,hε,hctrl⟩ := held_arc_control_accurate (T:=L) hδ ha (min_le_right _ _)
  refine ⟨L,hL,hN L hNL,ε,hε,fun W hW s hg hrest hdriver hstart=>?_⟩
  have hBand : δ/2∈Ioo 0 Real.pi := ⟨half_pos hδ.1,by linarith [hδ.2,Real.pi_pos]⟩
  have htr x hx := hctrl (RadSew.shiftW W s) (RadSew.continuous_shiftW hW s)
    (by simpa [RadSew.shiftW] using hdriver) x hx
  refine ⟨tip_interior_of_control hW hg hrest hstart hBand (fun x hx=>by
    obtain ⟨θ,hθ0,hθd,hθ⟩ := htr x hx
    exact ⟨θ,by simpa [RadSew.shiftW] using hθ0,hθd,fun r hr=>by
      have hrt : r.toNNReal≤L := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simpa only [Real.coe_toNNReal _ hr.1,RadSew.shiftW] using (hθ r.toNNReal hrt).1⟩),?_⟩
  apply preimages_after_angle_control hW hg (hrest L le_rfl) hstart hBand
  intro x hx
  obtain ⟨θ,hθ0,hθd,hθ⟩ := htr x hx
  refine ⟨θ,by simpa [RadSew.shiftW] using hθ0,?_,hθd,fun r hr=>?_⟩
  · have hdist := abs_lt.1 (hθ L le_rfl).2
    have hnear := abs_lt.1 (hN (L:ℝ) hNL x)
    have hal : a≤η/2 := min_le_left _ _
    change ∃ y∈Ioo (Real.pi-η) (Real.pi+η),cis (θ L)=cis (y+W (s+L))
    have hdist' : -a<θ L-W (s+L)-holdGap x L ∧ θ L-W (s+L)-holdGap x L<a := hdist
    exact ⟨θ L-W (s+L),⟨by linarith [hdist'.1,hnear.1],by linarith [hdist'.2,hnear.2]⟩,
      congrArg cis (sub_add_cancel _ _).symm⟩
  · have hrt : r.toNNReal≤L := (Real.toNNReal_le_iff_le_coe).2 hr.2
    simpa only [Real.coe_toNNReal _ hr.1,RadSew.shiftW] using (hθ r.toNNReal hrt).1

/-- The stopped short turn preserves interior tips from the terminal
hold arc. -/
theorem turn_interior {W : Angle} (hW : Continuous W) {s T : ℝ≥0}
    (hg : diskGenerated W s) (hrest : ∀ t≤T,diskGenerated (RadSew.shiftW W s) t)
    (hT : (T:ℝ)≤1/20) (hmove : ∀ t≤T,|W (s+t)-W s|≤1/2)
    {η : ℝ} (hη : η≤1/4) (hstart : ∀ z∈closure D,radialInv W s z∉D→
      ∃ x∈Ioo (Real.pi-η) (Real.pi+η),z=cis (x+W s)) :
    ∀ t≤T,radialTip W (s+t)∈D := by
  apply tip_interior_of_control hW hg hrest hstart (δ:=Real.pi/2)
    ⟨half_pos Real.pi_pos,by linarith [Real.pi_pos]⟩
  intro x hx
  obtain ⟨θ,hθ0,hθd,hθb⟩ := short_arc_control (RadSew.continuous_shiftW hW s) hT
    (by simpa [RadSew.shiftW] using hmove) (show |x-Real.pi|≤1/4 from (abs_lt.2 ⟨by linarith [hx.1],by linarith [hx.2]⟩).le.trans hη)
  exact ⟨θ,by simpa [RadSew.shiftW] using hθ0,hθd,fun r hr=>by
    simpa only [RadSew.shiftW,show 2*Real.pi-Real.pi/2=3*Real.pi/2 by ring] using hθb r hr⟩

end IGBlueprint.Lib.N28_1HoldInterior

#print axioms IGBlueprint.Lib.N28_1HoldInterior.tip_interior_of_control
#print axioms IGBlueprint.Lib.N28_1HoldInterior.held_preimages_and_interior
#print axioms IGBlueprint.Lib.N28_1HoldInterior.turn_interior
