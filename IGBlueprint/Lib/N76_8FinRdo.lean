import IGBlueprint.Lib.N76_8FinText
import IGBlueprint.Lib.N74_0FinEnds
import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N55_1FinMov
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.WindSwapBase

/-!
# Node 76.8: the winding readout

`readout_eq`: for a proper curve the readout is the winding increment of every lift of the argument. `readout_rev`: the readout of the inverted
reversal is the same number, since the inversion changes the sign of the argument and the reversal exchanges the first and the last visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N74_1Ray (sig sig_pos sig_lt_one log_sig sig_mem)
open IGBlueprint.Lib.N74_1Access (firstRadius_mem lastRadius_mem run_ne_pole)
open IGBlueprint.Lib.N73_1Fin (liftM liftM_eq cis_neg')
open IGBlueprint.Lib.N74_0Fin (hits hits_compact first_last)

variable {A B : Curve} {Θ : ℝ → ℝ}

theorem sig_cont : Continuous sig := by unfold sig; exact Real.continuous_exp.div (by fun_prop) fun u => by positivity

theorem sig_of {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : sig (Real.log (x/(1-x))) = x := by
  obtain ⟨t,rfl⟩ := N77_2Fin.sig_onto hx
  rw [log_sig]

theorem run_ne (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : A.run t ≠ pt 0 ∧ A.run t ≠ pole := by
  have h := Set.disjoint_left.1 hA.2.2 (mem_image_of_mem A.run ht)
  exact ⟨fun h1 => h (Or.inl h1),fun h1 => h (Or.inr h1)⟩

/-- The point at time `sig t`. -/
def vs (A : Curve) (t : ℝ) : ℂ := value (A.run (sig t))

theorem vs_ne (hA : A ∈ properCurves) (t : ℝ) : vs A t ≠ 0 := by
  obtain ⟨h1,h2⟩ := run_ne hA ⟨sig_pos t,sig_lt_one t⟩
  intro h
  refine h1 ?_
  rw [←N17_2Chart.pt_value h2]
  exact congrArg pt h

theorem vs_cont (hA : A ∈ properCurves) : Continuous (vs A) :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := value) (f := fun t => A.run (sig t))
    (WindSwap.continuousAt_value (run_ne hA ⟨sig_pos t,sig_lt_one t⟩).2) ((N17_2Window.continuous_run A).comp sig_cont).continuousAt

/-- The continuous argument from time `sig 0`. -/
def ang (A : Curve) (x : ℝ) : ℝ := liftM (fun r => vs A r/(‖vs A r‖ : ℂ)) (Real.log (x/(1-x)))

theorem lift_ang (hΘ : A.argLift Θ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ang A x = Θ x-Θ (sig 0) := by
  have h1 : Continuous fun t => Θ (sig t) := hΘ.1.comp_continuous sig_cont fun t => ⟨sig_pos t,sig_lt_one t⟩
  have h2 : (fun r => vs A r/(‖vs A r‖ : ℂ)) = fun r => cis (Θ (sig r)) := funext fun r => ((hΘ.2 _ ⟨sig_pos r,sig_lt_one r⟩).2.2).symm
  unfold ang
  rw [h2,liftM_eq h1,sig_of hx]

theorem exists_argLift (hA : A ∈ properCurves) : ∃ Θ, A.argLift Θ := by
  obtain ⟨L,hL,h⟩ := N23_1.exists_logLift (vs_cont hA) (vs_ne hA)
  refine ⟨fun x => (L (Real.log (x/(1-x)))).im,?_,fun x hx => ⟨(run_ne hA hx).2,(run_ne hA hx).1,?_⟩⟩
  · refine (Complex.continuous_im.comp hL).comp_continuousOn fun x hx => ContinuousAt.continuousWithinAt ?_
    have a3 : 0 < 1-x := by linarith [hx.2]
    exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) a3.ne').log (div_pos hx.1 a3).ne'
  · have h5 := h (Real.log (x/(1-x)))
    set z := L (Real.log (x/(1-x)))
    have h6 : value (A.run x) = Complex.exp z := by rw [h5]; unfold vs; rw [sig_of hx]
    have h7 : Complex.exp z = Complex.exp (z.re : ℂ) * Complex.exp ((z.im : ℂ)*Complex.I) := by
      rw [←Complex.exp_add,Complex.re_add_im]
    have h8 : (‖Complex.exp z‖ : ℂ) = Complex.exp (z.re : ℂ) := by rw [Complex.norm_exp,Complex.ofReal_exp]
    rw [h6,h8,h7,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    rfl

/-- **The readout does not depend on the lift.** -/
theorem readout_eq (hA : A ∈ properCurves) (hΘ : A.argLift Θ) (n : ℕ) : windingReadout A n = windingIncrement A Θ n := by
  have h1 : A.argLift (Classical.epsilon A.argLift) := Classical.epsilon_spec (p := A.argLift) ⟨Θ,hΘ⟩
  have h2 := (lastRadius_mem hA (Real.exp_pos (n : ℝ))).1
  have h3 := (firstRadius_mem hA (Real.exp_pos (-(n : ℝ)))).1
  unfold windingReadout windingIncrement
  linarith [lift_ang h1 h2,lift_ang h1 h3,lift_ang hΘ h2,lift_ang hΘ h3]

/-- The clock of the inverted reversal. -/
theorem rev_clock (A : Curve) : ∃ ψ : ℝ → ℝ, AntitoneOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ SurjOn ψ (Icc 0 1) (Icc 0 1) ∧
    ContinuousOn ψ (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1, (invertedReverse A).run (ψ t) = invert (A.run t) := by
  have hc := N17_2Window.continuous_run A
  have h1 : ContinuousOn (fun t => A.run (1-t)) (Icc 0 1) := (hc.comp (continuous_const.sub continuous_id)).continuousOn
  have h2 : ContinuousOn (fun t => invert (A.run (1-t))) (Icc 0 1) := SphereTopology.continuous_invert.comp_continuousOn h1
  have e : A.rev = Curve.ofFun fun t => A.run (1-t) := by
    conv_lhs => rw [←N42_1Fin.ofFun_run A]
    exact N77_2Fin.rev_fun hc.continuousOn
  have e2 : invertedReverse A = Curve.ofFun fun t => invert (A.run (1-t)) := by
    show A.rev.map invert = _
    rw [e,N62_7Fin.map_ofFun h1 h2]
  obtain ⟨φ,hφ⟩ := N62_7Fin.exists_clocked h2
  have hf : ∀ t ∈ Icc (0:ℝ) 1, 1-t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨fun t => φ (1-t),fun s hs t ht hst => hφ.mono (hf t ht) (hf s hs) (by linarith),fun t ht => hφ.maps (hf t ht),fun u hu => ?_,
    hφ.toClk.cont.comp (continuous_const.sub continuous_id).continuousOn hf,fun t ht => ?_⟩
  · obtain ⟨s,hs,h⟩ := hφ.surj hu
    exact ⟨1-s,hf s hs,by show φ (1-(1-s)) = u; rw [sub_sub_cancel]; exact h⟩
  · rw [e2,hφ.run _ (hf t ht),sub_sub_cancel]

theorem value_invert {x : Sph} (h0 : x ≠ pt 0) (h1 : x ≠ pole) : value (invert x) = (value x)⁻¹ := by
  obtain ⟨z,rfl⟩ : ∃ z : ℂ, x = pt z := ⟨value x,(N17_2Chart.pt_value h1).symm⟩
  rw [SphereTopology.invert_pt_of_ne fun h => h0 (by rw [h])]
  rfl

theorem proper_rev (hA : A ∈ properCurves) : invertedReverse A ∈ properCurves := by
  obtain ⟨ψ,anti,maps,surj,cont,run⟩ := rev_clock A
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have p0 : ψ 0 = 1 := by
    obtain ⟨t,ht,h⟩ := surj m1
    exact le_antisymm (maps m0).2 (h ▸ anti m0 ht ht.1)
  have p1 : ψ 1 = 0 := by
    obtain ⟨t,ht,h⟩ := surj m0
    exact le_antisymm (h ▸ anti ht m1 ht.2) (maps m1).1
  refine ⟨?_,?_,Set.disjoint_left.2 ?_⟩
  · have h := run 1 m1
    rw [p1,show A.run 1 = pole from hA.2.1,N55_1Fin.invert_pole] at h; exact h
  · have h := run 0 m0
    rw [p0,show A.run 0 = pt 0 from hA.1,N55_1Fin.invert_zero] at h; exact h
  · rintro _ ⟨u,hu,rfl⟩ h
    obtain ⟨t,ht,rfl⟩ := surj (Ioo_subset_Icc_self hu)
    have h0 : t ≠ 0 := by rintro rfl; exact hu.2.ne p0
    have h1 : t ≠ 1 := by rintro rfl; exact hu.1.ne' p1
    obtain ⟨n0,n1⟩ := run_ne hA ⟨lt_of_le_of_ne ht.1 h0.symm,lt_of_le_of_ne ht.2 h1⟩
    rw [run t ht] at h
    rcases h with h | h
    · exact n1 (by rw [←N77_2Fin.invert_invert (A.run t),h,N55_1Fin.invert_zero])
    · exact n0 (by rw [←N77_2Fin.invert_invert (A.run t),mem_singleton_iff.1 h,N55_1Fin.invert_pole])

/-- **Step 4: the winding of the inverted reversal.** -/
theorem readout_rev (hA : A ∈ properCurves) (n : ℕ) : windingReadout (invertedReverse A) n = windingReadout A n := by
  have hB := proper_rev hA
  set B := invertedReverse A with hBd
  obtain ⟨ψ,anti,maps,surj,cont,run⟩ := rev_clock A
  obtain ⟨Θ,hΘ⟩ := exists_argLift hB
  have hin : ∀ t ∈ Ioo (0:ℝ) 1, ψ t ∈ Ioo (0:ℝ) 1 := fun t ht => by
    have h1 := Ioo_subset_Icc_self ht
    have h2 := maps h1
    have h3 := run t h1
    have h4 := run_ne hA ht
    refine ⟨lt_of_le_of_ne h2.1 fun h => ?_,lt_of_le_of_ne h2.2 fun h => ?_⟩
    · rw [←h,show (invertedReverse A).run 0 = pt 0 from hB.1] at h3
      refine h4.2 ?_
      rw [←N77_2Fin.invert_invert (A.run t),←h3,N55_1Fin.invert_zero]
    · rw [h,show (invertedReverse A).run 1 = pole from hB.2.1] at h3
      refine h4.1 ?_
      rw [←N77_2Fin.invert_invert (A.run t),←h3,N55_1Fin.invert_pole]
  have hΦ : A.argLift fun t => -Θ (ψ t) := by
    refine ⟨((hΘ.1.comp (cont.mono Ioo_subset_Icc_self) hin)).neg,fun t ht => ⟨(run_ne hA ht).2,(run_ne hA ht).1,?_⟩⟩
    have h1 := (hΘ.2 _ (hin t ht)).2.2
    have hv : value (A.run t) ≠ 0 := fun h => (run_ne hA ht).1 (by rw [←N17_2Chart.pt_value (run_ne hA ht).2,h])
    have hx : (‖value (A.run t)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
    rw [run t (Ioo_subset_Icc_self ht),value_invert (run_ne hA ht).1 (run_ne hA ht).2] at h1
    show cis (-Θ (ψ t)) = _
    rw [cis_neg',h1,norm_inv,Complex.ofReal_inv]
    field_simp
  have hh : ∀ r : ℝ, 0 < r → ψ '' hits A r = hits B r⁻¹ := fun r hr => by
    ext u
    constructor
    · rintro ⟨t,⟨ht,h1⟩,rfl⟩
      refine ⟨maps ht,?_⟩
      show (invertedReverse A).run (ψ t) ∈ _
      rw [run t ht,N74_0Fin.mem_radius (inv_pos.2 hr),inv_inv]; exact h1
    · rintro ⟨hu,h1⟩
      obtain ⟨t,ht,rfl⟩ := surj hu
      refine ⟨t,⟨ht,?_⟩,rfl⟩
      have h2 : (invertedReverse A).run (ψ t) ∈ radiusSet r⁻¹ := h1
      rw [run t ht,N74_0Fin.mem_radius (inv_pos.2 hr),inv_inv] at h2; exact h2
  have hs : ∀ (C : Curve) (r : ℝ), hits C r ⊆ unitInterval := fun C r t ht => ht.1
  have hne : ∀ r : ℝ, 0 < r → (hits A r).Nonempty := fun r hr => ⟨_,Ioo_subset_Icc_self (lastRadius_mem hA hr).1,(lastRadius_mem hA hr).2⟩
  have key : ∀ r : ℝ, 0 < r → ψ (A.firstRadius r) = B.lastRadius r⁻¹ ∧ ψ (A.lastRadius r) = B.firstRadius r⁻¹ := fun r hr =>
    first_last (hs A r) (hs B r⁻¹) (hits_compact A r) (hne r hr) anti (hh r hr)
  have k1 := (key _ (Real.exp_pos (-(n:ℝ)))).1
  have k2 := (key _ (Real.exp_pos (n:ℝ))).2
  rw [Real.exp_neg,inv_inv] at k1
  rw [←Real.exp_neg] at k2
  rw [readout_eq hB hΘ,readout_eq hA hΦ]
  unfold windingIncrement
  rw [←k1,←k2,Real.exp_neg]
  ring

end IGBlueprint.Lib.N76_8Fin
