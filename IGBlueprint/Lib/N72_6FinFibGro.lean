import IGBlueprint.Lib.N72_6FinFibGeo
import IGBlueprint.Lib.N43_5FinWnd

/-!
# Node 72.6, `FibreStep`: harmonic functions of logarithmic growth in the chart of a cell

`Bd f`: the function `f` on the half-plane grows at most logarithmically at each real point and at infinity. `bd_log`: this holds for a function with a
logarithmic bound at a set, read in a conformal chart which avoids the set. `corr p d` is the function which the field of a cell adds to the pulled field, in the
outward coordinate; it is harmonic (`corr_harm`) and grows at most logarithmically (`corr_bd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Fib

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (ivt ivt_mem shift_mem chartBound_add chartBound_smul chartBound_bdd winding_bound winding_bound_inf conf_shift conf_ivt)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {f g : ℂ → ℝ}

/-- Logarithmic growth at all real points and at infinity. -/
def Bd (f : ℂ → ℝ) : Prop := (∀ t : ℝ, chartBound (fun w => f (w + t)) 1) ∧ chartBound (f ∘ ivt) 1

theorem Bd.add (hf : Bd f) (hg : Bd g) : Bd fun z => f z + g z := ⟨fun t => chartBound_add (hf.1 t) (hg.1 t), chartBound_add hf.2 hg.2⟩

theorem Bd.smul (hf : Bd f) (c : ℝ) : Bd fun z => c * f z := ⟨fun t => chartBound_smul (hf.1 t) c, chartBound_smul hf.2 c⟩

theorem bd_bdd {c : ℝ} (h : ∀ z ∈ H, |f z| ≤ c) : Bd f :=
  ⟨fun t => chartBound_bdd (C := c) fun _ hz => h _ (shift_mem hz t), chartBound_bdd (C := c) fun _ hz => h _ (ivt_mem hz)⟩

theorem Bd.congr (hf : Bd f) (h : ∀ z ∈ H, g z = f z) : Bd g := by
  refine ⟨fun t u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨c, hc, h1⟩ := hf.1 t u hu
    exact ⟨c, hc, fun z hz => by simp only [h _ (shift_mem hz.1 t)]; exact h1 z hz⟩
  · obtain ⟨c, hc, h1⟩ := hf.2 u hu
    exact ⟨c, hc, fun z hz => by rw [Function.comp_apply, h _ (ivt_mem hz.1)]; exact h1 z hz⟩

theorem bd_lift {F : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hα : Lift H F α) : Bd α := by
  have hF : IsConformalBijection F H (F '' H) := ⟨hd, hi.bijOn_image⟩
  refine ⟨fun t => ?_, winding_bound_inf hF hα 1⟩
  have h2 : Lift H (fun w => F (w + t)) fun w => α (w + t) := by
    refine ⟨hα.1.comp (continuousOn_id.add continuousOn_const) fun w hw => shift_mem hw t, fun w hw => ?_⟩
    rw [deriv_comp_add_const]
    exact hα.2 _ (shift_mem hw t)
  exact winding_bound (conf_shift hF t) h2 1

/-- **A function with a logarithmic bound at `S`, in a chart which avoids `S`.** -/
theorem bd_log {F : ℂ → ℂ} {A S : Set ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hm : MapsTo F H (A \ S)) (hf : logBound f A S) : Bd fun z => f (F z) := by
  have hF : IsConformalBijection F H (F '' H) := ⟨hd, hi.bijOn_image⟩
  have a1 : ∀ {G : ℂ → ℂ}, IsConformalBijection G H (F '' H) → chartBound (f ∘ G) 1 := fun {G} hG =>
    N26_2.chartBound_of_logBound' hf (hG.1.mono inter_subset_left) (hG.2.injOn.mono inter_subset_left) fun z hz => by
      obtain ⟨y, hy, e⟩ := hG.2.mapsTo hz.1
      rw [← e]; exact hm hy
  exact ⟨fun t => a1 (conf_shift hF t), a1 (conf_ivt hF)⟩

/-! ### The added function of a cell -/

/-- The added function of the field of a cell, in the outward coordinate: with the sign and the change of `centeredOut`. -/
def corr (p : ConeProfile) (d : RoundCell) (z : ℂ) : ℝ :=
  let L := coverTurn (localCoord d.f z)
  chi p.K * (d.arg z + L.im + π/2 - 2*(localCoord d.f z).arg - 2*(-z⁻¹).arg) - p.circular.strength p.K*L.im + p.b*L.re + chi (dual p.K)*(2*z.arg - π)

/-- The lift of the chart in the disc. -/
theorem ech_lift (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) :
    Lift H (ech d) fun z => d.arg z + (coverTurn (localCoord d.f z)).im + π/2 - 2*(localCoord d.f z).arg := by
  have hc := cell_cht h hC hf
  have ha : ContinuousOn (fun z => (localCoord d.f z).arg) H := N57_2Fin.arg_contH.comp hc.diff.continuousOn hc.maps
  refine ⟨((hg.1.add (Complex.continuous_im.comp_continuousOn (turn_diff h hC hf).continuousOn)).add continuousOn_const).sub (continuousOn_const.mul ha), fun z hz => ?_⟩
  set w := localCoord d.f z with hw
  have hwH : w ∈ H := hc.maps hz
  have hw0 : w ≠ 0 := ne0 hwH
  have h1 : HasDerivAt (localCoord d.f) (deriv (localCoord d.f) z) z := (hc.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt coverTurn (Complex.I * (w⁻¹ * w⁻¹)) w := by
    have h3 : HasDerivAt (fun v : ℂ => -Complex.I * v⁻¹) (-Complex.I * -(w ^ 2)⁻¹) w := (hasDerivAt_inv hw0).const_mul (-Complex.I)
    have e : -Complex.I * -(w ^ 2)⁻¹ = Complex.I * (w⁻¹ * w⁻¹) := by rw [sq, mul_inv]; ring
    rw [← e]; exact h3
  have h3 : HasDerivAt (ech d) (Complex.exp (coverTurn w) * (Complex.I * (w⁻¹ * w⁻¹) * deriv (localCoord d.f) z)) z := (h2.comp z h1).cexp
  rw [h3.deriv]
  have a1 : ArgOf w⁻¹.arg w⁻¹ := N27_1Fin.argOf_arg (inv_ne_zero hw0)
  have a2 : ArgOf (-w.arg) w⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg hw0)
  have a3 : ArgOf (π/2) Complex.I := by have := N27_1Fin.argOf_arg Complex.I_ne_zero; rwa [Complex.arg_I] at this
  have a4 := N27_3Fin.argOf_mul (N27_1Fin.argOf_im (L := coverTurn w) rfl) (N27_3Fin.argOf_mul (N27_3Fin.argOf_mul a3 (N27_3Fin.argOf_mul a2 a2)) (hg.2 z hz))
  convert a4 using 1
  ring

theorem abs_arg (z : ℂ) : |z.arg| ≤ π := Complex.abs_arg_le_pi z

/-- The logarithm of the modulus has a logarithmic bound at zero. -/
theorem log_norm : logBound (fun w => Real.log ‖w‖) D ({0} ∪ circle) := by
  refine ⟨1, one_pos, fun w hw => ?_⟩
  have h0 : w ≠ 0 := fun e => hw.2 (Or.inl e)
  have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hcl : IsClosed (({0} : Set ℂ) ∪ circle) := isClosed_singleton.union isClosed_sphere
  have h3 : 0 < infDist w ({0} ∪ circle) := (hcl.notMem_iff_infDist_pos ⟨0, Or.inl rfl⟩).1 hw.2
  have h4 : infDist w ({0} ∪ circle) ≤ ‖w‖ := by
    have := infDist_le_dist_of_mem (x := w) (show (0 : ℂ) ∈ ({0} : Set ℂ) ∪ circle from Or.inl rfl)
    rwa [dist_zero_right] at this
  have h5 := Real.log_le_log h3 h4
  rw [one_mul, abs_of_neg (Real.log_neg h2 h1)]
  linarith [le_max_right 0 (-Real.log (infDist w ({0} ∪ circle)))]

theorem turn_re (d : RoundCell) (z : ℂ) : (coverTurn (localCoord d.f z)).re = Real.log ‖ech d z‖ := by
  rw [ech, Complex.norm_exp, Real.log_exp]

/-- **The added function grows at most logarithmically.** -/
theorem corr_bd (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : Bd (corr p d) := by
  have hc := cell_cht h hC hf
  have hi : InjOn (localCoord d.f) H := fun y hy z hz e => hc.inj hy hz (congrArg _ e)
  have b1 : Bd d.arg := bd_lift hc.diff hi hg
  have b2 := bd_lift (ech_diff h hC hf) (ech_inj h hC hf) (ech_lift h hC hf hg)
  have b3 : Bd fun z => Real.log ‖ech d z‖ := bd_log (f := fun w => Real.log ‖w‖) (ech_diff h hC hf) (ech_inj h hC hf) (fun z hz => ⟨ech_D h hC hf hz, by
    have h1 : ‖ech d z‖ < 1 := mem_ball_zero_iff.1 (ech_D h hC hf hz)
    rintro (e | e)
    · exact Complex.exp_ne_zero _ e
    · exact absurd (mem_sphere_zero_iff_norm.1 e) h1.ne⟩) log_norm
  have b4 : Bd fun z => (localCoord d.f z).arg := bd_bdd (c := π) fun z _ => abs_arg _
  have b5 : Bd fun z : ℂ => (-z⁻¹).arg := bd_bdd (c := π) fun z _ => abs_arg _
  have b6 : Bd fun z : ℂ => z.arg := bd_bdd (c := π) fun z _ => abs_arg _
  have b7 : ∀ c : ℝ, Bd fun _ => c := fun c => bd_bdd (c := |c|) fun _ _ => le_rfl
  -- the turning of the chart
  have b8 : Bd fun z => (coverTurn (localCoord d.f z)).im :=
    (((b2.add (b1.smul (-1))).add (b4.smul 2)).add (b7 (-(π/2)))).congr fun z _ => by ring
  refine (((((b2.add (b5.smul (-2))).smul (chi p.K)).add (b8.smul (-p.circular.strength p.K))).add (b3.smul p.b)).add
    (((b6.smul 2).add (b7 (-π))).smul (chi (dual p.K)))).congr fun z _ => ?_
  simp only [corr]
  rw [turn_re]; ring

theorem harm_re {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) : Harmonic H fun z => (F z).re := fun _ hz =>
  (hF.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)).harmonicAt_re

theorem harm_im {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) : Harmonic H fun z => (F z).im := fun _ hz =>
  (hF.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)).harmonicAt_im

theorem harm_arg {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) (hm : MapsTo F H H) : Harmonic H fun z => (F z).arg := by
  have h1 : DifferentiableOn ℂ (fun z => Complex.log (F z)) H := hF.clog fun z hz => Or.inr (ne_of_gt (show 0 < (F z).im from hm hz))
  exact fun z hz => by simpa only [Complex.log_im] using harm_im h1 z hz

theorem harm_mul {f : ℂ → ℝ} (hf : Harmonic H f) (c : ℝ) : Harmonic H fun z => c * f z := InteractingSLE.Impl.harmonicOnNhd_const_mul c hf

theorem harm_cst (c : ℝ) : Harmonic H fun _ => c := fun _ _ => InnerProductSpace.harmonicAt_const _

/-- **The added function is harmonic.** -/
theorem corr_harm (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : Harmonic H (corr p d) := by
  have hc := cell_cht h hC hf
  have hn := N47_2FinLaw.conf_neginv
  have b1 : Harmonic H d.arg := N43_3Fin.Rst.lift_harm hc.diff hg
  have b2 := harm_im (turn_diff h hC hf)
  have b3 := harm_re (turn_diff h hC hf)
  have b4 := harm_arg hc.diff hc.maps
  have b5 := harm_arg hn.hol hn.maps
  have b6 := harm_arg (F := id) differentiableOn_id fun _ hz => hz
  exact (((harm_mul ((((b1.add b2).add (harm_cst (π/2))).sub (harm_mul b4 2)).sub (harm_mul b5 2)) (chi p.K)).sub (harm_mul b2 (p.circular.strength p.K))).add
    (harm_mul b3 p.b)).add (harm_mul ((harm_mul b6 2).sub (harm_cst π)) (chi (dual p.K)))

theorem harm_cont {f : ℂ → ℝ} (hf : Harmonic H f) : ContinuousOn f H := fun z hz => (hf z hz).1.continuousAt.continuousWithinAt

end IGBlueprint.Lib.N72_6Fin.Fib
