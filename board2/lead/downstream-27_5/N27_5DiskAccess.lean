import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N4_6PositiveReal
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! An interior conformal coordinate tending in modulus to the unit
circle extends across the actual bank. Odd reflection of its harmonic
log modulus supplies the entire analytic chart, without any finite
prime-end-fiber assumption. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate Classical
open QuantumZipper (H)

namespace IGBlueprint.Lib.N27_5DiskAccess
open InteractingSLE.Analysis.SchwarzHarmonic

/-- A disk-valued holomorphic access with no zero and unit boundary
modulus has a holomorphic extension with unit real-axis modulus. -/
theorem extension_of_norm_limit {f : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ f (halfDisk r))
    (h0 : ∀ w∈halfDisk r,f w≠0)
    (hlim : ∀ x : ℝ, (x:ℂ)∈ball (0:ℂ) r→
      Tendsto (fun z=>‖f z‖) (𝓝[H] (x:ℂ)) (𝓝 1)) :
    ∃ F : ℂ→ℂ,DifferentiableOn ℂ F (ball (0:ℂ) r) ∧
      EqOn F f (halfDisk r) ∧ ∀ x∈ball (0:ℂ) r,x.im=0→‖F x‖=1 := by
  let S := halfDisk r
  let B := ball (0:ℂ) r
  have hSo : IsOpen S := QuantumZipper.isOpen_H.inter isOpen_ball
  have hSc : IsPreconnected S := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  let u (z : ℂ) := Real.log ‖f z‖
  have hu : InnerProductSpace.HarmonicOnNhd u S := fun z hz=>
    (hd.analyticAt (hSo.mem_nhds hz)).harmonicAt_log_norm (h0 z hz)
  have hSym (z : ℂ) (hz : z∈B) : conj z∈B := by
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.1 hz
  have hLog (x : ℝ) (hx : (x:ℂ)∈B) : Tendsto u (𝓝[B∩H] (x:ℂ)) (𝓝 0) := by
    have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp (hlim x hx)
    rw [Real.log_one] at ht
    exact ht.mono_left (nhdsWithin_mono _ inter_subset_right)
  have hOdd := harmonicOnNhd_oddExtension isOpen_ball hSym
    (hu.mono (show B∩H⊆S from fun _ hz=>⟨hz.2,hz.1⟩)) hLog
  obtain ⟨L,hL,hRe⟩ := hOdd.exists_analyticOnNhd_ball_re_eq
  have huL (w : ℂ) (hw : w∈S) : (L w).re=Real.log ‖f w‖ :=
    (hRe hw.2).trans (oddExtension_of_pos hw.1)
  let Q (w : ℂ) := f w/exp (L w)
  have hQ : DifferentiableOn ℂ Q S :=
    hd.div ((hL.differentiableOn.mono inter_subset_right).cexp) (fun _ _=>exp_ne_zero _)
  have hNorm (w : ℂ) (hw : w∈S) : ‖Q w‖=1 := by
    change ‖f w/exp (L w)‖=1
    rw [norm_div,norm_exp,huL w hw,Real.exp_log (norm_pos_iff.2 (h0 w hw)),div_self (norm_ne_zero_iff.2 (h0 w hw))]
  let w₀ : ℂ := ((r/2:ℝ):ℂ)*I
  have hw₀ : w₀∈S := by
    refine ⟨?_,?_⟩
    · change 0<w₀.im
      simp [w₀,show 0<r/2 by positivity]
    · rw [mem_ball_zero_iff,w₀,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  have hMax : IsMaxOn (norm∘Q) S w₀ := isMaxOn_iff.mpr fun w hw=>by
    simp [hNorm w hw,hNorm w₀ hw₀]
  have hConst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hSc hSo hQ hw₀ hMax
  let F (w : ℂ) := Q w₀*exp (L w)
  refine ⟨F,hL.differentiableOn.cexp.const_mul _,?_ ,?_⟩
  · intro w hw
    have h := hConst hw
    change f w/exp (L w)=Q w₀ at h
    exact ((div_eq_iff (exp_ne_zero _)).1 h).symm
  · intro x hx hxi
    have hu0 : (L x).re=0 := (hRe hx).trans (oddExtension_of_im_eq_zero hxi)
    simp [F,norm_mul,hNorm w₀ hw₀,norm_exp,hu0]

/-- After a circle-pole choice away from the boundary access, its
normalized half-plane transition extends with positive real
derivative on a smaller launch collar. -/
theorem positive_transition {f F : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hF : DifferentiableOn ℂ F (ball (0:ℂ) r)) (he : EqOn F f (halfDisk r))
    (hReal : ∀ w∈ball (0:ℂ) r,w.im=0→‖F w‖=1)
    (hMap : MapsTo f (halfDisk r) D) (hInj : InjOn f (halfDisk r))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hPole : F 0≠ζ) :
    ∃ s>0,s<r ∧ ∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball (0:ℂ) s) ∧
      EqOn G (fun w=>QuantumZipper.CA.cayleyInv (ζ⁻¹*f w)) (halfDisk s) ∧
      (∀ w∈ball (0:ℂ) s,w.im=0→(G w).im=0) ∧
      MapsTo G (halfDisk s) H ∧ InjOn G (halfDisk s) ∧
      ∃ d : ℝ,0<d ∧ deriv G 0=(d:ℂ) := by
  have hζ0 : ζ≠0 := by intro h;simp [h] at hζ
  have hAvoid0 : ζ⁻¹*F 0≠1 := by
    intro h
    exact hPole (by calc F 0=ζ*(ζ⁻¹*F 0) := by simp [←mul_assoc,hζ0]
                        _=ζ := by rw [h,mul_one])
  have hCont : ContinuousAt (fun w=>ζ⁻¹*F w) 0 :=
    (hF.differentiableAt (ball_mem_nhds _ hr)).continuousAt.const_mul _
  obtain ⟨ε,hε,hAvoid⟩ := Metric.mem_nhds_iff.1
    (hCont.preimage_mem_nhds (isOpen_ne.mem_nhds hAvoid0))
  let s := min r ε/2
  have hs : 0<s := by dsimp [s];positivity
  have hsr : s<r := by dsimp [s];linarith [min_le_left r ε]
  have hse : s<ε := by dsimp [s];linarith [min_le_right r ε]
  let G (w : ℂ) := QuantumZipper.CA.cayleyInv (ζ⁻¹*F w)
  have hG : DifferentiableOn ℂ G (ball (0:ℂ) s) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    exact (QuantumZipper.CA.differentiableAt_cayleyInv (hAvoid (ball_subset_ball hse.le hw))).comp w
      ((hF.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hsr.le hw))).const_mul _)
  have he' : EqOn G (fun w=>QuantumZipper.CA.cayleyInv (ζ⁻¹*f w)) (halfDisk s) := by
    intro w hw
    simp [G,he ⟨hw.1,ball_subset_ball hsr.le hw.2⟩]
  have hReal' : ∀ w∈ball (0:ℂ) s,w.im=0→(G w).im=0 := by
    intro w hw hwi
    have hn : ‖ζ⁻¹*F w‖=1 := by rw [norm_mul,norm_inv,hζ,inv_one,hReal w (ball_subset_ball hsr.le hw) hwi,one_mul]
    rw [G,QuantumZipper.CA.im_cayleyInv,hn]
    norm_num
  have hMap' : MapsTo (fun w=>ζ⁻¹*f w) (halfDisk s) D := by
    intro w hw
    rw [mem_ball_zero_iff,norm_mul,norm_inv,hζ,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (hMap ⟨hw.1,ball_subset_ball hsr.le hw.2⟩)
  have hM : MapsTo G (halfDisk s) H :=
    (fun w hw=>QuantumZipper.CA.cayleyInv_mem_H (hMap' hw) : MapsTo
      (fun w=>QuantumZipper.CA.cayleyInv (ζ⁻¹*f w)) (halfDisk s) H).congr he'.symm
  have hi : InjOn G (halfDisk s) := by
    intro w hw v hv hEq
    rw [he' hw,he' hv] at hEq
    have hrot : ζ⁻¹*f w=ζ⁻¹*f v := by
      rw [←QuantumZipper.CA.cayley_cayleyInv
        (show ζ⁻¹*f w≠1 from by intro he;have hm:=hMap' hw;rw [he] at hm;simp at hm),hEq,
        QuantumZipper.CA.cayley_cayleyInv
        (show ζ⁻¹*f v≠1 from by intro he;have hm:=hMap' hv;rw [he] at hm;simp at hm)]
    exact hInj ⟨hw.1,ball_subset_ball hsr.le hw.2⟩ ⟨hv.1,ball_subset_ball hsr.le hv.2⟩
      (mul_left_cancel₀ (inv_ne_zero hζ0) hrot)
  exact ⟨s,hs,hsr,G,hG,he',hReal',hM,hi,
    N4_6PositiveReal.reflected_deriv_positive (x:=0) hs hG hReal'
      (fun w hw=>hM ⟨hw.2,hw.1⟩) (fun w hw v hv hh=>hi ⟨hw.2,hw.1⟩ ⟨hv.2,hv.1⟩ hh)⟩

end IGBlueprint.Lib.N27_5DiskAccess

#print axioms IGBlueprint.Lib.N27_5DiskAccess.extension_of_norm_limit
#print axioms IGBlueprint.Lib.N27_5DiskAccess.positive_transition
