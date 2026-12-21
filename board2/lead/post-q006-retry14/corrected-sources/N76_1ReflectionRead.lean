import IGBlueprint.Lib.N76_1Reflection
import IGBlueprint.Lib.N76_1CirclePatch
import IGBlueprint.Lib.N76_1CircleRead
import IGBlueprint.Lib.N2_3Patch
import QuantumZipper.Proofs.GFF.K3.HarmonicPart

/-! On a real centered circle the actual symmetric disk field doubles
the covariance, with a literal square-root-two relation before taking
any limit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper
open scoped ComplexConjugate Classical

namespace IGBlueprint.Lib.N76_1ReflectionRead

open N76_1CircleRead N76_1Reflection N76_1CirclePatch

/-- The normalized planar radial mollifier is conjugation invariant. -/
theorem bump_conj (t : ℝ) (z : ℂ) : scaledBump t (conj z)=scaledBump t z := by
  unfold scaledBump
  rw [show conj z/(t:ℂ)=conj (z/(t:ℂ)) by simp [map_div₀,Complex.conj_ofReal],Complex.norm_conj]

/-- The literal smooth kernel of every real-centered circle is
conjugation invariant at all smoothing widths. -/
theorem real_kernel_conj (t x r : ℝ) (z : ℂ) :
    circleKernel t ((x:ℂ),r) (conj z)=circleKernel t ((x:ℂ),r) z := by
  let f (v : ℂ) := scaledBump t (conj z-v)
  let g (v : ℂ) := scaledBump t (z-v)
  have hf : Measurable f := ((scaledBump_smooth t).continuous.comp (continuous_const.sub continuous_id)).measurable
  have hg : Measurable g := ((scaledBump_smooth t).continuous.comp (continuous_const.sub continuous_id)).measurable
  change Real.circleAverage f (x:ℂ) r=Real.circleAverage g (x:ℂ) r
  rw [←CoordReg.integral_circleUnif_eq_circleAverage hf,←CoordReg.integral_circleUnif_eq_circleAverage hg]
  rw [←K3.integral_circleUnif_conj (t:=x) (r:=r) hf]
  apply integral_congr_ae
  filter_upwards with v
  change scaledBump t (conj z-conj v)=scaledBump t (z-v)
  rw [←map_sub (starRingEnd ℂ),bump_conj]

/-- Every valid literal real circle test has exactly the reflected
distribution pairing prescribed by the frozen symmetrization. -/
theorem reflected_circleTerm (h : Fld dWin) (x r : ℝ) (n : ℕ) :
    circleTerm (reflectedDisk h) (x:ℂ) r n=Real.sqrt 2*circleTerm h (x:ℂ) r n := by
  unfold circleTerm
  split_ifs with hg
  · let t : ℝ := ((n:ℝ)+1)⁻¹
    have ht : 0<t := by dsimp [t];positivity
    let φ : Test dWin := circleTest (U:=dWin) (x:ℂ) r n
    have hsup : tsupport (circleKernel t ((x:ℂ),r))⊆points dWin := by
      have he := circleKernel_support ht ((x:ℂ),r)
      rw [abs_of_pos hg.1] at he
      exact he.trans hg.2
    have hφ (z : ℂ) : φ z=circleKernel t ((x:ℂ),r) z := by
      change asTest dWin (circleKernel t ((x:ℂ),r)) z=_
      exact Classical.epsilon_spec (show ∃ ψ : Test dWin,∀ w,ψ w=circleKernel t ((x:ℂ),r) w from
        ⟨⟨circleKernel t ((x:ℂ),r),circleKernel_smooth ht _,circleKernel_compact ht _,hsup⟩,fun _=>rfl⟩) z
    have he : (fun z=>φ (star z))=(φ:ℂ→ℝ) := by
      funext z
      rw [hφ,hφ]
      exact real_kernel_conj t x r z
    change reflectedDisk h φ=Real.sqrt 2*h φ
    have hRef : reflectedDisk h φ=(h φ+h (asTest dWin (fun z=>φ (star z))))/Real.sqrt 2 := by
      rw [conj_asTest disk_conj]
      exact reflected_choice_apply disk_conj h φ
    rw [hRef,he,N2_3.asTest_self]
    have h2 := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))).2
    calc h φ+h φ=2*h φ := by ring
      _=(Real.sqrt 2)^2*h φ := by rw [h2]
      _=Real.sqrt 2*h φ*Real.sqrt 2 := by ring
  · ring

/-- At every real center where the original guarded sequence has its
actual limit, the reflected disk sequence has the same limit multiplied
by square root two. -/
theorem reflected_quantumCircle (h : Fld dWin) (x r : ℝ) {v : ℝ}
    (hv : Tendsto (circleTerm h (x:ℂ) r) atTop (𝓝 v)) :
    Tendsto (circleTerm (reflectedDisk h) (x:ℂ) r) atTop (𝓝 (Real.sqrt 2*v)) ∧
    quantumCircle (reflectedDisk h) (x:ℂ) r=Real.sqrt 2*quantumCircle h (x:ℂ) r := by
  have hlim : Tendsto (circleTerm (reflectedDisk h) (x:ℂ) r) atTop (𝓝 (Real.sqrt 2*v)) :=
    (hv.const_mul (Real.sqrt 2)).congr fun n=>(reflected_circleTerm h x r n).symm
  exact ⟨hlim,by unfold quantumCircle;rw [scalarLimit_eq hv,scalarLimit_eq hlim]⟩

end IGBlueprint.Lib.N76_1ReflectionRead

#print axioms IGBlueprint.Lib.N76_1ReflectionRead.bump_conj
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.real_kernel_conj
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.reflected_circleTerm
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.reflected_quantumCircle
