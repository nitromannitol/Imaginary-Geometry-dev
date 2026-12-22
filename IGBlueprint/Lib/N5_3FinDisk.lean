import IGBlueprint.Lib.N5_3LiftEndPair
import IGBlueprint.Lib.N5_3LiftRoundChart
import IGBlueprint.Lib.N6_6Compose

/-! The closed half-plane on the sphere and the closed round disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint
open QuantumZipper.CA (cayley cayleyInv)

/-- The Cayley map on the closed half-plane, with `pole` sent to `1`. -/
def toRound (x : Sph) : ℂ := x.elim 1 cayley

/-- The inverse of `toRound` on the closed disk. -/
def ofRound (z : ℂ) : Sph := if z = 1 then pole else pt (cayleyInv z)

theorem toRound_pt (z : ℂ) : toRound (pt z) = cayley z := rfl
theorem toRound_pole : toRound pole = 1 := rfl

theorem closed_half_cases {x : Sph} (hx : x ∈ closure half) :
    x = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ x = pt z := by
  have hc : IsClosed ((pt '' {z : ℂ | z.im < 0})ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)).isClosed_compl
  have hs : half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have e : w = z := OnePoint.coe_injective he
    subst e
    exact lt_asymm (show 0 < w.im from hz) hw
  have h := closure_minimal hs hc hx
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z,not_lt.1 fun hz => h ⟨z,hz,rfl⟩,rfl⟩

theorem toRound_eq {x : Sph} (hx : x ∈ closure half) : toRound x = 1 - 2*I*N4_5D.Tsph x := by
  rcases closed_half_cases hx with rfl | ⟨z,hz,rfl⟩
  · rw [toRound_pole,N4_5D.Tsph_pole]; ring
  · have h := QuantumZipper.CA.one_sub_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)
    rw [toRound_pt,N4_5D.Tsph_pt,← div_eq_mul_inv,← h]; ring

theorem continuousOn_toRound : ContinuousOn toRound (closure half) := by
  refine ContinuousOn.congr (f := fun x => 1 - 2*I*N4_5D.Tsph x) ?_ fun _ hx => toRound_eq hx
  exact continuousOn_const.sub (continuousOn_const.mul fun x hx =>
    (N4_5D.continuousAt_Tsph hx).continuousWithinAt)

theorem injOn_toRound : InjOn toRound (closure half) := by
  intro x hx y hy h
  rw [toRound_eq hx,toRound_eq hy] at h
  refine N4_5D.Tsph_inj hx hy (mul_left_cancel₀ (show 2*I ≠ 0 by simp) ?_)
  linear_combination -h

theorem norm_toRound {x : Sph} (hx : x ∈ closure half) : ‖toRound x‖ ≤ 1 := by
  rcases closed_half_cases hx with rfl | ⟨z,hz,rfl⟩
  · simp [toRound_pole]
  · exact mem_closedBall_zero_iff.1 (QuantumZipper.CA.cayley_mem_closedBall hz)

theorem toRound_mem_ball {x : Sph} (hx : x ∈ half) : toRound x ∈ ball (0 : ℂ) 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact QuantumZipper.CA.cayley_mem_ball hz

theorem ofRound_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : ofRound z ∈ closure half := by
  unfold ofRound
  split_ifs with h
  · exact N17_2Chart.pole_mem
  · exact N6_1.pt_mem_closure_half' (QuantumZipper.CA.cayleyInv_mem_Hbar (mem_closedBall_zero_iff.2 hz))

theorem ofRound_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ofRound z = pt (cayleyInv z) := by
  refine ite_eq_right fun h => ?_
  subst h
  simp at hz

theorem ofRound_mem_half {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ofRound z ∈ half := by
  rw [ofRound_ball hz]
  exact ⟨_,QuantumZipper.CA.cayleyInv_mem_H hz,rfl⟩

theorem toRound_ofRound (z : ℂ) : toRound (ofRound z) = z := by
  unfold ofRound
  split_ifs with h
  · exact h.symm
  · exact QuantumZipper.CA.cayley_cayleyInv h

theorem ofRound_toRound {x : Sph} (hx : x ∈ closure half) : ofRound (toRound x) = x :=
  injOn_toRound (ofRound_mem (norm_toRound hx)) hx (toRound_ofRound _)

theorem continuousOn_ofRound : ContinuousOn ofRound (closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases h : z = 1
  · subst h
    have h1 : ofRound 1 = pole := ite_eq_left rfl
    have h2 : Tendsto (fun w => pt (cayleyInv w)) (𝓝[≠] 1) (𝓝 pole) :=
      N1_1.tendsto_pole_of_norm (tendsto_norm_atTop_iff_cobounded.2 QuantumZipper.CA.tendsto_cayleyInv_nhdsNE_one)
    have h3 : ContinuousAt ofRound 1 := by
      rw [continuousAt_iff_punctured_nhds,h1]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (ite_eq_right hw).symm
    exact h3.continuousWithinAt
  · have h3 : ContinuousAt (fun w => pt (cayleyInv w)) z :=
      OnePoint.continuous_coe.continuousAt.comp
        (QuantumZipper.CA.differentiableAt_cayleyInv h).continuousAt
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds h] with w hw using (ite_eq_right hw).symm

theorem toRound_real_re (x : ℝ) : (toRound (realPt x)).re = 1 - 2/(x^2+1) := by
  have h := toRound_eq (N9_8.realPt_mem_closure_half x)
  rw [h,show N4_5D.Tsph (realPt x) = ((x:ℂ)+I)⁻¹ from rfl]
  simp only [sub_re,one_re,mul_re,mul_im,inv_re,inv_im,normSq_apply,add_re,add_im,ofReal_re,ofReal_im,
    I_re,I_im,re_ofNat,im_ofNat]
  ring

theorem norm_real_round (x : ℝ) : ‖toRound (realPt x)‖ = 1 := by
  refine le_antisymm (norm_toRound (N9_8.realPt_mem_closure_half x)) (not_lt.1 fun h => ?_)
  have h1 := ofRound_mem_half (mem_ball_zero_iff.2 h)
  rw [ofRound_toRound (N9_8.realPt_mem_closure_half x)] at h1
  obtain ⟨z,hz,he⟩ := h1
  have e : z = (x:ℂ) := OnePoint.coe_injective he
  rw [e] at hz
  exact lt_irrefl (0:ℝ) (by simpa using (show 0 < (x:ℂ).im from hz))

theorem toRound_zero : toRound (pt 0) = -1 := by
  rw [toRound_pt]; unfold cayley; simp [I_ne_zero]

theorem real_re_lt {x y : ℝ} (h : |x| < |y|) :
    (toRound (realPt x)).re < (toRound (realPt y)).re := by
  rw [toRound_real_re,toRound_real_re]
  have := sq_lt_sq.2 h
  exact sub_lt_sub_left (div_lt_div_of_pos_left two_pos (by positivity) (by linarith)) _

theorem real_re_lt_one (x : ℝ) : (toRound (realPt x)).re < 1 := by
  rw [toRound_real_re]
  exact sub_lt_self _ (by positivity)

end IGBlueprint.Lib.N5_3Fin
