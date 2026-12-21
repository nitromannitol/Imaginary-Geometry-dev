import IGBlueprint.Lib.N27_5DualCompletion
import IGBlueprint.Lib.N27_5OpeningLogLift
import IGBlueprint.Lib.N27_5GateChartRead

/-! The one real derivative branch at a launch fixes the exact
base secant argument for the actual incoming log opening and the
positive common-chart transition. This supplies the real anchor
for the later directed pair lift comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5GateBaseSecant
open N27_5GateLift

private theorem arg_eq_of_close {z : ℂ} {a b : ℝ} (ha : ArgOf a z) (hb : ArgOf b z)
    (h : |a-b|<fullTurn) : a=b := by
  obtain ⟨j,hj⟩ := ArcTurn.argOf_sub ha hb
  have hP : 0<fullTurn := by unfold fullTurn;positivity
  by_contra hn
  have hj0 : j≠0 := fun he=>hn (by rw [he,Int.cast_zero,zero_mul,sub_eq_zero] at hj;exact hj)
  have hj1 : (1:ℝ)≤|(j:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs hj0
  rw [hj,abs_mul,abs_of_pos hP] at h
  nlinarith

private theorem arg_upper {z : ℂ} (hz : z∈H) : z.arg∈Ioo 0 π := by
  have hi : 0<z.im := hz
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hi.le) (fun h=>hi.ne' (arg_eq_zero_iff.1 h.symm).2),
    arg_lt_pi_iff.2 (Or.inr hi.ne')⟩

/-- The normalized base divided-difference argument plus the
original upper-half-plane principal secant is the principal
secant in the target sector. The real normalization on the
single zero diagonal fixes this on the whole connected collar. -/
theorem base_principal_arg {f : ℂ→ℂ} {A : ℂ→ℝ} {r d : ℝ} (hr : 0<r)
    (hA : ContinuousOn A (ball (0:ℂ) r)) (hA0 : A 0=d)
    (hArg : ∀ z∈halfDisk r,ArgOf (A z) ((f z-f 0)/z))
    (hF : ContinuousOn f (halfDisk r))
    (hSector : ∀ z∈halfDisk r,f z-f 0∈slitPlane ∧ (f z-f 0).arg∈Ioo d (d+π)) :
    ∀ z∈halfDisk r,(f z-f 0).arg=z.arg+A z := by
  let U := halfDisk r
  have hU : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hArgC : ContinuousOn (fun z : ℂ=>z.arg+A z) U :=
    (continuousOn_arg.mono (fun z hz=>Or.inr (show 0<z.im from hz.1).ne')).add
      (hA.mono inter_subset_right)
  have hFC : ContinuousOn (fun z=>(f z-f 0).arg) U :=
    continuousOn_arg.comp (hF.sub continuousOn_const) (fun z hz=>(hSector z hz).1)
  have hA' (z : ℂ) (hz : z∈U) : ArgOf (z.arg+A z) (f z-f 0) := by
    have hz0 : z≠0 := fun h=>by have hi : 0<z.im:=hz.1;rw [h,zero_im] at hi;exact lt_irrefl _ hi
    have h := N27_2.arg_mul (N4_2.argOf_arg hz0) (hArg z hz)
    rwa [mul_comm z,div_mul_cancel₀ _ hz0] at h
  have hP' (z : ℂ) (hz : z∈U) : ArgOf ((f z-f 0).arg) (f z-f 0) :=
    N4_2.argOf_arg (fun he=>(hA' z hz).1 he)
  have hNear := (hA.continuousAt (ball_mem_nhds _ hr)).tendsto.eventually (ball_mem_nhds (A 0) (by positivity : 0<π/2))
  obtain ⟨ε,hε,hNear⟩ := Metric.eventually_nhds_iff.1 hNear
  let δ := min r ε/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδr : δ<r := by dsimp [δ];linarith [min_le_left r ε]
  have hδε : δ<ε := by dsimp [δ];linarith [min_le_right r ε]
  let z₀ : ℂ := (δ:ℂ)*I
  have hz₀ : z₀∈U := by
    refine ⟨?_,?_⟩
    · change 0<z₀.im
      simp [z₀,hδ]
    · rw [mem_ball_zero_iff,z₀,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      exact hδr
  have hzε : dist z₀ 0<ε := by
    rw [dist_zero_right,z₀,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    exact hδε
  have hClose := hNear hzε
  rw [mem_ball,Real.dist_eq,hA0,abs_lt] at hClose
  have h1 := arg_upper hz₀.1
  have h2 := (hSector z₀ hz₀).2
  have hSmall : |z₀.arg+A z₀-(f z₀-f 0).arg|<fullTurn := by
    unfold fullTurn
    rw [abs_lt]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hClose.1,hClose.2,Real.pi_pos]
  have hAnchor := arg_eq_of_close (hA' z₀ hz₀) (hP' z₀ hz₀) hSmall
  exact N5_3LiftBase.arg_lifts_eqOn hU hFC hArgC hP' hA' hz₀ hAnchor.symm

/-- The actual reciprocal logarithmic opening has a -π/2 base
branch, so its initial secants transport the upper principal
argument to the original right half-plane branch. -/
theorem log_opening_base_arg {W : ℂ→ℂ} {A : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hA : ContinuousOn A (ball (0:ℂ) r)) (hA0 : A 0= -(π/2))
    (hArg : ∀ z∈halfDisk r,ArgOf (A z) ((W z-W 0)/z))
    (hW : ContinuousOn W (halfDisk r)) (hRight : ∀ z∈halfDisk r,0<(W z-W 0).re) :
    ∀ z∈halfDisk r,(W z-W 0).arg=z.arg+A z := by
  apply base_principal_arg hr hA hA0 hArg hW
  intro z hz
  have hr := hRight z hz
  have he := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hr))
  exact ⟨Or.inl hr,⟨he.1,by linarith [he.2]⟩⟩

/-- The positive reflected transition fixes the analogous upper
principal base secants with the zero real branch. -/
theorem positive_transition_base_arg {T : ℂ→ℂ} {A : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hA : ContinuousOn A (ball (0:ℂ) r)) (hA0 : A 0=0)
    (hArg : ∀ z∈halfDisk r,ArgOf (A z) ((T z-T 0)/z))
    (hT : ContinuousOn T (halfDisk r)) (hUpper : ∀ z∈halfDisk r,T z∈H)
    (hReal : (T 0).im=0) :
    ∀ z∈halfDisk r,(T z-T 0).arg=z.arg+A z := by
  apply base_principal_arg hr hA hA0 hArg hT
  intro z hz
  have hi : 0<(T z-T 0).im := by rw [sub_im,hReal,sub_zero];exact hUpper z hz
  have h := arg_upper (show T z-T 0∈H from hi)
  exact ⟨Or.inr hi.ne',by simpa using h⟩

end IGBlueprint.Lib.N27_5GateBaseSecant

#print axioms IGBlueprint.Lib.N27_5GateBaseSecant.base_principal_arg
#print axioms IGBlueprint.Lib.N27_5GateBaseSecant.positive_transition_base_arg
