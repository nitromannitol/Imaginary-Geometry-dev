import IGBlueprint.Lib.N20_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The disk Harnack inequality in an arbitrary interior ball,
with a uniform factor at points in its half-radius ball. -/
theorem im_lower_halfBall {f : ℂ→ℂ} {x y : ℂ} {r : ℝ} (hr : 0<r)
    (hf : DifferentiableOn ℂ f (ball x r))
    (hm : ∀ z∈ball x r,0<(f z).im) (hy : dist y x≤r/2) : (f x).im/3≤(f y).im := by
  let S := fun z : ℂ=>x+(r:ℂ)*z
  have hS : MapsTo S (ball 0 1) (ball x r) := by
    intro z hz
    rw [mem_ball,Complex.dist_eq,show S z-x=(r:ℂ)*z by dsimp [S];ring,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  let g := fun z=> -I*f (S z)+(f x).re*I
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    ((hf.comp ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).differentiableOn hS).const_mul _).add_const _
  have hg0 : g 0=((f x).im:ℂ) := by
    apply Complex.ext <;> simp [g,S,Complex.mul_re,Complex.mul_im]
  have hgre (z : ℂ) (hz : z∈ball 0 1) : 0≤(g z).re := by
    simpa [g,Complex.mul_re] using (hm _ (hS hz)).le
  let w := (y-x)/(r:ℂ)
  have hw : ‖w‖≤1/2 := by
    rw [show ‖w‖=dist y x/r by simp [w,norm_div,Complex.dist_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]]
    exact (div_le_iff₀ hr).2 (by linarith)
  have hw' : ‖w‖<1 := hw.trans_lt (by norm_num)
  have h := N20_1.harnack_re (hm x (mem_ball_self hr)) hg hg0 hgre hw'
  have hSy : S w=y := by dsimp [S,w];field_simp [Complex.ofReal_ne_zero.2 hr.ne'] <;> ring
  have he : (g w).re=(f y).im := by simp [g,hSy,Complex.mul_re]
  rw [he] at h
  have hbound : (1:ℝ)/3≤(1-‖w‖)/(1+‖w‖) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc (f x).im/3=(f x).im*(1/3) := by ring
    _≤(f x).im*((1-‖w‖)/(1+‖w‖)) := mul_le_mul_of_nonneg_left hbound (hm _ (mem_ball_self hr)).le
    _≤(f y).im := by rwa [mul_div_assoc] at h

/-- A family of holomorphic self-upper-side maps has a uniform positive
imaginary lower bound at every point of a connected common domain,
if it has such a bound at a single point. No parameter compactness or
boundary smoothness is needed. -/
theorem uniform_im_lower_of_connected {ι : Type} {f : ι→ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ∀ i,DifferentiableOn ℂ (f i) U) (hm : ∀ i,∀ z∈U,0<(f i z).im)
    {x : ℂ} (hx : x∈U) {δ : ℝ} (hδ : 0<δ) (hbound : ∀ i,δ≤(f i x).im) :
    ∀ y∈U,∃ b>0,∀ i,b≤(f i y).im := by
  let E : Set ℂ := {y∈U|∃ b>0,∀ i,b≤(f i y).im}
  have hE : IsOpen E := by
    apply Metric.isOpen_iff.2
    rintro z ⟨hz,b,hb,hbz⟩
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hU z hz
    refine ⟨r/2,by positivity,?_⟩
    intro w hw
    have hwr : dist w z<r/2 := hw
    refine ⟨hball (ball_subset_ball (by linarith) hw),b/3,by positivity,?_⟩
    intro i
    exact (by linarith [hbz i] : b/3≤(f i z).im/3).trans
      (im_lower_halfBall hr ((hf i).mono hball) (fun u hu=>hm i u (hball hu)) hwr.le)
  have hEcl : closure E∩U⊆E := by
    rintro z ⟨hz,hzU⟩
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hU z hzU
    obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.1 hz (r/4) (by positivity)
    obtain ⟨hwU,b,hb,hbw⟩ := hw
    have hsmall : ball w (r/2)⊆U := by
      intro u hu
      apply hball
      rw [mem_ball] at hu ⊢
      calc dist u z≤dist u w+dist w z := dist_triangle _ _ _
        _<r := by rw [dist_comm w z];linarith
    refine ⟨hzU,b/3,by positivity,?_⟩
    intro i
    exact (by linarith [hbw i] : b/3≤(f i w).im/3).trans
      (im_lower_halfBall (by positivity : 0<r/2) ((hf i).mono hsmall)
        (fun u hu=>hm i u (hsmall hu)) (by linarith))
  have hEU : U⊆E := hUc.subset_of_closure_inter_subset hE (by exact ⟨x,hx,⟨hx,δ,hδ,hbound⟩⟩) hEcl
  exact fun y hy=>(hEU hy).2

end IGBlueprint.Lib.N25_6
