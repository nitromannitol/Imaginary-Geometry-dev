import IGBlueprint.Lib.N24_3MovingPoissonMark
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N24_3BankHeight

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Periodicity of the correction of a degree-one real circle lift
holds for every integer turn. -/
theorem lift_correction_int_turn {ell : ℝ→ℝ}
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn) (x : ℝ) (n : ℤ) :
    ell (x+(n:ℝ)*fullTurn)=ell x+(n:ℝ)*fullTurn := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x+((n:ℝ)+1)*fullTurn=(x+(n:ℝ)*fullTurn)+fullTurn by ring,hturn,ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := hturn (x+(-(n:ℝ)-1)*fullTurn)
    rw [show x+(-(n:ℝ)-1)*fullTurn+fullTurn=x+(-(n:ℝ))*fullTurn by ring,ih] at h
    linarith

/-- The exact boundary value of the paired Poisson jump in terms of
the two real angle increments. At a coincident access the extended
difference is zero, as follows from degree one. -/
theorem circle_poisson_difference {ell : ℝ→ℝ}
    (hm : StrictMono ell) (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn)
    (a x : ℝ) :
    (if cis x=cis a then 0 else
      (1-cis (ell x)/cis (ell a)).arg-(1-cis x/cis a).arg)
      = ((ell x-x)-(ell a-a))/2 := by
  have hdiv (u v : ℝ) : cis u/cis v=cis (u-v) := by
    rw [sub_eq_add_neg,N21_2.cis_add,SW.cis_neg,div_eq_mul_inv]
  by_cases he : cis x=cis a
  · have h : cis (x-a)=1 := by rw [←hdiv,he,div_self (show cis a≠0 from Complex.exp_ne_zero _)]
    obtain ⟨n,hn⟩ := (N21_1.cis_eq_one_iff _).1 h
    have hx : x=a+(n:ℝ)*fullTurn := by unfold fullTurn;linarith
    rw [if_pos he,hx,lift_correction_int_turn hturn]
    ring
  have hne : cis (x-a)≠1 := by
    rw [←hdiv]
    intro h
    apply he
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).1 h
  obtain ⟨n,hn⟩ := N21_1.exists_window hne
  let u := x-(n:ℝ)*fullTurn
  have hu : u-a∈Ioo 0 fullTurn := by
    constructor <;> dsimp [u,fullTurn] <;> linarith [hn.1,hn.2]
  have hua : a< u := sub_pos.1 hu.1
  have huA : u< a+fullTurn := by linarith [hu.2]
  have hu' : ell u-ell a∈Ioo 0 fullTurn := by
    refine ⟨sub_pos.2 (hm hua),?_⟩
    have hh := hm huA
    rw [hturn] at hh
    linarith
  have hx : x=u+(n:ℝ)*fullTurn := by dsimp [u];ring
  have hci : cis ((n:ℝ)*fullTurn)=1 := by
    rw [show (n:ℝ)*fullTurn=2*Real.pi*n by unfold fullTurn;ring]
    exact N21_2.cis_int n
  have hcx : cis x=cis u := by rw [hx,N21_2.cis_add,hci,mul_one]
  have hcx' : cis (ell x)=cis (ell u) := by
    rw [hx,lift_correction_int_turn hturn,N21_2.cis_add,hci,mul_one]
  rw [if_neg he,hcx,hcx',hdiv,hdiv,N21_1.arg_one_sub_cis hu',N21_1.arg_one_sub_cis hu,
    hx,lift_correction_int_turn hturn]
  ring

/-- At distinct limit accesses the Poisson difference is an ordinary
continuous principal-argument read. The positive real part removes
the possible branch discontinuity. -/
theorem moving_poisson_distinct {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    {U : Set ℂ} {a q : ℂ} {y z : ℕ→ℂ}
    (hU : IsOpen U) (ha : a∈U) (hq : q∈U)
    (ha1 : ‖a‖=1) (hq1 : ‖q‖=1) (hne : q≠a)
    (hFa : ‖F₀ a‖=1) (hFq : ‖F₀ q‖=1) (hFne : F₀ q≠F₀ a)
    (hy : Tendsto y atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 q))
    (hlim : TendstoLocallyUniformlyOn F F₀ atTop U) (hFc : ContinuousOn F₀ U) :
    Tendsto (fun n=>(1-F n (z n)/F n (y n)).arg-(1-z n/y n).arg) atTop
      (𝓝 ((1-F₀ q/F₀ a).arg-(1-q/a).arg)) := by
  have ha0 : a≠0 := norm_pos_iff.1 (by rw [ha1];norm_num)
  have hFa0 : F₀ a≠0 := norm_pos_iff.1 (by rw [hFa];norm_num)
  have hY := hlim.tendsto_comp (hFc a ha) ha
    (tendsto_nhdsWithin_iff.2 ⟨hy,hy.eventually (hU.mem_nhds ha)⟩)
  have hZ := hlim.tendsto_comp (hFc q hq) hq
    (tendsto_nhdsWithin_iff.2 ⟨hz,hz.eventually (hU.mem_nhds hq)⟩)
  have hright {v w : ℂ} (hv : ‖v‖=1) (hw : ‖w‖=1) (hne : v≠w) :
      0<(1-v/w).re := by
    have hnorm : ‖v/w‖=1 := by rw [norm_div,hv,hw,div_one]
    have hle := Complex.re_le_norm (v/w)
    rw [hnorm] at hle
    by_contra h
    have he : (v/w).re=1 := by simp only [Complex.sub_re,Complex.one_re] at h;linarith
    have him : (v/w).im=0 := by
      have hsq := Complex.sq_norm (v/w)
      rw [hnorm,Complex.normSq_apply,he] at hsq
      exact mul_self_eq_zero.1 (by nlinarith)
    have heq : v/w=1 := Complex.ext he (by simpa using him)
    exact hne ((div_eq_one_iff_eq (norm_pos_iff.1 (by rw [hw];norm_num))).1 heq)
  have hm₁ : (1-F₀ q/F₀ a)∈Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hright hFq hFa hFne))
  have hm₂ : (1-q/a)∈Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hright hq1 ha1 hne))
  exact ((Complex.continuousAt_arg hm₁).tendsto.comp
    (tendsto_const_nhds.sub (hZ.div hY hFa0))).sub
    ((Complex.continuousAt_arg hm₂).tendsto.comp (tendsto_const_nhds.sub (hz.div hy ha0)))

end IGBlueprint.Lib.N24_3
