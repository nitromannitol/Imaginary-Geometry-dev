import IGBlueprint.Lib.N21_3Drift
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib GapPath

/-- Every interior angle has an old-boundary trajectory on a sufficiently
short two-sided window. Its relative angle stays uniformly near the chosen interior value. -/
theorem exists_local_old_path {e : PlaneRay} (hU : Continuous e.U) (t x : ℝ)
    (hx : x ∈ Ioo 0 fullTurn) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ g : ℝ → ℝ,
      (∀ u ∈ Icc (t-δ) (t+δ), |g u+e.U u-x|<η) ∧
      (∀ u ∈ Icc (t-δ) (t+δ), g u+e.U u∈Ioo 0 fullTurn ∧
        HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc (t-δ) (t+δ)) u) := by
  let ε := min (η/4) (min (x/4) ((fullTurn-x)/4))
  have hε : 0 < ε := by unfold ε; exact lt_min (by positivity) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hεη : 4*ε≤η := by unfold ε; linarith [min_le_left (η/4) (min (x/4) ((fullTurn-x)/4))]
  have hεx : 4*ε≤x := by unfold ε; linarith [(min_le_right (η/4) (min (x/4) ((fullTurn-x)/4))).trans (min_le_left _ _)]
  have hεy : 4*ε≤fullTurn-x := by unfold ε; linarith [(min_le_right (η/4) (min (x/4) ((fullTurn-x)/4))).trans (min_le_right _ _)]
  have hεπ : ε<π := by unfold fullTurn at hεy; linarith [Real.pi_pos]
  obtain ⟨K,hK⟩ := lipschitzWith_sDrift (L:=0) hε hεπ
  let M := Real.cot (ε/2)+π
  have hM (y : ℝ) : |sDrift ε 0 y|≤M := by simpa [M] using abs_sDrift_le (L:=0) le_rfl hε hεπ y
  have hM0 := (abs_nonneg _).trans (hM 0)
  obtain ⟨r,hr,hUr⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x:=t)) ε hε
  let δ := min (r/2) (ε/(2*(M+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδr : δ<r := by unfold δ; linarith [min_le_left (r/2) (ε/(2*(M+1)))]
  have hδM : M*(2*δ)<ε := by
    have hh : δ≤ε/(2*(M+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  let s := t-δ
  let w (v : ℝ) := e.U (s+v)
  obtain ⟨v,hv0,hvd⟩ := exists_unc_sol hK hM (hU.comp (continuous_const.add continuous_id)) (T:=2*δ) (by positivity) (x-e.U s)
  let g (u : ℝ) := v (u-s)
  have hsub (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : u-s∈Icc 0 (2*δ) := by
    exact ⟨by dsimp [s]; linarith [hu.1],by dsimp [s]; linarith [hu.2]⟩
  have hUclose (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : |e.U u-e.U t|<ε := by
    apply hUr
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2]
  have hsclose : |e.U s-e.U t|<ε := hUclose s ⟨le_rfl,by dsimp [s];linarith⟩
  have hnear (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : |g u+e.U u-x|<3*ε := by
    have hd := (convex_Icc (0:ℝ) (2*δ)).norm_image_sub_le_of_norm_hasDerivWithin_le hvd
      (fun y _=>by simpa [Real.norm_eq_abs] using hM (v y+w y)) (show (0:ℝ)∈Icc 0 (2*δ) from ⟨le_rfl,by positivity⟩) (hsub u hu)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hv0,abs_of_nonneg (hsub u hu).1] at hd
    have h1 : |g u-(x-e.U s)|<ε := hd.trans_lt ( (mul_le_mul_of_nonneg_left (hsub u hu).2 hM0).trans_lt hδM)
    have he : g u+e.U u-x=(g u-(x-e.U s))+(e.U u-e.U t)-(e.U s-e.U t) := by ring
    rw [he]
    exact (abs_sub _ _).trans_lt (by have hh := abs_add_le (g u-(x-e.U s)) (e.U u-e.U t); linarith [hUclose u hu])
  refine ⟨δ,hδ,g,fun u hu=>(hnear u hu).trans (by linarith),?_⟩
  intro u hu
  have hh := abs_lt.1 (hnear u hu)
  have hm : g u+e.U u∈Icc ε (2*π-ε) := by
    unfold fullTurn at hεy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  refine ⟨⟨hε.trans_le hm.1,by unfold fullTurn;linarith [hm.2]⟩,?_⟩
  have hd := (hvd (u-s) (hsub u hu)).comp u ((hasDerivAt_id u).sub_const s).hasDerivWithinAt (fun y hy=>hsub y hy)
  simpa [Function.comp_def,g,w,sDrift_of_mem (L:=0) le_rfl hε hm,show s+(u-s)=u by ring] using hd

end IGBlueprint.Lib.N21_3
