import IGBlueprint.Lib.N59_2ReflectedUniform
import IGBlueprint.Lib.N27_5PushProfiles
import IGBlueprint.Lib.N59_2RealCompositionBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped ContDiff
open ComplexConjugate
namespace IGBlueprint.Lib.N27_5ReflectedProfiles
open N28_3 N59_2 N27_5CollarProfiles N27_5PushProfiles

/-- The actual Jacobian-pushed thin tests retain uniform H³ bounds under
any regular reflected inverse chart once their supports are uniformly
compact and remain over its real collar. -/
theorem local_reflected_profile_norm_uniform {U V : Window} {F G : ℂ→ℂ} {x ε : ℝ}
    (hF : DifferentiableOn ℂ F (ball (x:ℂ) ε)) (hFi : InjOn F (ball (x:ℂ) ε))
    (href : ∀ z∈ball (x:ℂ) ε,F (conj z)=conj (F z))
    (hG : DifferentiableOn ℂ G (points V))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈ball (x:ℂ) ε,F w∈points V → G (F w)=w)
    {P : Test V→Test U}
    (hPs : ∀ φ,tsupport (P φ : ℂ→ℝ)⊆G '' points V)
    (hPj : ∀ (φ : Test V) z,z∈points V → P φ (G z)*‖deriv G z‖^2=φ z)
    {L : Set ℂ} (hL : IsCompact L)
    (hbase : ∀ z∈L,(z.re:ℂ)∈ball (x:ℂ) ε)
    (Φ : ℕ→PlaneTest) {B : ℝ} (hB : ∀ n,sobolevSq 3 (Φ n)≤B)
    (hS : ∀ᶠ n in atTop,tsupport (localThin (Φ n) n)⊆points V ∧
      tsupport (rescaleTest (P (asTest V (localThin (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L) :
    ∃ C : ℝ,∀ᶠ n in atTop,
      sobolevSq 3 (rescaleTest (P (asTest V (localThin (Φ n) n))) (by positivity : 0<(2:ℝ)^n))≤C := by
  let O := restoreHeight ⁻¹' ball (x:ℂ) ε
  have hO : IsOpen O := isOpen_ball.preimage contDiff_restoreHeight.continuous
  have hO0 : ({0}:Set ℝ)×ˢL⊆O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have ht' : t=0 := ht
    subst t
    have he : restoreHeight (0,z)=(z.re:ℂ) := by apply Complex.ext <;> simp
    change restoreHeight (0,z)∈ball (x:ℂ) ε
    rw [he]
    exact hbase z hz
  obtain ⟨W,N,hW,hN,hW0,hNL,hWN⟩ := generalized_tube_lemma isCompact_singleton hL hO hO0
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (hW0 (mem_singleton 0)))
  let r₀ := min (r/2) 1
  have hr₀ : 0<r₀ := lt_min (by positivity) zero_lt_one
  have hr1 : r₀≤1 := min_le_right _ _
  have hmap (t : ℝ) (ht : t∈Icc 0 r₀) (z : ℂ) (hz : z∈L) : restoreHeight (t,z)∈ball (x:ℂ) ε := by
    apply hWN
    refine ⟨hrW ?_,hNL hz⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have hh := ht.2.trans (min_le_left (r/2) 1)
    linarith
  obtain ⟨D,hD,δ,hδ,hbounds⟩ := reflected_uniform_bounds hF hFi href hL hr₀ hr1 hmap
  let C := (2*Real.pi)^8*(81*((48*D^4)^2*4/δ)*(256*(2*Real.pi)^6))
  have hC : 0≤C := by dsimp [C]; positivity
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
  refine ⟨C*B,?_⟩
  filter_upwards [hS,hlim.eventually (Iio_mem_nhds hr₀)] with n hn hnsmall
  let d := (2:ℝ)^n
  have hd : 0<d := by dsimp [d]; positivity
  let t := d⁻¹
  have ht : t∈Ioc 0 r₀ := ⟨inv_pos.2 hd,le_of_lt hnsmall⟩
  let T := verticalScale t ht.1.ne'
  let A := T ⁻¹' ball (x:ℂ) ε
  have hA : IsOpen A := isOpen_ball.preimage T.continuous
  have hLA : L⊆A := by
    intro z hz
    have he : restoreHeight (t,z)=T z := by apply Complex.ext <;> simp [T]
    change T z∈ball (x:ℂ) ε
    rw [←he]
    exact hmap t ⟨ht.1.le,ht.2⟩ z hz
  let f := fun z => verticalScale t⁻¹ (inv_ne_zero ht.1.ne') (F (T z))
  let w := fun z => (Complex.normSq (deriv F (T z)):ℂ)
  let Ψ := rescaleTest (P (asTest V (localThin (Φ n) n))) hd
  have hfcd : ContDiffOn ℝ 3 F (ball (x:ℂ) ε) := (hF.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hFder : ContDiffOn ℝ 3 (deriv F) (ball (x:ℂ) ε) := ((hF.deriv isOpen_ball).contDiffOn isOpen_ball).restrict_scalars ℝ
  have htc : ContDiff ℝ 3 T := T.toContinuousLinearMap.contDiff
  have hf : ContDiffOn ℝ 3 f A := (verticalScale t⁻¹ (inv_ne_zero ht.1.ne')).toContinuousLinearMap.contDiff.comp_contDiffOn
    (hfcd.comp htc.contDiffOn (fun z hz => hz))
  have hnorm : ContDiff ℝ 3 Complex.normSq := by
    rw [show Complex.normSq=(fun z : ℂ => z.re^2+z.im^2) from funext fun z => by rw [Complex.normSq_apply]; ring]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hw : ContDiffOn ℝ 3 w A := (Complex.ofRealCLM.contDiff.comp hnorm).comp_contDiffOn
    (hFder.comp htc.contDiffOn (fun z hz => hz))
  have hfi : InjOn f L := by
    intro z hz v hv he
    apply T.injective
    apply hFi (hLA hz) (hLA hv)
    exact (verticalScale t⁻¹ (inv_ne_zero ht.1.ne')).injective he
  have he (z : ℂ) (hz : z∈A) : (Ψ z:ℂ)=w z*((Φ n) (f z):ℂ) := by
    have hrest : restoreHeight (d⁻¹,z)=T z := by apply Complex.ext <;> simp [T,t]
    have hz' : restoreHeight (d⁻¹,z)∈ball (x:ℂ) ε := by rw [hrest]; exact hz
    have h := rescaled_push_profile isOpen_ball hF hG hFG hGF hPs hPj (Φ n) n hn.1 hz'
    change Ψ z=Φ n (verticalScale d hd.ne' (F (T z)))*‖deriv F (T z)‖^2 at h
    have hscale : verticalScale d hd.ne'=verticalScale t⁻¹ (inv_ne_zero ht.1.ne') := by ext v <;> simp [t]
    rw [hscale,←Complex.normSq_eq_norm_sq] at h
    simpa [f,w,mul_comm] using congrArg Complex.ofReal h
  have hB' := real_weighted_comp_H3 hL hA hLA hn.2 he hf hw hfi hD hδ
    (fun z hz j _ hj => (hbounds t ht z hz).1 j hj |>.1)
    (fun z hz j hj => (hbounds t ht z hz).1 j hj |>.2) (fun z hz => (hbounds t ht z hz).2)
  exact hB'.trans (mul_le_mul_of_nonneg_left (hB n) hC)

end IGBlueprint.Lib.N27_5ReflectedProfiles

#print axioms IGBlueprint.Lib.N27_5ReflectedProfiles.local_reflected_profile_norm_uniform
