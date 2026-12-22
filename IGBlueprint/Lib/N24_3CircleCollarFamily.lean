import LQGMetric.Papers.GM.S2.Bilip
import IGBlueprint.Lib.N24_3ReflectionBound
import IGBlueprint.Lib.N24_3UniformNonzero
import IGBlueprint.Lib.N74_1Circle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar

/-- A fixed reflected annulus fits in a full angular collar, with a
quantitative positive inner radius. -/
theorem exists_annulus_in_full_collar {δ : ℝ} (hδ : 0<δ) :
    ∃ r>0,r<1 ∧ {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}⊆V (-Real.pi) Real.pi δ := by
  let r := (1+δ/2)⁻¹
  have hr : 0< r := by dsimp [r];positivity
  have hr1 : r<1 := by dsimp [r];apply inv_lt_one_of_one_lt₀;linarith
  have hrlo : 1-δ< r := by
    dsimp [r]
    rw [inv_eq_one_div,lt_div_iff₀ (by positivity : 0< 1+δ/2)]
    nlinarith
  refine ⟨r,hr,hr1,?_⟩
  intro z hz
  have hz0 := norm_pos_iff.1 (hr.trans hz.1)
  let w := z/(‖z‖:ℂ)
  have hw : ‖w‖=1 := by rw [show w=z/(‖z‖:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_pos_iff.2 hz0).ne']
  have ha : Complex.arg w∈Icc (-Real.pi) Real.pi := ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  apply ball_subset_V ha
  rw [IGBlueprint.Lib.N74_1Full.cis_arg hw,mem_ball,dist_eq_norm]
  have hzw : z=(‖z‖:ℂ)*w := by dsimp [w];field_simp [Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hz0).ne']
  have he : z-w=((‖z‖-1:ℝ):ℂ)*w := by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,←hzw]
  rw [he,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  have hhi : ‖z‖<1+δ/2 := by simpa only [r,inv_inv] using hz.2
  constructor <;> linarith [hz.1]

/-- The boundary and derivative values of the actual reflected
transitions converge when the common inner and outer reflection
bounds are available. This applies to moving arguments on the
circle without needing joint boundary convergence of physical charts. -/
theorem reflected_transition_moving_limit {r m : ℝ} (hr : 0< r) (hr1 : r<1)
    (hm : 0< m) (hm1 : m≤1) {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    (hFd : ∀ n,DifferentiableOn ℂ (F n) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hF₀d : DifferentiableOn ℂ F₀ {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hunit : ∀ n z,‖z‖=1→‖F n z‖=1)
    (hinner : ∀ n z,r<‖z‖→‖z‖<1→ m≤‖F n z‖ ∧ ‖F n z‖<1)
    (houter : ∀ n z,1<‖z‖→‖z‖< r⁻¹→1<‖F n z‖)
    (hlim : ∀ z,r<‖z‖→‖z‖<1→ Tendsto (fun n=>F n z) atTop (𝓝 (F₀ z)))
    {q : ℕ→ℂ} {q₀ : ℂ} (hq₀ : ‖q₀‖=1) (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n=>F n (q n)) atTop (𝓝 (F₀ q₀)) ∧
    Tendsto (fun n=>deriv (F n) (q n)) atTop (𝓝 (deriv F₀ q₀)) := by
  let U : Set ℂ := {z|r<‖z‖ ∧ ‖z‖< r⁻¹}
  let I : Set ℂ := {z|r<‖z‖ ∧ ‖z‖<1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hUc : IsPreconnected U := by
    rw [show U=(LQGMetric.Blueprint.annulus (0:ℂ) r r⁻¹ : Set ℂ) by ext z;simp [U,LQGMetric.Blueprint.annulus,sub_zero]]
    exact LQGMetric.GM.Bilip.isPreconnected_annulus_zero hr.le
  have hI : IsOpen I := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hIn : I.Nonempty := ⟨(((r+1)/2:ℝ):ℂ),by
    change r<‖(((r+1)/2:ℝ):ℂ)‖ ∧ ‖(((r+1)/2:ℝ):ℂ)‖<1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    constructor <;> linarith⟩
  have hIU : I⊆U := fun z hz=>⟨hz.1,hz.2.trans ((one_lt_inv₀ hr).2 hr1)⟩
  have hbound (K : Set ℂ) (hKU : K⊆U) (_ : IsCompact K) :
      ∃ M,∀ n z,z∈K→‖F n z‖≤M :=
    ⟨m⁻¹,fun n z hz=>circle_reflection_bound hr hr1 hm hm1 (hFd n) (hunit n)
      (hinner n) (houter n) z (hKU hz)⟩
  obtain ⟨hF,hD⟩ := collar_normal_family hU hUc hI hIn hIU hFd hF₀d hbound
    (fun z hz=>hlim z hz.1 hz.2)
  have hqU : q₀∈U := by change r<‖q₀‖ ∧ ‖q₀‖< r⁻¹;rw [hq₀];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  have hq' : Tendsto q atTop (𝓝[U] q₀) := tendsto_nhdsWithin_iff.2
    ⟨hq,hq.eventually (hU.mem_nhds hqU)⟩
  exact ⟨hF.tendsto_comp (hF₀d.continuousOn q₀ hqU) hqU hq',
    hD.tendsto_comp ((hF₀d.deriv hU).continuousOn q₀ hqU) hqU hq'⟩

end IGBlueprint.Lib.N24_3
