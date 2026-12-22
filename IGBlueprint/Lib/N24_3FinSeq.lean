import IGBlueprint.Lib.N24_3FinTopo

/-! # Node 24.3: continuity of the exterior charts in the hull

Hausdorff convergence `HConv (K n) K` of hulls gives convergence of the capacity, of the chart,
of its inverse and of the angle correction `turn`, at convergent arguments. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- Continuous functions with equal exponentials on a preconnected set agree if they agree once. -/
theorem eqOn_of_exp {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {a b : X → ℂ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (he : ∀ x ∈ S, Complex.exp (a x) = Complex.exp (b x))
    {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : a x₀ = b x₀) : EqOn a b S := by
  have hdisc : DiscreteTopology (range (Int.cast : ℤ → ℝ)) :=
    (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).symm.isEmbedding.discreteTopology
  have key : ∀ x ∈ S, ∃ n : ℤ, a x = b x + n*(2*π*Complex.I) := fun x hx =>
    Complex.exp_eq_exp_iff_exists_int.1 (he x hx)
  have hval : ∀ x ∈ S, ∀ n : ℤ, a x = b x + n*(2*π*Complex.I) → (a x-b x).im/(2*π) = n := fun x hx n hn => by
    rw [hn]
    have : (b x + (n : ℂ)*(2*π*Complex.I) - b x).im = n*(2*π) := by simp
    rw [this]; field_simp
  have hc : ContinuousOn (fun x => (a x-b x).im/(2*π)) S :=
    (Complex.continuous_im.comp_continuousOn (ha.sub hb)).div_const _
  intro x hx
  have h1 := hS.constant_of_mapsTo (T := range (Int.cast : ℤ → ℝ)) ⟨hdisc⟩ hc
    (fun y hy => by obtain ⟨n,hn⟩ := key y hy; exact ⟨n,(hval y hy n hn).symm⟩) hx hx₀
  obtain ⟨n,hn⟩ := key x hx
  simp only [hval x hx n hn,h0,sub_self,Complex.zero_im,zero_div] at h1
  rw [hn,show n = 0 by exact_mod_cast h1]; simp

/-- Normalized logarithms converge with the functions. -/
theorem log_tendsto {p ℓ : ℕ → ℂ → ℂ} {p₀ ℓ₀ : ℂ → ℂ}
    (hp : TendstoLocallyUniformlyOn p p₀ atTop (ball 0 1)) (hc : ∀ n, ContinuousOn (p n) (ball 0 1))
    (hℓ : ∀ n, ContinuousOn (ℓ n) (ball 0 1)) (hℓ₀ : ContinuousOn ℓ₀ (ball 0 1))
    (h0 : ∀ n, ℓ n 0 = 0) (h00 : ℓ₀ 0 = 0) (he : ∀ n, ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (ℓ n w) = p n w)
    (he0 : ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (ℓ₀ w) = p₀ w) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) : Tendsto (fun n => ℓ n (u n)) atTop (𝓝 (ℓ₀ w)) := by
  have hc₀ : ContinuousOn p₀ (ball 0 1) := (Complex.continuous_exp.comp_continuousOn hℓ₀).congr
    fun v hv => (he0 v hv).symm
  obtain ⟨r,hwr,hr1⟩ := exists_between (mem_ball_zero_iff.1 hw)
  have hrs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hwr.le
  have hne : ∀ v ∈ ball (0 : ℂ) 1, p₀ v ≠ 0 := fun v hv => he0 v hv ▸ Complex.exp_ne_zero _
  obtain ⟨v₀,hv₀,hmin⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨0,mem_closedBall_self hr0⟩
    ((hc₀.mono hrs).norm)
  have hcpos : 0 < ‖p₀ v₀‖ := norm_pos_iff.2 (hne _ (hrs hv₀))
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hp _ hrs (isCompact_closedBall _ _))
    _ (half_pos hcpos)
  have hball : ∀ᶠ n in atTop, u n ∈ closedBall (0 : ℂ) r :=
    hu.eventually (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwr)) ball_subset_closedBall)
  have hslit : ∀ n, (∀ v ∈ closedBall (0 : ℂ) r, dist (p₀ v) (p n v) < ‖p₀ v₀‖/2) →
      ∀ v ∈ closedBall (0 : ℂ) r, p n v/p₀ v ∈ Complex.slitPlane := by
    intro n hn v hv
    refine Complex.ball_one_subset_slitPlane ?_
    have h1 := hne v (hrs hv)
    have h2 : p n v/p₀ v - 1 = (p n v - p₀ v)/p₀ v := by field_simp
    rw [mem_ball,dist_eq_norm,h2,norm_div,div_lt_one (norm_pos_iff.2 h1),← dist_eq_norm,dist_comm]
    exact (hn v hv).trans_le ((half_le_self hcpos.le).trans (hmin hv))
  have hform : ∀ᶠ n in atTop, ℓ n (u n) = ℓ₀ (u n) + Complex.log (p n (u n)/p₀ (u n)) := by
    filter_upwards [hunif,hball] with n hn hun
    have hs := hslit n hn
    have hcs : ContinuousOn (fun v => ℓ₀ v + Complex.log (p n v/p₀ v)) (closedBall 0 r) :=
      (hℓ₀.mono hrs).add ((((hc n).mono hrs).div (hc₀.mono hrs) (fun v hv => hne v (hrs hv))).clog hs)
    refine eqOn_of_exp (convex_closedBall (0 : ℂ) r).isPreconnected ((hℓ n).mono hrs) hcs
      (fun v hv => ?_) (mem_closedBall_self hr0) ?_ hun
    · have h1 := hne v (hrs hv)
      rw [Complex.exp_add,he n v (hrs hv),he0 v (hrs hv),Complex.exp_log (Complex.slitPlane_ne_zero (hs v hv))]
      field_simp
    · have h1 : p n 0 = 1 := by rw [← he n 0 (mem_ball_self one_pos),h0,Complex.exp_zero]
      have h2 : p₀ 0 = 1 := by rw [← he0 0 (mem_ball_self one_pos),h00,Complex.exp_zero]
      rw [h0,h00,h1,h2]; simp
  refine Tendsto.congr' (EventuallyEq.symm hform) ?_
  have hu' : Tendsto u atTop (𝓝[ball 0 1] w) := tendsto_nhdsWithin_iff.2 ⟨hu,by
    filter_upwards [hball] with n hn using hrs hn⟩
  have h1 : Tendsto (fun n => p n (u n)/p₀ (u n)) atTop (𝓝 1) := by
    have h2 := (hp.tendsto_comp (hc₀ w hw) hw hu').div ((hc₀ w hw).tendsto.comp hu') (hne w hw)
    rwa [div_self (hne w hw)] at h2
  have h3 := ((hℓ₀ w hw).tendsto.comp hu').add
    ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h1)
  simpa using h3

/-! ### Convergence of the charts -/

/-- The reciprocal chart of a hull. -/
def R (K : Set ℂ) : ℂ → ℂ := recipChart (mapOf K)

theorem Hull.R_diff {K : Set ℂ} (h : Hull K) : DifferentiableOn ℂ (R K) (ball 0 1) :=
  N21_3.differentiableOn_recipChart h.spec h.zero
theorem Hull.R_inj {K : Set ℂ} (h : Hull K) : InjOn (R K) (ball 0 1) := N21_3.injOn_recipChart h.spec h.zero
theorem Hull.R_zero {K : Set ℂ} (h : Hull K) : R K 0 = 0 := N21_3.recipChart_zero h.spec
theorem Hull.R_eq {K : Set ℂ} (h : Hull K) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : R K w = (F K w)⁻¹ :=
  N21_3.recipChart_eq h.spec hw
theorem Hull.R_deriv {K : Set ℂ} (h : Hull K) : deriv (R K) 0 = (Real.exp (-capOf K) : ℂ) := h.spec.2.2

variable {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (h₀ : Hull K₀) (hc : HConv K K₀)
include hK h₀ hc

theorem R_tendsto : TendstoLocallyUniformlyOn (fun n => R (K n)) (R K₀) atTop (ball 0 1) :=
  N21_3.tendstoLocallyUniformlyOn_recipChart (fun n => (hK n).spec) h₀.spec (fun n => (hK n).zero) h₀.zero h₀.comp hc

theorem dR_tendsto : TendstoLocallyUniformlyOn (fun n => deriv (R (K n))) (deriv (R K₀)) atTop (ball 0 1) :=
  (R_tendsto hK h₀ hc).deriv (Eventually.of_forall fun n => (hK n).R_diff) isOpen_ball

theorem capOf_tendsto : Tendsto (fun n => capOf (K n)) atTop (𝓝 (capOf K₀)) := by
  have h1 := (dR_tendsto hK h₀ hc).tendsto_at (mem_ball_self one_pos)
  simp only [(hK _).R_deriv,h₀.R_deriv] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  simp only [Function.comp_def,Complex.ofReal_re] at h2
  have h3 := (Real.continuousAt_log (Real.exp_pos (-capOf K₀)).ne').tendsto.comp h2
  simp only [Function.comp_def,Real.log_exp] at h3
  simpa using h3.neg

theorem F_tendsto {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => F (K n) (u n)) atTop (𝓝 (F K₀ w)) := by
  have hev : ∀ᶠ n in atTop, u n ∈ (puncDisc : Set ℂ) := hu.eventually (N21_3.isOpen_puncDisc.mem_nhds hw)
  have h1 := (R_tendsto hK h₀ hc).tendsto_comp (h₀.R_diff.continuousOn w hw.1) hw.1
    (tendsto_nhdsWithin_iff.2 ⟨hu,hev.mono fun n hn => hn.1⟩)
  have h2 : R K₀ w ≠ 0 := by rw [h₀.R_eq hw]; exact inv_ne_zero (h₀.F_ne hw)
  have h3 := h1.inv₀ h2
  rw [h₀.R_eq hw,inv_inv] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with n hn
  rw [(hK n).R_eq hn,inv_inv]

theorem J_tendsto {z : ℂ} (hz : z ∈ ext K₀) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) :
    (∀ᶠ n in atTop, u n ∈ ext (K n)) ∧ Tendsto (fun n => J (K n) (u n)) atTop (𝓝 (J K₀ z)) := by
  set a := J K₀ z with ha
  have hap : a ∈ (puncDisc : Set ℂ) := h₀.J_mem hz
  have hz0 : z ≠ 0 := fun h => Hull.ext_disjoint hz (h ▸ h₀.zero)
  have hRa : R K₀ a = z⁻¹ := by rw [h₀.R_eq hap,h₀.F_J hz]
  have key : ∀ δ > 0, ∀ᶠ n in atTop, ∃ v ∈ closedBall a δ, v ∈ (puncDisc : Set ℂ) ∧ R (K n) v = (u n)⁻¹ := by
    intro δ hδ
    obtain ⟨δ',hδ',hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (N21_3.isOpen_puncDisc.mem_nhds hap)
    set r := min δ δ'
    have hr : 0 < r := lt_min hδ hδ'
    have hrs : closedBall a r ⊆ (puncDisc : Set ℂ) := (closedBall_subset_closedBall (min_le_right _ _)).trans hsub
    have hrb : closedBall a r ⊆ ball 0 1 := hrs.trans fun v hv => hv.1
    have hsph : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
    obtain ⟨v₀,hv₀,hmin⟩ := (isCompact_sphere a r).exists_isMinOn hsph
      (((h₀.R_diff.continuousOn.mono (sphere_subset_closedBall.trans hrb)).sub continuousOn_const).norm :
        ContinuousOn (fun v => ‖R K₀ v - R K₀ a‖) _)
    set m := ‖R K₀ v₀ - R K₀ a‖
    have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
      have := h₀.R_inj (hrb (sphere_subset_closedBall hv₀)) (hrb (mem_closedBall_self hr.le)) h
      rw [mem_sphere,this,dist_self] at hv₀
      exact hr.ne hv₀)
    have hunif := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 (R_tendsto hK h₀ hc) _ hrb
        (isCompact_closedBall _ _)) (m/8) (by positivity)
    have hinv : ∀ᶠ n in atTop, dist (u n)⁻¹ (R K₀ a) < m/8 := by
      rw [hRa]; exact Metric.tendsto_nhds.1 (hu.inv₀ hz0) _ (by positivity)
    filter_upwards [hunif,hinv] with n hn hn'
    have hd : DiffContOnCl ℂ (R (K n)) (ball a r) :=
      (((hK n).R_diff.mono hrb).diffContOnCl_ball subset_rfl)
    have h1 : ∀ v ∈ sphere a r, m/2 ≤ ‖R (K n) v - R (K n) a‖ := fun v hv => by
      have e1 := hn v (sphere_subset_closedBall hv)
      have e2 := hn a (mem_closedBall_self hr.le)
      have e3 : m ≤ ‖R K₀ v - R K₀ a‖ := hmin hv
      rw [dist_eq_norm] at e1 e2
      have e4 : R K₀ v - R K₀ a = (R K₀ v - R (K n) v) + (R (K n) v - R (K n) a) - (R K₀ a - R (K n) a) := by ring
      rw [e4] at e3
      have e5 := norm_sub_le ((R K₀ v - R (K n) v) + (R (K n) v - R (K n) a)) (R K₀ a - R (K n) a)
      have e6 := norm_add_le (R K₀ v - R (K n) v) (R (K n) v - R (K n) a)
      linarith
    have h2 : ∃ᶠ v in 𝓝 a, R (K n) v ≠ R (K n) a := by
      refine Filter.Frequently.filter_mono (Filter.Eventually.frequently ?_) (nhdsWithin_le_nhds (s := {a}ᶜ))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a hr)] with v hv hv'
      exact fun h => hv ((hK n).R_inj (hrb hv') (hrb (mem_closedBall_self hr.le)) h)
    have h4 := hd.ball_subset_image_closedBall hr h1 h2
    have h5 : (u n)⁻¹ ∈ ball (R (K n) a) (m/2/2) := by
      have e2 := hn a (mem_closedBall_self hr.le)
      rw [mem_ball]
      calc _ ≤ dist (u n)⁻¹ (R K₀ a) + dist (R K₀ a) (R (K n) a) := dist_triangle _ _ _
        _ < m/2/2 := by linarith
    obtain ⟨v,hv,hve⟩ := h4 h5
    exact ⟨v,closedBall_subset_closedBall (min_le_left _ _) hv,hrs hv,hve⟩
  have key2 : ∀ δ > 0, ∀ᶠ n in atTop, u n ∈ ext (K n) ∧ dist (J (K n) (u n)) a ≤ δ := by
    intro δ hδ
    filter_upwards [key δ hδ] with n hn
    obtain ⟨v,hv,hvp,hve⟩ := hn
    rw [(hK n).R_eq hvp,inv_inj] at hve
    exact ⟨hve ▸ (hK n).F_mem hvp,by rw [← hve,(hK n).J_F hvp]; exact hv⟩
  refine ⟨(key2 1 one_pos).mono fun n hn => hn.1,Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [key2 (ε/2) (half_pos hε)] with n hn
  exact hn.2.trans_lt (half_lt_self hε)

/-! ### The angle correction -/

omit hK h₀ hc

def denQ (K : Set ℂ) (w : ℂ) : ℂ := (Real.exp (capOf K) : ℂ) * dslope (R K) 0 w
def denL (K : Set ℂ) (w : ℂ) : ℂ := (Real.exp (capOf K) : ℂ) * deriv (R K) w

/-- The logarithm on the disk, zero at zero. -/
def logD (p : ℂ → ℂ) : ℂ → ℂ := Classical.epsilon fun L =>
  DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (L w) = p w

/-- The angle correction read in the disk and in the exterior domain. -/
def turnD (K : Set ℂ) (w : ℂ) : ℝ := (logD (denL K) w).im - 2*(logD (denQ K) w).im
def turn (K : Set ℂ) (z : ℂ) : ℝ := turnD K (J K z)

theorem Hull.denQ_props {K : Set ℂ} (h : Hull K) : DifferentiableOn ℂ (denQ K) (ball 0 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, denQ K w ≠ 0) ∧ denQ K 0 = 1 := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,-,-⟩ := Hull.ray_eq he
  have := N21_3.denQ_props (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
  unfold N21_3.denQ at this
  rw [h1] at this
  exact this

theorem Hull.denL_props {K : Set ℂ} (h : Hull K) : DifferentiableOn ℂ (denL K) (ball 0 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, denL K w ≠ 0) ∧ denL K 0 = 1 := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,-,-⟩ := Hull.ray_eq he
  have := N21_3.denL_props (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
  unfold N21_3.denL at this
  rw [h1] at this
  exact this

theorem logD_spec {p : ℂ → ℂ} (h : DifferentiableOn ℂ p (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, p w ≠ 0) ∧ p 0 = 1) :
    DifferentiableOn ℂ (logD p) (ball 0 1) ∧ logD p 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (logD p w) = p w :=
  Classical.epsilon_spec (N21_3.exists_log_ball h.1 h.2.1 h.2.2)

include hK h₀ hc in
theorem denQ_tendsto : TendstoLocallyUniformlyOn (fun n => denQ (K n)) (denQ K₀) atTop (ball 0 1) := by
  have h1 : TendstoLocallyUniformlyOn (fun n => dslope (R (K n)) 0) (dslope (R K₀) 0) atTop (ball 0 1) := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun B hB hBc => ?_
    obtain ⟨r,hr1,hBr⟩ : ∃ r < 1, B ⊆ ball (0 : ℂ) r := by
      rcases B.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0,one_pos,empty_subset _⟩
      · obtain ⟨v,hv,hmax⟩ := hBc.exists_isMaxOn hne continuous_norm.continuousOn
        obtain ⟨r,h1,h2⟩ := exists_between (mem_ball_zero_iff.1 (hB hv))
        exact ⟨r,h2,fun w hw => mem_ball_zero_iff.2 ((hmax hw).trans_lt h1)⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨w₀,hw₀⟩
    · exact tendstoUniformlyOn_empty
    have hr0 : 0 < r := pos_of_mem_ball (hBr hw₀)
    have hrs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 (R_tendsto hK h₀ hc) _ hrs
        (isCompact_closedBall _ _)) (r*(ε/2)) (by positivity)] with n hn w hw
    have hd : DifferentiableOn ℂ (fun v => R K₀ v - R (K n) v) (ball 0 r) :=
      (h₀.R_diff.sub (hK n).R_diff).mono (ball_subset_closedBall.trans hrs)
    have h2 := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := r*(ε/2)) hd (fun v hv => by
      have := hn v (ball_subset_closedBall hv)
      rw [dist_eq_norm] at this
      show _ ∈ closedBall (R K₀ 0 - R (K n) 0) _
      rw [h₀.R_zero,(hK n).R_zero,sub_zero,mem_closedBall_zero_iff]
      exact this.le) (hBr hw)
    have h3 : dslope (fun v => R K₀ v - R (K n) v) 0 w = dslope (R K₀) 0 w - dslope (R (K n)) 0 w := by
      by_cases h0 : w = 0
      · subst h0
        rw [dslope_same,dslope_same,dslope_same]
        have hb : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
        exact ((h₀.R_diff.differentiableAt hb).hasDerivAt.sub ((hK n).R_diff.differentiableAt hb).hasDerivAt).deriv
      · rw [dslope_of_ne _ h0,dslope_of_ne _ h0,dslope_of_ne _ h0,slope_def_field,slope_def_field,slope_def_field]
        ring
    rw [h3,mul_div_cancel_left₀ _ hr0.ne'] at h2
    rw [dist_eq_norm]
    linarith
  have h2 : Tendsto (fun n => (Real.exp (capOf (K n)) : ℂ)) atTop (𝓝 (Real.exp (capOf K₀) : ℂ)) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp (capOf_tendsto hK h₀ hc)
  have hcd : ContinuousOn (dslope (R K₀) 0) (ball 0 1) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 h₀.R_diff).continuousOn
  exact TendstoLocallyUniformlyOn.mul₀ (h2.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn h1
    continuousOn_const hcd

include hK h₀ hc in
theorem denL_tendsto : TendstoLocallyUniformlyOn (fun n => denL (K n)) (denL K₀) atTop (ball 0 1) := by
  have h2 : Tendsto (fun n => (Real.exp (capOf (K n)) : ℂ)) atTop (𝓝 (Real.exp (capOf K₀) : ℂ)) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp (capOf_tendsto hK h₀ hc)
  exact TendstoLocallyUniformlyOn.mul₀ (h2.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    (dR_tendsto hK h₀ hc) continuousOn_const (h₀.R_diff.deriv isOpen_ball).continuousOn

include hK h₀ hc in
theorem turn_tendsto {z : ℂ} (hz : z ∈ ext K₀) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n => turn (K n) (u n)) atTop (𝓝 (turn K₀ z)) := by
  have hJ := (J_tendsto hK h₀ hc hz hu).2
  have hw : J K₀ z ∈ ball (0 : ℂ) 1 := (h₀.J_mem hz).1
  have h1 := log_tendsto (denL_tendsto hK h₀ hc) (fun n => (hK n).denL_props.1.continuousOn)
    (fun n => (logD_spec (hK n).denL_props).1.continuousOn) (logD_spec h₀.denL_props).1.continuousOn
    (fun n => (logD_spec (hK n).denL_props).2.1) (logD_spec h₀.denL_props).2.1
    (fun n => (logD_spec (hK n).denL_props).2.2) (logD_spec h₀.denL_props).2.2 hw hJ
  have h2 := log_tendsto (denQ_tendsto hK h₀ hc) (fun n => (hK n).denQ_props.1.continuousOn)
    (fun n => (logD_spec (hK n).denQ_props).1.continuousOn) (logD_spec h₀.denQ_props).1.continuousOn
    (fun n => (logD_spec (hK n).denQ_props).2.1) (logD_spec h₀.denQ_props).2.1
    (fun n => (logD_spec (hK n).denQ_props).2.2) (logD_spec h₀.denQ_props).2.2 hw hJ
  exact ((Complex.continuous_im.tendsto _).comp h1).sub (((Complex.continuous_im.tendsto _).comp h2).const_mul 2)

end IGBlueprint.Lib.N24_3Fin
