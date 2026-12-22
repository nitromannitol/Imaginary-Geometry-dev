import IGBlueprint.Lib.N24_3CanonicalClosedTransition
import IGBlueprint.Lib.N24_3MovingTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- The true closed-circle transition and its reflected derivative
converge jointly along moving unit accesses and converging compact
prefixes inside a single buffered physical chart interface. -/
theorem closed_transition_moving_circle
    {K L : ℕ→ Set ℂ} {K₀ L₀ : Set ℂ}
    {s t : ℕ→ℝ} {s₀ t₀ : ℝ}
    {f g : ℕ→ SphereMap} {f₀ g₀ : SphereMap}
    (W : ℂ≃ₜℂ)
    (hK : ∀ n,(0:ℂ)∈K n) (hK₀ : (0:ℂ)∈K₀)
    (hL : ∀ n,(0:ℂ)∈L n) (hL₀ : (0:ℂ)∈L₀)
    (hKc : IsCompact K₀) (hLc : IsCompact L₀)
    (hf : ∀ n,reciprocalDisk (K n) (s n) (f n))
    (hg : ∀ n,reciprocalDisk (L n) (t n) (g n))
    (hf₀ : reciprocalDisk K₀ s₀ f₀) (hg₀ : reciprocalDisk L₀ t₀ g₀)
    (hKH : HConv K K₀) (hLH : HConv L L₀)
    (hW : ∀ n,W '' K n=L n) (hW₀ : W '' K₀=L₀)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hKO : ∀ n,K n⊆O) (hK₀O : K₀⊆O)
    {F : ℂ→ℂ} (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {T : ℕ→ℂ→ℂ} {T₀ : ℂ→ℂ}
    (hTD : ∀ n,MapsTo (T n) D D) (hT₀D : MapsTo T₀ D D)
    (hEq : ∀ n z,z∈D→ g n (pt (T n z))=W.onePointCongr (f n (pt z)))
    (hEq₀ : ∀ z∈D,g₀ (pt (T₀ z))=W.onePointCongr (f₀ (pt z)))
    {q : ℕ→ℂ} {q₀ : ℂ} (hq : ∀ n,q n∈closure D) (hq₀ : ‖q₀‖=1)
    (hqnear : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n=>closedTransition (T n) (q n)) atTop (𝓝 (closedTransition T₀ q₀)) ∧
      Tendsto (fun n=>deriv (reflectedTransition (T n)) (q n)) atTop
        (𝓝 (deriv (reflectedTransition T₀) q₀)) := by
  obtain ⟨δ,hδ,-,hδclear⟩ := reciprocal_collar_clearance hKc hf₀ hO hK₀O
  obtain ⟨R,hR,hR1,hann⟩ := exists_annulus_in_full_collar hδ
  let r := (R+1)/2
  have hr : 0< r := by dsimp [r];linarith
  have hr1 : r<1 := by dsimp [r];linarith
  have hcircle (z : ℂ) (hz : z∈sphere (0:ℂ) r) : f₀ (pt z)∈pt '' O := by
    have hnorm := mem_sphere_zero_iff_norm.1 hz
    have hV := hann (show R<‖z‖ ∧ ‖z‖<R⁻¹ by rw [hnorm];exact
      ⟨by dsimp [r];linarith,hr1.trans ((one_lt_inv₀ hR).2 hR1)⟩)
    exact (hδclear (-Real.pi) Real.pi z
      ⟨mem_ball_zero_iff.2 (by rw [hnorm];exact hr1),N74_1Collar.V_mono (by linarith) hV⟩).1
  have hPole : pole∈(pt '' O)ᶜ := fun ⟨z,_,hz⟩=>OnePoint.coe_ne_infty z hz
  have hclear₀ := interface_encloses_collar hK₀ hf₀ hOconn hPole
    (image_mono hK₀O) hr hr1 hcircle
  have hclear := uniform_interface_clearance hK hK₀ hKc hf hf₀ hKH
    (OnePoint.isOpenEmbedding_coe.isOpenMap O hO) hOconn hPole
    (fun n=>image_mono (hKO n)) hr hr1 hcircle
  obtain ⟨r',hr',hr'1,hcommon⟩ := common_reflected_transition_annulus hr hr1
  obtain ⟨Ψ₀,hΨ₀d,-,hΨ₀e,hΨ₀sg,hrr'⟩ :=
    hcommon hK₀ hL₀ hf₀ hg₀ W hW₀ hO hFO hWF hclear₀ hT₀D hEq₀
  let V := {z : ℂ|r'<‖z‖ ∧ ‖z‖<(r')⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hq₀V : q₀∈V := by change r'<‖q₀‖ ∧ ‖q₀‖<(r')⁻¹; rw [hq₀];exact ⟨hr'1,(one_lt_inv₀ hr').2 hr'1⟩
  obtain ⟨M,hM⟩ := (hOc.image W.continuous).isBounded.exists_norm_le
  let M' := max M 1
  have hM' : 0<M' := zero_lt_one.trans_le (le_max_right _ _)
  have hglim := tendstoLocallyUniformlyOn_recipChart hg hg₀ hL hL₀ hLc hLH
  obtain ⟨m,hm,hm1,hsmall⟩ := uniform_nonzero_preimage hglim
    ((differentiableOn_recipChart hg₀ hL₀).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))) (recipChart_zero hg₀) (inv_pos.2 hM')
  have htail : ∀ᶠ n in atTop,
      (∃ Ψ : ℂ→ℂ,DifferentiableOn ℂ Ψ V ∧ EqOn Ψ (T n) (D∩V) ∧
        (∀ z∈V,(‖z‖<1→‖Ψ z‖<1) ∧ (‖z‖=1→‖Ψ z‖=1) ∧ (1<‖z‖→1<‖Ψ z‖))) ∧
      (∀ z∈D∩V,m≤‖T n z‖) ∧ q n∈V := by
    filter_upwards [hclear,hsmall,hqnear.eventually (hV.mem_nhds hq₀V)] with n hn hnsmall hqn
    obtain ⟨Ψ,hd,-,he,hs,-⟩ := hcommon (hK n) (hL n) (hf n) (hg n) W (hW n)
      hO hFO hWF hn (hTD n) (hEq n)
    refine ⟨⟨Ψ,hd,he,hs⟩,fun z hz=>?_,hqn⟩
    apply hnsmall
    obtain ⟨w,hw,heq⟩ := hn z hz.1 (hrr'.trans hz.2.1.le)
    have he' : g n (pt (T n z))=pt (W w) := by rw [hEq n z hz.1,←heq];rfl
    have hwn : W w≠0 := by
      intro he0
      rw [he0] at he'
      exact unboundedComp_subset (L n) ((hg n).1.1.2.2.1.mapsTo
        (mem_image_of_mem pt (hTD n hz.1))) ⟨0,hL n,he'.symm⟩
    rw [recipChart_apply,he',N24_5Ray.value_invert,show value (pt (W w))=W w from rfl,norm_inv]
    exact (inv_le_inv₀ hM' (norm_pos_iff.2 hwn)).2
      ((hM _ (mem_image_of_mem W (subset_closure hw))).trans (le_max_left _ _))
  obtain ⟨N,hN⟩ := eventually_atTop.1 htail
  have hh (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  choose Ψ hΨd hΨe hΨsg using fun n=>(hh n).1
  have hlim := reciprocal_transition_pointwise W.onePointCongr hK hK₀ hL hL₀
    hKc hLc hf hg hf₀ hg₀ hKH hLH hTD hT₀D hEq hEq₀
  have hΨlim (z : ℂ) (hz : r'<‖z‖) (hz1 : ‖z‖<1) :
      Tendsto (fun n=>Ψ n z) atTop (𝓝 (Ψ₀ z)) := by
    have hmem : z∈D∩V := ⟨mem_ball_zero_iff.2 hz1, hz,hz1.trans ((one_lt_inv₀ hr').2 hr'1)⟩
    have hc := (hlim z hmem.1).comp (tendsto_add_atTop_nat N)
    rw [←hΨ₀e hmem] at hc
    exact hc.congr' (Eventually.of_forall fun n=>(hΨe n hmem).symm)
  obtain ⟨hval,hder⟩ := reflected_transition_moving_limit hr' hr'1 hm hm1.le
    hΨd hΨ₀d (fun n z hz=>(hΨsg n z (by change r'< ‖z‖∧‖z‖< r'⁻¹; rw [hz];exact
      ⟨hr'1,(one_lt_inv₀ hr').2 hr'1⟩)).2.1 hz)
    (fun n z hz hz1=>by
      have hmem : z∈D∩V := ⟨mem_ball_zero_iff.2 hz1,hz,hz1.trans ((one_lt_inv₀ hr').2 hr'1)⟩
      exact ⟨by rw [hΨe n hmem];exact (hh n).2.1 z hmem,(hΨsg n z hmem.2).1 hz1⟩)
    (fun n z hz hz' =>(hΨsg n z ⟨hr'1.trans hz,hz'⟩).2.2 hz)
    hΨlim hq₀ (hqnear.comp (tendsto_add_atTop_nat N))
  have hne (n : ℕ) (z : ℂ) (hz : z∈D) (h0 : z≠0) : T n z≠0 := by
    intro h
    have he := hEq n z hz
    rw [h,(hg n).2.1] at he
    have hp : f n (pt z)=pole := W.onePointCongr.injective (he.symm.trans (by rfl))
    exact h0 (OnePoint.coe_injective ((hf n).1.1.2.2.1.injOn
      (mem_image_of_mem pt hz) (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans (hf n).2.1.symm)))
  have hne₀ (z : ℂ) (hz : z∈D) (h0 : z≠0) : T₀ z≠0 := by
    intro h
    have he := hEq₀ z hz
    rw [h,hg₀.2.1] at he
    have hp : f₀ (pt z)=pole := W.onePointCongr.injective (he.symm.trans (by rfl))
    exact h0 (OnePoint.coe_injective (hf₀.1.1.2.2.1.injOn
      (mem_image_of_mem pt hz) (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans hf₀.2.1.symm)))
  have hq₀cl : q₀∈closure D := N20_2.mem_closure_D hq₀
  have hread₀ := closedTransition_eq_reflection hr' hr'1 hΨ₀d hΨ₀e hq₀cl hq₀V.1
  have hread (n : ℕ) := closedTransition_eq_reflection hr' hr'1 (hΨd n) (hΨe n)
    (hq (n+N)) ((hh n).2.2).1
  have hder₀ := (reflectedTransition_eq_annulus hr' hr'1 hΨ₀d hΨ₀e hΨ₀sg hne₀).deriv hV hq₀V
  have hder' (n : ℕ) := (reflectedTransition_eq_annulus hr' hr'1
    (hΨd n) (hΨe n) (hΨsg n) (hne (n+N))).deriv hV (hh n).2.2
  refine ⟨(tendsto_add_atTop_iff_nat N).1 ?_,(tendsto_add_atTop_iff_nat N).1 ?_⟩
  · rw [hread₀]
    exact hval.congr' (Eventually.of_forall fun n=>(hread n).symm)
  · rw [hder₀]
    exact hder.congr' (Eventually.of_forall fun n=>(hder' n).symm)

end IGBlueprint.Lib.N24_3
