import IGBlueprint.Lib.N24_3Herglotz
import IGBlueprint.Lib.N24_3CollarNormal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The Schwarz estimate for positive-real-part functions,
normalized at the centre. The bound is uniform on compact
subdisks and gives a normal family of radial generators. -/
theorem herglotz_interior_bound {Q : ℂ→ℂ}
    (hd : DifferentiableOn ℂ Q D) (h0 : Q 0=1)
    (hp : ∀ z∈D,0≤(Q z).re) {z : ℂ} (hz : z∈D) :
    ‖Q z‖≤(1+‖z‖)/(1-‖z‖) := by
  let F := fun w=>(1-Q w)/(1+Q w)
  have hn (w : ℂ) (hw : w∈D) : 1+Q w≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at h
    linarith [hp w hw]
  have hFd : DifferentiableOn ℂ F D :=
    (differentiableOn_const.sub hd).div (differentiableOn_const.add hd) hn
  have hF0 : F 0=0 := by simp [F,h0]
  have hmap : MapsTo F D (closedBall (F 0) 1) := by
    intro w hw
    rw [hF0,mem_closedBall_zero_iff]
    change ‖(1-Q w)/(1+Q w)‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.2 (hn w hw))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
      Complex.add_re,Complex.add_im]
    nlinarith [hp w hw]
  have hsch := Complex.dist_le_dist_of_mapsTo_ball hFd hmap hz
  rw [hF0,dist_zero_right,dist_zero_right] at hsch
  have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 hz
  have hFz : ‖F z‖<1 := hsch.trans_lt hz1
  have hden : 1+F z≠0 := by
    intro he
    have h : F z=-1 := by linear_combination he
    rw [h,norm_neg,norm_one] at hFz
    exact (lt_irrefl _ hFz)
  have hQ : Q z=(1-F z)/(1+F z) := by
    apply (eq_div_iff hden).2
    dsimp [F]
    field_simp [hn z hz]
    ring
  have hdenlb : 1-‖F z‖≤‖1+F z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-F z)
    simpa only [norm_one,norm_neg,sub_neg_eq_add] using h
  rw [hQ,norm_div]
  calc
    ‖1-F z‖/‖1+F z‖ ≤ (1+‖F z‖)/(1-‖F z‖) :=
      div_le_div₀ (by positivity) (by simpa only [norm_one] using norm_sub_le (1:ℂ) (F z))
        (sub_pos.2 hFz) hdenlb
    _≤(1+‖z‖)/(1-‖z‖) :=
      div_le_div₀ (by positivity) (by linarith) (sub_pos.2 hz1) (by linarith)

/-- Continuity through each free circle arc gives uniform decay of
the real part off the exceptional driving point. Compactness of
the circle is used on the actual free-arc cover. -/
theorem free_arc_uniform_decay {Q : ℂ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hfree : ∀ q : ℂ,‖q‖=1→q≠p→
      ∃ R>0,∃ G : ℂ→ℂ,ContinuousOn G (ball q R) ∧
        EqOn G Q (D∩ball q R) ∧ (G q).re=0) :
    ∀ ε>0,∀ δ>0,∃ r₀<1,∀ z∈D,r₀<‖z‖→δ≤‖z-p‖→(Q z).re<ε := by
  intro ε hε δ hδ
  by_contra! hn
  have hchoice (n : ℕ) : ∃ z∈D,1-1/((n:ℝ)+2)<‖z‖ ∧ δ≤‖z-p‖ ∧ ε≤(Q z).re := by
    apply hn (1-1/((n:ℝ)+2))
    have h : 0<1/((n:ℝ)+2) := by positivity
    linarith
  choose z hzD hzn hzd hzε using hchoice
  obtain ⟨q,hq,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (fun n=>ball_subset_closedBall (hzD n))
  have hnorm : ‖q‖=1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hq) ?_
    have hnlim : Tendsto (fun n=>1-1/((φ n:ℝ)+2)) atTop (𝓝 1) := by
      have h := (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop :
        Tendsto (fun n=>(φ n:ℝ)) atTop atTop)
      have hinv : Tendsto (fun n=>((φ n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 h)
      simpa only [one_div,sub_zero] using tendsto_const_nhds.sub hinv
    exact le_of_tendsto_of_tendsto' hnlim (continuous_norm.continuousAt.tendsto.comp hlim)
      (fun n=>(hzn (φ n)).le)
  have hsep : δ≤‖q-p‖ :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim.sub tendsto_const_nhds))
      (Eventually.of_forall fun n=>hzd (φ n))
  have hqp : q≠p := by
    intro he
    rw [he,sub_self,norm_zero] at hsep
    linarith
  obtain ⟨R,hR,G,hGc,hG,hG0⟩ := hfree q hnorm hqp
  have hev : ∀ᶠ n in atTop,z (φ n)∈ball q R := hlim.eventually (ball_mem_nhds q hR)
  have hGlim : Tendsto (fun n=>G (z (φ n))) atTop (𝓝 (G q)) :=
    (hGc q (mem_ball_self hR)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim,hev⟩)
  have hQlim : Tendsto (fun n=>(Q (z (φ n))).re) atTop (𝓝 0) := by
    rw [←hG0]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hGlim).congr'
      (hev.mono fun n hn=>congrArg Complex.re (hG ⟨hzD (φ n),hn⟩))
  have he := le_of_tendsto hQlim (Eventually.of_forall fun n=>hzε (φ n))
  linarith

/-- A normal family of positive radial logarithmic generators
whose analytic extensions have purely imaginary boundary values
away from one shrinking access converges to that access kernel.
For each free arc it suffices to provide local extensions and
uniform bounds on its own fixed doubled ball. -/
theorem herglotz_family_single_access {Q : ℕ→ℂ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hd : ∀ n,DifferentiableOn ℂ (Q n) D)
    (h0 : ∀ n,Q n 0=1)
    (hpos : ∀ n z,z∈D→0≤(Q n z).re)
    (hfree : ∀ q : ℂ,‖q‖=1→q≠p→
      ∃ R>0,∃ G : ℕ→ℂ→ℂ,
        (∀ n,DifferentiableOn ℂ (G n) (ball q R)) ∧
        (∀ n,EqOn (G n) (Q n) (D∩ball q R)) ∧
        (∀ n,(G n q).re=0) ∧
        (∃ M,∀ n z,z∈ball q R→‖G n z‖≤M)) :
    TendstoLocallyUniformlyOn Q (fun w=>herglotzRieszKernel 0 w p) atTop D := by
  have hb {K : Set ℂ} (hKD : K⊆D) (hK : IsCompact K) :
      ∃ M,∀ n,∀ z∈K,‖Q n z‖≤M := by
    by_cases hn : K.Nonempty
    · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
      have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 (hKD hz)
      refine ⟨(1+‖z‖)/(1-‖z‖),fun n w hw=>?_⟩
      have hw1 : ‖w‖<1 := mem_ball_zero_iff.1 (hKD hw)
      have h := hmax hw
      exact (herglotz_interior_bound (hd n) (h0 n) (hpos n) (hKD hw)).trans
        (div_le_div₀ (by positivity) (by linarith) (sub_pos.2 hz1) (by linarith))
    · exact ⟨0,fun n z hz=>False.elim (hn ⟨z,hz⟩)⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKD hK
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε,hε,hfreq⟩ := hnot
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ,q,hψ,hqd,hlim⟩ := QuantumZipper.CA.montel isOpen_ball
    (fun n=>hd (φ n)) (fun L hLD hLc=>by
      obtain ⟨M,hM⟩ := hb hLD hLc
      exact ⟨M,fun n=>hM (φ n)⟩)
  have hq0 : q 0=1 := by
    have h := hlim.tendsto_at (mem_ball_self one_pos : (0:ℂ)∈D)
    simp only [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hqp (z : ℂ) (hz : z∈D) : 0≤(q z).re :=
    le_of_tendsto ((Complex.continuous_re.continuousAt.tendsto).comp (hlim.tendsto_at hz))
      (Eventually.of_forall fun n=>hpos (φ (ψ n)) z hz)
  have hfreeq (w : ℂ) (hw : ‖w‖=1) (hwp : w≠p) :
      ∃ R>0,∃ G : ℂ→ℂ,ContinuousOn G (ball w R) ∧ EqOn G q (D∩ball w R) ∧ (G w).re=0 := by
    obtain ⟨R,hR,G,hGd,hGE,hG0,M,hM⟩ := hfree w hw hwp
    obtain ⟨θ,G₀,hθ,hG₀d,hGlim⟩ := QuantumZipper.CA.montel isOpen_ball
      (fun n=>hGd (φ (ψ n))) (fun A hA _=>⟨M,fun n z hz=>hM _ _ (hA hz)⟩)
    have hEq : EqOn G₀ q (D∩ball w R) := by
      intro z hz
      apply tendsto_nhds_unique (hGlim.tendsto_at hz.2)
      exact ((hlim.tendsto_at hz.1).comp hθ.tendsto_atTop).congr'
        (Eventually.of_forall fun n=>(hGE _ hz).symm)
    have hG₀real := Complex.continuous_re.continuousAt.tendsto.comp
      (hGlim.tendsto_at (mem_ball_self hR))
    simp only [hG0] at hG₀real
    exact ⟨R,hR,G₀,hG₀d.continuousOn,hEq,tendsto_nhds_unique hG₀real tendsto_const_nhds⟩
  have hEq := herglotz_single_access hqd hq0 hqp hp (free_arc_uniform_decay hp hfreeq)
  have hK' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hlim K hKD hK
  rw [Metric.tendstoUniformlyOn_iff] at hK'
  obtain ⟨n,hn⟩ := (hK' ε hε).exists
  obtain ⟨z,hz,hb⟩ := hbad (ψ n)
  have hh := hn z hz
  rw [hEq (hKD hz)] at hh
  exact (not_lt.2 hb) hh

end IGBlueprint.Lib.N24_3
