import IGBlueprint.Lib.N4_1BVFlat

/-! The half-plane normalization at a contact point works uniformly on a smaller real
interval. Nearby boundary values are real and stay within the same image collar. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_1BVNearby

open QuantumZipper (H)
open QuantumZipper.CA (cayley cayleyInv)

/-- A rotation that puts the center of a reflected round collar at zero in the
half-plane puts all sufficiently nearby real boundary values within an arbitrary
prescribed neighborhood of zero. -/
theorem nearby_real_limits {g G : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball (x : ℂ) r))
    (hEq : EqOn G g (ball (x : ℂ) r ∩ H))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    (hmap : MapsTo g (ball (x : ℂ) r ∩ H) (ball (0 : ℂ) 1))
    {β : ℂ} (hβ : ‖β‖ = 1) (hlim : Tendsto (fun z => cayleyInv (β*g z)) (𝓝[H] (x : ℂ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ioo (x-δ) (x+δ), ∃ a : ℝ, |a| < ε ∧
      Tendsto (fun z => cayleyInv (β*g z)) (𝓝[H] (t : ℂ)) (𝓝 (a : ℂ)) := by
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hcont : ContinuousAt (fun z => β*G z) (x : ℂ) :=
    continuousAt_const.mul (hG.differentiableAt (isOpen_ball.mem_nhds hxB)).continuousAt
  have hgLim : Tendsto (fun z => β*g z) (𝓝[H] (x : ℂ)) (𝓝 (β*G x)) := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hr),self_mem_nhdsWithin] with z hz hH
    rw [hEq ⟨hz,hH⟩]
  have hzero : cayley 0 = -1 := by unfold cayley; simp [I_ne_zero]
  have hc : Tendsto (fun z => β*g z) (𝓝[H] (x : ℂ)) (𝓝 (-1)) := by
    have h := ((QuantumZipper.CA.differentiableAt_cayley (by simp : (0 : ℂ)+I ≠ 0)).continuousAt.tendsto.comp hlim)
    rw [hzero] at h
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hr),self_mem_nhdsWithin] with z hz hH
    have hn : β*g z ≠ 1 := by
      intro he
      have hn : ‖β*g z‖ < 1 := by rw [norm_mul,hβ,one_mul]; exact mem_ball_zero_iff.1 (hmap ⟨hz,hH⟩)
      rw [he,norm_one] at hn
      exact (lt_irrefl _) hn
    exact QuantumZipper.CA.cayley_cayleyInv hn
  have hxcl : (x : ℂ) ∈ closure H := by
    change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im 0]
    simp
  haveI : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hβx : β*G x = -1 := tendsto_nhds_unique hgLim hc
  let F := fun z => cayleyInv (β*G z)
  have hF0 : F x = 0 := by change cayleyInv (β*G x) = 0; rw [hβx]; simp [cayleyInv]
  have hFc : ContinuousAt F (x : ℂ) :=
    (QuantumZipper.CA.differentiableAt_cayleyInv (by rw [hβx]; norm_num)).continuousAt.comp hcont
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ < ε := by
    have h := continuous_norm.continuousAt.comp hFc
    have ht := h.tendsto
    change Tendsto (fun z => ‖F z‖) (𝓝 (x : ℂ)) (𝓝 ‖F x‖) at ht
    rw [hF0,norm_zero] at ht
    exact ht.eventually (Iio_mem_nhds hε)
  have hne : ∀ᶠ z in 𝓝 (x : ℂ), β*G z ≠ 1 :=
    hcont.tendsto.eventually (isOpen_ne.mem_nhds (by rw [hβx]; norm_num))
  obtain ⟨s,hs,hsg⟩ := Metric.eventually_nhds_iff.1 (hev.and hne)
  let δ := min s r / 2
  have hδ : 0 < δ := by positivity
  have hδs : δ < s := by dsimp [δ]; linarith [min_le_left s r]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right s r]
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have htb : (t : ℂ) ∈ ball (x : ℂ) δ := by
    rw [mem_ball,Complex.dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hts : (t : ℂ) ∈ ball (x : ℂ) s := ball_subset_ball hδs.le htb
  have htr : (t : ℂ) ∈ ball (x : ℂ) r := ball_subset_ball hδr.le htb
  have hFt : (F t).im = 0 := by
    have hn : ‖β*G t‖ = 1 := by rw [norm_mul,hβ,hreal t htr (ofReal_im t),mul_one]
    change (cayleyInv (β*G t)).im = 0
    rw [QuantumZipper.CA.im_cayleyInv,hn]
    norm_num
  have hReal : F t = ((F t).re : ℂ) := Complex.ext (by simp) (by simpa using hFt)
  have ha : |(F t).re| < ε := (abs_re_le_norm _).trans_lt (hsg hts).1
  refine ⟨(F t).re,ha,?_⟩
  rw [← hReal]
  have hmul : ContinuousAt (fun z : ℂ => β*G z) (t : ℂ) :=
    continuousAt_const.mul (hG.differentiableAt (isOpen_ball.mem_nhds htr)).continuousAt
  have hcF : ContinuousAt F (t : ℂ) :=
    (QuantumZipper.CA.differentiableAt_cayleyInv (hsg hts).2).continuousAt.comp_of_eq hmul rfl
  refine (hcF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds htr),self_mem_nhdsWithin] with z hz hH
  change cayleyInv (β*G z) = _
  rw [hEq ⟨hz,hH⟩]

end IGBlueprint.Lib.N4_1BVNearby
