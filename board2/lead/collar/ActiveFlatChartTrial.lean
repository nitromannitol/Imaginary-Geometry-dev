import IGBlueprint.Lib.N4_1ActiveFlatExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

/-- A transition mapping into H that has vanishing imaginary part on
a buffered real interval has a locally injective flat extension. -/
theorem flat_transition_of_im_limits {O Ob : IGBlueprint.Window} {f : ℂ → ℂ}
    (hOH : points O⊆H) (hd : DifferentiableOn ℂ f (points O)) (hmap : MapsTo f (points O) H)
    (hlim : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0, ball (x:ℂ) r∩H⊆points O ∧
      ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → Tendsto (fun z => (f z).im) (𝓝[H] (t:ℂ)) (𝓝 0)) :
    let F := extendFrom (points O) f
    EqOn F f (points O) ∧ FlatAt O Ob F := by
  intro F
  have hF : EqOn F f (points O) := extendFrom_extends hd.continuousOn
  refine ⟨hF,?_⟩
  intro x hx
  obtain ⟨r,hr,hsub,hL⟩ := hlim x hx
  obtain ⟨G,hG,hGf,hGr⟩ := real_extension_of_im_limit hr (hd.mono hsub) hL
  have hGupper : ∀ z∈H∩ball (x:ℂ) r, 0<(G z).im := by
    intro z hz
    rw [hGf ⟨hz.2,hz.1⟩]
    exact hmap (hsub ⟨hz.2,hz.1⟩)
  have hxB : (x:ℂ)∈ball (x:ℂ) r := mem_ball_self hr
  have hnc : ¬ ∀ᶠ z in 𝓝 (x:ℂ), G z=G x := by
    intro h
    have hxcl : (x:ℂ)∈closure H := by
      change (x:ℂ)∈closure QuantumZipper.H
      rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar]
    haveI : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hxcl
    have hHmem : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈H := self_mem_nhdsWithin
    have hBmem : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈ball (x:ℂ) r := nhdsWithin_le_nhds (ball_mem_nhds _ hr)
    obtain ⟨z,hz,hzH,hzB⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (hHmem.and hBmem)).exists
    have hp := hGupper z ⟨hzH,hzB⟩
    rw [hz,hGr _ hxB (ofReal_im x)] at hp
    exact (lt_irrefl _ hp)
  have hder := InteractingSLE.Sec7.R5Lift.deriv_ne_zero_of_real_of_im_pos hr hG hGr hGupper hnc
  have hs : HasStrictDerivAt G (deriv G x) x :=
    ((hG.analyticAt (isOpen_ball.mem_nhds hxB)).contDiffAt (n:=1)).hasStrictDerivAt one_ne_zero
  obtain ⟨ε,hε,hleft⟩ := Metric.eventually_nhds_iff.1 (hs.eventually_left_inverse hder)
  let δ := min r ε / 2
  have hδ : 0<δ := by positivity
  have hδr : δ<r := by dsimp [δ]; linarith [min_le_left r ε]
  have hδε : δ<ε := by dsimp [δ]; linarith [min_le_right r ε]
  have hδsub : ball (x:ℂ) δ⊆ball (x:ℂ) r := ball_subset_ball hδr.le
  have hi : InjOn G (ball (x:ℂ) δ) := by
    intro z hz y hy he
    have hz' := hleft (ball_subset_ball hδε.le hz)
    have hy' := hleft (ball_subset_ball hδε.le hy)
    rw [he] at hz'
    exact hz'.symm.trans hy'
  have hEq : EqOn F G (ball (x:ℂ) δ∩Hbar) := by
    intro z hz
    have hzB := hδsub hz.1
    have hzcl : z∈closure H := InteractingSLE.closure_H.symm ▸ hz.2
    have hloc : points O∈𝓝[H] z := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzB),self_mem_nhdsWithin] with y hy hH
      exact hsub ⟨hy,hH⟩
    have hzcl' : z∈closure (points O) := by
      haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzcl
      exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[H] z) (𝓝 z)) hloc
    have hlimG : Tendsto G (𝓝[points O] z) (𝓝 (G z)) :=
      ((hG.differentiableAt (isOpen_ball.mem_nhds hzB)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have he : G=ᶠ[𝓝[points O] z] f := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzB),self_mem_nhdsWithin] with y hy hOy
      exact hGf ⟨hy,hOH hOy⟩
    exact extendFrom_eq hzcl' (hlimG.congr' he)
  refine ⟨δ,hδ,fun z hz => hsub ⟨hδsub hz.1,hz.2⟩,
    (hG.continuousOn.mono fun z hz => hδsub hz.1).congr hEq,?_,?_⟩
  · intro z hz hzero
    rw [hEq ⟨hz,show z∈Hbar from hzero.ge⟩]
    exact hGr z (hδsub hz) hzero
  · intro z hz y hy he
    apply hi hz.1 hy.1
    rw [←hEq hz,←hEq hy,he]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.flat_transition_of_im_limits
