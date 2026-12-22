import IGBlueprint.Lib.N4_1FieldSide
import IGBlueprint.Lib.N4_1Mean

/-! # Node 4.1, fact 7: the active mean near a real point that the hull does not reach

In the common coordinate the active mean of a stage is a finite sum of angles of one upper chart about
real points, plus terms that are constant near a real point off the hull (`SideAt.sect_mean`). It is
harmonic off the hull (`SideAt.harmonic_mean`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap

/-- The function has one angle term at `c`. -/
def HasSect (g : ℂ → ℝ) (c : ℝ) : Prop := ∃ J k, Sect g c J k

theorem HasSect.congr {g g' : ℂ → ℝ} {c : ℝ} (h : HasSect g c)
    (he : ∀ᶠ z in 𝓝[QuantumZipper.H] (c : ℂ), g z = g' z) : HasSect g' c := by
  obtain ⟨J, k, h⟩ := h
  exact ⟨J, k, h.congr he⟩

theorem HasSect.add {g g' : ℂ → ℝ} {c : ℝ} (h : HasSect g c) (h' : HasSect g' c) :
    HasSect (fun z => g z + g' z) c := by
  obtain ⟨J, k, h⟩ := h
  obtain ⟨J', k', h'⟩ := h'
  exact ⟨_, _, h.add h'⟩

theorem HasSect.affine {g : ℂ → ℝ} {c : ℝ} (h : HasSect g c) (a b : ℝ) :
    HasSect (fun z => a + b * g z) c := by
  obtain ⟨J, k, h⟩ := h
  exact ⟨_, _, (sect_flat (k := a) (Eventually.of_forall fun t => tendsto_const_nhds)).add (h.smul b)⟩

/-- The branch of the argument of a launch is constant on the flat part. -/
theorem hasSect_lift {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) {c : ℝ}
    (hc : c ∈ Ioo N.outer.l N.outer.r) : HasSect A.arg c := by
  obtain ⟨δ₁, g, hδ₁, hup, hd, hi, hgf, -⟩ := flat_nhd hN hA hc
  have hcb : (c : ℂ) ∈ ball (c : ℂ) δ₁ := mem_ball_self hδ₁
  have hO : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ₁ → t ∈ Ioo N.outer.l N.outer.r →
      (deriv g t).im = 0 ∧ 0 < (deriv g t).re := by
    intro t ht hto
    obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioo)) (t : ℂ)
        (show (t : ℂ) ∈ ball (c : ℂ) δ₁ ∩ Complex.re ⁻¹' Ioo N.outer.l N.outer.r from ⟨ht, by simpa using hto⟩)
    refine deriv_real_pos hρ (hd.mono fun z hz => (hs hz).1) (fun z hz hzi => ?_) (fun u hu => ?_)
      (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi ht)
    · rw [hgf z (hs hz).1 hzi.le]
      exact (embed_pt hA (hup z (hs hz).1 hzi)).2
    · have h2 : u ∈ Ioo N.outer.l N.outer.r := by simpa using (hs hu).2
      rw [hgf u (hs hu).1 (by simp), local_real hA (Ioo_subset_Icc_self h2)]
      simp
  have hdc : ContinuousOn (deriv g) (ball (c : ℂ) δ₁) :=
    (hd.deriv isOpen_ball).continuousOn
  have hsl : ∀ᶠ z in 𝓝 (c : ℂ), z ∈ ball (c : ℂ) δ₁ ∧ deriv g z ∈ slitPlane ∧
      z.re ∈ Ioo N.outer.l N.outer.r := by
    refine inter_mem (isOpen_ball.mem_nhds hcb) (inter_mem ?_ ?_)
    · exact (hdc.continuousAt (isOpen_ball.mem_nhds hcb)).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds (Or.inl (hreal c hcb hc).2))
    · exact Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hsl
  set U : Set ℂ := ball (c : ℂ) δ ∩ QuantumZipper.H with hU
  have hUp : IsPreconnected U :=
    ((convex_ball (c : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hUO : U ⊆ points N.outer.inside := fun z hz => hup z (hb z hz.1).1 hz.2
  have hL := hA.2.2.2.2.2.2.2.1
  have hcont : ContinuousOn (fun z => A.arg z - arg (deriv g z)) U := by
    refine (hL.1.mono hUO).sub fun z hz => ?_
    exact ((continuousAt_arg (hb z hz.1).2.1).comp
      (hdc.continuousAt (isOpen_ball.mem_nhds (hb z hz.1).1))).continuousWithinAt
  have hmaps : MapsTo (fun z => A.arg z - arg (deriv g z)) U N4_5.TT := by
    intro z hz
    obtain ⟨hne, h1⟩ := hL.2 z (hUO hz)
    have he : localCoord A.embed =ᶠ[𝓝 z] g := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hz] with w hw
      exact (hgf w (hb w hw.1).1 hw.2.le).symm
    rw [he.deriv_eq] at hne h1
    have h2 : (‖deriv g z‖ : ℂ) * cexp (arg (deriv g z) * I) = deriv g z := norm_mul_exp_arg_mul_I _
    have h3 : cis (A.arg z) = cexp (arg (deriv g z) * I) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (h1.symm.trans h2.symm)
    unfold cis at h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : A.arg z - arg (deriv g z) = (n : ℝ) * (2 * π) := by linarith
    change A.arg z - arg (deriv g z) ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  have hp : ((c : ℂ) + (δ / 2 : ℝ) * I) ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith
    · simpa [QuantumZipper.H] using hδ
  refine ⟨0, _, sect_flat (k := A.arg ((c : ℂ) + (δ / 2 : ℝ) * I) -
    arg (deriv g ((c : ℂ) + (δ / 2 : ℝ) * I))) ?_⟩
  have hball : ∀ᶠ t : ℝ in 𝓝 c, (t : ℂ) ∈ ball (c : ℂ) δ :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
  filter_upwards [hball] with t ht
  obtain ⟨h1, h2, h3⟩ := hb _ ht
  obtain ⟨h4, h5⟩ := hreal t h1 (by simpa using h3)
  have h6 : Tendsto (fun z => arg (deriv g z)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    have h7 := ((continuousAt_arg h2).comp (hdc.continuousAt (isOpen_ball.mem_nhds h1))).tendsto
    have h8 : arg (deriv g t) = 0 := by
      rw [show deriv g t = (((deriv g t).re : ℝ) : ℂ) from Complex.ext rfl (by simpa using h4),
        arg_ofReal_of_nonneg h5.le]
    simp only [Function.comp_apply, h8] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  have h9 := h6.const_add (A.arg ((c : ℂ) + (δ / 2 : ℝ) * I) - arg (deriv g ((c : ℂ) + (δ / 2 : ℝ) * I)))
  rw [add_zero] at h9
  refine h9.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with z h10 h11
  have := hUp.constant_of_mapsTo N4_5.isDiscrete_TT hcont hmaps hp ⟨h10, h11⟩
  linarith

namespace SideAt

variable {N : Nest} {A : Launch} {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S)

include H

/-- **The active mean has one angle term** at a real point off the hull. -/
theorem sect_mean (q : ℝ) {c : ℝ} (hc : c ∈ Ioo N.outer.l N.outer.r) (hc0 : c ≠ 0)
    (hoff : (A.wall c : ℂ) ∉ closure (a.toDrive.hull S)) : HasSect (pulledMean q A a S) c := by
  obtain ⟨δ, F, hδ, hd, hH, hR, h0, hF⟩ := H.chart_near hc hc0 hoff
  have hW := H.cont
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using H.tr.zero
  have hT : ∀ y : ℝ, HasSect (fun z => arg (F z - y)) c := fun y => sect_arg hδ hd hH hR h0 y
  have hT0 : HasSect (fun z => arg (F z)) c := by simpa using hT 0
  -- the derivative term
  have hD : HasSect (fun z => (QuantumZipper.logDerivFwd a.toDrive.realDriver S
      (localCoord A.embed z)).im) c := by
    refine ⟨0, 0, sect_flat ?_⟩
    have h1 : ∀ᶠ t : ℝ in 𝓝 c, (A.wall t : ℂ) ∉ closure (a.toDrive.hull S) :=
      (Complex.continuous_ofReal.continuousAt.comp
        (wall_continuous H.hN H.hA hc)).preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hoff)
    filter_upwards [h1, isOpen_Ioo.mem_nhds hc] with t h2 h3
    exact (InteractingSLE.Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0
      S.coe_nonneg h2).comp (tendsto_local H.hN H.hA h3)
  have hL : HasSect (fun z => ∑ i, A.word.ρL i * (1 - (1 -
      arg (F z - (min 0 (a.toDrive.left A.word i S - a.W S) : ℝ)) / π))) c :=
    sect_sum Finset.univ fun i => ((hT _).affine 0 (A.word.ρL i / π)).congr
      (Eventually.of_forall fun z => by ring)
  have hRr : HasSect (fun z => ∑ i, A.word.ρR i * (1 -
      arg (F z - (max 0 (a.toDrive.right A.word i S - a.W S) : ℝ)) / π)) c :=
    sect_sum Finset.univ fun i => ((hT _).affine (A.word.ρR i) (-A.word.ρR i / π)).congr
      (Eventually.of_forall fun z => by ring)
  have hM : HasSect (fun z => (a.reword A.word S).mean q (F z)) c := by
    refine ((((hT0.affine 1 (-2 / π)).add (hL.affine 0 (-1))).add hRr).affine 0 (π / √q)).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)),
      self_mem_nhdsWithin] with z h1 h2
    rw [N4_1Diff.mean_reword_eq q A.word a S (hH z h1 h2)]
    ring
  refine ((hM.add (hD.affine 0 (-QuantumZipper.chiC q))).add
    ((hasSect_lift H.hN H.hA hc).affine 0 (-chi q))).congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)),
    self_mem_nhdsWithin] with z h1 h2
  rw [(hF z h1 h2).2.2]
  simp only [pulledMean, InteractingSLE.couplingMean, Drive.centered]
  ring

/-- The active mean is harmonic off the hull in the outer cap. -/
theorem harmonic_mean (q : ℝ) : InnerProductSpace.HarmonicOnNhd (pulledMean q A a S)
    {z | z ∈ points N.outer.inside ∧ localCoord A.embed z ∉ a.toDrive.hull S} := by
  obtain ⟨-, -, -, -, -, -, hd, hl, -⟩ := id H.hA
  have hO : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  have hW := H.cont
  have hU : IsOpen (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver S) :=
    QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW S.coe_nonneg
  have hm := (N2_2Integrand.mean_ext (a.reword A.word S) q).1
  have h1 : InnerProductSpace.HarmonicOnNhd (InteractingSLE.couplingMean q a.toDrive.realDriver S
      ((a.reword A.word S).mean q)) (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver S) := by
    intro w hw
    have hfa : AnalyticAt ℂ (QuantumZipper.fwdMap a.toDrive.realDriver S) w :=
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW S.coe_nonneg).analyticAt (hU.mem_nhds hw)
    have hLa : AnalyticAt ℂ (QuantumZipper.logDerivFwd a.toDrive.realDriver S) w :=
      (InteractingSLE.isDerivLog_fwdMap hW S.coe_nonneg).1.analyticAt (hU.mem_nhds hw)
    exact (harmonicAt_comp (hm _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hW S.coe_nonneg hw)) hfa).sub
      (hLa.harmonicAt_im.const_smul (c := QuantumZipper.chiC q))
  intro z hz
  exact (harmonicAt_comp (h1 _ ⟨(embed_pt H.hA hz.1).2, hz.2⟩) (hd.analyticAt (hO.mem_nhds hz.1))).sub
    ((harmonicOnNhd_lift hO hd hl z hz.1).const_smul (c := chi q))

end SideAt

end IGBlueprint.Lib.N4_1Field
