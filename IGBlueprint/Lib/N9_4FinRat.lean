import IGBlueprint.Lib.N9_4FinPkt
import IGBlueprint.Lib.N7_2FinTurn
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N6_3Stub

/-!
# Node 9.4: the side derivative near the start depends on the initial stub only

`near_same`: two simple curves with the same stub have the same trace near their start.
`transfer`: the change of the pocket chart near the start is a reflected conformal map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Near the start a simple curve is its stub. -/
theorem near_stub {c : Curve} (hs : c.Simple) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 c.start, p ∈ c.trace → p ∈ (c.stub r).trace := by
  set T := c.firstTime (sBall c.start r)ᶜ with hT
  have hT0 : 0 < T := N6_3.firstTime_outside_pos c hr
  have hTI := N15_3G1Cut.firstTime_mem c (sBall c.start r)ᶜ
  have hcl : IsClosed (c.run '' Icc T 1) :=
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hn : c.start ∉ c.run '' Icc T 1 := by
    rintro ⟨t, ht, he⟩
    have htI : t ∈ unitInterval := ⟨hT0.le.trans ht.1, ht.2⟩
    have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have he' : c.rep ⟨t, htI⟩ = c.rep ⟨0, h0⟩ := by
      have h1 : c.run t = c.run 0 := he
      rwa [N61_1.run_of_mem htI, N61_1.run_of_mem h0] at h1
    have := congrArg Subtype.val (rep_inj hs he')
    exact absurd this (ne_of_gt (hT0.trans_le ht.1))
  filter_upwards [hcl.isOpen_compl.mem_nhds hn] with p hp hpc
  show p ∈ (c.through (sBall c.start r)ᶜ).trace
  rw [N15_3Acc.trace_through_eq]
  obtain ⟨t, ht, rfl⟩ := hpc
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra h
  exact hp ⟨t, ⟨(not_le.1 h).le, ht.2⟩, rfl⟩

theorem stub_sub (c : Curve) (r : ℝ) : (c.stub r).trace ⊆ c.trace := by
  show (c.through (sBall c.start r)ᶜ).trace ⊆ _
  rw [N15_3Acc.trace_through_eq]
  have hTI := N15_3G1Cut.firstTime_mem c (sBall c.start r)ᶜ
  exact image_mono (Icc_subset_Icc_right hTI.2)

/-- Curves with the same stub have the same trace near the start. -/
theorem near_same {c c' : Curve} (hs : c.Simple) {q : Sph} (h0 : c.start = q) {r : ℝ} (hr : 0 < r)
    (h : c.stub r = c'.stub r) : ∀ᶠ p in 𝓝 q, p ∈ c.trace → p ∈ c'.trace := by
  have h1 := near_stub hs hr
  rw [h0] at h1
  filter_upwards [h1] with p hp hpc
  exact stub_sub c' r (h ▸ hp hpc)

variable {c c' : Curve} {s : Side}

/-- The chart of the pocket fixes the start. -/
theorem pk_zero (hM : Middle c) : (incident c s.sign).chart (pt 0) = pt 0 := (middle_opp hM s).ends.1

theorem pole_cl : pole ∈ closure half := by
  have := N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half 0)
  rwa [show exchange (realPt 0) = pole from N7_1C.exchange_zero] at this

theorem pt_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  rcases hz.lt_or_eq with h | h
  · exact subset_closure ⟨z, h, rfl⟩
  · have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [this]; exact realPt_mem _

/-- Near the start one pocket lies in the other. -/
theorem inside (hM : Middle c) (hM' : Middle c')
    (hsame : ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ z ∈ H ∩ ball (0 : ℂ) δ, (incident c s.sign).chart (pt z) ∈ (incident c' s.sign).chart '' half) ∧
      ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → (incident c s.sign).chart (pt z) ∈ c.trace →
        (incident c s.sign).chart (pt z) ∈ c'.trace := by
  set f := (incident c s.sign).chart with hf
  set f' := (incident c' s.sign).chart with hf'
  have hS := middle_opp hM s
  have hS' := middle_opp hM' s
  have hE := hS.emb
  have hE' := hS'.emb
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h0m : pt 0 ∈ closure half := by have := realPt_mem 0; rwa [realPt_zero] at this
  have hcf : ContinuousWithinAt f (closure half) (pt 0) := hE.cont _ h0m
  have hU : ∀ᶠ p in 𝓝[closure half] (pt 0), (f p ∈ c.trace → f p ∈ c'.trace) ∧
      (f p ∈ c'.trace → f p ∈ c.trace) := by
    have h1 : Tendsto f (𝓝[closure half] (pt 0)) (𝓝 (pt 0)) := by
      have := hcf.tendsto; rwa [show f (pt 0) = pt 0 from hS.ends.1] at this
    exact h1.eventually hsame
  rw [eventually_nhdsWithin_iff] at hU
  have hU2 := (OnePoint.continuous_coe.tendsto (0 : ℂ)).eventually hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff_ball.1 hU2
  have hcl : ∀ {z : ℂ}, 0 ≤ z.im → pt z ∈ closure half := pt_cl
  -- the upper half ball goes into the second pocket
  set A : Set ℂ := H ∩ ball (0 : ℂ) δ with hA
  have hAp : IsPreconnected A := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hfA : ContinuousOn (fun z => f (pt z)) A :=
    hE.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl (le_of_lt hz.1)
  have himg : ∀ z ∈ A, f (pt z) = pt (value (f (pt z))) ∧
      value (f (pt z)) ∈ points (incident c' s.sign).dom := by
    have hval : ∀ z ∈ A, f (pt z) = pt (value (f (pt z))) ∧
        value (f (pt z)) ∈ H \ c'.finiteTrace := fun z hz => by
      have h1 : f (pt z) ∈ f '' half := mem_image_of_mem _ ⟨z, hz.1, rfl⟩
      rw [hS.image] at h1
      obtain ⟨w, hw, hwe⟩ := h1
      have h2 : value (f (pt z)) = w := by rw [← hwe]; rfl
      rw [h2]
      have h3 := hS.dom_sub hw
      refine ⟨hwe.symm, h3.1, fun hc' => h3.2 ?_⟩
      have h4 := (hδU z hz.2 (hcl (le_of_lt hz.1))).2
      rw [show ((z : ℂ) : OnePoint ℂ) = pt z from rfl, ← hwe] at h4
      exact h4 hc'
    have hcv : ContinuousOn (fun z => value (f (pt z))) A := fun z hz =>
      ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => f (pt z))
        (by show ContinuousAt value (f (pt z)); rw [(hval z hz).1]; exact SphereRiemann.continuousAt_value _)
        (hfA z hz)
    -- a point near the ray
    obtain ⟨u, hu, huδ⟩ : ∃ u ∈ s.ray, |u| < δ := ⟨s.sign * (δ / 2), by
      show 0 < s.sign * (s.sign * (δ / 2)); rw [← mul_assoc, sign_sq]; linarith, by
      rw [abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (by linarith)]; linarith⟩
    obtain ⟨v, hv, hve⟩ : ∃ v ∈ s.ray, f (realPt u) = realPt v := by
      have h1 : f (realPt u) ∈ (incident c s.sign).base := by
        rw [Pocket.base, hS.side, opp_opp']; exact mem_image_of_mem _ ⟨u, hu, rfl⟩
      rw [hS.base, opp_opp'] at h1
      obtain ⟨v, hv, h2⟩ := h1
      exact ⟨v, hv, h2.symm⟩
    have hvo : s.opp.sign * v < 0 := by
      rw [sign_opp]; have : 0 < s.sign * v := hv; linarith
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (N9_8.isClosed_finiteTrace c').isOpen_compl (v : ℂ)
      (show (v : ℂ) ∈ (c'.finiteTrace)ᶜ from ray_not_middle hM' s ⟨v, hv, rfl⟩)
    have hnear := near_ball hS' hvo hε hεA
    obtain ⟨z, hzA, hzv⟩ : ∃ z ∈ A, value (f (pt z)) ∈ ball (v : ℂ) ε := by
      have hu0 : (u : ℂ) ∈ closure A := by
        have h1 : ((u : ℂ)) ∈ ball (0 : ℂ) δ := by
          rw [mem_ball, dist_zero_right, Complex.norm_real]; exact huδ
        have h2 : (u : ℂ) ∈ closure H := by
          rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; simp
        rw [hA, inter_comm]
        exact isOpen_ball.inter_closure ⟨h1, h2⟩
      have h3 : ContinuousWithinAt (fun z => value (f (pt z))) A (u : ℂ) := by
        have h4 : ContinuousWithinAt (fun z => f (pt z)) A (u : ℂ) :=
          ContinuousWithinAt.comp (g := f) (f := pt) (t := closure half) (hE.cont _ (realPt_mem u))
            OnePoint.continuous_coe.continuousWithinAt fun z hz => hcl (le_of_lt hz.1)
        refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => f (pt z)) ?_ h4
        show ContinuousAt value (f (realPt u))
        rw [hve]; exact SphereRiemann.continuousAt_value _
      have h5 : ball (v : ℂ) ε ∈ 𝓝 ((fun z => value (f (pt z))) (u : ℂ)) := by
        show _ ∈ 𝓝 (value (f (realPt u)))
        rw [hve]; exact ball_mem_nhds _ hε
      have h6 := h3 h5
      have := mem_closure_iff_nhdsWithin_neBot.1 hu0
      have h7 : ∀ᶠ z in 𝓝[A] (u : ℂ), value (f (pt z)) ∈ ball (v : ℂ) ε := h6
      obtain ⟨z, hz, hz'⟩ := (h7.and self_mem_nhdsWithin).exists
      exact ⟨z, hz', hz⟩
    have h7 : value (f (pt z)) ∈ points (incident c' s.sign).dom :=
      hnear ⟨hzv, (hval z hzA).2.1⟩
    obtain ⟨z₀, -, e⟩ := hS'.chord.2.2.2.1
    have h8 := (hAp.image _ hcv).subset_connectedComponentIn (F := H \ c'.finiteTrace)
      (mem_image_of_mem _ hzA) (by rintro _ ⟨w, hw, rfl⟩; exact (hval w hw).2)
    rw [e] at h7 ⊢
    rw [← connectedComponentIn_eq h7] at h8
    exact fun w hw => ⟨(hval w hw).1, h8 (mem_image_of_mem _ hw)⟩
  refine ⟨δ, hδ, fun z hz => ?_, fun z hz hz0 => (hδU z hz (hcl hz0)).1⟩
  rw [hS'.image]
  exact ⟨_, (himg z hz).2, (himg z hz).1.symm⟩

/-- **The change of charts near the start.** -/
theorem transfer (hM : Middle c) (hM' : Middle c')
    (hsame : ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace)) :
    ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ G (ball ((0 : ℝ) : ℂ) δ) ∧
      InjOn G (ball ((0 : ℝ) : ℂ) δ) ∧ G 0 = 0 ∧
      ∀ y : ℝ, |y| < δ → (G y).im = 0 ∧
        (incident c' s.sign).chart (pt (G y)) = (incident c s.sign).chart (realPt y) := by
  obtain ⟨δ, hδ, hin, htr⟩ := inside (s := s) hM hM' hsame
  set f := (incident c s.sign).chart with hf
  set f' := (incident c' s.sign).chart with hf'
  have hS := middle_opp hM s
  have hS' := middle_opp hM' s
  have hE : Emb f := hS.emb
  have hE' : Emb f' := hS'.emb
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h0m : pt 0 ∈ closure half := by have := realPt_mem 0; rwa [realPt_zero] at this
  set B : Set ℂ := QuantumZipper.Hbar ∩ ball (0 : ℂ) δ with hB
  have hBA : H ∩ ball (0 : ℂ) δ ⊆ B := fun z hz => ⟨show (0 : ℝ) ≤ z.im from le_of_lt hz.1, hz.2⟩
  have hcB : ContinuousOn (fun z => f (pt z)) B :=
    hE.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_cl hz.1
  -- the closed half ball goes to the closed pocket
  have hin' : ∀ z ∈ B, f (pt z) ∈ f' '' closure half := by
    intro z hz
    have h1 : z ∈ closure (H ∩ ball (0 : ℂ) δ) := by
      rw [inter_comm]
      refine isOpen_ball.inter_closure ⟨hz.2, ?_⟩
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz.1
    have h2 : f (pt z) ∈ closure ((fun z => f (pt z)) '' (H ∩ ball (0 : ℂ) δ)) :=
      ((hcB z hz).mono hBA).mem_closure_image h1
    refine closure_minimal ?_ (hK.image_of_continuousOn hE'.cont).isClosed h2
    rintro _ ⟨w, hw, rfl⟩
    exact image_mono subset_closure (hin w hw)
  set q : Sph → Sph := InverseOn f' (closure half) with hq
  have hqm : ∀ p ∈ f' '' closure half, q p ∈ closure half ∧ f' (q p) = p := by
    rintro _ ⟨x, hx, rfl⟩
    have : q (f' x) = x := N6_4Fin.inverseOn_eq hE'.inj hx
    rw [this]; exact ⟨hx, rfl⟩
  have hqc : ContinuousOn q (f' '' closure half) :=
    inv_cont hK hE'.cont (fun p hp => (hqm p hp).1) (fun p hp => (hqm p hp).2)
      fun x hx => N6_4Fin.inverseOn_eq hE'.inj hx
  have hpole : ∀ z ∈ B, q (f (pt z)) ≠ pole := fun z hz e => by
    have h1 := (hqm _ (hin' z hz)).2
    rw [e, hE'.inf] at h1
    have h2 := hE.inj pole_cl (pt_cl hz.1) (hE.inf.trans h1)
    exact OnePoint.coe_ne_infty z h2.symm
  set ψ : ℂ → ℂ := fun z => value (q (f (pt z))) with hψ
  have hψe : ∀ z ∈ B, q (f (pt z)) = pt (ψ z) := fun z hz => by
    rcases closed_cases (hqm _ (hin' z hz)).1 with ⟨w, -, h1⟩ | h1 | ⟨x, h1⟩
    · show _ = pt (value _); rw [← h1]; rfl
    · exact (hpole z hz h1).elim
    · show _ = pt (value _); rw [h1]; rfl
  have hψf : ∀ z ∈ B, f' (pt (ψ z)) = f (pt z) := fun z hz => by
    rw [← hψe z hz]; exact (hqm _ (hin' z hz)).2
  have hψc : ContinuousOn ψ B := fun z hz => by
    have h1 : ContinuousWithinAt (fun z => q (f (pt z))) B z :=
      ContinuousWithinAt.comp (g := q) (f := fun z => f (pt z)) (t := f' '' closure half)
        (hqc _ (hin' z hz)) (hcB z hz) hin'
    refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => q (f (pt z))) ?_ h1
    show ContinuousAt value (q (f (pt z)))
    rw [hψe z hz]; exact SphereRiemann.continuousAt_value _
  have hψH : MapsTo ψ (H ∩ ball (0 : ℂ) δ) H := by
    intro z hz
    obtain ⟨_, ⟨w, hw, rfl⟩, h2⟩ := hin z hz
    have h3 : q (f (pt z)) = pt w := by
      rw [← h2]; exact N6_4Fin.inverseOn_eq hE'.inj (subset_closure ⟨w, hw, rfl⟩)
    show value (q (f (pt z))) ∈ H
    rw [h3]; exact hw
  have hψi : InjOn ψ B := fun z hz w hw e => by
    have h1 : f (pt z) = f (pt w) := by rw [← hψf z hz, ← hψf w hw, e]
    exact OnePoint.coe_injective (hE.inj (pt_cl hz.1) (pt_cl hw.1) h1)
  have hψr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (ψ z).im = 0 := by
    intro z hz hz0
    have hzB : z ∈ B := ⟨hz0.ge, hz⟩
    have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
    rcases closed_cases (hqm _ (hin' z hzB)).1 with h1 | h1 | ⟨x, h1⟩
    · exfalso
      have h2 : f (pt z) ∈ f' '' half := ⟨_, h1, (hqm _ (hin' z hzB)).2⟩
      rw [hS'.image] at h2
      obtain ⟨w, hw, hwe⟩ := h2
      have h3 := hS'.dom_sub hw
      have h4 : f (pt z) ∈ half := by rw [← hwe]; exact ⟨w, h3.1, rfl⟩
      have h5 : f (pt z) ∈ c.trace := by
        rcases lt_or_ge 0 (s.sign * z.re) with hx | hx
        · exfalso
          have h6 : f (realPt z.re) ∈ (incident c s.sign).base := by
            rw [Pocket.base, hS.side, opp_opp']; exact mem_image_of_mem _ ⟨z.re, hx, rfl⟩
          rw [hS.base, opp_opp'] at h6
          obtain ⟨y, -, h7⟩ := h6
          have h8 : f (pt z) = realPt y := by rw [hzr]; exact h7.symm
          rw [h8] at h4
          exact realPt_not_half _ h4
        · have h6 := hS.right (x := z.re) (by rw [sign_opp]; linarith)
          rw [hzr]; exact h6
      exact h3.2 (show pt w ∈ c'.trace by rw [hwe]; exact htr z hz hzB.1 h5)
    · exact (hpole z hzB h1).elim
    · show (value (q (f (pt z)))).im = 0
      rw [h1]; exact Complex.ofReal_im x
  have hψd : DifferentiableOn ℂ ψ (H ∩ ball (0 : ℂ) δ) := by
    have hcd : DifferentiableOn ℂ (localCoord f') H := hE'.diff
    have hinvd := SmallGammaGeodesics.CC.differentiableOn_leftInv (ψ := fun w => value (q (pt w)))
      QuantumZipper.isOpen_H hcd hE'.injH fun z hz => by
        show value (q (pt (localCoord f' z))) = z
        rw [← hE'.pt_eq hz, show q (f' (pt z)) = pt z from
          N6_4Fin.inverseOn_eq hE'.inj (subset_closure ⟨z, hz, rfl⟩)]
        rfl
    have h1 : MapsTo (localCoord f) (H ∩ ball (0 : ℂ) δ) (localCoord f' '' H) := fun z hz => by
      obtain ⟨_, ⟨w, hw, rfl⟩, h2⟩ := hin z hz
      refine ⟨w, hw, ?_⟩
      show value (f' (pt w)) = value (f (pt z))
      rw [h2]
    refine (hinvd.comp (hE.diff.mono inter_subset_left) h1).congr fun z hz => ?_
    show value (q (f (pt z))) = value (q (pt (localCoord f z)))
    rw [← hE.pt_eq hz.1]
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  rw [← e0] at hψd hψr hψH
  obtain ⟨G, hGd, hGe, hGc⟩ := QuantumZipper.CA.exists_reflection_extension (x := 0) (r := δ) hψd
    (by rw [e0]; exact hψc) hψr
  have hψi0 : InjOn ψ {z | z ∈ ball ((0 : ℝ) : ℂ) δ ∧ z.im = 0} := by
    refine hψi.mono fun z hz => ?_
    have h1 := hz.1
    rw [e0] at h1
    exact ⟨show (0 : ℝ) ≤ z.im from hz.2.ge, h1⟩
  have hGi := N9_2Koebe.injOn_reflect hGe hGc hψr hψH (hψi.mono (by rw [e0]; exact hBA)) hψi0
  have h0B : (0 : ℂ) ∈ B := ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, mem_ball_self hδ⟩
  refine ⟨δ, G, hδ, hGd, hGi, ?_, fun y hy => ?_⟩
  · rw [hGe (by rw [e0]; exact h0B)]
    show value (q (f (pt 0))) = 0
    rw [show f (pt 0) = f' (pt 0) from (hS.ends.1).trans hS'.ends.1.symm,
      show q (f' (pt 0)) = pt 0 from N6_4Fin.inverseOn_eq hE'.inj h0m]
    rfl
  · have hyB : (y : ℂ) ∈ B := ⟨show (0 : ℝ) ≤ (y : ℂ).im by simp, by
      rw [mem_ball, dist_zero_right, Complex.norm_real]; exact hy⟩
    rw [hGe (by rw [e0]; exact hyB)]
    exact ⟨hψr _ (by rw [e0]; exact hyB.2) (Complex.ofReal_im y), hψf _ hyB⟩

end IGBlueprint.Lib.N9_4Fin
