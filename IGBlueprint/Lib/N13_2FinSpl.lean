import IGBlueprint.Lib.N13_2FinInc
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N9_4FinBtw
import IGBlueprint.Lib.N5_3FinGap

/-!
# Node 13.2: an inclusion split into two one-sided inclusions

`split`: an embedding `h` of the half-plane fixing `0` and `∞` is a composition `q ∘ g`, where `g` keeps the
left ray and `q` keeps the right ray. The intermediate region is the pocket on the right of the image of
the left ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb map_facts realPt_mem realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_6Region (dom_in dom_region)
open IGBlueprint.Lib.N5_3Fin (chart_cont chart_inj chart_zero chart_pole Good exists_pocket_at)

/-- **Boundary values increase.** -/
theorem emb_mono {F : SphereMap} (hF : Emb F) {l r : ℝ} (hr : ∀ t ∈ Ioo l r, ∃ x, F (realPt t) = realPt x) :
    StrictMonoOn (fun t : ℝ => (value (F (realPt t))).re) (Ioo l r) := by
  have hnp : ∀ z : ℂ, 0 ≤ z.im → F (pt z) ≠ pole := fun z hz e =>
    OnePoint.coe_ne_infty z (hF.inj (N4_5.pt_mem_closure_half hz) pole_mem (e.trans hF.inf.symm))
  have hc : ContinuousOn (localCoord F) {z : ℂ | 0 ≤ z.im} := by
    have h1 : ContinuousOn (fun z : ℂ => F (pt z)) {z : ℂ | 0 ≤ z.im} :=
      hF.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => F (pt z))
      (N4_5.continuousAt_value (hnp z hz)) (h1 z hz)
  refine N6_4Fin.strictMono_of hF.diff hF.injH hF.mapsH hc fun t ht => ?_
  obtain ⟨x, hx⟩ := hr t ht
  show (value (F (realPt t))).im = 0
  rw [hx]
  exact Complex.ofReal_im x

theorem split {h : SphereMap} (hh : Emb h) (h0 : h (pt 0) = pt 0) :
    ∃ q g : SphereMap, Emb q ∧ Emb g ∧ q (pt 0) = pt 0 ∧ g (pt 0) = pt 0 ∧
      (∀ z ∈ closure half, q (g z) = h z) ∧
      (∀ x : ℝ, 0 < x → ∃ t, q (realPt x) = realPt t) ∧
      (∀ y : ℝ, y < 0 → ∃ t : ℝ, t < 0 ∧ g (realPt y) = realPt t) ∧
      ∀ x : ℝ, x < 0 → ∃ y : ℝ, y < 0 ∧ g (realPt y) = realPt x := by
  have hl := N7_3Fin.last_alongRay .left
  set c := (alongRay .left).map h with hc
  obtain ⟨f1, f2, f3⟩ := map_facts hl.walk.sub hh.cont
  have cs : c.Simple := N7_3Fin.simple_map hl.simple hl.walk.sub hh.cont hh.inj
  have c0 : c.start = pt 0 := by rw [hc, f1, hl.walk.start, h0]
  have c1 : c.finish = pole := by rw [hc, f2, hl.fin, hh.inf]
  have ct : c.trace ⊆ closure half := by
    rw [hc, f3]
    exact (image_mono hl.walk.sub).trans hh.maps.image_subset
  have co : ∀ p, p ∈ c.openTrace ↔ ∃ y : ℝ, y < 0 ∧ h (realPt y) = p := by
    intro p
    rw [N9_3Fin.openTrace_simple cs, c0, c1, hc, f3, N7_3Fin.alongRay_trace]
    constructor
    · rintro ⟨⟨_, (rfl | ⟨y, hy, rfl⟩), rfl⟩, hn⟩
      · exact (hn (.inr hh.inf)).elim
      · have hy' : y ≤ 0 := by simpa [Side.sign] using hy
        refine ⟨y, hy'.lt_of_ne ?_, rfl⟩
        rintro rfl
        exact hn (.inl h0)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨_, .inr ⟨y, by simp [Side.sign]; exact hy.le, rfl⟩, rfl⟩, ?_⟩
      rintro (e | e)
      · rw [← h0] at e
        exact hy.ne (realPt_inj (hh.inj (realPt_mem y) pt_zero_mem e))
      · rw [mem_singleton_iff, ← hh.inf] at e
        exact OnePoint.coe_ne_infty _ (hh.inj (realPt_mem y) pole_mem e)
  have hG : Good c := ⟨cs, c0, c1, ct⟩
  -- the region avoids the curve
  have hoff : ∀ p ∈ h '' half, p ∈ half \ c.trace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hh.up hz, fun hm => ?_⟩
    rw [hc, f3, N7_3Fin.alongRay_trace] at hm
    obtain ⟨w, hw, e⟩ := hm
    have hw' : w ∈ closure half := hl.walk.sub (by rw [N7_3Fin.alongRay_trace]; exact hw)
    have := hh.inj hw' (subset_closure hz) e
    subst this
    rcases hw with rfl | ⟨y, -, rfl⟩
    · exact N17_2Comp.pole_not_mem_half hz
    · exact realPt_not_half y hz
  have hI : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
  obtain ⟨p, hp, hpz⟩ := exists_pocket_at hG (hoff _ ⟨_, hI, rfl⟩)
  have himg : p.chart '' half = onSphere p.dom := N9_8.image_half hp
  have hsub : h '' half ⊆ onSphere p.dom := by
    have h3 : IsPreconnected (pt ⁻¹' (h '' half)) := by
      rw [hh.pre.image_half, show pt ⁻¹' (pt '' (localCoord h '' H)) = localCoord h '' H from
        preimage_image_eq _ OnePoint.coe_injective]
      exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hh.diff.continuousOn
    obtain ⟨z₁, hz₁, hz₁'⟩ := hpz
    have h4 : pt ⁻¹' (h '' half) ⊆ H \ c.finiteTrace := fun w hw =>
      ⟨mem_half.1 (hoff _ hw).1, (hoff _ hw).2⟩
    have h5 := h3.subset_connectedComponentIn (show z₁ ∈ pt ⁻¹' (h '' half) from ⟨_, hI, hz₁'.symm⟩) h4
    obtain ⟨z₀, -, e⟩ := hp.2.2.2.1
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := hh.up hz
    refine ⟨w, ?_, hw⟩
    rw [e] at hz₁ ⊢
    rw [connectedComponentIn_eq hz₁]
    exact h5 (show pt w ∈ h '' half from hw ▸ ⟨z, hz, rfl⟩)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcl : MapsTo h (closure half) (p.chart '' closure half) := by
    intro z hz
    have h1 : h z ∈ closure (h '' half) := hh.cont.image_closure ⟨z, hz, rfl⟩
    have h2 : closure (h '' half) ⊆ p.chart '' closure half := by
      refine closure_minimal ((hsub.trans himg.ge).trans (image_mono subset_closure))
        (hK.image_of_continuousOn (chart_cont hp)).isClosed
    exact h2 h1
  set q := p.chart with hq
  set g : SphereMap := InverseOn q (closure half) ∘ h with hg
  have gs : ∀ z ∈ closure half, g z ∈ closure half ∧ q (g z) = h z := fun z hz => by
    have := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ q x = h z) (hcl hz)
    exact this
  have gc : ContinuousOn g (closure half) :=
    (N14_1.continuousOn_inverseOn hK (chart_cont hp) (chart_inj hp)).comp hh.cont hcl
  have gi : InjOn g (closure half) := fun z hz w hw e => hh.inj hz hw (by
    rw [← (gs z hz).2, ← (gs w hw).2, e])
  have gu : MapsTo g half half := fun z hz => by
    have h1 : h z ∈ q '' half := himg.ge (hsub ⟨z, hz, rfl⟩)
    obtain ⟨w, hw, e⟩ := h1
    have := chart_inj hp (subset_closure hw) (gs z (subset_closure hz)).1 (e.trans (gs z (subset_closure hz)).2.symm)
    rwa [← this]
  -- the left ray goes to the side opposite to the base
  have bopp : bank q p.side.opp = (p.arc c).openTrace := hp.2.2.2.2.2.2.2.1
  have hbase : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  have hdis : Disjoint p.base c.trace := hp.2.2.2.2.2.2.1
  have harc : ∀ y : ℝ, y < 0 → g (realPt y) = pt 0 ∨ g (realPt y) = pole ∨
      ∃ x ∈ p.side.opp.ray, g (realPt y) = realPt x := by
    intro y hy
    obtain ⟨h1, h2⟩ := gs _ (realPt_mem y)
    have h3 : h (realPt y) ∈ c.trace := image_mono Ioo_subset_Icc_self ((co _).2 ⟨y, hy, rfl⟩)
    rcases closed_cases h1 with h4 | h4 | ⟨x, h4⟩
    · have h5 : q (g (realPt y)) ∈ onSphere p.dom := himg ▸ ⟨_, h4, rfl⟩
      rw [h2] at h5
      exact ((dom_in hp h5).2 h3).elim
    · exact .inr (.inl h4)
    · rcases lt_trichotomy (p.side.sign * x) 0 with h5 | h5 | h5
      · refine .inr (.inr ⟨x, ?_, h4⟩)
        show 0 < p.side.opp.sign * x
        rw [N7_3Fin.sign_opp]; linarith
      · left
        rw [h4, (mul_eq_zero.1 h5).resolve_left (N7_3Fin.sign_ne _)]
        rfl
      · exfalso
        have h6 : q (g (realPt y)) ∈ p.base := ⟨_, ⟨x, h5, rfl⟩, by rw [h4]⟩
        rw [h2] at h6
        exact disjoint_left.1 hdis h6 h3
  obtain ⟨p0, p01, p1, -⟩ := id hp
  have hT : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc p.first p.last := by
    intro t ht
    obtain ⟨y, hy, e⟩ := (co (c.run t)).1 ⟨t, ht, rfl⟩
    have h2 := (gs _ (realPt_mem y)).2
    rw [e] at h2
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    rcases harc y hy with h3 | h3 | ⟨x, hx, h3⟩
    · rw [h3, hq, chart_zero hp] at h2
      have := cs ⟨p0, p01.le.trans p1⟩ htI h2
      rw [← this]; exact ⟨le_rfl, p01.le⟩
    · rw [h3, hq, chart_pole hp] at h2
      have := cs ⟨p0.trans p01.le, p1⟩ htI h2
      rw [← this]; exact ⟨p01.le, le_rfl⟩
    · have h4 : c.run t ∈ (p.arc c).openTrace := by
        rw [← bopp, ← h2, h3]
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h5 : c.run t ∈ (p.arc c).trace := image_mono Ioo_subset_Icc_self h4
      unfold Pocket.arc at h5
      rw [N15_1.trace_part c p0 p01.le p1] at h5
      obtain ⟨u, hu, e2⟩ := h5
      have := cs ⟨p0.trans hu.1, hu.2.trans p1⟩ htI e2
      rwa [← this]
  have hfirst : p.first = 0 := by
    by_contra hne
    have h1 : 0 < p.first := lt_of_le_of_ne p0 (Ne.symm hne)
    have := (hT (p.first / 2) ⟨by linarith, by linarith⟩).1
    linarith
  have hlast : p.last = 1 := by
    by_contra hne
    have h1 : p.last < 1 := lt_of_le_of_ne p1 hne
    have := (hT ((p.last + 1) / 2) ⟨by linarith [p0.trans_lt p01], by linarith⟩).2
    linarith
  have q0 : q (pt 0) = pt 0 := by rw [hq, chart_zero hp, hfirst]; exact c0
  have q1 : q pole = pole := by rw [hq, chart_pole hp, hlast]; exact c1
  have g0 : g (pt 0) = pt 0 := chart_inj hp (gs _ pt_zero_mem).1 pt_zero_mem (by
    rw [show p.chart (g (pt 0)) = h (pt 0) from (gs _ pt_zero_mem).2, h0]; exact q0.symm)
  have g1 : g pole = pole := chart_inj hp (gs _ pole_mem).1 pole_mem (by
    rw [show p.chart (g pole) = h pole from (gs _ pole_mem).2, hh.inf]; exact q1.symm)
  have hge : Emb g := by
    refine ⟨gc, gi, g1, gu, ?_⟩
    refine (N6_4Fin.inverse_diff hp hh.diff fun z hz => ?_).congr fun z hz => ?_
    · rw [← hh.pt_eq hz]
      exact hsub ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · show value (InverseOn q (closure half) (h (pt z))) = _
      rw [hh.pt_eq hz]
  have hqe : Emb q := by
    refine ⟨chart_cont hp, chart_inj hp, q1, fun z hz => ?_, ?_⟩
    · exact (dom_in hp (himg ▸ ⟨z, hz, rfl⟩ : q z ∈ onSphere p.dom)).1
    · intro z hz
      have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
      refine (hp.2.2.2.2.1.1.1.1.2.2.2.2 _ hz' fun e => ?_).differentiableWithinAt
      have h1 := (dom_in hp (himg ▸ ⟨_, hz', rfl⟩ : q (pt z) ∈ onSphere p.dom)).1
      rw [show q (pt z) = pole from e] at h1
      exact N17_2Comp.pole_not_mem_half h1
  have hreal : ∀ y : ℝ, y < 0 → ∃ x ∈ p.side.opp.ray, g (realPt y) = realPt x := by
    intro y hy
    rcases harc y hy with h1 | h1 | h1
    · exact absurd (realPt_inj (gi (realPt_mem y) pt_zero_mem (h1.trans g0.symm))) hy.ne
    · exact absurd (gi (realPt_mem y) pole_mem (h1.trans g1.symm)) (OnePoint.coe_ne_infty _)
    · exact h1
  -- orientation
  set τ : ℝ → ℝ := fun t => (value (g (realPt t))).re with hτ
  have hτv : ∀ y < 0, g (realPt y) = realPt (τ y) := fun y hy => by
    obtain ⟨x, -, hx⟩ := hreal y hy
    rw [hτ]; simp only
    rw [hx]; rfl
  have hneg : ∀ y < 0, τ y < 0 := by
    intro y hy
    have hm := emb_mono hge (l := 2 * y) (r := 0) fun t ht => by
      obtain ⟨x, -, hx⟩ := hreal t ht.2
      exact ⟨x, hx⟩
    have hc0 : ContinuousAt τ 0 := by
      have h1 : Continuous fun t : ℝ => g (realPt t) := gc.comp_continuous
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
      have h2 : g (realPt 0) ≠ pole := by
        rw [show realPt 0 = pt 0 from rfl, g0]; exact OnePoint.coe_ne_infty _
      exact Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (f := fun t : ℝ => g (realPt t)) (N4_5.continuousAt_value h2) h1.continuousAt)
    have ht0 : τ 0 = 0 := by
      show (value (g (pt 0))).re = 0
      rw [g0]; rfl
    have h3 : τ (y / 2) ≤ 0 := by
      have h4 : Tendsto τ (𝓝[<] 0) (𝓝 0) := by
        have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
        rwa [ht0] at this
      refine ge_of_tendsto h4 ?_
      have h5 : Ioo (y / 2) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
      filter_upwards [h5] with t ht
      exact (hm ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1).le
    exact (hm ⟨by linarith, hy⟩ ⟨by linarith, by linarith⟩ (by linarith : y < y / 2)).trans_le h3
  have hside : p.side = .right := by
    obtain ⟨x, hx, e⟩ := hreal (-1) (by norm_num)
    have h1 := hneg (-1) (by norm_num)
    rw [hτv (-1) (by norm_num)] at e
    rw [realPt_inj e] at h1
    cases hs : p.side with
    | right => rfl
    | left =>
      rw [hs] at hx
      have h2 : 0 < Side.left.opp.sign * x := hx
      simp only [Side.opp, Side.sign, one_mul] at h2
      linarith
  refine ⟨q, g, hqe, hge, q0, g0, fun z hz => (gs z hz).2, fun x hx => ?_, fun y hy =>
    ⟨τ y, hneg y hy, hτv y hy⟩, fun x hx => ?_⟩
  · have h1 : q (realPt x) ∈ p.base := by
      unfold Pocket.base
      rw [hside]
      exact ⟨_, ⟨x, by show 0 < Side.right.sign * x; simpa [Side.sign] using hx, rfl⟩, rfl⟩
    obtain ⟨t, -, ht⟩ := hbase h1
    exact ⟨t, ht.symm⟩
  · have h1 : q (realPt x) ∈ (p.arc c).openTrace := by
      rw [← bopp, hside]
      exact ⟨_, ⟨x, by show 0 < Side.right.opp.sign * x; simpa [Side.opp, Side.sign] using hx, rfl⟩, rfl⟩
    unfold Pocket.arc at h1
    rw [hfirst, hlast, N1_1.part_zero_one, co] at h1
    obtain ⟨y, hy, e⟩ := h1
    refine ⟨y, hy, ?_⟩
    refine chart_inj hp (gs _ (realPt_mem y)).1 (realPt_mem x) ?_
    rw [show p.chart (g (realPt y)) = h (realPt y) from (gs _ (realPt_mem y)).2, e]

end IGBlueprint.Lib.N13_2Fin
