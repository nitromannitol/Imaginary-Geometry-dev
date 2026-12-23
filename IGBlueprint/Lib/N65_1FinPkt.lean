import IGBlueprint.Lib.N65_1FinPar
import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N14_1PocketUnique
import IGBlueprint.Lib.N27_1FinFlat

/-!
# Node 65.1: charts into the pocket of the first line

`pocket_sym`: a chart `M` of a half-disk into the component of the first line `c` on the side `σ`, whose real points go to `c` or to the ray of
the side `σ`, factors through the chart of the pocket by a symmetric chart of the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd)
open IGBlueprint.Lib.N5_3Fin (chart_cont chart_inj chart_zero chart_pole upper_finite)
open IGBlueprint.Lib.N27_4Fin (Clear)
open QuantumZipper (Hbar)

variable {σ : Side} {c : Curve} {P : Pocket}

theorem miss_real (h : Miss σ c) : Disjoint c.realTrace σ.ray := disjoint_left.2 fun _ hx hr => h _ hr hx

theorem miss_ends (hc : c ∈ Clear σ) (hm : Miss σ c) (hP : P.ofChord c) (hs : P.side = σ) : P.first = 0 ∧ P.last = 1 :=
  N14_1.first_last hc.1.1 hc.1.2.1 hc.1.2.2.1 hP (hs ▸ miss_real hm)

theorem disk_bot {t : ℝ} (ht : (t:ℂ) ∈ ball (0:ℂ) 1) : (𝓝[halfDisk 1] (t:ℂ)).NeBot := by
  have h1 : (𝓝[QuantumZipper.H] (t:ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    show (0:ℝ) ≤ (t:ℂ).im
    simp
  have h2 : 𝓝[QuantumZipper.H ∩ ball 0 1] (t:ℂ) = 𝓝[QuantumZipper.H] (t:ℂ) :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht))
  show (𝓝[QuantumZipper.H ∩ ball 0 1] (t:ℂ)).NeBot
  rw [h2]; exact h1

theorem pocket_into (hc : c ∈ Clear σ) (hm : Miss σ c) (hP : P.ofChord c) (hs : P.side = σ) {M : ℂ → ℂ}
    (hcont : ContinuousOn M (ball 0 1 ∩ Hbar)) (hM : ∀ z ∈ halfDisk 1, M z ∈ H ∧ pt (M z) ∉ c.trace)
    (hb : ∃ u ∈ Ioo (-1:ℝ) 1, ∃ y ∈ σ.ray, M u = (y:ℝ)) : MapsTo M (halfDisk 1) (points P.dom) := by
  obtain ⟨u, hu, y, hy, he⟩ := hb
  have hub : (u:ℂ) ∈ ball (0:ℂ) 1 := N63_6Fin.real_ball hu
  have huH : (u:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (u:ℂ).im; simp
  have hyP : realPt y ∈ P.base := by
    rw [N14_1.base_eq' hc.1.1 hc.1.2.1 hc.1.2.2.1 (miss_real hm) hP hs]; exact ⟨y, hy, rfl⟩
  obtain ⟨r, hr, hB⟩ := N14_1.near_ball (hm y hy)
  obtain ⟨z', hz', hz'H, hz'd⟩ := N14_1.pocket_near_base hP hyP r hr
  have hne := disk_bot hub
  have h1 : Tendsto M (𝓝[halfDisk 1] (u:ℂ)) (𝓝 (y:ℂ)) := by
    rw [← he]
    exact (hcont _ ⟨hub, huH⟩).mono fun z hz => ⟨hz.2, up_bar hz.1⟩
  obtain ⟨z, hz, hzd⟩ := ((h1.eventually (ball_mem_nhds (y:ℂ) hr)).and self_mem_nhdsWithin).exists
  obtain ⟨a, ha, hPa⟩ := hP.2.2.2.1
  have hBc : IsPreconnected (ball (y:ℂ) r ∩ {w : ℂ | 0 < w.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have h2 : M z ∈ points P.dom := by
    have h3 := hBc.subset_connectedComponentIn (show z' ∈ _ from ⟨hz', hz'H⟩) hB (show M z ∈ _ from ⟨hz, (hM z hzd).1⟩)
    have h4 := hz'd
    rw [hPa] at h4 ⊢
    rwa [connectedComponentIn_eq h4]
  have hS : IsPreconnected (M '' halfDisk 1) := by
    refine IsPreconnected.image ?_ _ (hcont.mono fun z hz => ⟨hz.2, up_bar hz.1⟩)
    exact (((convex_halfSpace_gt Complex.imLm.isLinear 0)).inter (convex_ball (0:ℂ) 1)).isPreconnected
  intro v hv
  have h5 := hS.subset_connectedComponentIn (mem_image_of_mem M hzd) (F := H \ c.finiteTrace)
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(hM v hv).1, (hM v hv).2⟩) (mem_image_of_mem M hv)
  rw [hPa] at h2 ⊢
  rwa [connectedComponentIn_eq h2]

/-- **The chart factors through the pocket.** -/
theorem pocket_sym (hc : c ∈ Clear σ) (hm : Miss σ c) (hP : P.ofChord c) (hs : P.side = σ) {M : ℂ → ℂ}
    (hd : DifferentiableOn ℂ M (halfDisk 1)) (hi : InjOn M (halfDisk 1)) (hcont : ContinuousOn M (ball 0 1 ∩ Hbar))
    (hM : ∀ z ∈ halfDisk 1, M z ∈ H ∧ pt (M z) ∉ c.trace) (hr : ∀ u ∈ Ioo (-1:ℝ) 1, pt (M u) ∈ c.trace ∨ ∃ y ∈ σ.ray, M u = (y:ℝ))
    (hb : ∃ u ∈ Ioo (-1:ℝ) 1, ∃ y ∈ σ.ray, M u = (y:ℝ)) (h0 : M 0 = 0) :
    MapsTo M (halfDisk 1) (points P.dom) ∧
      ∃ ψ θ, Sym ψ θ ∧ ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → P.chart (pt (ψ z)) = pt (M z) := by
  have hin := pocket_into hc hm hP hs hcont hM hb
  refine ⟨hin, ?_⟩
  obtain ⟨hf, hl⟩ := miss_ends hc hm hP hs
  obtain ⟨f1, f2, f3, f4, -⟩ := N4_5J.pocket_facts hP
  let φ := (QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H f1 f3).symm
  have g1 : DifferentiableOn ℂ φ (localCoord P.chart '' QuantumZipper.H) := QuantumZipper.CA.differentiableOn_univalentOPH_symm _ f1 f3
  have g2 : ∀ z ∈ QuantumZipper.H, φ (localCoord P.chart z) = z := fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply _ f1 f3 hz
  have g3 : ∀ w ∈ points P.dom, φ w ∈ QuantumZipper.H ∧ P.chart (pt (φ w)) = pt w := by
    intro w hw
    rw [← f4] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [g2 z hz]
    refine ⟨hz, ?_⟩
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (upper_finite hP hz)
    show _ = pt (value (P.chart (pt z)))
    rw [← hv]; rfl
  have hgg : ∀ w ∈ points P.dom, φ w = value (InverseOn P.chart (closure half) (pt w)) := fun w hw => by
    obtain ⟨a1, a2⟩ := g3 w hw
    rw [← a2, N6_4Fin.inverseOn_eq (chart_inj hP) (N6_1.pt_mem_closure_half' (show 0 ≤ (φ w).im from (show (0:ℝ) < (φ w).im from a1).le))]
    rfl
  have hdH : H ∩ ball ((0:ℝ):ℂ) 1 = halfDisk 1 := by rw [ofReal_zero]; rfl
  have hgcont : ContinuousOn M (ball 0 1 ∩ Hbar) := hcont
  have hhB : ∀ {z}, z ∈ halfDisk 1 → z ∈ ball (0:ℂ) 1 ∩ Hbar := fun hz => ⟨hz.2, up_bar hz.1⟩
  have hlim : ∀ t : ℝ, (t:ℂ) ∈ ball ((0:ℝ):ℂ) 1 → Tendsto (fun z => (φ (M z)).im) (𝓝[ball ((0:ℝ):ℂ) 1 ∩ H] (t:ℂ)) (𝓝 0) := by
    intro t ht
    have ht' : (t:ℂ) ∈ ball (0:ℂ) 1 := by rwa [ofReal_zero] at ht
    have htI : t ∈ Ioo (-1:ℝ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at ht'; exact abs_lt.1 ht'
    have htH : (t:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (t:ℂ).im; simp
    rw [inter_comm, hdH]
    have hne := disk_bot ht'
    have h1 : Tendsto (fun z => pt (M z)) (𝓝[halfDisk 1] (t:ℂ)) (𝓝 (pt (M t))) :=
      (OnePoint.continuous_coe.tendsto _).comp ((hcont _ ⟨ht', htH⟩).mono fun z hz => hhB hz)
    have h2 : ∀ᶠ z in 𝓝[halfDisk 1] (t:ℂ), pt (M z) ∈ onSphere P.dom :=
      eventually_nhdsWithin_of_forall fun z hz => ⟨M z, hin hz, rfl⟩
    have hcl : pt (M t) ∈ closure (onSphere P.dom) := mem_closure_of_tendsto h1 h2
    have h3 := (N6_6Branch.inverse_continuous hP _ hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, h2.mono fun z hz => subset_closure hz⟩)
    rw [← N6_6Branch.closed_image hP] at hcl
    obtain ⟨w, hw, hwe⟩ := hcl
    rw [← hwe, N6_4Fin.inverseOn_eq (chart_inj hP) hw] at h3
    have hoff : pt (M t) ∉ onSphere P.dom := fun h => by
      have h4 := N6_6Region.dom_in hP h
      rcases hr t htI with h5 | ⟨y, -, h5⟩
      · exact h4.2 h5
      · rw [h5] at h4; exact N27_4Fin.realPt_not_half _ h4.1
    have hwh : w ∉ half := fun h => hoff (by rw [← hwe, ← N9_8.image_half hP]; exact mem_image_of_mem _ h)
    have hwp : w ≠ pole := fun h => by
      rw [h, chart_pole hP, hl, show c.run 1 = pole from hc.1.2.2.1] at hwe
      exact OnePoint.infty_ne_coe _ hwe
    obtain ⟨s, rfl⟩ := N4_5B.frontier_real ⟨hw, hwh⟩ hwp
    have h4 := (Complex.continuous_im.tendsto _).comp ((N1_1.continuousAt_value (s:ℂ)).tendsto.comp h3)
    have h5 : (value (pt (s:ℂ))).im = 0 := ofReal_im s
    rw [h5] at h4
    refine h4.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    show (value (InverseOn P.chart (closure half) (pt (M z)))).im = _
    rw [← hgg _ (hin hz)]
  obtain ⟨ψ, S, he⟩ := N27_1Fin.exists_flat_ext (φ := fun z => φ (M z)) (x := 0) one_pos
    (by rw [hdH]; exact g1.comp hd fun z hz => f4 ▸ hin hz)
    (by
      rw [hdH]
      intro z hz w hw h
      refine hi hz hw (OnePoint.coe_injective ?_)
      show pt (M z) = pt (M w)
      rw [← (g3 _ (hin hz)).2, ← (g3 _ (hin hw)).2]
      exact congrArg (fun v => P.chart (pt v)) h)
    (by rw [hdH]; exact fun z hz => (g3 _ (hin hz)).1) hlim
  have key : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → P.chart (pt (ψ z)) = pt (M z) := by
    intro z hz h0z
    rcases h0z.eq_or_lt with h | h
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨z.re, Complex.ext rfl (by simp [← h])⟩
      have htH : (t:ℂ) ∈ Hbar := h0z
      have hne := disk_bot hz
      have a1 : Tendsto (fun z => pt (M z)) (𝓝[halfDisk 1] (t:ℂ)) (𝓝 (pt (M t))) :=
        (OnePoint.continuous_coe.tendsto _).comp ((hcont _ ⟨hz, htH⟩).mono fun z hz => hhB hz)
      have hzz : (t:ℂ) ∈ ball ((0:ℝ):ℂ) 1 := by rwa [ofReal_zero]
      have a2 : Tendsto (fun z => pt (ψ z)) (𝓝[halfDisk 1] (t:ℂ)) (𝓝[closure half] (pt (ψ t))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp
          ((S.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hzz)).tendsto.mono_left nhdsWithin_le_nhds), eventually_nhdsWithin_of_forall fun w hw => ?_⟩
        exact N6_1.pt_mem_closure_half' (S.up w (by rw [ofReal_zero]; exact hw.2) hw.1).le
      have a3 := (chart_cont hP (pt (ψ t)) (N6_1.pt_mem_closure_half' (S.real _ hzz (by simp)).ge)).tendsto.comp a2
      refine tendsto_nhds_unique a3 (a1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_))
      show _ = P.chart (pt (ψ w))
      rw [he (hdH ▸ hw)]
      exact (g3 _ (hin hw)).2.symm
    · rw [he (hdH ▸ ⟨h, hz⟩)]
      exact (g3 _ (hin ⟨h, hz⟩)).2
  have hψ0 : ψ 0 = 0 := by
    have h1 := key 0 (mem_ball_self one_pos) (by simp)
    have h0b : (0:ℂ) ∈ ball ((0:ℝ):ℂ) 1 := by rw [ofReal_zero]; exact mem_ball_self one_pos
    rw [h0, show pt 0 = P.chart (pt 0) by rw [chart_zero hP, hf]; exact hc.1.2.1.symm] at h1
    exact OnePoint.coe_injective (chart_inj hP (N6_1.pt_mem_closure_half' (S.real _ h0b (by simp)).ge) (N6_1.pt_mem_closure_half' (by simp)) h1)
  obtain ⟨θ, hθ⟩ := N63_6Fin.to_sym (Q := ψ) ⟨one_pos, by have := S.diff; rwa [ofReal_zero] at this, by have := S.inj; rwa [ofReal_zero] at this,
    fun x hx => S.real x (by rw [ofReal_zero, mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact hx) (by simp),
    fun z hz h => S.up z (by rwa [ofReal_zero]) h, hψ0⟩
  exact ⟨ψ, θ, hθ, key⟩

end IGBlueprint.Lib.N65_1Fin
