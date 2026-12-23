import IGBlueprint.Lib.N11_4AvcLop
import IGBlueprint.Lib.N11_4AvtTop
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 11.4, `SideStepG`: plane topology

`spread`: a chart value next to a connected part of the line stays in one component of the complement of a cut.
`near_tip`: near the end of an arc, off the rest of the cut, the complement of the cut lies in one component.
`near_once`: where the region of a chart is locally connected, one common value next to a point is enough.
`near_bank`: where a value cuts the cut into two parts `A` and `B`, with the launch in `A` and the pole in `B`, the line between the launch
and a point with this value lies over `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Aws

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F

/-- **Along a connected set the component does not change.** -/
theorem spread {f : SphereMap} (hf : ContinuousOn f (closure half)) {K U : Set Sph} (hU : IsComp Kᶜ U) {E : Set Sph}
    (hE : IsPreconnected E) (hEc : E ⊆ closure half) (h : ∀ w ∈ E, ∀ᶠ z in 𝓝[half] w, f z ∉ K) {w₀ : Sph} (hw₀ : w₀ ∈ E)
    (h₀ : ∃ᶠ z in 𝓝[half] w₀, f z ∈ U) : ∀ w ∈ E, ∀ᶠ z in 𝓝[half] w, f z ∈ U := by
  have hW : ∀ w ∈ E, ∃ W ∈ 𝓝[half] w, IsPreconnected W ∧ W ⊆ half ∧ ∀ z ∈ W, f z ∉ K := fun w hw => by
    obtain ⟨W, h1, h2, h3, h4⟩ := half_local (h w hw)
    exact ⟨W, h2, h3, h4, fun z hz => h1 hz⟩
  choose! W hWn hWc hWh hWK using hW
  have hS := preconnected_collar hE hEc W hWn hWc hWh
  set S := ⋃ q ∈ E, W q with hSd
  have hSh : S ⊆ half := iUnion₂_subset hWh
  have h1 : IsPreconnected (f '' S) := hS.image _ (hf.mono (hSh.trans subset_closure))
  have h2 : f '' S ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact hWK q hq z hzq
  obtain ⟨z, hz, hzW⟩ := (h₀.and_eventually (hWn w₀ hw₀)).exists
  have h3 : f '' S ⊆ U := by
    obtain ⟨z0, -, e⟩ := hU
    rw [e] at hz ⊢
    rw [connectedComponentIn_eq hz]
    exact h1.subset_connectedComponentIn (mem_image_of_mem _ (mem_iUnion₂.2 ⟨w₀, hw₀, hzW⟩)) h2
  intro w hw
  filter_upwards [hWn w hw] with y hy
  exact h3 (mem_image_of_mem _ (mem_iUnion₂.2 ⟨w, hw, hy⟩))

/-- **Near the tip of an arc the complement is in one component.** -/
theorem near_tip {T B D : Set Sph} {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hFi : InjOn F (Icc 0 1)) (hB : IsClosed B)
    (hT : T = B ∪ F '' Icc 0 1) (h0 : F 0 ∈ half) (h0B : F 0 ∉ B) (hD : IsComp Tᶜ D) (hDc : F 0 ∈ closure D) :
    ∀ᶠ y in 𝓝 (F 0), y ∉ T → y ∈ D := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  -- a first part of the arc
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ t ∈ Icc 0 s, F t ∈ half ∧ F t ∉ B := by
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), F t ∈ half ∩ Bᶜ :=
      (hF 0 m0) ((hhalf.inter hB.isOpen_compl).mem_nhds ⟨h0, h0B⟩)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun t ht => ?_⟩
    refine h2 ⟨?_, ht.1, ht.2.trans ((min_le_right _ _).trans (by norm_num))⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (by linarith)
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs1.le
  have hsub' : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0.le le_rfl
  set A := F '' Icc 0 s with hA
  set B' := B ∪ F '' Icc s 1 with hB'
  have hAc : IsClosed A := (isCompact_Icc.image_of_continuousOn (hF.mono hsub)).isClosed
  have hBc : IsClosed B' := hB.union (isCompact_Icc.image_of_continuousOn (hF.mono hsub')).isClosed
  have hTe : A ∪ B' = T := by
    rw [hT, hA, hB', union_left_comm, ← image_union, Icc_union_Icc_eq_Icc hs0.le hs1.le]
  have hAB : A ∩ B' = {F s} := by
    ext p
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h | ⟨u, hu, e⟩⟩
      · exact absurd h (hs t ht).2
      · have h1 := hFi (hsub' hu) (hsub ht) e
        have h2 : t = s := le_antisymm ht.2 (h1 ▸ hu.1)
        rw [h2]; rfl
    · rintro rfl
      exact ⟨mem_image_of_mem _ ⟨hs0.le, le_rfl⟩, Or.inr (mem_image_of_mem _ ⟨le_rfl, hs1.le⟩)⟩
  have h0B' : F 0 ∉ B' := by
    rintro (h | ⟨u, hu, e⟩)
    · exact h0B h
    · exact absurd (hFi (hsub' hu) m0 e ▸ hu.1) (not_le.2 hs0)
  -- the complement of the first part is connected
  have hAconn : IsPreconnected Aᶜ := by
    have h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, pt z = F (s * t) := fun t ht => by
      obtain ⟨z, -, e⟩ := (hs (s * t) ⟨mul_nonneg hs0.le ht.1, mul_le_of_le_one_right hs0.le ht.2⟩).1
      exact ⟨z, e⟩
    choose! w hw using h
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc 0 s := fun t ht => ⟨mul_nonneg hs0.le ht.1, mul_le_of_le_one_right hs0.le ht.2⟩
    have h1 : ContinuousOn w (Icc 0 1) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ hw)
      exact hF.comp (by fun_prop) fun t ht => hsub (hm t ht)
    have h2 : InjOn w (Icc 0 1) := fun a ha b hb e => by
      have := hFi (hsub (hm a ha)) (hsub (hm b hb)) (by rw [← hw a ha, ← hw b hb, e])
      exact mul_left_cancel₀ hs0.ne' this
    have h3 := N30_1ArcSphereChart.isConnected_sphere_compl_arc h1 h2
    have e : pt '' (w '' Icc 0 1) = A := by
      rw [image_image, image_congr hw, hA]
      ext p
      constructor
      · rintro ⟨t, ht, rfl⟩; exact mem_image_of_mem _ (hm t ht)
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t / s, ⟨div_nonneg ht.1 hs0.le, (div_le_one hs0).2 ht.2⟩, by
          show F (s * (t / s)) = _; rw [mul_div_cancel₀ _ hs0.ne']⟩
    exact (e ▸ h3 : IsConnected Aᶜ).isPreconnected
  -- a small connected neighbourhood off the rest
  set N := connectedComponentIn B'ᶜ (F 0) with hN
  have hNo : IsOpen N := hBc.isOpen_compl.connectedComponentIn
  have hN0 : F 0 ∈ N := mem_connectedComponentIn h0B'
  have hNB : Disjoint N B' := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ hp
  obtain ⟨P₀, hP₀N, hP₀D⟩ := mem_closure_iff.1 hDc N hNo hN0
  have hDT : D ⊆ Tᶜ := by obtain ⟨z, -, e⟩ := hD; exact e ▸ connectedComponentIn_subset _ _
  filter_upwards [hNo.mem_nhds hN0] with y hyN hyT
  have ha : P₀ ∈ Aᶜ := fun h => hDT hP₀D (hTe ▸ Or.inl h)
  have hb : y ∈ Aᶜ := fun h => hyT (hTe ▸ Or.inl h)
  obtain ⟨E, hE, h1, h2, h3⟩ := N11_4Rba.jan_join hAc hBc (hAB ▸ isPreconnected_singleton) hAconn
    isPreconnected_connectedComponentIn (disjoint_left.2 fun _ h h' => h h') hNB ha hb hP₀N hyN
  rw [hTe] at h3
  obtain ⟨z, -, e⟩ := hD
  rw [e] at hP₀D ⊢
  rw [connectedComponentIn_eq hP₀D]
  exact hE.subset_connectedComponentIn h1 (fun p hp => disjoint_left.1 h3 hp) h2

/-- **A value at which the region is locally connected.** -/
theorem near_once {g : SphereMap} {D K T U : Set Sph} (hg : Extended g half D) (hD : IsComp Tᶜ D) (hU : IsComp Kᶜ U) {p : Sph}
    (hp : p ∈ closure half) (hl : LocalAt D (g p)) (hK : ∀ᶠ y in 𝓝 (g p), y ∈ K → y ∈ T)
    (hDU : ∃ᶠ y in 𝓝 (g p), y ∈ D ∧ y ∈ U) : ∀ᶠ z in 𝓝[half] p, g z ∈ U := by
  have hDT : D ⊆ Tᶜ := by obtain ⟨z, -, e⟩ := hD; exact e ▸ connectedComponentIn_subset _ _
  obtain ⟨W, h1, h2, h3⟩ := hl ({y | y ∈ K → y ∈ T} ∩ D) (inter_mem (mem_nhdsWithin_of_mem_nhds hK) self_mem_nhdsWithin)
  obtain ⟨y, ⟨hyD, hyU⟩, hyW⟩ := (hDU.and_eventually (eventually_nhdsWithin_iff.1 h2)).exists
  have hWU : W ⊆ U := by
    obtain ⟨z, -, e⟩ := hU
    rw [e] at hyU ⊢
    rw [connectedComponentIn_eq hyU]
    exact h3.subset_connectedComponentIn (hyW hyD) fun q hq hqK => hDT (h1 hq).2 ((h1 hq).1 hqK)
  have hc : Tendsto g (𝓝[half] p) (𝓝[D] (g p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hg.2 p hp).mono subset_closure, eventually_nhdsWithin_of_forall fun z hz => hg.1.2.2.1.mapsTo hz⟩
  filter_upwards [hc h2] with z hz
  exact hWU hz

/-- **The line before a cut value.** -/
theorem near_bank {g : SphereMap} {D A B : Set Sph} {v : Sph} (hg : Extended g half D) (hpD : pole ∉ D) (hv : v ≠ pole) (hvD : v ∉ D)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAD : Disjoint A D) (hBD : Disjoint B D) (hvA : v ∉ A) (hvB : v ∉ B)
    (hAc : IsClosed (A ∪ {v})) (hBc : IsClosed (B ∪ {v})) (hAB : Disjoint A B)
    (hT : ∀ y : ℝ, g (realPt y) ∈ A ∪ B ∪ {v}) (h0 : g (pt 0) ∈ A) (h1 : g pole ∉ A) (h1v : g pole ≠ v) (s : Side) {c : ℝ} (hc : 0 < c)
    (hgc : g (realPt (s.sign * c)) = v) : ∀ y ∈ Icc 0 c, g (realPt (s.sign * y)) ∈ A ∪ {v} := by
  set F : ℝ → Sph := fun y => g (realPt (s.sign * y)) with hF
  have hFc : Continuous F := by
    rw [← continuousOn_univ]
    exact hg.2.comp (N11_4Arv.side_line s).continuousOn fun y _ => N2_9.realPt_mem_closure_half _
  have F0 : F 0 ∈ A := by
    show g (realPt (s.sign * 0)) ∈ A
    rw [mul_zero, show realPt 0 = pt 0 by simp [realPt]]; exact h0
  -- far out the values are in `B`
  obtain ⟨d, hcd, hdB⟩ : ∃ d, c < d ∧ F d ∈ B := by
    have ht : Tendsto (fun y : ℝ => realPt (s.sign * y)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => N2_9.realPt_mem_closure_half _⟩
      have h2 : Tendsto (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        cases s <;> simp [Side.sign]
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
      exact OnePoint.tendsto_coe_infty.comp h2
    have h3 : Tendsto F atTop (𝓝 (g pole)) := Tendsto.comp (hg.2 pole pole_mem_closure_half) ht
    have h4 : ∀ᶠ y in atTop, F y ∉ A ∪ {v} := h3 (hAc.isOpen_compl.mem_nhds fun h => h.elim h1 h1v)
    obtain ⟨d, hd, hcd⟩ := (h4.and (eventually_gt_atTop c)).exists
    refine ⟨d, hcd, ?_⟩
    rcases hT (s.sign * d) with (h | h) | h
    · exact absurd (Or.inl h) hd
    · exact h
    · exact absurd (Or.inr h) hd
  -- the first point with this value
  obtain ⟨a, ⟨haI, hav⟩, ham⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hFc) :
    IsCompact (Icc 0 c ∩ F ⁻¹' {v})).exists_isLeast ⟨c, ⟨hc.le, le_rfl⟩, hgc⟩
  have hav : F a = v := hav
  have ha0 : 0 < a := haI.1.lt_of_ne fun e => hvA (by rw [← hav, ← e]; exact F0)
  have hbefore : ∀ y ∈ Ico 0 a, F y ∈ A := by
    have hpre : IsPreconnected (F '' Ico 0 a) := isPreconnected_Ico.image _ hFc.continuousOn
    have hnv : ∀ y ∈ Ico 0 a, F y ≠ v := fun y hy e => not_le.2 hy.2 (ham ⟨⟨hy.1, hy.2.le.trans haI.2⟩, e⟩)
    have hcase : ∀ y ∈ Ico 0 a, F y ∈ A ∨ F y ∈ B := fun y hy =>
      (hT (s.sign * y)).resolve_right (hnv y hy)
    intro y hy
    by_contra hyA
    have hyB := (hcase y hy).resolve_left hyA
    have h2 := isPreconnected_closed_iff.1 hpre (A ∪ {v}) (B ∪ {v}) hAc hBc ?_ ⟨F 0, ⟨0, ⟨le_rfl, ha0⟩, rfl⟩, Or.inl F0⟩
      ⟨F y, mem_image_of_mem _ hy, Or.inl hyB⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, h3, h4⟩ := h2
      exact disjoint_left.1 hAB (h3.resolve_right (hnv u hu)) (h4.resolve_right (hnv u hu))
    · rintro _ ⟨u, hu, rfl⟩
      exact (hcase u hu).imp Or.inl Or.inl
  -- afterwards the value is not taken again
  have hac : a = c := by
    by_contra hne
    have hlt : a < c := lt_of_le_of_ne haI.2 hne
    obtain ⟨b, hb, hbv⟩ : ∃ b ∈ Ioo a c, F b ≠ v := by
      by_contra hcon
      push Not at hcon
      cases s
      · refine N77_3Fin.Sup.ext_const hg (a := -c) (b := -a) (by linarith) v fun t ht => ?_
        have := hcon (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [← this]; show _ = g (realPt (-1 * -t)); rw [neg_one_mul, neg_neg]
      · refine N77_3Fin.Sup.ext_const hg hlt v fun t ht => ?_
        rw [← hcon t ht]; show _ = g (realPt (1 * t)); rw [one_mul]
    rcases (hT (s.sign * b)).resolve_right hbv with h | h
    · exact N11_4Avc.loop_side hg hpD s hb.1 hb.2 (Or.inl ha0) hv hav hgc hvD hA hAD hvA h F0
    · exact N11_4Avc.loop_side hg hpD s hb.1 hb.2 (Or.inr hcd) hv hav hgc hvD hB hBD hvB h hdB
  intro y hy
  rcases hy.2.eq_or_lt with h | h
  · exact Or.inr (by rw [h]; exact hgc)
  · exact Or.inl (hbefore y ⟨hy.1, hac ▸ h⟩)

/-- A simple path with both ends off the half plane reaches its outside from every point, off any one point. -/
theorem reach_ends {c : Curve} (hs : c.Simple) (h0 : c.start ∉ half) (h1 : c.finish ∉ half) (p : Sph) : Reach p c.trace := by
  rintro _ ⟨u, hu, rfl⟩ hne
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hc := N1_2.continuousOn_run c
  have hsub : Icc 0 u ⊆ unitInterval := Icc_subset_Icc_right hu.2
  have hsub' : Icc u 1 ⊆ unitInterval := Icc_subset_Icc_left hu.1
  by_cases h : ∃ t ∈ Icc 0 u, c.run t = p
  · obtain ⟨t, ht, e⟩ := h
    refine ⟨c.run '' Icc u 1, ?_, isPreconnected_Icc.image _ (hc.mono hsub'), mem_image_of_mem _ ⟨le_rfl, hu.2⟩, c.run 1,
      mem_image_of_mem _ ⟨hu.2, le_rfl⟩, h1⟩
    rintro _ ⟨t', ht', rfl⟩
    refine ⟨mem_image_of_mem _ (hsub' ht'), fun e' => hne ?_⟩
    have h2 : t' = t := hs (hsub' ht') (hsub ht) ((mem_singleton_iff.1 e').trans e.symm)
    have h3 : t = u := le_antisymm ht.2 (h2 ▸ ht'.1)
    rw [← h3]; exact e
  · refine ⟨c.run '' Icc 0 u, ?_, isPreconnected_Icc.image _ (hc.mono hsub), mem_image_of_mem _ ⟨hu.1, le_rfl⟩, c.run 0,
      mem_image_of_mem _ ⟨le_rfl, hu.1⟩, h0⟩
    rintro _ ⟨t', ht', rfl⟩
    exact ⟨mem_image_of_mem _ (hsub ht'), fun e' => h ⟨t', ht', e'⟩⟩

end Lib.N11_4Aws
end IGBlueprint
