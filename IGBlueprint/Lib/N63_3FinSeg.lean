import IGBlueprint.Lib.N63_3FinLau
import IGBlueprint.Lib.N63_6FinIncl

/-!
# Node 63.3: matched launches with one local field have one segment

`launch_unique`: on one full Borel set of samples, the segment of a launch on a flared nest which matches an integer turn is a function
of the local field, uniformly in the launch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (lft hd Follow Sym to_sym of_sym hd_compact hd_ball)
open IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N4_6TurnGraph (turnLaunch turn_arg)

variable {j : FlaredIndex} {M : ℂ → ℂ} {r : ℝ}

/-- The part of the disk on the inner edge. -/
def edg (j : FlaredIndex) (M : ℂ → ℂ) (r : ℝ) : Set Sph := (pt '' hd r) ∩ lft M ⁻¹' (nest j).inner.edge.trace

theorem hd_cpt (r : ℝ) : IsCompact (pt '' hd r) := (hd_compact r).image OnePoint.continuous_coe

theorem lft_cont {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) (hr : r < 1) : ContinuousOn (lft F) (pt '' hd r) := by
  rintro _ ⟨z, hz, rfl⟩
  have h5 : ContinuousAt value (pt z) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
  have h7 : ContinuousAt F (value (pt z)) := hF.continuousAt (isOpen_ball.mem_nhds (hd_ball hr hz))
  exact (OnePoint.continuous_coe.continuousAt.comp (h7.comp h5)).continuousWithinAt

theorem edg_closed (D : Dbl j M) (hr : r < 1) : IsClosed (edg j M r) :=
  (lft_cont D.1.diff.continuousOn hr).preimage_isClosed_of_isClosed (hd_cpt r).isClosed (N9_8.isClosed_trace _)

theorem edge_cl (j : FlaredIndex) : (nest j).inner.edge.trace ⊆ closure (onSphere (nest j).outer.inside) := fun z hz => by
  apply N4_1.closure_inner_subset (nest_valid j)
  apply frontier_subset_closure
  rw [N4_1.frontier_of_valid (nest_valid j).1]
  exact Or.inl hz

theorem edge_im_closed {A : Launch} (hA : A.valid (nest j)) : IsClosed (A.embed '' (nest j).inner.edge.trace) :=
  ((N4_1.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono (edge_cl j))).isClosed

theorem lft_eq (D : Dbl j M) {A : Launch} {F : ℂ → ℂ} (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z)) (hr : r < 1)
    {q : Sph} (hq : q ∈ pt '' hd r) : lft F q = A.embed (lft M q) ∧ lft M q ∈ closure (onSphere (nest j).outer.inside) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have h1 := hd_ball hr hz
  exact ⟨(hF z h1 hz.1).symm, D.cl h1 hz.1⟩

theorem mem_edg (D : Dbl j M) {A : Launch} (hA : A.valid (nest j)) {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z)) (hr : r < 1) {q : Sph} (hq : q ∈ pt '' hd r) :
    q ∈ edg j M r ↔ lft F q ∈ A.embed '' (nest j).inner.edge.trace := by
  obtain ⟨h1, h2⟩ := lft_eq D hF hr hq
  rw [h1]
  refine ⟨fun h => ⟨_, h.2, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  exact ⟨hq, show lft M q ∈ _ from hA.2.2.2.1 (edge_cl j hy) h2 e ▸ hy⟩

theorem hit_through {c : Curve} {E : Set Sph} (hE : IsClosed E) (h : ¬ Disjoint c.trace E) : ¬ Disjoint (c.through E).trace E := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := not_disjoint_iff.1 h
  have hT : c.firstTime E ∈ unitInterval := N4_1.firstTime_mem _ _
  have key : c.run (c.firstTime E) ∈ E := by
    rcases (N37_3.firstTime_le_iff hE c (c.firstTime E)).1 le_rfl with h2 | ⟨v, hv1, hv2⟩
    · have h3 : c.firstTime E ≤ t := N15_3G1Cut.firstTime_le ht h1
      have e : t = c.firstTime E := le_antisymm (ht.2.trans h2) h3
      rw [← e]; exact h1
    · have h3 : c.run v ∈ E := by rw [N17_2Window.run_eq, projIcc_val]; exact hv2
      have h4 : c.firstTime E ≤ v := N15_3G1Cut.firstTime_le v.2 h3
      rw [le_antisymm h4 hv1]; exact h3
  refine not_disjoint_iff.2 ⟨_, ?_, key⟩
  show _ ∈ (c.part 0 _).trace
  rw [N15_1.trace_part c le_rfl hT.1 hT.2]
  exact ⟨_, ⟨hT.1, le_rfl⟩, rfl⟩

/-- **The segment, read in the disk.** -/
theorem seg_of (D : Dbl j M) {A : Launch} (hA : A.valid (nest j)) {F : ℂ → ℂ} (hFc : ContinuousOn F (ball 0 1))
    (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z)) (hr : r < 1) {c d : Curve} (hd' : d.trace ⊆ pt '' hd r)
    (hp : (d.map (lft F)).Prefix c) (hh : ¬ Disjoint d.trace (edg j M r) ∨ d.map (lft F) = c) :
    A.segment (nest j) c = (d.through (edg j M r)).map (lft M) := by
  have hE := edge_im_closed hA
  have hc := (lft_cont hFc hr).mono hd'
  have h1 : (d.map (lft F)).through (A.embed '' (nest j).inner.edge.trace) = (d.through (edg j M r)).map (lft F) :=
    N63_6Fin.map_thr hc (edg_closed D hr) fun q hq => mem_edg D hA hF hr (hd' hq)
  have h2 : c.through (A.embed '' (nest j).inner.edge.trace) = (d.map (lft F)).through (A.embed '' (nest j).inner.edge.trace) := by
    rcases hh with hh | hh
    · refine N63_6Fin.thr_prefix hp hE ?_
      obtain ⟨q, hq, h3⟩ := not_disjoint_iff.1 hh
      refine not_disjoint_iff.2 ⟨lft F q, ?_, (mem_edg D hA hF hr (hd' hq)).1 h3⟩
      rw [N4_1.trace_map_compact (hd_cpt r) hd' (lft_cont hFc hr)]; exact ⟨q, hq, rfl⟩
    · rw [hh]
  have ht : (d.through (edg j M r)).trace ⊆ pt '' hd r := (N49_3Fin.trace_prefix ⟨_, N15_3G1Cut.firstTime_mem _ _, rfl⟩).trans hd'
  show (c.through _).map _ = _
  rw [h2, h1]
  have hMc := lft_cont D.1.diff.continuousOn hr
  have hsub : lft M '' (pt '' hd r) ⊆ closure (onSphere (nest j).outer.inside) := by
    rintro _ ⟨q, hq, rfl⟩; exact (lft_eq D hF hr hq).2
  have hKo : IsCompact (closure (onSphere (nest j).outer.inside)) := isClosed_closure.isCompact
  have hinv := N14_1.continuousOn_inverseOn hKo hA.2.2.1 hA.2.2.2.1
  rw [N17_2Chart.map_map (hd_cpt r) ((hd_cpt r).image_of_continuousOn (lft_cont hFc hr)) ht (lft_cont hFc hr) (mapsTo_image _ _) (hinv.mono ?_)]
  · refine N17_2Chart.map_congr ht fun q hq => ?_
    obtain ⟨h3, h4⟩ := lft_eq D hF hr hq
    show InverseOn A.embed _ (lft F q) = _
    rw [h3]; exact N6_4Fin.inverseOn_eq hA.2.2.2.1 h4
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h3, h4⟩ := lft_eq D hF hr hq
    exact ⟨_, h4, h3.symm⟩

/-- The beginning of the path up to the inner edge, in the disk. -/
theorem beg_sub {A : Launch} (hA : A.valid (nest j)) {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z)) (hr : r < 1)
    (hi : closure (onSphere (nest j).inner.inside) ⊆ (fun u => pt (M u)) '' hd r) {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    c.run '' Icc 0 (c.firstTime (A.embed '' (nest j).inner.edge.trace)) ⊆ (fun u => pt (F u)) '' hd r := by
  have hT : c.firstTime (A.embed '' (nest j).inner.edge.trace) ∈ unitInterval := N4_1.firstTime_mem _ _
  have h1 := N4_1.segment_trace_subset (nest_valid j) hA h0 hc
  change (c.part 0 _).trace ⊆ _ at h1
  rw [N15_1.trace_part c le_rfl hT.1 hT.2] at h1
  refine h1.trans ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hi hx
  exact ⟨u, hu, (hF u (hd_ball hr hu) hu.1).symm⟩

/-- Two paths which follow each other in the charts have one segment. -/
theorem seg_eq (D : Dbl j M) {A B : Launch} (hA : A.valid (nest j)) (hB : B.valid (nest j)) {F F' : ℂ → ℂ} (SF : N5_2Fin.Sym 1 F)
    (SF' : N5_2Fin.Sym 1 F') (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z))
    (hF' : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → B.embed (pt (M z)) = pt (F' z)) {c c' : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (h0' : c'.start = pt 0) (hc' : c'.trace ⊆ closure half) (hs' : c'.Simple)
    (W : ∀ r ∈ Ioo (0:ℝ) 1, Follow F F' c c' r) (W' : ∀ r ∈ Ioo (0:ℝ) 1, Follow F' F c' c r) :
    A.segment (nest j) c = B.segment (nest j) c' := by
  obtain ⟨r, hr, hi⟩ := D.inner
  have hTI := N4_1.firstTime_mem c (A.embed '' (nest j).inner.edge.trace)
  have hTI' := N4_1.firstTime_mem c' (B.embed '' (nest j).inner.edge.trace)
  obtain ⟨d, d1, -, d2, t', ht', d3⟩ := W r hr _ hTI (beg_sub hA hF hr.2 hi h0 hc)
  obtain ⟨e, e1, -, e2, u', hu', e3⟩ := W' r hr _ hTI' (beg_sub hB hF' hr.2 hi h0' hc')
  have tr := fun {G : ℂ → ℂ} (S : N5_2Fin.Sym 1 G) {x : Curve} (hx : x.trace ⊆ pt '' hd r) =>
    N4_1.trace_map_compact (hd_cpt r) hx (lft_cont S.diff.continuousOn hr.2)
  by_cases h1 : Disjoint c.trace (A.embed '' (nest j).inner.edge.trace)
  · by_cases h2 : Disjoint c'.trace (B.embed '' (nest j).inner.edge.trace)
    · have k1 : d.map (lft F) = c := d2.trans (N12_1Fin.through_eq_self h1)
      have k2 : e.map (lft F') = c' := e2.trans (N12_1Fin.through_eq_self h2)
      have hinj : InjOn (lft F) (pt '' hd r) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
        exact congrArg pt (SF.inj (hd_ball hr.2 hx) (hd_ball hr.2 hy) (OnePoint.coe_injective h))
      have k3 : e.trace ⊆ d.trace := fun q hq => by
        have h3 : lft F q ∈ c.trace := by
          have h4 : lft F q ∈ (e.map (lft F)).trace := by rw [tr SF e1]; exact ⟨q, hq, rfl⟩
          rw [e3] at h4
          exact N49_3Fin.trace_prefix ⟨u', hu', rfl⟩ h4
        rw [← k1, tr SF d1] at h3
        obtain ⟨p, hp, he⟩ := h3
        rw [← hinj (d1 hp) (e1 hq) he]; exact hp
      have k4 : c'.run 1 ∈ (c'.part 0 t').trace := by
        have h3 : c'.run 1 ∈ lft F' '' e.trace := by
          rw [← tr SF' e1, k2]; exact ⟨1, unitInterval.one_mem, rfl⟩
        rw [← d3, tr SF' d1]
        exact image_mono k3 h3
      rw [N15_1.trace_part c' le_rfl ht'.1 ht'.2] at k4
      obtain ⟨v, hv, he⟩ := k4
      have h3 := hs' ⟨hv.1, hv.2.trans ht'.2⟩ unitInterval.one_mem he
      have h4 : t' = 1 := le_antisymm ht'.2 (h3 ▸ hv.2)
      have k5 : d.map (lft F') = c' := by rw [d3, h4]; exact N1_1.part_zero_one c'
      rw [seg_of D hA SF.diff.continuousOn hF hr.2 d1 ⟨_, hTI, d2.symm⟩ (Or.inr k1),
        seg_of D hB SF'.diff.continuousOn hF' hr.2 d1 ⟨_, ht', d3.symm⟩ (Or.inr k5)]
    · have h3 : ¬ Disjoint e.trace (edg j M r) := by
        obtain ⟨p, hp, h4⟩ := not_disjoint_iff.1 (hit_through (edge_im_closed hB) h2)
        have hp' : p ∈ (e.map (lft F')).trace := by rw [e2]; exact hp
        rw [tr SF' e1] at hp'
        obtain ⟨q, hq, rfl⟩ := hp'
        exact not_disjoint_iff.2 ⟨q, hq, (mem_edg D hB hF' hr.2 (e1 hq)).2 h4⟩
      rw [seg_of D hA SF.diff.continuousOn hF hr.2 e1 ⟨_, hu', e3.symm⟩ (Or.inl h3),
        seg_of D hB SF'.diff.continuousOn hF' hr.2 e1 ⟨_, hTI', e2.symm⟩ (Or.inl h3)]
  · have h3 : ¬ Disjoint d.trace (edg j M r) := by
      obtain ⟨p, hp, h4⟩ := not_disjoint_iff.1 (hit_through (edge_im_closed hA) h1)
      have hp' : p ∈ (d.map (lft F)).trace := by rw [d2]; exact hp
      rw [tr SF d1] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      exact not_disjoint_iff.2 ⟨q, hq, (mem_edg D hA hF hr.2 (d1 hq)).2 h4⟩
    rw [seg_of D hA SF.diff.continuousOn hF hr.2 d1 ⟨_, hTI, d2.symm⟩ (Or.inl h3),
      seg_of D hB SF'.diff.continuousOn hF' hr.2 d1 ⟨_, ht', d3.symm⟩ (Or.inl h3)]

/-- **One graph for all matched launches on flared nests.** -/
theorem launch_unique {k : ℝ} (hk : flowing k) : ∃ V : Set (Word × (Curve × HField)), MeasurableSet V ∧
    (∀ w, w.ready → ∀ᵐ x ∂paired k w, (w, x) ∈ V) ∧
    ∀ p ∈ V, ∀ q ∈ V, ∀ (j : FlaredIndex) (w₀ : Word) (n : ℤ) (A B : Launch), A.word = p.1 → B.word = q.1 → A.valid (nest j) → B.valid (nest j) →
      (turnLaunch w₀ n).matchesOn (nest j) k A → (turnLaunch w₀ n).matchesOn (nest j) k B →
      A.localField (nest j) k p.2.2 = B.localField (nest j) k q.2.2 → A.segment (nest j) p.2.1 = B.segment (nest j) q.2.1 := by
  obtain ⟨U, hU, hUf, hUU⟩ := N63_6Fin.markStep k hk
  obtain ⟨S, hS, hSS⟩ := N62_8Fin.exists_path_carrier ⟨hk.1, hk.2.le⟩
  refine ⟨U ∩ S, hU.inter hS.1, fun w hw => (hUf w hw).and (hS.2.2 w hw), ?_⟩
  intro p hp q hq j w₀ n A B eA eB hA hB mA mB hf
  obtain ⟨M, D⟩ := exists_Dbl j
  obtain ⟨F, SF, hF⟩ := ext_sym D hA
  obtain ⟨F', SF', hF'⟩ := ext_sym D hB
  obtain ⟨θM, TM⟩ := to_sym D.1
  obtain ⟨θ, TF⟩ := to_sym SF
  obtain ⟨θ', TF'⟩ := to_sym SF'
  obtain ⟨a1, a2, a3, -⟩ := hSS p hp.2
  obtain ⟨b1, b2, b3, -⟩ := hSS q hq.2
  have hflat : ∀ u ∈ Ioo (-1:ℝ) 1, (M u).re ∈ Ioo (nest j).outer.l (nest j).outer.r ∧ M u = ((M u).re : ℂ) := fun u hu =>
    D.flat (abs_lt.2 hu)
  have hl : ∀ {L : Launch}, (turnLaunch w₀ n).matchesOn (nest j) k L →
      Tendsto L.arg (𝓝[points (nest j).outer.inside] (0:ℂ)) (𝓝 ((n:ℝ)*(2*Real.pi))) := fun {L} hL => by
    have h0 := (hflat 0 ⟨by norm_num, one_pos⟩).1
    rw [ofReal_zero, D.1.zero, zero_re] at h0
    obtain ⟨-, ⟨a, h1, h2⟩, -⟩ := hL 0 h0
    rw [ofReal_zero] at h1 h2
    have hnb : (𝓝[points (nest j).outer.inside] (0:ℂ)).NeBot := by
      refine Filter.NeBot.mono (f := map M (𝓝[halfDisk 1] 0)) (halfDisk_ne.map _) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by
        filter_upwards [self_mem_nhdsWithin] with z hz using pt_mem (mid_out j ⟨_, D.mid hz.2 hz.1, rfl⟩)⟩
      have := (D.1.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := halfDisk 1))
      rwa [D.1.zero] at this
    have h5 : Tendsto (turnLaunch w₀ n).arg (𝓝[points (nest j).outer.inside] (0:ℂ)) (𝓝 ((n:ℝ)*(2*Real.pi))) := tendsto_const_nhds
    rw [tendsto_nhds_unique h5 h1]; exact h2
  have hwall : ∀ {L : Launch} {G : ℂ → ℂ}, (∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → L.embed (pt (M z)) = pt (G z)) →
      ∀ u ∈ Ioo (-1:ℝ) 1, (G u).re = L.wall (M u).re := fun {L G} hG u hu => by
    have h1 := hG u (N63_6Fin.real_ball hu) (by simp)
    show _ = (value (L.embed (pt (((M u).re : ℝ) : ℂ)))).re
    rw [← (hflat u hu).2, h1]; rfl
  have hh : ∀ {L : Launch} {G : ℂ → ℂ}, (turnLaunch w₀ n).matchesOn (nest j) k L → (∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → L.embed (pt (M z)) = pt (G z)) →
      ∀ u ∈ Ioo (-1:ℝ) 1, (G u).re ∉ L.word.marks → w₀.heights k (M u).re = L.word.heights k (G u).re := fun {L G} hL hG u hu hn => by
    obtain ⟨h1, -, h3⟩ := hL _ (hflat u hu).1
    have e := hwall hG u hu
    have e0 : (turnLaunch w₀ n).wall (M u).re = (M u).re := rfl
    rw [e0] at h1 h3
    rw [e] at hn ⊢
    exact h3 fun h4 => hn (h1.1 h4)
  have hfield : coordField (hCap 1) F (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) F' (fun u => (θ' u).im) (chi k) q.2.2 := by
    rw [ext_field D hA TF TM hF (turn_arg n) (hl mA) k p.2.2, ext_field D hB TF' TM hF' (turn_arg n) (hl mB) k q.2.2, hf]
  have hhe : ∀ u ∈ Ioo (-1:ℝ) 1, (F u).re ∉ p.1.marks → (F' u).re ∉ q.1.marks → p.1.heights k (F u).re = q.1.heights k (F' u).re :=
    fun u hu h1 h2 => by
      have g1 := hh mA hF u hu (eA ▸ h1)
      have g2 := hh mB hF' u hu (eB ▸ h2)
      rw [eA] at g1; rw [eB] at g2
      exact g1.symm.trans g2
  exact seg_eq D hA hB SF SF' hF hF' a1 a2 b1 b2 b3 (hUU p hp.1 q hq.1 F θ F' θ' TF TF' hfield hhe)
    (hUU q hq.1 p hp.1 F' θ' F θ TF' TF hfield.symm fun u hu h1 h2 => (hhe u hu h2 h1).symm)

end IGBlueprint.Lib.N63_3Fin
