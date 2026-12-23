import IGBlueprint.Lib.N47_2FinEdgCut

/-!
# Node 47.2: `EdgeStep`

The open exposed arc has no contact, so it lies on one walk and inside the edge of one disk; the walk and the arc run in the same
direction (both backwards on the path), so parts of the arc are parts of the walk. The exposed region lies in the disk, so the side is the
right one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {f : SphereMap} {U : Region} {x y z : Sph} {a b X : Curve} {s : Side} {Z : BankPair} {K : ℝ}

/-- An arc along a simple curve, in the clock of the curve. -/
theorem follow (ha : a.Simple) (hb : b.Simple) (hab : a.trace ⊆ b.trace)
    (ho : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → b.precedes (a.run u) (a.run v)) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ I ∧ ContinuousOn ψ I ∧ MapsTo ψ I I ∧ ∀ t ∈ I, b.run (ψ t) = a.run t := by
  let ψ : ℝ → ℝ := fun t => b.firstTime {a.run t}
  have hm : MapsTo ψ I I := fun t _ => N4_1.firstTime_mem b _
  have hr : ∀ t ∈ I, b.run (ψ t) = a.run t := fun t ht => first_run (hab (run_mem a ht))
  have hmono : StrictMonoOn ψ I := fun u hu v hv huv =>
    ((ho u hu v hv huv.le).2.2).lt_of_ne fun e => huv.ne (ha hu hv (by
      rw [← hr u hu, ← hr v hv]; exact congrArg b.run e))
  refine ⟨ψ, hmono, ?_, hm, hr⟩
  have hl : Function.Injective b.rep := N7_1C.injective_rep hb
  rw [continuousOn_iff_continuous_domRestrict]
  let F : I → I := fun t => ⟨ψ t, hm t.2⟩
  have hF : Continuous F := by
    rw [(b.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff]
    refine ((N17_2Window.continuous_run a).comp continuous_subtype_val).congr fun t => ?_
    show a.run t = b.rep (F t)
    rw [← N17_2Chart.run_coe]; exact (hr t t.2).symm
  exact continuous_subtype_val.comp hF

theorem follow_part (ha : ∃ ψ : ℝ → ℝ, StrictMonoOn ψ I ∧ ContinuousOn ψ I ∧ MapsTo ψ I I ∧ ∀ t ∈ I, b.run (ψ t) = a.run t)
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) :
    ∃ p' ∈ I, ∃ q' ∈ I, p' < q' ∧ b.run p' = a.run p ∧ b.run q' = a.run q ∧ b.part p' q' = a.part p q := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := ha
  have hs : Icc p q ⊆ I := Icc_subset_Icc hp.1 hq.2
  exact ⟨ψ p, h3 hp, ψ q, h3 hq, h1 hp hq hpq, h4 p hp, h4 q hq,
    part_of hpq.le (h2.mono hs) (h1.monotoneOn.mono hs) fun t ht => h4 t (hs ht)⟩

/-- **An arc of a simple curve.** -/
structure ArcOf (c b : Curve) (x y : Sph) : Prop where
  simple : b.Simple
  start : b.start = x
  finish : b.finish = y
  prec : ∀ p ∈ b.trace, ∀ q ∈ b.trace, (b.precedes p q ↔ c.precedes p q)

theorem part_arc {c : Curve} (hc : c.Simple) {l e : ℝ} (hl : l ∈ I) (he : e ∈ I) (h : l < e) :
    ArcOf c (c.part l e) (c.run l) (c.run e) := by
  have hm : ∀ t ∈ I, l + (e - l) * t ∈ I := fun t ht => Icc_subset_Icc hl.1 he.2 (aff_mem h.le ht)
  have hinj : InjOn (fun t => c.run (l + (e - l) * t)) I := fun u hu v hv huv => by
    have := hc (hm u hu) (hm v hv) huv
    have h1 : (e - l) * u = (e - l) * v := by linarith
    exact mul_left_cancel₀ (by linarith : e - l ≠ 0) h1
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj (γ := fun t => c.run (l + (e - l) * t))
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn hinj
  have hs : (c.part l e).Simple := hφ.simple hinj
  refine ⟨hs, ?_, ?_, ?_⟩
  · have := hφ.run 0 mem0
    rw [hφ.zero] at this
    exact this.trans (by simp)
  · have := hφ.run 1 mem1
    rw [hφ.one] at this
    exact this.trans (by simp)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu', rfl⟩ := hφ.surj hu
    obtain ⟨v, hv', rfl⟩ := hφ.surj hv
    rw [prec_iff hs hu hv, (hφ.strict hinj).le_iff_le hu' hv']
    have e1 : (c.part l e).run (φ u) = c.run (l + (e - l) * u) := hφ.run u hu'
    have e2 : (c.part l e).run (φ v) = c.run (l + (e - l) * v) := hφ.run v hv'
    rw [e1, e2, prec_iff hc (hm u hu') (hm v hv')]
    have hd : 0 < e - l := by linarith
    constructor
    · intro h; nlinarith
    · intro h
      exact le_of_mul_le_mul_left (by linarith) hd

theorem between_arc {c : Curve} (hc : c.Simple) (h : c.precedes x y) (hxy : x ≠ y) : ArcOf c (c.between x y) x y := by
  obtain ⟨l, hl, e, he, hle, rfl, rfl⟩ := N15_8Fin.order_times hc h hxy
  unfold Curve.between
  rw [N15_1.firstTime_run hc hl, N15_1.firstTime_run hc he]
  exact part_arc hc hl he hle

theorem frontier_eq_rim (hZ : Z.bandLaw K X) : frontier (planarFill X.trace) = Z.rim := by
  rw [← hZ.2.1]; exact hZ.1.2.2.2.2.2.2.2.2.2.2.2.2

theorem prec_total (hx : x ∈ b.trace) (hy : y ∈ b.trace) : b.precedes x y ∨ b.precedes y x := by
  rcases le_total (b.firstTime {x}) (b.firstTime {y}) with h | h
  · exact Or.inl ⟨hx, hy, h⟩
  · exact Or.inr ⟨hy, hx, h⟩

/-- **The exposed arc lies in one edge of one disk.** -/
theorem in_edge (hZ : Z.bandLaw K X) (ha : exposedArc X s a) :
    ∃ s', a.trace ⊆ (Z s').trace ∧ ∃ C ∈ Z.disks, a.openTrace ⊆ (Z.across C s').openTrace := by
  have hno : ∀ z ∈ a.openTrace, z ∉ Z.contacts := by
    rintro _ ⟨t, ht, rfl⟩; exact no_contact hZ ha ht
  have hrim : a.trace ⊆ Z.rim := frontier_eq_rim hZ ▸ ha.2.2.2.1
  have hopen : a.openTrace ⊆ a.trace := image_mono Ioo_subset_Icc_self
  have hc : IsPreconnected a.openTrace := isPreconnected_Ioo.image _ (N17_2Window.continuous_run a).continuousOn
  have hhalf : a.run (1 / 2) ∈ a.openTrace := ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hcl : a.trace ⊆ closure a.openTrace := by
    have h1 : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
    exact (image_mono h1).trans (image_closure_subset_closure_image (N17_2Window.continuous_run a))
  have one : ∃ s', a.openTrace ⊆ (Z s').trace := by
    by_contra hn
    push Not at hn
    obtain ⟨p, hp, hp'⟩ := not_subset.1 (hn .left)
    obtain ⟨q, hq, hq'⟩ := not_subset.1 (hn .right)
    obtain ⟨w, hw, h1, h2⟩ := isPreconnected_closed_iff.1 hc _ _ (N9_8.isClosed_trace (Z .left)) (N9_8.isClosed_trace (Z .right))
      (hopen.trans hrim) ⟨q, hq, (hrim (hopen hq)).resolve_right hq'⟩ ⟨p, hp, (hrim (hopen hp)).resolve_left hp'⟩
    exact hno w hw ⟨h1, h2⟩
  obtain ⟨s', hs'⟩ := one
  refine ⟨s', hcl.trans (closure_minimal hs' (N9_8.isClosed_trace _)), ?_⟩
  obtain ⟨C, ⟨hC, hz⟩, -⟩ := hZ.1.2.2.2.1 s' _ ⟨hs' hhalf, hno _ hhalf⟩
  refine ⟨C, hC, ?_⟩
  have hS := (hZ.1.1 s').1
  have hne : C.leave ≠ C.enter := by
    obtain ⟨f, hf, -⟩ := hC.2.2.2; exact strip_ne hf
  obtain ⟨l, hl, e, he, hle, e1, e2⟩ := N15_8Fin.order_times hS (hC.2.2.1 s') hne
  have harc : (Z.across C s').openTrace = (Z s').run '' Ioo l e := by
    show ((Z s').between C.leave C.enter).openTrace = _
    rw [← e1, ← e2]; exact (N15_8Fin.run_arc hS hl he hle).2
  -- the two outer closed pieces of the walk
  have hrun := N17_2Window.continuous_run (Z s')
  have hcp : ∀ p q : ℝ, IsClosed ((Z s').run '' Icc p q) := fun p q => (isCompact_Icc.image hrun).isClosed
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := not_subset.1 hn
  obtain ⟨v, hv, h1, h2⟩ := isPreconnected_closed_iff.1 hc ((Z s').run '' Icc l e) ((Z s').run '' Icc 0 l ∪ (Z s').run '' Icc e 1) (hcp _ _)
    ((hcp _ _).union (hcp _ _)) (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := hs' hv
      rcases le_total t l with h | h
      · exact Or.inr (Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩)
      rcases le_total t e with h' | h'
      · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩)) ⟨_, hhalf, by rw [harc] at hz; exact image_mono Ioo_subset_Icc_self hz⟩
    ⟨w, hw, by
      obtain ⟨t, ht, rfl⟩ := hs' hw
      rw [harc] at hw'
      rcases le_or_gt t l with h | h
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨not_lt.1 fun h' => hw' ⟨t, ⟨h, h'⟩, rfl⟩, ht.2⟩, rfl⟩⟩
  have hend : v = C.leave ∨ v = C.enter := by
    obtain ⟨t, ht, rfl⟩ := h1
    have ht' : t ∈ I := ⟨hl.1.trans ht.1, ht.2.trans he.2⟩
    rcases h2 with ⟨r, hr, e3⟩ | ⟨r, hr, e3⟩
    · have : r = t := hS ⟨hr.1, hr.2.trans hl.2⟩ ht' e3
      left; rw [← e1, le_antisymm (this ▸ hr.2) ht.1]
    · have : r = t := hS ⟨he.1.trans hr.1, hr.2⟩ ht' e3
      right; rw [← e2, le_antisymm ht.2 (this ▸ hr.1)]
  rcases hend with rfl | rfl
  · exact hno _ hv hC.2.1
  · exact hno _ hv hC.1

/-- **The exposed arcs are parts of the walks.** -/
theorem edgeStep : EdgeStep := by
  intro K Z X hZ _ s a ha p hp q hq
  obtain ⟨s', htr, C, hC, hedge⟩ := in_edge hZ ha
  have hZo := hZ.1
  obtain ⟨hs, hback, hdisc, hfr, U, f, hf, hbank, hU, G, hG, haG, hFG⟩ := ha
  have hS := (hZo.1 s').1
  have hIo : Ioo (0 : ℝ) 1 ⊆ I := Ioo_subset_Icc_self
  have hZb := hZo.2.2.2.2.2.2.1 s'
  have ho : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (Z s').precedes (a.run u) (a.run v) := fun u hu v hv huv =>
    (hZb.2 _ (htr (run_mem a hu)) _ (htr (run_mem a hv))).2
      ((hback.2 _ (run_mem a hu) _ (run_mem a hv)).1 ((prec_iff hs hu hv).2 huv))
  -- the side
  have hside : s = s' := by
    obtain ⟨h, hh, hhb⟩ := hC.2.2.2
    have harc : ArcOf (Z s') (Z.across C s') C.leave C.enter := between_arc hS (hC.2.2.1 s') (strip_ne hh)
    have hhs := N38_1Fin.frontier_strip hh
    have hop : a.openTrace ⊆ a.trace := image_mono hIo
    have hFo : interior (planarFill X.trace) ⊆ Z.occupied := fun w hw => by
      have h1 : w ∈ Z.closed := hZ.2.1 ▸ interior_subset hw
      refine h1.resolve_right fun h2 => ?_
      rw [← frontier_eq_rim hZ] at h2
      exact h2.2 hw
    have hCF : C.U ⊆ interior (planarFill X.trace) := by
      refine interior_maximal ?_ hh.1.1.1.2.1.1
      rw [← hZ.2.1]
      exact fun w hw => Or.inl (mem_biUnion hC hw)
    have hpC : pole ∉ C.U := fun h => pole_not_mem_fill ⟨_, hfr (run_mem a mem0)⟩ (interior_subset (hCF h))
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hz₀ : a.run (1 / 2) ∈ a.openTrace := ⟨_, hhalf, rfl⟩
    -- the exposed region meets the disk
    have hmeet : (U ∩ C.U).Nonempty := by
      by_contra hd
      have hUsub : U ⊆ ⋃ B ∈ Z.disks \ {C}, B.U := fun w hw => by
        obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 (hFo (hU hw))
        refine mem_biUnion ⟨hB, fun e => hd ⟨w, hw, ?_⟩⟩ hwB
        rw [← mem_singleton_iff.1 e]; exact hwB
      obtain ⟨w, hw⟩ := hf.1.1.1.2.1.2.nonempty
      obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 (hUsub hw)
      obtain ⟨k, hk, hkb⟩ := hB.1.2.2.2
      have hks := N38_1Fin.frontier_strip hk
      have hUB : U ⊆ B.U := by
        refine hf.1.1.1.2.1.2.isPreconnected.subset_left_of_subset_union hk.1.1.1.2.1.1
          (v := ⋃ D ∈ Z.disks \ {B}, D.U) (isOpen_biUnion fun D hD => ?_) ?_ (fun v hv => ?_) ⟨w, hw, hwB⟩
        · obtain ⟨m, hm, -⟩ := hD.1.2.2.2; exact hm.1.1.1.2.1.1
        · refine disjoint_iUnion₂_right.2 fun D hD => hZo.2.2.2.2.1 B hB.1 D hD.1 fun e => hD.2 e.symm
        · obtain ⟨D, hD, hvD⟩ := mem_iUnion₂.1 (hFo (hU hv))
          by_cases e : D = B
          · exact Or.inl (e ▸ hvD)
          · exact Or.inr (mem_biUnion ⟨hD, e⟩ hvD)
      have h1 : a.run (1 / 2) ∈ closure B.U := by
        refine closure_mono hUB ?_
        rw [(N38_1Fin.frontier_strip hf).2.1]
        have : a.run (1 / 2) ∈ bank f s := hbank ▸ hz₀
        obtain ⟨_, ⟨t, -, rfl⟩, e⟩ := this
        exact ⟨_, real_cl t, e⟩
      have h2 : a.run (1 / 2) ∉ B.U := fun h => by
        have hBF : B.U ⊆ interior (planarFill X.trace) := by
          refine interior_maximal ?_ hk.1.1.1.2.1.1
          rw [← hZ.2.1]
          exact fun w hw => Or.inl (mem_biUnion hB.1 hw)
        exact (hfr (hop hz₀)).2 (hBF h)
      have hnc : a.run (1 / 2) ∉ Z.contacts := no_contact hZ ⟨hs, hback, hdisc, hfr, U, f, hf, hbank, hU, G, hG, haG, hFG⟩ hhalf
      have h3 : ∃ s'', a.run (1 / 2) ∈ (Z.across B s'').openTrace := by
        rw [hks.2.1] at h1
        obtain ⟨v, hv, e⟩ := h1
        rcases N5_2Fin.closure_half_cases' hv with h | rfl | ⟨t, rfl⟩
        · exact absurd (e ▸ hk.1.1.1.2.2.1.mapsTo h) h2
        · exact absurd (by rw [← e, hk.1.2.2]; exact hB.1.1) hnc
        · by_cases ht : t = 0
          · refine absurd (?_ : a.run (1 / 2) ∈ Z.contacts) hnc
            rw [← e, ht, N7_3Fin.realPt_zero, hk.1.2.1]; exact hB.1.2.1
          · obtain ⟨s'', h⟩ := N9_3Fin.sign_pos_or ht
            exact ⟨s'', hkb s'' ▸ ⟨_, ⟨t, h, rfl⟩, e⟩⟩
      obtain ⟨s'', h3⟩ := h3
      have h4 : a.run (1 / 2) ∈ (Z s'').trace := by
        have h5 : (Z.across B s'').trace ⊆ (Z s'').trace := N15_8Fin.between_sub (hB.1.2.2.1 s'')
        exact h5 (image_mono hIo h3)
      have h5 : s'' = s' := by
        by_contra hne
        refine hnc ?_
        have h6 := htr (hop hz₀)
        cases s'' <;> cases s' <;> first | exact absurd rfl hne | exact ⟨h4, h6⟩ | exact ⟨h6, h4⟩
      subst h5
      have h6 := (hZo.2.2.2.1 s'' _ ⟨h4, hnc⟩).unique ⟨hB.1, h3⟩ ⟨hC, hedge hz₀⟩
      exact hB.2 h6
    have hUC : U ⊆ C.U := by
      refine hf.1.1.1.2.1.2.isPreconnected.subset_left_of_subset_union hh.1.1.1.2.1.1
        (v := ⋃ D ∈ Z.disks \ {C}, D.U) (isOpen_biUnion fun D hD => ?_) ?_ (fun v hv => ?_) hmeet
      · obtain ⟨m, hm, -⟩ := hD.1.2.2.2; exact hm.1.1.1.2.1.1
      · refine disjoint_iUnion₂_right.2 fun D hD => hZo.2.2.2.2.1 C hC D hD.1 fun e => hD.2 e.symm
      · obtain ⟨D, hD, hvD⟩ := mem_iUnion₂.1 (hFo (hU hv))
        by_cases e : D = C
        · exact Or.inl (e ▸ hvD)
        · exact Or.inr (mem_biUnion ⟨hD, e⟩ hvD)
    have hbo : (Z.across C s').openTrace ⊆ (Z.across C s').trace := image_mono hIo
    refine same_side (h := h) (b := Z.across C s') hs harc.simple hf hbank (by rw [harc.start, harc.finish]; exact hh)
      (hhb s') hUC hpC hedge (fun e => ?_) fun u hu v hv huv => ?_
    · rw [harc.finish] at e
      have h1 : (Z s').precedes (a.run 0) (a.run (1 / 2)) := ho _ mem0 _ (hIo hhalf) (by norm_num)
      have h2 : a.run (1 / 2) ∈ (Z.across C s').trace := hbo (hedge hz₀)
      have h3 : (Z s').precedes (a.run (1 / 2)) C.enter := by
        obtain ⟨t, ht, e'⟩ := h2
        rw [← e', ← harc.finish]
        have h4 := (prec_iff harc.simple ht mem1).2 ht.2
        exact (harc.prec _ (run_mem _ ht) _ (run_mem _ mem1)).1 h4
      have e0 : a.run 0 = C.enter := e
      have h5 : (Z s').firstTime {a.run (1 / 2)} = (Z s').firstTime {a.run 0} :=
        le_antisymm (by rw [e0]; exact h3.2.2) h1.2.2
      have h6 : a.run (1 / 2) = a.run 0 := by
        rw [← first_run h1.2.1, h5, first_run h1.1]
      have := hs (hIo hhalf) mem0 h6
      norm_num at this
    · exact (harc.prec _ (hbo (hedge ⟨u, hu, rfl⟩)) _ (hbo (hedge ⟨v, hv, rfl⟩))).2 (ho u (hIo hu) v (hIo hv) huv.le)
  subst hside
  obtain ⟨p', hp', q', hq', hlt, e1, e2, e3⟩ := follow_part (follow hs hS htr ho) (hIo hp) ⟨hp.1.le.trans hq.1.le, hq.2.le⟩ hq.1
  have hcont : Z.contacts.Nonempty → (Z s).run 0 ∈ Z.contacts ∧ (Z s).run 1 ∈ Z.contacts := fun _ => by
    have h0 : ∀ r, (Z r).run 0 = X.finish := fun r => (hZo.1 r).2.1
    have h1 : ∀ r, (Z r).run 1 = X.start := fun r => (hZo.1 r).2.2
    refine ⟨?_, ?_⟩
    · rw [h0]; exact ⟨h0 .left ▸ run_mem _ mem0, h0 .right ▸ run_mem _ mem0⟩
    · rw [h1]; exact ⟨h1 .left ▸ run_mem _ mem1, h1 .right ▸ run_mem _ mem1⟩
  obtain ⟨c0, c1⟩ := hcont ⟨_, hC.1⟩
  have hno : ∀ t ∈ Ioo (0 : ℝ) 1, a.run t ∉ Z.contacts := fun t ht =>
    no_contact hZ ⟨hs, hback, hdisc, hfr, U, f, hf, hbank, hU, G, hG, haG, hFG⟩ ht
  refine ⟨p', ⟨hp'.1.lt_of_ne fun e => hno p hp (by rw [← e1, ← e]; exact c0), hlt.trans_le hq'.2⟩, q', ⟨hlt, hq'.2.lt_of_ne fun e =>
    hno q ⟨hp.1.trans hq.1, hq.2⟩ (by rw [← e2, e]; exact c1)⟩, e3⟩

end IGBlueprint.Lib.N47_2Fin
