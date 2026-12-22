import IGBlueprint.Lib.N27_5FinTail

/-!
# Node 27.5: cutting two passages near a contact

`Pairs k T h B c c'`: what is known about every pair of one ordinary passage of the list `c` and one of the list
`c'` (first contacts, persistence, realized cuts in the listed regions). `Cutting`: two arbitrary passages are followed by
helpers which are cut in one region. `build_cut` builds it from the last entries into a listed region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The facts about the pairs of ordinary passages, first the receiver, then the incoming one. -/
structure Pairs (k : ℝ) (T : GatePair → Set HField) {O : Window} (h : Fld O) (B : Set ℂ)
    (c c' : ℕ → Passage) : Prop where
  path : ∀ i, IsPath (c i)
  path' : ∀ j, IsPath (c' j)
  help' : ∀ j α β, Help (c' j) c' k α β
  first : ∀ i j T s t, (c i).firstAt (c' j) T s t → (c i).rule (c' j) k s t
  pers : ∀ i j s t, (c i).freshAt (c' j) s t → (c i).matchedIn (c' j) k s t → (c i).matchedOut (c' j) k s t
  cuts : ∀ i j, ∀ D ∈ regions, D ⊆ B → ∀ s₀ s₁ t₀ t₁ : ℚ, Frame D (c i) (c' j) s₀ s₁ t₀ t₁ →
    ∀ e, Cut k T h (c i) (c' j) e s₀ s₁ t₀ t₁

/-- Helpers of two passages, cut in one region around the contact `(s, t)`. -/
structure Cutting (k : ℝ) (T : GatePair → Set HField) {O : Window} (h : Fld O) (a b a' b' : Passage)
    (s t : ℝ) (N N' : Set ℂ) (p₀ p S q₀ q V : ℝ) (σ τ : ℝ → ℝ) : Prop where
  tail : Tail a a' k N p₀ p S σ
  tail' : Tail b b' k N' q₀ q V τ
  hs : s ∈ Ioo p S
  ht : t ∈ Ioo q V
  cut : ∀ e, Cut k T h a' b' e (σ p) (σ S) (τ q) (τ V)
  first : ∀ S' ∈ Ioc (σ p) (σ S), ∀ s' ∈ Ioo (σ p) S', ∀ t' ∈ Ioo (τ q) (τ V), a'.pos s' = b'.pos t' →
    (∀ r ∈ Ico (τ q) t', ∀ u ∈ Icc (σ p) S', a'.pos u ≠ b'.pos r) → a'.rule b' k s' t'
  sep : ∀ u ∈ Icc (σ p) (σ S), a'.pos u ≠ b'.pos (τ q)
  sep' : ∀ u ∈ Icc (τ q) (τ V), a'.pos (σ p) ≠ b'.pos u

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B D : Set ℂ} {c c' : ℕ → Passage}
  {a b : Passage} {s t r₀ p₀ S₁ r₁ q₀ T₁ : ℝ}

/-- **Cutting at the last entries into a region.** -/
theorem build_cut (W : Pairs k T h B c c') {α β α' β' : ℝ} (ha : Help a c k α β)
    (hb : Help b c' k α' β') (hα : α ≤ r₀) (hβ : S₁ < β) (hα' : α' ≤ r₁) (hβ' : T₁ < β') (pa : IsPath a)
    (pb : IsPath b) (hD : D ∈ regions) (hDB : D ⊆ B) (hr : r₀ < p₀) (hps : p₀ < s) (hsS : s < S₁)
    (hr' : r₁ < q₀) (hqt : q₀ < t) (htT : t < T₁) (fa : a.freshInterval r₀ S₁) (fb : b.freshInterval r₁ T₁)
    (h1 : a.pos p₀ ∉ D) (h2 : a.pos '' Ioc p₀ S₁ ⊆ D) (h3 : b.pos q₀ ∉ D) (h4 : b.pos '' Ioc q₀ T₁ ⊆ D)
    (hne : a.pos p₀ ≠ b.pos q₀) (hst : a.pos s = b.pos t) :
    ∃ i j N N' p S q V σ τ, p₀ < p ∧ S < S₁ ∧ q₀ < q ∧ V < T₁ ∧
      Cutting k T h a b (c i) (c' j) s t N N' p₀ p S q₀ q V σ τ := by
  have ca : ContinuousOn a.pos (Icc p₀ S₁) := pa.contIcc (fa.2.1 ⟨hr.le, (hps.trans hsS).le⟩)
    (fa.2.1 ⟨fa.1.le, le_rfl⟩)
  have cb : ContinuousOn b.pos (Icc q₀ T₁) := pb.contIcc (fb.2.1 ⟨hr'.le, (hqt.trans htT).le⟩)
    (fb.2.1 ⟨fb.1.le, le_rfl⟩)
  -- separated neighborhoods of the two entries
  have d1 : a.pos p₀ ∉ b.pos '' Icc q₀ T₁ := by
    rintro ⟨y, hy, he⟩
    rcases hy.1.eq_or_lt with rfl | hy1
    exacts [hne he.symm, h1 (he ▸ h4 ⟨y, ⟨hy1, hy.2⟩, rfl⟩)]
  have d2 : b.pos q₀ ∉ a.pos '' Icc p₀ S₁ := by
    rintro ⟨y, hy, he⟩
    rcases hy.1.eq_or_lt with rfl | hy1
    exacts [hne he, h3 (he ▸ h2 ⟨y, ⟨hy1, hy.2⟩, rfl⟩)]
  have k1 : IsClosed (b.pos '' Icc q₀ T₁) := (isCompact_Icc.image_of_continuousOn cb).isClosed
  have k2 : IsClosed (a.pos '' Icc p₀ S₁) := (isCompact_Icc.image_of_continuousOn ca).isClosed
  obtain ⟨M, M', hM, hM', hpM, hqM, hMM⟩ := t2_separation hne
  set N := M ∩ (b.pos '' Icc q₀ T₁)ᶜ with hN
  set N' := M' ∩ (a.pos '' Icc p₀ S₁)ᶜ with hN'
  obtain ⟨i, p, -, S, hS, σ, ta, hpm, hmS, ⟨cp, hcp⟩, cS, hcS⟩ := exists_tail ha hα hβ pa W.path
    (hM.inter k1.isOpen_compl) hr hps hsS fa ⟨hpM, d1⟩ hps
  obtain ⟨j, q, -, V, hV, τ, tb, hqm, hmV, ⟨cq, hcq⟩, cV, hcV⟩ := exists_tail hb hα' hβ' pb W.path'
    (hM'.inter k2.isOpen_compl) hr' hqt htT fb ⟨hqM, d2⟩ hqt
  have sa : Icc p S ⊆ Icc p₀ S₁ := Icc_subset_Icc ta.lt₀.le hS.le
  have sb : Icc q V ⊆ Icc q₀ T₁ := Icc_subset_Icc tb.lt₀.le hV.le
  have e0 : Disjoint N N' := hMM.mono inter_subset_left inter_subset_left
  have e1 : Disjoint N (b.pos '' Icc q V) :=
    disjoint_left.2 fun z hz hz' => hz.2 (image_mono sb hz')
  have e2 : Disjoint N' (a.pos '' Icc p S) :=
    disjoint_left.2 fun z hz hz' => hz.2 (image_mono sa hz')
  have e3 : a.pos '' Icc p S ⊆ D := (image_mono fun y hy =>
    (⟨ta.lt₀.trans_le hy.1, hy.2.trans hS.le⟩ : y ∈ Ioc p₀ S₁)).trans h2
  have e4 : b.pos '' Icc q V ⊆ D := (image_mono fun y hy =>
    (⟨tb.lt₀.trans_le hy.1, hy.2.trans hV.le⟩ : y ∈ Ioc q₀ T₁)).trans h4
  have F := ta.frame tb e0 e1 e2 e3 e4 h1 h3 ⟨hpm, hmS⟩ ⟨hqm, hmV⟩ hst
  have hcut := fun e => W.cuts i j D hD hDB cp cS cq cV (by rw [← hcp, ← hcS, ← hcq, ← hcV]; exact F) e
  rw [← hcp, ← hcS, ← hcq, ← hcV] at hcut
  have mq : (c' j).pos (τ q) ∈ (c' j).earlier (τ q) :=
    mem_earlier (tb.fr'.2.1 (tb.track.maps tb.mp)) le_rfl
  have mp : (c i).pos (σ p) ∈ (c i).earlier (σ p) :=
    mem_earlier (ta.fr'.2.1 (ta.track.maps ta.mp)) le_rfl
  exact ⟨i, j, N, N', p, S, q, V, σ, τ, ta.lt₀, hS, tb.lt₀, hV, ta, tb, ⟨hpm, hmS⟩, ⟨hqm, hmV⟩, hcut,
    fun S' hS' s' hs' t' ht' he hmiss => W.first i j S' s' t'
      (ta.first tb (W.path i) e0 e1 e2 hS' hs' ht' he hmiss),
    fun u hu he => disjoint_left.1 F.cross ⟨u, hu, rfl⟩ (he ▸ mq),
    fun u hu he => disjoint_left.1 F.cross' ⟨u, hu, rfl⟩ (he ▸ mp)⟩

/-- Two different entries near a contact without a common incoming piece. -/
theorem cut_of_not_sameIn (W : Pairs k T h B c c') (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {x y x' y' : ℝ} (ha : Help a c k x x') (hb : Help b c' k y y') (pa : IsPath a) (pb : IsPath b)
    (hs : a.fresh s) (ht : b.fresh t) (hst : a.pos s = b.pos t) (hsB : a.pos s ∈ B)
    (hnot : ¬ a.sameIn b s t) (hx : x < s)
    (hy : y < t) (hx' : s < x') (hy' : t < y') :
    ∃ i j N N' p₀ p S q₀ q V σ τ, x < p₀ ∧ S < x' ∧ y < q₀ ∧ V < y' ∧
      Cutting k T h a b (c i) (c' j) s t N N' p₀ p S q₀ q V σ τ := by
  have hsI := fresh_mem hs
  have htI := fresh_mem ht
  -- the arc of `a` stays in `B`
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa hsI).eventually (hB.mem_nhds hsB))
  obtain ⟨p', S₀, k1, k2, k3, k4, fa⟩ := exists_freshInterval pa hs (max_lt hx (show s - ε < s by linarith))
    (lt_min hx' (show s < s + ε by linarith))
  obtain ⟨q', T₀, l1, l2, l3, l4, fb⟩ := exists_freshInterval pb ht hy hy'
  have haB : ∀ u ∈ Icc p' S₀, a.pos u ∈ B := fun u hu => hεB (by
    have := le_max_right x (s - ε); have := min_le_right x' (s + ε)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have ia := injOn_fresh fa
  have ib := injOn_fresh fb
  have mem : ∀ {u}, u ∈ Icc p' S₀ → u ∈ a.I := fun h => fa.2.1 h
  have mem' : ∀ {u}, u ∈ Icc q' T₀ → u ∈ b.I := fun h => fb.2.1 h
  have hnot' : ¬ b.sameIn a t s := by
    rintro ⟨u, hu, v, hv, h1, h2, h3⟩
    exact hnot ⟨v, hv, u, hu, h2, h1, h3.symm⟩
  -- a time of `b` off `a`, a time of `a` off `b`
  obtain ⟨q₁, hq₁, m1⟩ := exists_off_in pb pa htI hsI hst.symm hnot' l2 (mem' ⟨le_rfl, fb.1.le⟩) k2
    (mem ⟨le_rfl, fa.1.le⟩) (ib.mono (Icc_subset_Icc le_rfl l3.le)) (ia.mono (Icc_subset_Icc le_rfl k3.le))
  have hq₁I : q₁ ∈ Icc q' T₀ := ⟨hq₁.1.le, (hq₁.2.trans l3).le⟩
  obtain ⟨p₁, hp₁, m2⟩ := exists_off_in pa pb hsI htI hst hnot k2 (mem ⟨le_rfl, fa.1.le⟩) hq₁.2 (mem' hq₁I)
    (ia.mono (Icc_subset_Icc le_rfl k3.le)) (ib.mono (Icc_subset_Icc hq₁.1.le l3.le))
  have hp₁I : p₁ ∈ Icc p' S₀ := ⟨hp₁.1.le, (hp₁.2.trans k3).le⟩
  -- also after the contact
  have hne1 : b.pos q₁ ≠ a.pos s := m1 s ⟨k2.le, le_rfl⟩
  have hne2 : a.pos p₁ ≠ b.pos t := m2 t ⟨hq₁.2.le, le_rfl⟩
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa hsI).eventually_ne hne1.symm)
  obtain ⟨δ', hδ', hδb⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pb htI).eventually_ne hne2.symm)
  set S₁ := min S₀ (s + δ / 2) with hS₁
  have s1 : s < S₁ := lt_min k3 (by linarith)
  have s2 : S₁ ≤ S₀ := min_le_left _ _
  have o1 : ∀ u ∈ Icc p' S₁, a.pos u ≠ b.pos q₁ := fun u hu => by
    rcases le_total u s with h | h
    · exact (m1 u ⟨hu.1, h⟩).symm
    · refine hδa ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hu.2.trans (min_le_right S₀ (s + δ / 2))]
  set T₁ := min T₀ (t + δ' / 2) with hT₁
  have t1 : t < T₁ := lt_min l3 (by linarith)
  have t2 : T₁ ≤ T₀ := min_le_left _ _
  have o2 : ∀ u ∈ Icc q₁ T₁, b.pos u ≠ a.pos p₁ := fun u hu => by
    rcases le_total u t with h | h
    · exact (m2 u ⟨hu.1, h⟩).symm
    · refine hδb ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hu.2.trans (min_le_right T₀ (t + δ' / 2))]
  have ca : ContinuousOn a.pos (Icc p' S₀) := pa.contIcc (mem ⟨le_rfl, fa.1.le⟩) (mem ⟨fa.1.le, le_rfl⟩)
  have cb : ContinuousOn b.pos (Icc q' T₀) := pb.contIcc (mem' ⟨le_rfl, fb.1.le⟩) (mem' ⟨fb.1.le, le_rfl⟩)
  -- a start of the core close to `p₁`
  have kb : IsClosed (b.pos '' Icc q₁ T₁) := (isCompact_Icc.image_of_continuousOn
    (cb.mono (Icc_subset_Icc hq₁.1.le t2))).isClosed
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa (mem hp₁I)).eventually
    (kb.isOpen_compl.mem_nhds fun ⟨u, hu, h⟩ => o2 u hu h))
  set p₂ := min ((p₁ + s) / 2) (p₁ + η / 2) with hp₂
  have g1 : p₁ < p₂ := lt_min (by linarith [hp₁.2]) (by linarith)
  have g2 : p₂ < s := (min_le_left _ _).trans_lt (by linarith [hp₁.2])
  have g3 : ∀ u ∈ Icc p₁ p₂, a.pos u ∉ b.pos '' Icc q₁ T₁ := fun u hu => hηa (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2.trans (min_le_right ((p₁ + s) / 2) (p₁ + η / 2))])
  -- slightly shorter end, so that the core is inside a larger arc
  set S₂ := (s + S₁) / 2 with hS₂
  have s3 : s < S₂ := by linarith
  have s4 : S₂ < S₁ := by linarith
  have hKsub : Icc p₂ S₂ ⊆ Icc p' S₀ :=
    Icc_subset_Icc (hp₁.1.trans g1).le (s4.le.trans s2)
  have hK : IsCompact (a.pos '' Icc p₂ S₂) := isCompact_Icc.image_of_continuousOn (ca.mono hKsub)
  have hKc : IsPreconnected (a.pos '' Icc p₂ S₂)ᶜ :=
    compl_arc (hp₁.1.trans g1) (g2.trans s3).le (s4.trans_le s2) ca ia
  obtain ⟨D, hD, hKD, hDU⟩ := exists_region (U := (B \ {a.pos p₁}) \ {b.pos q₁}) hK hKc
    ((hB.sdiff isClosed_singleton).sdiff isClosed_singleton) (by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨⟨haB u (hKsub hu), fun h => ?_⟩, o1 u ⟨(hKsub hu).1, hu.2.trans s4.le⟩⟩
      exact absurd (ia (hKsub hu) hp₁I h) (ne_of_gt (g1.trans_le hu.1)))
    (hBb.subset (sdiff_subset.trans sdiff_subset))
  have hDo := regions_open hD
  have hsD : a.pos s ∈ D := hKD ⟨s, ⟨g2.le, s3.le⟩, rfl⟩
  have hp₁D : a.pos p₁ ∉ D := fun h => (hDU h).1.2 rfl
  have hq₁D : b.pos q₁ ∉ D := fun h => (hDU h).2 rfl
  obtain ⟨p₃, hp₃, n1, n2⟩ := exists_last_entry hDo hp₁.2.le
    (ca.mono (Icc_subset_Icc hp₁I.1 k3.le)) hp₁D hsD
  obtain ⟨q₃, hq₃, n3, n4⟩ := exists_last_entry hDo hq₁.2.le
    (cb.mono (Icc_subset_Icc hq₁I.1 l3.le)) hq₁D (hst ▸ hsD)
  have hp₃₂ : p₃ < p₂ := by
    by_contra! hh
    exact n1 (hKD ⟨p₃, ⟨hh, (hp₃.2.trans s3).le⟩, rfl⟩)
  -- a short outgoing piece of `b`
  obtain ⟨ν, hν, hνb⟩ := Metric.eventually_nhds_iff.1
    ((Path.contAt pb htI).eventually (hDo.mem_nhds (hst ▸ hsD)))
  set T₂ := min T₁ (t + ν / 2) with hT₂
  have t3 : t < T₂ := lt_min t1 (by linarith)
  have t4 : T₂ ≤ T₁ := min_le_left _ _
  have hS0 : S₂ < S₀ := s4.trans_le s2
  obtain ⟨i, j, N, N', p, S, q, V, σ, τ, w1, w2, w3, w4, w5⟩ := build_cut W ha hb
    ((le_max_left x (s - ε)).trans k1.le) ((hS0.trans k4).trans_le (min_le_left _ _)) l1.le
    ((t4.trans t2).trans_lt l4) pa pb hD
    (hDU.trans (sdiff_subset.trans sdiff_subset)) (hp₁.1.trans_le hp₃.1) hp₃.2 s3
    (hq₁.1.trans_le hq₃.1) hq₃.2 t3
    (fresh_sub fa le_rfl (k2.trans s3) hS0.le) (fresh_sub fb le_rfl (l2.trans t3) (t4.trans t2))
    n1 (by
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u s with hh | hh
      · exact n2 u ⟨hu.1, hh⟩
      · exact hKD ⟨u, ⟨g2.le.trans hh, hu.2⟩, rfl⟩) n3 (by
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u t with hh | hh
      · exact n4 u ⟨hu.1, hh⟩
      · refine hνb ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hu.2.trans (min_le_right T₁ (t + ν / 2))])
    (fun he => g3 p₃ ⟨hp₃.1, hp₃₂.le⟩ ⟨q₃, ⟨hq₃.1, (hq₃.2.trans t1).le⟩, he.symm⟩) hst
  have z1 := le_max_left x (s - ε)
  have z2 := min_le_left x' (s + ε)
  exact ⟨i, j, N, N', p₃, p, S, q₃, q, V, σ, τ, by linarith [hp₁.1, hp₃.1], by linarith,
    by linarith [hq₁.1, hq₃.1], by linarith, w5⟩

end IGBlueprint.Lib.N27_5Fin
