import IGBlueprint.Lib.N27_5FinPairs

/-!
# Node 27.5: no reversed common arcs

`Cutting.order`: if the contact is the first one of the incoming passage with the whole tail of the receiver, then
all contacts in the window are ordered. `no_reversal`: two fresh visits have no common arc which is run in opposite
directions. A helper of the second passage which merges inside the arc would first meet the first passage there and
then follow it backwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B D : Set ℂ} {c c' : ℕ → Passage}
  {a b a' b' : Passage} {s t p₀ p S q₀ q V : ℝ} {N N' : Set ℂ} {σ τ : ℝ → ℝ}

theorem Cutting.order (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H')
    (C : Cutting k T h a b a' b' s t N N' p₀ p S q₀ q V σ τ)
    (hmiss : ∀ r ∈ Ico q t, ∀ u ∈ Icc p S, a.pos u ≠ b.pos r) {u v : ℝ} (hu : u ∈ Ioo p S) (hv : v ∈ Ioo q V)
    (huv : a.pos u = b.pos v) (hst : a.pos s = b.pos t) : u ≤ s ↔ v ≤ t := by
  have hA := C.tail
  have hB := C.tail'
  have i1 : ∀ {y}, y ∈ Icc p S → y ∈ Icc p₀ S := fun hy => ⟨hA.lt₀.le.trans hy.1, hy.2⟩
  have i2 : ∀ {y}, y ∈ Icc q V → y ∈ Icc q₀ V := fun hy => ⟨hB.lt₀.le.trans hy.1, hy.2⟩
  have j1 : ∀ {y}, y ∈ Ioo p S → σ y ∈ Ioo (σ p) (σ S) := fun hy =>
    ⟨hA.track.mono hA.mp (i1 (Ioo_subset_Icc_self hy)) hy.1,
      hA.track.mono (i1 (Ioo_subset_Icc_self hy)) hA.mS hy.2⟩
  have j2 : ∀ {y}, y ∈ Ioo q V → τ y ∈ Ioo (τ q) (τ V) := fun hy =>
    ⟨hB.track.mono hB.mp (i2 (Ioo_subset_Icc_self hy)) hy.1,
      hB.track.mono (i2 (Ioo_subset_Icc_self hy)) hB.mS hy.2⟩
  have e1 : ∀ {y z}, y ∈ Icc p S → z ∈ Icc q V → (a'.pos (σ y) = b'.pos (τ z) ↔ a.pos y = b.pos z) :=
    fun hy hz => by rw [hA.track.pos _ (i1 hy), hB.track.pos _ (i2 hz)]
  have hs' := Ioo_subset_Icc_self C.hs
  have ht' := Ioo_subset_Icc_self C.ht
  have hmiss' : ∀ r ∈ Ico (τ q) (τ t), ∀ u ∈ Icc (σ p) (σ S), a'.pos u ≠ b'.pos r := by
    intro r hr u hu he
    obtain ⟨z, hz, rfl⟩ := hB.lift ⟨hr.1, hr.2.le.trans (j2 C.ht).2.le⟩
    obtain ⟨y, hy, rfl⟩ := hA.lift hu
    exact hmiss z ⟨hz.1, (hB.lt_iff (i2 hz) (i2 ht')).1 hr.2⟩ y hy ((e1 hy hz).1 he)
  have h0 := (e1 hs' ht').2 hst
  have hr := C.first (σ S) ⟨hA.track.mono hA.mp hA.mS hA.lt, le_rfl⟩ (σ s) (j1 C.hs) (τ t) (j2 C.ht) h0 hmiss'
  have key := first_order hT C.cut ((injOn_fresh hA.fr').mono
    (Icc_subset_Icc (hA.track.maps hA.mp).1 le_rfl)) le_rfl (j1 C.hs) (j2 C.ht) h0 hmiss' hr
    (j1 hu) (j2 hv) ((e1 (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).2 huv) (j1 C.hs) (j2 C.ht) h0
  rw [hA.track.mono.le_iff_le (i1 (Ioo_subset_Icc_self hu)) (i1 hs'),
    hB.track.mono.le_iff_le (i2 (Ioo_subset_Icc_self hv)) (i2 ht')] at key
  exact key

/-- **No reversed common arcs.** -/
theorem no_reversal (W : Pairs k T h B c c') (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) {α β α' β' : ℝ} (ha : Help a c k α β)
    (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t) (hβ' : t < β') (pa : IsPath a) (pb : IsPath b)
    (hs : a.fresh s) (ht : b.fresh t) (hsB : a.pos s ∈ B) : ¬ Co a.pos (neg b.pos) s (-t) := by
  rintro ⟨u, hu, σ₀, hσ₀, hF⟩
  have hsI := fresh_mem hs
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa hsI).eventually (hB.mem_nhds hsB))
  obtain ⟨p', S₀, k1, k2, k3, k4, fa⟩ := exists_freshInterval pa hs hα
    (lt_min (lt_min hu hβ) (show s < s + ε by linarith))
  obtain ⟨q', T₀, l1, l2, l3, l4, fb⟩ := exists_freshInterval pb ht hα' hβ'
  -- the reversed clock on a short interval
  set ρ : ℝ → ℝ := fun y => -σ₀ y with hρ
  have hρs : ρ s = t := by show -σ₀ s = t; rw [hσ₀, neg_neg]
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁ ∈ Ioo s S₀, ρ u₁ > q' := by
    have h1 : ContinuousWithinAt ρ (Icc s u) s := (hF.cont s ⟨le_rfl, hu.le⟩).neg
    have h2 : ∀ᶠ y in 𝓝[>] s, ρ y > q' := by
      have h3 : 𝓝[>] s ≤ 𝓝[Icc s u] s := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT hu]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
      refine (h1.mono_left h3).eventually (lt_mem_nhds ?_)
      rw [hρs]; exact l2
    obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT k3)).exists
    exact ⟨y, h4, h3⟩
  have hS₀u : S₀ < u := k4.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have cρ : ContinuousOn ρ (Icc s u₁) := (hF.cont.mono (Icc_subset_Icc le_rfl (hu₁.2.trans hS₀u).le)).neg
  have mρ : StrictAntiOn ρ (Icc s u₁) := fun x hx y hy hxy => neg_lt_neg
    (hF.mono ⟨hx.1, hx.2.trans (hu₁.2.trans hS₀u).le⟩ ⟨hy.1, hy.2.trans (hu₁.2.trans hS₀u).le⟩ hxy)
  have eρ : ∀ y ∈ Icc s u₁, b.pos (ρ y) = a.pos y := fun y hy =>
    hF.pos y ⟨hy.1, hy.2.trans (hu₁.2.trans hS₀u).le⟩
  have rρ : ∀ y ∈ Icc s u₁, ρ y ∈ Icc q' t := fun y hy =>
    ⟨hu₁'.le.trans (mρ.antitoneOn hy ⟨hu₁.1.le, le_rfl⟩ hy.2), by
      rw [← hρs]; exact mρ.antitoneOn ⟨le_rfl, hu₁.1.le⟩ hy hy.1⟩
  -- three times inside the arc
  set e₁ := s + (u₁ - s) / 4 with he₁
  set e₂ := s + (u₁ - s) / 2 with he₂
  set e₃ := s + 3 * (u₁ - s) / 4 with he₃
  have hsu := hu₁.1
  have m1 : e₁ ∈ Icc s u₁ := ⟨by linarith, by linarith⟩
  have m2 : e₂ ∈ Icc s u₁ := ⟨by linarith, by linarith⟩
  have m3 : e₃ ∈ Icc s u₁ := ⟨by linarith, by linarith⟩
  have r1 : ρ e₃ < ρ e₂ := mρ m2 m3 (by linarith)
  have r2 : ρ e₂ < ρ e₁ := mρ m1 m2 (by linarith)
  have r3 : ρ e₁ < t := by rw [← hρs]; exact mρ ⟨le_rfl, hsu.le⟩ m1 (by linarith)
  have ib := injOn_fresh fb
  have qt : q' ≤ T₀ := fb.1.le
  have cb : ContinuousOn b.pos (Icc (ρ e₁) t) := pb.contIcc
    (fb.2.1 ⟨(rρ _ m1).1, (r3.trans l3).le⟩) (fresh_mem ht)
  have fas : a.freshInterval s S₀ := fresh_sub fa k2.le k3 le_rfl
  -- the helper of `b`
  have kc : IsClosed (b.pos '' Icc (ρ e₁) t ∪ a.earlier s) :=
    (isCompact_Icc.image_of_continuousOn cb).isClosed.union (isClosed_earlier (a := a))
  have hz : b.pos (ρ e₃) ∉ b.pos '' Icc (ρ e₁) t ∪ a.earlier s := by
    rintro (⟨y, hy, he⟩ | h1)
    · have := ib ⟨(rρ _ m1).1.trans hy.1, hy.2.trans l3.le⟩ ⟨(rρ _ m3).1, (rρ _ m3).2.trans l3.le⟩ he
      linarith [hy.1]
    · rw [eρ _ m3] at h1
      exact disjoint_left.1 (fresh_off fas le_rfl) ⟨e₃, ⟨by linarith, m3.2.trans hu₁.2.le⟩, rfl⟩ h1
  obtain ⟨j, t₂, ht₂, τ₀, g1, g2, g3, g4, g5⟩ := hb (ρ e₃) (ρ e₂) (ρ e₁)
    (l1.trans_le (rρ _ m3).1) ((r3.trans l3).trans l4) r1 r2
    (fresh_sub fb (rρ _ m3).1 (r1.trans r2) (r3.trans l3).le) _ (kc.isOpen_compl.mem_nhds hz)
  have t2v : t₂ < ρ e₁ := ht₂.2.trans r2
  obtain ⟨s₂, hs₂, hs₂t⟩ : ∃ s₂ ∈ Ioo e₂ e₃, ρ s₂ = t₂ := by
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc' (show e₂ ≤ e₃ by linarith)
      (cρ.mono (Icc_subset_Icc m2.1 m3.2)) ⟨ht₂.1.le, ht₂.2.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, h1⟩
    · rintro rfl; linarith [ht₂.2]
    · rintro rfl; linarith [ht₂.1]
  have ms₂ : s₂ ∈ Icc s u₁ := ⟨m2.1.trans hs₂.1.le, hs₂.2.le.trans m3.2⟩
  have w0 : t₂ ∈ Icc t₂ (ρ e₁) := ⟨le_rfl, t2v.le⟩
  have hcon : a.pos s₂ = (c' j).pos (τ₀ t₂) := by rw [g1.pos t₂ w0, ← hs₂t, eρ s₂ ms₂]
  -- its past misses the first passage
  have hoff : ∀ z ∈ (c' j).I, z < τ₀ t₂ → ∀ y ∈ a.I, y ≤ u₁ → a.pos y ≠ (c' j).pos z := by
    intro z hzI hz y hyI hy he
    have h1 : (c' j).pos z ∈ (c' j).earlier (τ₀ t₂) := mem_earlier hzI hz.le
    have h2 := g3 h1
    rcases le_total y s with h3 | h3
    · exact h2 (Or.inr (he ▸ mem_earlier hyI h3))
    · have h4 := rρ y ⟨h3, hy⟩
      rw [← eρ y ⟨h3, hy⟩] at he
      rcases le_total (ρ e₁) (ρ y) with h5 | h5
      · exact h2 (Or.inl ⟨ρ y, ⟨h5, h4.2⟩, he⟩)
      · exact disjoint_left.1 g5 ⟨z, ⟨hzI, hz⟩, rfl⟩
          (he ▸ mem_earlier (fb.2.1 ⟨h4.1, h4.2.trans l3.le⟩) h5)
  have pb' := W.path' j
  have hf' : (c' j).fresh (τ₀ t₂) := g4.2.2 _ (g1.maps w0)
  obtain ⟨r₁, T₁, -, n2, n3, -, fb'⟩ := exists_freshInterval pb' hf' (show τ₀ t₂ - 1 < τ₀ t₂ by linarith)
    (show τ₀ t₂ < τ₀ t₂ + 1 by linarith)
  have ib' := injOn_fresh fb'
  have hr₁I : r₁ ∈ (c' j).I := fb'.2.1 ⟨le_rfl, fb'.1.le⟩
  have hs₂I : s₂ ∈ a.I := fa.2.1 ⟨k2.le.trans ms₂.1, ms₂.2.trans hu₁.2.le⟩
  have hs₂S : s₂ < u₁ := hs₂.2.trans_le m3.2
  have ia := injOn_fresh fa
  have em : ∀ {y}, y ∈ Icc s u₁ → y ∈ Icc p' S₀ := fun hy => ⟨k2.le.trans hy.1, hy.2.trans hu₁.2.le⟩
  -- a region around the contact
  have hs₂B : a.pos s₂ ∈ B := hεB (by
    have := min_le_right (min u β) (s + ε)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ms₂.1])]; linarith [ms₂.2, hu₁.2])
  obtain ⟨D, hD, hxD, hDU⟩ := exists_region (K := {a.pos s₂}) (U := (B \ {a.pos e₂}) \ {(c' j).pos r₁})
    isCompact_singleton
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _).isPreconnected
    ((hB.sdiff isClosed_singleton).sdiff isClosed_singleton) (by
      rintro _ rfl
      refine ⟨⟨hs₂B, fun h1 => ?_⟩, fun h1 => ?_⟩
      · exact absurd (ia (em ms₂) (em m2) h1) hs₂.1.ne'
      · rw [mem_singleton_iff, hcon] at h1
        exact absurd (ib' ⟨n2.le, n3.le⟩ ⟨le_rfl, fb'.1.le⟩ h1) n2.ne')
    (hBb.subset (sdiff_subset.trans sdiff_subset))
  have hDo := regions_open hD
  have hsD : a.pos s₂ ∈ D := hxD rfl
  have ca : ContinuousOn a.pos (Icc e₂ s₂) :=
    pa.contIcc (fa.2.1 (em m2)) hs₂I
  have cb' : ContinuousOn (c' j).pos (Icc r₁ (τ₀ t₂)) := pb'.contIcc hr₁I (fresh_mem hf')
  obtain ⟨p₃, hp₃, z1, z2⟩ := exists_last_entry hDo hs₂.1.le ca (fun h => (hDU h).1.2 rfl) hsD
  obtain ⟨q₃, hq₃, z3, z4⟩ := exists_last_entry hDo n2.le cb' (fun h => (hDU h).2 rfl) (hcon ▸ hsD)
  obtain ⟨ν, hν, hνa⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa hs₂I).eventually (hDo.mem_nhds hsD))
  obtain ⟨ν', hν', hνb⟩ := Metric.eventually_nhds_iff.1
    ((Path.contAt pb' (fresh_mem hf')).eventually (hDo.mem_nhds (hcon ▸ hsD)))
  set S₁ := min u₁ (s₂ + ν / 2) with hS₁
  set T₂ := min T₁ (τ₀ t₂ + ν' / 2) with hT₂
  have x1 : s₂ < S₁ := lt_min hs₂S (by linarith)
  have x2 : τ₀ t₂ < T₂ := lt_min n3 (by linarith)
  have hp₃s : s < p₃ := lt_of_lt_of_le (by linarith) hp₃.1
  have hq₃I : q₃ ∈ (c' j).I := fb'.2.1 ⟨hq₃.1, (hq₃.2.trans n3).le⟩
  -- one more time to have room below `q₃`
  obtain ⟨r₂, hr₂, fb₂⟩ : ∃ r₂ < q₃, (c' j).freshInterval r₂ T₂ := by
    obtain ⟨r₂, x₂, -, h2, h3, -, h4⟩ := exists_freshInterval pb' (fb'.2.2 q₃ ⟨hq₃.1, (hq₃.2.trans n3).le⟩)
      (show q₃ - 1 < q₃ by linarith) (show q₃ < q₃ + 1 by linarith)
    refine ⟨r₂, h2, (h2.trans hq₃.2).trans x2, fun y hy => ?_, fun y hy => ?_⟩ <;>
    rcases le_total y q₃ with h5 | h5
    · exact h4.2.1 ⟨hy.1, h5.trans h3.le⟩
    · exact fb'.2.1 ⟨hq₃.1.trans h5, hy.2.trans (min_le_left _ _)⟩
    · exact h4.2.2 y ⟨hy.1, h5.trans h3.le⟩
    · exact fb'.2.2 y ⟨hq₃.1.trans h5, hy.2.trans (min_le_left _ _)⟩
  obtain ⟨i, j', N, N', p, S, q, V, σ, τ, y1, y2, y3, y4, C⟩ := build_cut W ha (W.help' j (r₂ - 1) (T₂ + 1))
    hα.le ((((min_le_left _ _).trans_lt hu₁.2).trans k4).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (by linarith) (by linarith) pa pb' hD
    (hDU.trans (sdiff_subset.trans sdiff_subset)) hp₃s hp₃.2 x1 hr₂ hq₃.2 x2
    (fresh_sub fa k2.le ((hp₃s.trans hp₃.2).trans x1) ((min_le_left _ _).trans hu₁.2.le)) fb₂
    z1 (by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y s₂ with hh | hh
      · exact z2 y ⟨hy.1, hh⟩
      · refine hνa ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hy.2.trans (min_le_right u₁ (s₂ + ν / 2))]) z3 (by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y (τ₀ t₂) with hh | hh
      · exact z4 y ⟨hy.1, hh⟩
      · refine hνb ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hy.2.trans (min_le_right T₁ (τ₀ t₂ + ν' / 2))])
    (hoff q₃ hq₃I hq₃.2 p₃ (fa.2.1 ⟨(k2.trans hp₃s).le, ((hp₃.2.trans hs₂S).trans hu₁.2).le⟩)
      (hp₃.2.trans hs₂S).le) hcon
  have hSu : S ≤ u₁ := y2.le.trans (min_le_left _ _)
  -- the helper follows `a` backwards
  have hlim : Tendsto (fun y => τ₀ (ρ y)) (𝓝[<] s₂) (𝓝 (τ₀ t₂)) := by
    have h1 : ContinuousWithinAt τ₀ (Icc t₂ (ρ e₁)) t₂ := g1.cont t₂ w0
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : ContinuousAt ρ s₂ := cρ.continuousAt (Icc_mem_nhds (by linarith [hs₂.1]) hs₂S)
      rw [← hs₂t]; exact h2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hs₂.1] with y hy
      have hy' : y ∈ Icc s u₁ := ⟨m2.1.trans hy.1.le, (hy.2.trans hs₂S).le⟩
      exact ⟨hs₂t ▸ (mρ hy' ms₂ hy.2).le, (mρ m1 hy' (by linarith [hy.1])).le⟩
  obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually (gt_mem_nhds C.ht.2)).and
    (Ioo_mem_nhdsLT (max_lt C.hs.1 hs₂.1))).exists
  have hyp : p < y := (le_max_left _ _).trans_lt hy2.1
  have hye : e₂ < y := (le_max_right _ _).trans_lt hy2.1
  have hy' : y ∈ Icc s u₁ := ⟨m2.1.trans hye.le, (hy2.2.trans hs₂S).le⟩
  have h1 : t₂ < ρ y := hs₂t ▸ mρ hy' ms₂ hy2.2
  have h2 : ρ y ∈ Icc t₂ (ρ e₁) := ⟨h1.le, (mρ m1 hy' (by linarith)).le⟩
  have h3 : τ₀ t₂ < τ₀ (ρ y) := g1.mono w0 h2 h1
  have key := C.order hT (fun r hr w hw => hoff r (fb₂.2.1 ⟨by linarith [hr.1, y3], hr.2.le.trans x2.le⟩) hr.2 w
    (fa.2.1 ⟨by linarith [hw.1, y1], by linarith [hw.2, hu₁.2]⟩) (hw.2.trans hSu))
    (u := y) (v := τ₀ (ρ y)) ⟨hyp, hy2.2.trans C.hs.2⟩ ⟨C.ht.1.trans h3, hy1⟩
    (by rw [g1.pos _ h2, eρ y hy']) hcon
  exact absurd (key.1 hy2.2.le) (not_le.2 h3)

end IGBlueprint.Lib.N27_5Fin
