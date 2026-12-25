import IGBlueprint.Lib.N37_1FinCell

/-!
# Finitely many crossings of an annulus by lines of one angle

`confined`: a point on a wall of the mark `u` which the space-filling curve does not visit between
the marks `u` and `v` is on a wall of `v`. `no_crossing_arcs` (Lemma F): infinitely many arcs of
walls of one family, no two of which share an arc, cannot cross one annulus.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq disj_sides cover_sides tr_closure)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v x : ℂ}

/-- The two walls of a mark. -/
abbrev walls (e e' : ℂ → PlaneRay) (v : ℂ) : Set ℂ := tr (pth e v) v ∪ tr (pth e' v) v

theorem confined (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hu : u ∈ S)
    (hv : v ∈ S) (hx : x ∈ walls e e' u) (h : x ∉ c.η '' uIcc (T u) (T v)) : x ∈ walls e e' v := by
  obtain ⟨du, hdu⟩ := W.alt u hu
  obtain ⟨dv, hdv⟩ := W.alt v hv
  have hx' := tr_closure W hu hdu hx
  by_contra hn
  have hc : x ∈ Lf e e' dv v ∪ Rt e e' dv v := by
    rw [cover_sides W hv hdv]; exact hn
  have dis := disj_sides W hv hdv
  have hcl : IsClosed (c.η '' uIcc (T u) (T v)) := (isCompact_uIcc.image F.thru.cont).isClosed
  rcases le_total (T u) (T v) with huv | hvu
  · have hL : closure (Lf e e' du u) ⊆ closure (Lf e e' dv v) := by
      rw [← past_eq W hS F hu hdu, ← past_eq W hS F hv hdv]
      exact image_mono (Iic_subset_Iic.2 huv)
    have hxL : x ∈ Lf e e' dv v := hc.resolve_right fun hr =>
      disjoint_left.1 (dis.closure_left (open_rt W hv dv)) (hL hx'.1) hr
    have h1 : x ∈ closure (Lf e e' dv v ∩ Rt e e' du u) :=
      (open_lf W hv dv).inter_closure ⟨hxL, hx'.2⟩
    refine h (closure_minimal ?_ hcl h1)
    rintro z ⟨zl, zr⟩
    have hz : z ∈ c.η '' Iic (T v) := by
      rw [past_eq W hS F hv hdv]; exact subset_closure zl
    obtain ⟨s, hs, rfl⟩ := hz
    refine ⟨s, ?_, rfl⟩
    rw [uIcc_of_le huv]
    refine ⟨le_of_lt (lt_of_not_ge fun hsu => ?_), hs⟩
    have : c.η s ∈ closure (Lf e e' du u) := by
      rw [← past_eq W hS F hu hdu]; exact ⟨s, hsu, rfl⟩
    exact disjoint_left.1 ((disj_sides W hu hdu).closure_left (open_rt W hu du)) this zr
  · have hR : closure (Rt e e' du u) ⊆ closure (Rt e e' dv v) := by
      rw [← future_eq W hS F hu hdu, ← future_eq W hS F hv hdv]
      exact image_mono (Ici_subset_Ici.2 hvu)
    have hxR : x ∈ Rt e e' dv v := hc.resolve_left fun hl =>
      disjoint_left.1 (dis.closure_right (open_lf W hv dv)) hl (hR hx'.2)
    have h1 : x ∈ closure (Rt e e' dv v ∩ Lf e e' du u) :=
      (open_rt W hv dv).inter_closure ⟨hxR, hx'.1⟩
    refine h (closure_minimal ?_ hcl h1)
    rintro z ⟨zr, zl⟩
    have hz : z ∈ c.η '' Ici (T v) := by
      rw [future_eq W hS F hv hdv]; exact subset_closure zr
    obtain ⟨s, hs, rfl⟩ := hz
    refine ⟨s, ?_, rfl⟩
    rw [uIcc_of_ge hvu]
    refine ⟨hs, le_of_lt (lt_of_not_ge fun hsu => ?_)⟩
    have : c.η s ∈ closure (Rt e e' du u) := by
      rw [← future_eq W hS F hu hdu]; exact ⟨s, hsu, rfl⟩
    exact disjoint_left.1 ((disj_sides W hu hdu).closure_right (open_lf W hu du)) zl this

/-- The parameters of a connected part of an arc form an interval. -/
theorem pre_preconnected {f : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) {X : Set ℂ} (hX : IsPreconnected X) (hXK : X ⊆ f '' K) :
    IsPreconnected (K ∩ f ⁻¹' X) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hg : IsClosedEmbedding (K.restrict f) :=
    (continuousOn_iff_continuous_restrict.1 hf).isClosedEmbedding (injOn_iff_injective.1 hi)
  have himg : K.restrict f '' (K.restrict f ⁻¹' X) = X :=
    image_preimage_eq_of_subset fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hXK hy
      exact ⟨⟨x, hx⟩, rfl⟩
  have h1 : IsPreconnected (K.restrict f ⁻¹' X) :=
    hg.isInducing.isPreconnected_image.1 (by rwa [himg])
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  have h3 : Subtype.val '' (K.restrict f ⁻¹' X) = K ∩ f ⁻¹' X :=
    Subtype.image_preimage_coe K (f ⁻¹' X)
  rwa [h3] at h2

/-- Infinitely many arcs of which no two share an arc do not lie on a compact piece of one simple
line, if their ends stay apart. -/
theorem no_arcs {β : ℝ → ℂ} (hβ : Continuous β) (hβi : Function.Injective β) (M : ℝ)
    (α : ℕ → ℝ → ℂ) (hα : ∀ n, Continuous (α n)) (hαi : ∀ n, Function.Injective (α n))
    (a b : ℕ → ℝ) (hsub : ∀ n, α n '' uIcc (a n) (b n) ⊆ β '' Icc (-M) M) {ρ : ℝ} (hρ : 0 < ρ)
    (hfar : ∀ n, ρ ≤ dist (α n (a n)) (α n (b n)))
    (hsh : ∀ m n, m ≠ n → ∀ p q, p < q → Icc p q ⊆ uIcc (a m) (b m) →
      ¬ α m '' Icc p q ⊆ α n '' uIcc (a n) (b n)) : False := by
  have key : ∀ n, ∃ c' d', c' ∈ Icc (-M) M ∧ d' ∈ Icc (-M) M ∧ ρ ≤ dist (β c') (β d') ∧
      β '' uIcc c' d' ⊆ α n '' uIcc (a n) (b n) := by
    intro n
    obtain ⟨c', hc, hcv⟩ := hsub n (mem_image_of_mem _ left_mem_uIcc)
    obtain ⟨d', hd, hdv⟩ := hsub n (mem_image_of_mem _ right_mem_uIcc)
    refine ⟨c', d', hc, hd, by rw [hcv, hdv]; exact hfar n, ?_⟩
    have hP := pre_preconnected isCompact_Icc hβ.continuousOn hβi.injOn
      (isPreconnected_uIcc.image (α n) (hα n).continuousOn) (hsub n)
    have hcP : c' ∈ Icc (-M) M ∩ β ⁻¹' (α n '' uIcc (a n) (b n)) :=
      ⟨hc, by rw [mem_preimage, hcv]; exact mem_image_of_mem _ left_mem_uIcc⟩
    have hdP : d' ∈ Icc (-M) M ∩ β ⁻¹' (α n '' uIcc (a n) (b n)) :=
      ⟨hd, by rw [mem_preimage, hdv]; exact mem_image_of_mem _ right_mem_uIcc⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hP.ordConnected.uIcc_subset hcP hdP ht).2
  choose C D hC hD hCD hsubC using key
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous hβ.continuousOn) ρ hρ
  have hlen : ∀ n, η ≤ dist (C n) (D n) := fun n =>
    le_of_not_gt fun h => (huc _ (hC n) _ (hD n) h).not_ge (hCD n)
  obtain ⟨⟨c0, d0⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (C n, D n)) (s := Icc (-M) M ×ˢ Icc (-M) M) fun n => ⟨hC n, hD n⟩
  have h1 : Tendsto (fun n => C (φ n)) atTop (𝓝 c0) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => D (φ n)) atTop (𝓝 d0) := (continuous_snd.tendsto _).comp hlim
  have h3 : η ≤ dist c0 d0 :=
    ge_of_tendsto' (h1.dist h2) fun n => hlen (φ n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually (ball_mem_nhds c0 (by linarith : 0 < η / 4))).and
    (h2.eventually (ball_mem_nhds d0 (by linarith : 0 < η / 4))))
  set p := (c0 + d0) / 2 - η / 8 with hp
  set q := (c0 + d0) / 2 + η / 8 with hq
  have hpq : p < q := by rw [hp, hq]; linarith
  have hin : ∀ n ≥ N, Icc p q ⊆ uIcc (C (φ n)) (D (φ n)) := by
    intro n hn t ht
    obtain ⟨x1, x2⟩ := hN n hn
    rw [Real.dist_eq, abs_lt] at x1 x2
    rw [Real.dist_eq] at h3
    obtain ⟨t1, t2⟩ := ht
    rw [mem_uIcc]
    rcases le_total c0 d0 with h | h
    · rw [abs_of_nonpos (by linarith)] at h3
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith)] at h3
      exact Or.inr ⟨by linarith, by linarith⟩
  have hm := hsubC (φ N)
  have hn := hsubC (φ (N + 1))
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hJ : β '' Icc p q ⊆ α (φ N) '' uIcc (a (φ N)) (b (φ N)) :=
    (image_mono (hin N le_rfl)).trans hm
  have hP := pre_preconnected isCompact_uIcc (hα (φ N)).continuousOn (hαi (φ N)).injOn
    (isPreconnected_Icc.image β hβ.continuousOn) hJ
  have hmem : ∀ t ∈ Icc p q, ∃ s ∈ uIcc (a (φ N)) (b (φ N)) ∩ α (φ N) ⁻¹' (β '' Icc p q),
      α (φ N) s = β t := fun t ht => by
    obtain ⟨s, hs, h⟩ := hJ (mem_image_of_mem _ ht)
    exact ⟨s, ⟨hs, by rw [mem_preimage, h]; exact mem_image_of_mem _ ht⟩, h⟩
  obtain ⟨s, hs, es⟩ := hmem p (left_mem_Icc.2 hpq.le)
  obtain ⟨t, ht, et⟩ := hmem q (right_mem_Icc.2 hpq.le)
  have hst : s ≠ t := fun h => hpq.ne (hβi (by rw [← es, ← et, h]))
  have hsub' := hP.ordConnected.uIcc_subset hs ht
  refine hsh _ _ hne (min s t) (max s t) (min_lt_max.2 hst) (fun r hr => (hsub' hr).1) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hn (image_mono (hin (N + 1) (Nat.le_succ N)) (hsub' hr).2)

/-- A path between its seed and infinity is away from both only at times in a compact interval. -/
theorem ridge_times {y : ℝ → ℂ} {z : ℂ} (h : Ridge y z) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ M : ℝ, ∀ t, δ ≤ dist (y t) z → ‖y t‖ ≤ R → t ∈ Icc (-M) M := by
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h.bot.eventually (ball_mem_nhds z hδ))
  obtain ⟨B, hB⟩ := eventually_atTop.1
    ((tendsto_norm_cobounded_atTop.comp h.top).eventually_gt_atTop R)
  refine ⟨max (-A) B, fun t h1 h2 => ⟨?_, ?_⟩⟩
  · by_contra c
    exact (not_lt.2 h1) (hA t (by linarith [le_max_left (-A) B, not_le.1 c]))
  · by_contra c
    exact (not_lt.2 h2) (hB t (by linarith [le_max_right (-A) B, not_le.1 c]))

/-- A crossing of an annulus contains a crossing of each smaller annulus. -/
theorem sub_crossing {f : ℝ → ℝ} (hf : Continuous f) {a b r s : ℝ} (ha : f a ≤ r) (hb : s ≤ f b)
    (hrs : r < s) : ∃ a' b', uIcc a' b' ⊆ uIcc a b ∧ f a' = r ∧ f b' = s ∧
      ∀ t ∈ uIcc a' b', f t ∈ Icc r s := by
  set L : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap a b with hL
  have hLc : Continuous L := by rw [hL]; exact AffineMap.lineMap_continuous
  have hg : Continuous fun t => f (L t) := hf.comp hLc
  have g0 : f (L 0) ≤ r := by simpa [hL] using ha
  have g1 : s ≤ f (L 1) := by simpa [hL] using hb
  obtain ⟨t2, ⟨ht2, h2⟩, least⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
    (isClosed_Ici.preimage hg)).exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, g1⟩
  have e2 : f (L t2) = s := by
    refine le_antisymm (le_of_not_gt fun c => ?_) h2
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc ht2.1 hg.continuousOn
      (show s ∈ Icc (f (L 0)) (f (L t2)) from ⟨by linarith, c.le⟩)
    have et' : f (L t) = s := et
    have : t2 ≤ t := least ⟨⟨ht.1, ht.2.trans ht2.2⟩, et'.ge⟩
    rw [le_antisymm ht.2 this] at et'
    exact c.ne' et'
  obtain ⟨t1, ⟨ht1, h1⟩, most⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t2)).inter_right
    (isClosed_Iic.preimage hg)).exists_isGreatest ⟨0, ⟨le_rfl, ht2.1⟩, g0⟩
  have e1 : f (L t1) = r := by
    refine le_antisymm h1 (le_of_not_gt fun c => ?_)
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc ht1.2 hg.continuousOn
      (show r ∈ Icc (f (L t1)) (f (L t2)) from ⟨c.le, by rw [e2]; exact hrs.le⟩)
    have et' : f (L t) = r := et
    have : t ≤ t1 := most ⟨⟨ht1.1.trans ht.1, ht.2⟩, et'.le⟩
    rw [le_antisymm this ht.1] at et'
    exact c.ne et'
  have himg : uIcc (L t1) (L t2) = L '' Icc t1 t2 := by
    rw [← segment_eq_uIcc, ← image_segment ℝ L t1 t2, segment_eq_uIcc, uIcc_of_le ht1.2]
  have hab : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ uIcc a b := fun t ht => by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  refine ⟨L t1, L t2, uIcc_subset_uIcc (hab t1 ⟨ht1.1, ht1.2.trans ht2.2⟩) (hab t2 ht2), e1, e2,
    fun x hx => ?_⟩
  rw [himg] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have h01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.trans ht.1, ht.2.trans ht2.2⟩
  refine ⟨le_of_not_gt fun c => ?_, le_of_not_gt fun c => ?_⟩
  · obtain ⟨u, hu, eu⟩ := intermediate_value_Icc ht.2 hg.continuousOn
      (show r ∈ Icc (f (L t)) (f (L t2)) from ⟨c.le, by rw [e2]; exact hrs.le⟩)
    have eu' : f (L u) = r := eu
    have : u ≤ t1 := most ⟨⟨h01.1.trans hu.1, hu.2⟩, eu'.le⟩
    have : t = t1 := le_antisymm (hu.1.trans this) ht.1
    rw [this, e1] at c
    exact c.false
  · have : t2 ≤ t := least ⟨h01, c.le⟩
    rw [le_antisymm ht.2 this, e2] at c
    exact c.false

/-- **Lemma F.** Arcs of walls of the first family, no two of which share an arc, cannot cross one
annulus infinitely often. -/
theorem no_crossing_arcs (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T)
    (hinj : ∀ u ∈ S, Function.Injective (pth e u)) (hinj' : ∀ u ∈ S, Function.Injective (pth e' u))
    (hsimp : ∀ u ∈ S, tr (pth e u) u ∩ tr (pth e' u) u ⊆ {u})
    (v : ℕ → ℂ) (hv : ∀ n, v n ∈ S) (a b : ℕ → ℝ) (o : ℂ) {r1 r2 R : ℝ} (hr : r1 < r2)
    (ha : ∀ n, dist (pth e (v n) (a n)) o ≤ r1) (hb : ∀ n, r2 ≤ dist (pth e (v n) (b n)) o)
    (hR : ∀ n, ∀ s ∈ uIcc (a n) (b n), dist (pth e (v n) s) o ≤ R)
    (hsh : ∀ m n, m ≠ n → ∀ p q, p < q → Icc p q ⊆ uIcc (a m) (b m) →
      ¬ pth e (v m) '' Icc p q ⊆ pth e (v n) '' uIcc (a n) (b n)) : False := by
  have hc : ∀ n, Continuous (pth e (v n)) := fun n => (W.ridge (hv n)).cont
  -- the times of the marks are bounded
  obtain ⟨A, -, hA⟩ := IGBlueprint.Lib.N37_1Fin.visits F.area.1 o (R + 1)
  have htime : ∀ n, T (v n) ∈ Icc (-A) A := by
    intro n
    obtain ⟨d, hd⟩ := W.alt _ (hv n)
    set x := pth e (v n) (a n) with hx
    have hw : x ∈ walls e e' (v n) := Or.inl (mem_insert_of_mem _ (mem_range_self _))
    have h' := tr_closure W (hv n) hd hw
    have hxb : dist x o < R + 1 := lt_of_le_of_lt (hR n _ left_mem_uIcc) (lt_add_one R)
    obtain ⟨s, hs, es⟩ : x ∈ c.η '' Iic (T (v n)) := by
      rw [past_eq W hS F (hv n) hd]; exact h'.1
    obtain ⟨t, ht, et⟩ : x ∈ c.η '' Ici (T (v n)) := by
      rw [future_eq W hS F (hv n) hd]; exact h'.2
    exact ⟨(hA s (by rw [mem_ball, es]; exact hxb)).1.trans hs,
      le_trans ht (hA t (by rw [mem_ball, et]; exact hxb)).2⟩
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq htime
  set p := c.η τ with hp
  set δ := (r2 - r1) / 4 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  -- a smaller annulus away from `p`
  obtain ⟨s1, s2, h11, h12, h22, haway⟩ : ∃ s1 s2 : ℝ, r1 ≤ s1 ∧ s1 < s2 ∧ s2 ≤ r2 ∧
      ∀ y, s1 ≤ dist y o → dist y o ≤ s2 → δ ≤ dist y p := by
    by_cases h : dist p o ≤ (r1 + r2) / 2
    · refine ⟨(r1 + r2) / 2 + δ, r2, by linarith, by rw [hδ]; linarith, le_rfl, fun y h1 _ => ?_⟩
      have := dist_triangle y p o
      linarith
    · refine ⟨r1, (r1 + r2) / 2 - δ, le_rfl, by rw [hδ]; linarith, by linarith, fun y _ h2 => ?_⟩
      have := dist_triangle p y o
      rw [dist_comm p y] at this
      linarith [not_le.1 h]
  have hsub : ∀ n, ∃ a' b', uIcc a' b' ⊆ uIcc (a n) (b n) ∧ dist (pth e (v n) a') o = s1 ∧
      dist (pth e (v n) b') o = s2 ∧ ∀ t ∈ uIcc a' b', dist (pth e (v n) t) o ∈ Icc s1 s2 :=
    fun n => sub_crossing (f := fun t => dist (pth e (v n) t) o) ((hc n).dist continuous_const)
      ((ha n).trans h11) (h22.trans (hb n)) h12
  choose a' b' hJ hfa hfb hmid using hsub
  -- the curve stays near `p` between the late marks
  obtain ⟨ε, ε0, hε⟩ := Metric.continuousAt_iff.1 (F.thru.cont.continuousAt (x := τ)) (δ / 2)
    (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds τ ε0))
  set w := v (φ N) with hw
  have hwS : w ∈ S := hv _
  have hnear : ∀ n ≥ N, ∀ t ∈ uIcc (T (v (φ n))) (T w), dist (c.η t) p < δ / 2 := by
    intro n hn t ht
    have h1 : T (v (φ n)) ∈ ball τ ε := hN n hn
    have h2 : T w ∈ ball τ ε := hN N le_rfl
    rw [Real.ball_eq_Ioo] at h1 h2
    have : t ∈ ball τ ε := by
      rw [Real.ball_eq_Ioo]
      exact (ordConnected_Ioo.uIcc_subset h1 h2) ht
    exact hε this
  have hwp : dist w p < δ / 2 := by
    have := hnear N le_rfl (T w) right_mem_uIcc
    rwa [F.thru.val w hwS] at this
  set ψ : ℕ → ℕ := fun n => φ (N + n) with hψ
  have ψi : Function.Injective ψ := fun m n h => by
    have := hφ.injective h; omega
  have hfar : ∀ n, ∀ s ∈ uIcc (a' (ψ n)) (b' (ψ n)),
      pth e (v (ψ n)) s ∈ walls e e' w ∧ δ / 2 ≤ dist (pth e (v (ψ n)) s) w ∧
        ‖pth e (v (ψ n)) s‖ ≤ ‖o‖ + R := by
    intro n s hs
    set y := pth e (v (ψ n)) s with hy
    have hyp : δ ≤ dist y p := haway y (hmid _ s hs).1 (hmid _ s hs).2
    refine ⟨confined W hS F (hv _) hwS (Or.inl (mem_insert_of_mem _ (mem_range_self _))) ?_, ?_, ?_⟩
    · rintro ⟨t, ht, et⟩
      have := hnear (N + n) (Nat.le_add_right _ _) t ht
      rw [et] at this
      linarith
    · have := dist_triangle y w p
      linarith
    · have h1 := hR (ψ n) s (hJ _ hs)
      have h2 := norm_le_norm_add_norm_sub' y o
      rw [← dist_eq_norm] at h2
      exact h2.trans (add_le_add le_rfl h1)
  obtain ⟨M1, hM1⟩ := ridge_times (W.ridge hwS) (by linarith : 0 < δ / 2) (‖o‖ + R)
  obtain ⟨M2, hM2⟩ := ridge_times ((W.nR w hwS).ridge w) (by linarith : 0 < δ / 2) (‖o‖ + R)
  set X : ℕ → Set ℂ := fun n => pth e (v (ψ n)) '' uIcc (a' (ψ n)) (b' (ψ n)) with hX
  have hsplit : ∀ n, X n ⊆ pth e w '' Icc (-M1) M1 ∨ X n ⊆ pth e' w '' Icc (-M2) M2 := by
    intro n
    have hpre : IsPreconnected (X n) := isPreconnected_uIcc.image _ (hc _).continuousOn
    have hcl : IsClosed {y : ℂ | δ / 2 ≤ dist y w} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have key := (isPreconnected_iff_subset_of_fully_disjoint_closed
      (isCompact_uIcc.image (hc (ψ n))).isClosed).1 hpre
      (pth e w '' Icc (-M1) M1 ∩ {y | δ / 2 ≤ dist y w})
      (pth e' w '' Icc (-M2) M2 ∩ {y | δ / 2 ≤ dist y w})
      ((isCompact_Icc.image (W.ridge hwS).cont).isClosed.inter hcl)
      ((isCompact_Icc.image ((W.nR w hwS).ridge w).cont).isClosed.inter hcl) ?_ ?_
    · exact key.imp (fun h => h.trans inter_subset_left) fun h => h.trans inter_subset_left
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hwall, hd, hb'⟩ := hfar n s hs
      have hne : pth e (v (ψ n)) s ≠ w := fun h => by
        rw [h, dist_self] at hd; linarith
      rcases hwall with h | h
      · obtain ⟨t, ht⟩ := h.resolve_left hne
        rw [← ht] at hd hb' ⊢
        exact Or.inl ⟨⟨t, hM1 t hd hb', rfl⟩, hd⟩
      · obtain ⟨t, ht⟩ := h.resolve_left hne
        rw [← ht] at hd hb' ⊢
        exact Or.inr ⟨⟨t, hM2 t hd hb', rfl⟩, hd⟩
    · rw [disjoint_left]
      rintro y ⟨⟨t, -, rfl⟩, hy⟩ ⟨⟨t', -, ht'⟩, -⟩
      have h : pth e w t = w := hsimp w hwS
        ⟨mem_insert_of_mem _ (mem_range_self _), mem_insert_of_mem _ ⟨t', ht'⟩⟩
      rw [mem_setOf_eq, h, dist_self] at hy
      linarith
  have hfin : ∀ (β : ℝ → ℂ), Continuous β → Function.Injective β → ∀ M : ℝ,
      (∃ᶠ n in atTop, X n ⊆ β '' Icc (-M) M) → False := by
    intro β hβ hβi M h
    obtain ⟨χ, hχ, hin⟩ := extraction_of_frequently_atTop h
    refine no_arcs hβ hβi M (fun n => pth e (v (ψ (χ n)))) (fun n => hc _)
      (fun n => hinj _ (hv _)) (fun n => a' (ψ (χ n))) (fun n => b' (ψ (χ n))) hin
      (ρ := s2 - s1) (by linarith) (fun n => ?_) (fun m n hmn p q hpq hsubI hcontra => ?_)
    · have h1 := hfa (ψ (χ n))
      have h2 := hfb (ψ (χ n))
      have := dist_triangle (pth e (v (ψ (χ n))) (b' (ψ (χ n))))
        (pth e (v (ψ (χ n))) (a' (ψ (χ n)))) o
      rw [dist_comm (pth e (v (ψ (χ n))) (b' (ψ (χ n)))) (pth e (v (ψ (χ n))) (a' (ψ (χ n))))] at this
      linarith
    · exact hsh _ _ (fun h => hmn (hχ.injective (ψi h))) p q hpq (hsubI.trans (hJ _))
        (hcontra.trans (image_mono (hJ _)))
  rcases frequently_or_distrib.1 (Frequently.of_forall (f := atTop) hsplit) with h | h
  · exact hfin _ (W.ridge hwS).cont (hinj w hwS) M1 h
  · exact hfin _ ((W.nR w hwS).ridge w).cont (hinj' w hwS) M2 h

end IGBlueprint.Lib.PrintedEscape
