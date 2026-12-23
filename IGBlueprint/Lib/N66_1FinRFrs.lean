import IGBlueprint.Lib.N27_5FinPairs

/-!
# Node 66.1, `ReadStep`: every fresh visit is seen by a helper led by a gate line

`fresh_cut`: a passage with helpers of two lists. At a fresh visit some helper of the first list follows the passage, and it
is led there by a line of a gate pair: the second list gives a passage which joins the first one shortly before the visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B : Set ℂ} {c c' : ℕ → Passage} {a : Passage} {s : ℝ}

theorem fresh_cut (W : Pairs k T h B c c') (hB : IsOpen B) (hBb : Bornology.IsBounded B) {x x' : ℝ} (ha : Help a c k x x')
    (ha' : Help a c' k x x') (pa : IsPath a) (hs : a.fresh s) (hsB : a.pos s ∈ B) (hx : x < s) (hx' : s < x') :
    ∃ i j N p₀ p S q V σ, Tail a (c i) k N p₀ p S σ ∧ s ∈ Ioo p S ∧ ∀ e, Cut k T h (c i) (c' j) e (σ p) (σ S) q V := by
  have hsI := fresh_mem hs
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa hsI).eventually (hB.mem_nhds hsB))
  obtain ⟨p', S₀, k1, k2, k3, k4, fa⟩ := exists_freshInterval pa hs (max_lt hx (show s - ε < s by linarith))
    (lt_min hx' (show s < s + ε by linarith))
  have haB : ∀ u ∈ Icc p' S₀, a.pos u ∈ B := fun u hu => hεB (by
    have := le_max_right x (s - ε); have := min_le_right x' (s + ε)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hxp : x < p' := (le_max_left _ _).trans_lt k1
  have hSx : S₀ < x' := k4.trans_le (min_le_left _ _)
  have ia := injOn_fresh fa
  have ca : ContinuousOn a.pos (Icc p' S₀) := pa.contIcc (fa.2.1 ⟨le_rfl, fa.1.le⟩) (fa.2.1 ⟨fa.1.le, le_rfl⟩)
  -- the times
  set p₁ := (p' + s) / 2 with hp₁
  set r := (p₁ + s) / 2 with hr
  set u := (r + s) / 2 with hu
  set v := (s + S₀) / 2 with hv
  have a1 : p' < p₁ := by linarith
  have a2 : p₁ < r := by linarith
  have a3 : r < u := by linarith
  have a4 : u < s := by linarith
  have a5 : s < v := by linarith
  have a6 : v < S₀ := by linarith
  have mem : ∀ {y}, p' ≤ y → y ≤ S₀ → y ∈ Icc p' S₀ := fun h h' => ⟨h, h'⟩
  have hrp : a.pos r ∈ ({a.pos p₁}ᶜ : Set ℂ) := fun h =>
    a2.ne' (ia (mem (by linarith) (by linarith)) (mem a1.le (by linarith)) h)
  -- the second helper
  obtain ⟨j, s₁, hs₁, σ, tr, ho, early, fb, disj⟩ := ha' r u v (by linarith) (by linarith) a3 (by linarith)
    (fresh_sub fa (by linarith) (by linarith) a6.le) _ (isOpen_compl_singleton.mem_nhds hrp)
  set b := c' j with hb
  have pb : IsPath b := W.path' j
  have hs₁s : s₁ < s := hs₁.2.trans a4
  have hs₁v : s₁ < v := hs₁s.trans a5
  have m0 : s₁ ∈ Icc s₁ v := ⟨le_rfl, hs₁v.le⟩
  have ms : s ∈ Icc s₁ v := ⟨hs₁s.le, a5.le⟩
  have mv : v ∈ Icc s₁ v := ⟨hs₁v.le, le_rfl⟩
  have tm := tr.mono
  have fb1 : b.fresh (σ s₁) := fb.2.2 _ ⟨le_rfl, fb.1.le⟩
  obtain ⟨q', Q₀, l1, l2, l3, l4, fb'⟩ := exists_freshInterval pb fb1 (show σ s₁ - 1 < σ s₁ by linarith) fb.1
  -- the fresh interval of `b` around the join
  have hbI : Icc q' (σ v) ⊆ b.I := pb.ord.out (fb'.2.1 ⟨le_rfl, fb'.1.le⟩) (fb.2.1 ⟨fb.1.le, le_rfl⟩)
  have fbb : b.freshInterval q' (σ v) := ⟨l2.trans fb.1, hbI, fun y hy => by
    rcases le_total y (σ s₁) with h | h
    · exact fb'.2.2 y ⟨hy.1, h.trans l3.le⟩
    · exact fb.2.2 y ⟨h, hy.2⟩⟩
  have ib := injOn_fresh fbb
  have cb : ContinuousOn b.pos (Icc q' (σ v)) := pb.contIcc (hbI ⟨le_rfl, fbb.1.le⟩) (hbI ⟨fbb.1.le, le_rfl⟩)
  set q₁ := (q' + σ s₁) / 2 with hq₁
  have b1 : q' < q₁ := by linarith
  have b2 : q₁ < σ s₁ := by linarith
  have b3 : σ s₁ < σ s := tm m0 ms hs₁s
  have b4 : σ s < σ v := tm ms mv a5
  have hq₁a : ∀ y ∈ a.I, y ≤ v → a.pos y ≠ b.pos q₁ := fun y hy hyv he =>
    disjoint_left.1 disj ⟨q₁, ⟨hbI ⟨b1.le, (b2.trans (b3.trans b4)).le⟩, b2⟩, rfl⟩ (he ▸ mem_earlier hy hyv)
  have hp₁b : ∀ y ∈ b.I, y ≤ σ v → b.pos y ≠ a.pos p₁ := fun y hy hyv he => by
    rcases le_total y (σ s₁) with h | h
    · exact early (mem_earlier hy h) he
    · obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hs₁v.le tr.cont ⟨h, hyv⟩
      rw [tr.pos w hw] at he
      have := ia (mem (by linarith [hs₁.1, hw.1]) (by linarith [hw.2])) (mem a1.le (by linarith)) he
      linarith [hs₁.1, hw.1]
  -- the core
  set S₂ := (s + v) / 2 with hS₂
  have c1 : s < S₂ := by linarith
  have c2 : S₂ < v := by linarith
  have mS : S₂ ∈ Icc s₁ v := ⟨by linarith, c2.le⟩
  have kb : IsClosed (b.pos '' Icc q₁ (σ v)) := (isCompact_Icc.image_of_continuousOn
    (cb.mono (Icc_subset_Icc b1.le le_rfl))).isClosed
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 ((Path.contAt pa (fa.2.1 (mem a1.le (by linarith)))).eventually
    (kb.isOpen_compl.mem_nhds fun ⟨y, hy, h⟩ => hp₁b y (hbI ⟨b1.le.trans hy.1, hy.2⟩) hy.2 h))
  set p₂ := min r (p₁ + η / 2) with hp₂
  have g1 : p₁ < p₂ := lt_min a2 (by linarith)
  have g2 : p₂ < s := (min_le_left _ _).trans_lt (by linarith)
  have g2' : p₂ ≤ r := min_le_left _ _
  have g3 : ∀ y ∈ Icc p₁ p₂, a.pos y ∉ b.pos '' Icc q₁ (σ v) := fun y hy => hηa (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2.trans (min_le_right r (p₁ + η / 2))])
  have hKsub : Icc p₂ S₂ ⊆ Icc p' S₀ := Icc_subset_Icc (a1.trans g1).le (by linarith)
  have hK : IsCompact (a.pos '' Icc p₂ S₂) := isCompact_Icc.image_of_continuousOn (ca.mono hKsub)
  have hKc : IsPreconnected (a.pos '' Icc p₂ S₂)ᶜ := compl_arc (a1.trans g1) (g2.trans c1).le (by linarith) ca ia
  obtain ⟨D, hD, hKD, hDU⟩ := exists_region (U := (B \ {a.pos p₁}) \ {b.pos q₁}) hK hKc
    ((hB.sdiff isClosed_singleton).sdiff isClosed_singleton) (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨⟨haB y (hKsub hy), fun h => ?_⟩, hq₁a y (fa.2.1 (hKsub hy)) (hy.2.trans c2.le)⟩
      exact absurd (ia (hKsub hy) (mem a1.le (by linarith)) h) (ne_of_gt (g1.trans_le hy.1)))
    (hBb.subset (sdiff_subset.trans sdiff_subset))
  have hDo := regions_open hD
  have hsD : a.pos s ∈ D := hKD ⟨s, ⟨g2.le, c1.le⟩, rfl⟩
  have hst : a.pos s = b.pos (σ s) := (tr.pos s ms).symm
  have hp₁D : a.pos p₁ ∉ D := fun h => (hDU h).1.2 rfl
  have hq₁D : b.pos q₁ ∉ D := fun h => (hDU h).2 rfl
  obtain ⟨p₃, hp₃, n1, n2⟩ := exists_last_entry hDo (show p₁ ≤ s by linarith)
    (ca.mono (Icc_subset_Icc a1.le k3.le)) hp₁D hsD
  obtain ⟨q₃, hq₃, n3, n4⟩ := exists_last_entry hDo (b2.trans b3).le
    (cb.mono (Icc_subset_Icc b1.le b4.le)) hq₁D (hst ▸ hsD)
  have hp₃₂ : p₃ < p₂ := by
    by_contra! hh
    exact n1 (hKD ⟨p₃, ⟨hh, (hp₃.2.trans c1).le⟩, rfl⟩)
  have d1 : σ s < σ S₂ := tm ms mS c1
  have d2 : σ S₂ < σ v := tm mS mv c2
  obtain ⟨i, j', N, N', p, S, q, V, σ₁, τ, w1, w2, w3, w4, w5⟩ := build_cut W ha
    (W.help' j (q' - 1) (σ v)) hxp.le (show S₂ < x' by linarith) (show q' - 1 ≤ q' by linarith) d2 pa pb hD
    (hDU.trans (sdiff_subset.trans sdiff_subset)) (a1.trans_le hp₃.1) hp₃.2 c1
    (b1.trans_le hq₃.1) hq₃.2 d1
    (fresh_sub fa le_rfl (k2.trans c1) (by linarith)) (fresh_sub fbb le_rfl (l2.trans (b3.trans d1)) d2.le)
    n1 (by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y s with hh | hh
      · exact n2 y ⟨hy.1, hh⟩
      · exact hKD ⟨y, ⟨g2.le.trans hh, hy.2⟩, rfl⟩) n3 (by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y (σ s) with hh | hh
      · exact n4 y ⟨hy.1, hh⟩
      · obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc c1.le (tr.cont.mono (Icc_subset_Icc hs₁s.le c2.le)) ⟨hh, hy.2⟩
        rw [tr.pos w ⟨hs₁s.le.trans hw.1, hw.2.trans c2.le⟩]
        exact hKD ⟨w, ⟨g2.le.trans hw.1, hw.2⟩, rfl⟩)
    (fun he => g3 p₃ ⟨hp₃.1, hp₃₂.le⟩ ⟨q₃, ⟨hq₃.1, (hq₃.2.trans b4).le⟩, he.symm⟩) hst
  exact ⟨i, j', N, p₃, p, S, _, _, σ₁, w5.tail, w5.hs, w5.cut⟩

end IGBlueprint.Lib.N66_1Fin
