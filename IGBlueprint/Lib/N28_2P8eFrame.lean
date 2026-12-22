import IGBlueprint.Lib.N28_2P8eCuts
import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.Lib.N27_3K7GCut
import IGBlueprint.Lib.N27_5FinRegion
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 28.2, piece P8e: the frame near a contact

`exists_frame`: rational cut times of the representative and of the helper near a contact, and a small region, such that
the two passages form a frame in which the first contact after the cuts is described.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine Track)

namespace IGBlueprint.Lib.N28_2P8e

/-- The past up to a later time is the earlier past and an arc. -/
theorem earlier_split {c : Passage} (pc : IsPath c) {q q' : ℝ} (hq : q ∈ c.I) (hq' : q' ∈ c.I) :
    c.earlier q' ⊆ c.earlier q ∪ c.pos '' Icc q q' := by
  have hK : IsClosed (c.pos '' Icc q q') := (isCompact_Icc.image_of_continuousOn (pc.contIcc hq hq')).isClosed
  refine closure_minimal ?_ (N28_2Fin.isClosed_earlier.union hK)
  rintro _ ⟨r, ⟨hr, hrq⟩, rfl⟩
  rcases le_total r q with h | h
  · exact Or.inl (subset_closure ⟨r, ⟨hr, h⟩, rfl⟩)
  · exact Or.inr ⟨r, ⟨h, hrq⟩, rfl⟩

/-- Arcs in two clocks. -/
theorem arc_clock {a c : Passage} {l r : ℝ} {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc l r)) (hm : StrictMonoOn σ (Icc l r))
    (hp : ∀ x ∈ Icc l r, c.pos (σ x) = a.pos x) {α β : ℝ} (hα : l ≤ α) (hαβ : α ≤ β) (hβ : β ≤ r) :
    c.pos '' Icc (σ α) (σ β) = a.pos '' Icc α β := by
  have hs : Icc α β ⊆ Icc l r := Icc_subset_Icc hα hβ
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hαβ (hσ.mono hs) hw
    exact ⟨x, hx, (hp x (hs hx)).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, ⟨hm.monotoneOn (hs ⟨le_rfl, hαβ⟩) (hs hx) hx.1, hm.monotoneOn (hs hx) (hs ⟨hαβ, le_rfl⟩) hx.2⟩,
      hp x (hs hx)⟩

/-- Cut times can be chosen with a rational value of the clock. -/
theorem exists_rat_clock {l r : ℝ} {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc l r)) (hm : StrictMonoOn σ (Icc l r)) {α β : ℝ}
    (hα : l ≤ α) (hαβ : α < β) (hβ : β ≤ r) : ∃ x ∈ Ioo α β, ∃ q : ℚ, σ x = q := by
  obtain ⟨q, hq⟩ := exists_rat_btwn (hm ⟨hα, hαβ.le.trans hβ⟩ ⟨hα.trans hαβ.le, hβ⟩ hαβ)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hαβ.le (hσ.mono (Icc_subset_Icc hα hβ)) hq
  exact ⟨x, hx, q, he⟩

/-- **The frame of the cuts.** -/
theorem frame_of_cut {a c₀ c : Passage} (p₀ : IsPath c₀) (pc : IsPath c) {s y y₀ y₁ : ℝ} {σ : ℝ → ℝ} (he : a.pos s = a.pos y)
    (hF : Follows a c₀ y₀ y₁ σ) {z₀ z₁ : ℂ} (h₀ : Seeded c₀ z₀) (h₁ : Seeded c z₁)
    {r₀ v : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc r₀ s))
    (hωm : StrictMonoOn ω (Icc r₀ s)) (hωp : ∀ r ∈ Icc r₀ s, c.pos (ω r) = a.pos r) (hωs : ω s = v) {d : ℝ}
    (hdI : Icc (v - d) (v + d) ⊆ c.I) (hdi : InjOn c.pos (Icc (v - d) (v + d))) {D₀ W : Set ℂ} (hW : W ∈ 𝓝 (a.pos s))
    (hWD : W ⊆ D₀) (n₀ : z₀ ∉ D₀) (n₁ : z₁ ∉ D₀) {y₂ r₂ r' s' y₀' y₁' : ℝ} (hy₂ : y₀ ≤ y₂) (hr₂ : r₀ ≤ r₂)
    (hrd : v - d ≤ ω r₂) (hW₀ : Disjoint W (c₀.earlier (σ y₂))) (hW₁ : Disjoint W (c.earlier (ω r₂)))
    (h1 : y₂ < y₀') (h2 : y₀' < y) (h3 : y < y₁') (h4 : y₁' ≤ y₁) (h5 : r₂ < r') (h6 : r' < s)
    (hYW : a.pos '' Icc y₀' y₁' ⊆ W) (hRW : a.pos '' Icc r' s ⊆ W) (hcut : Cut a s y₂ r₂ r' s' y₀' y₁') :
    ∃ q₁ : ℚ, v < q₁ ∧ Frm D₀ c₀ c (σ y₀') (σ y₁') (ω r') q₁ := by
  have hi := N28_2Fin.injOn_fresh hF.fresh
  have hy₂I : y₂ ∈ Icc y₀ y₁ := ⟨hy₂, by linarith⟩
  have hy₀I : y₀' ∈ Icc y₀ y₁ := ⟨by linarith, by linarith⟩
  have hyI : y ∈ Icc y₀ y₁ := ⟨by linarith, by linarith⟩
  have hy₁I : y₁' ∈ Icc y₀ y₁ := ⟨by linarith, h4⟩
  have hr₂I : r₂ ∈ Icc r₀ s := ⟨hr₂, (h5.trans h6).le⟩
  have hr'I : r' ∈ Icc r₀ s := ⟨hr₂.trans h5.le, h6.le⟩
  have hsI : s ∈ Icc r₀ s := ⟨hr'I.1.trans h6.le, le_rfl⟩
  have l1 : σ y₂ < σ y₀' := hF.mono hy₂I hy₀I h1
  have l2 : σ y₀' < σ y := hF.mono hy₀I hyI h2
  have l3 : σ y < σ y₁' := hF.mono hyI hy₁I h3
  have l4 : ω r₂ < ω r' := hωm hr₂I hr'I h5
  have l5 : ω r' < v := hωs ▸ hωm hr'I hsI h6
  have hle : ∀ x ∈ Icc y₀ y₁, σ x ∈ Icc (σ y₀) (σ y₁) := fun x hx =>
    ⟨hF.mono.monotoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1, hF.mono.monotoneOn hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2⟩
  have hσI : ∀ x ∈ Icc y₀ y₁, σ x ∈ c₀.I := fun x hx => hF.fresh.2.1 (hle x hx)
  have hvI : v ∈ c.I := hdI ⟨by linarith, by linarith⟩
  have hr₂c : ω r₂ ∈ c.I := hdI ⟨hrd, by linarith⟩
  have e1 := arc_clock hF.cont hF.mono hF.pos (hy₂.trans h1.le) (h2.trans h3).le h4
  have e2 := arc_clock hF.cont hF.mono hF.pos hy₂ h1.le hy₀I.2
  have e3 := arc_clock hω hωm hωp hr₂ h5.le h6.le
  have e4 := arc_clock hω hωm hωp hr'I.1 h6.le le_rfl
  rw [hωs] at e4
  have hx : a.pos y = c.pos v := by rw [← he, ← hωs, hωp s hsI]
  have s0 : c₀.earlier (σ y₀') ⊆ c₀.earlier (σ y₂) ∪ a.pos '' Icc y₂ y₀' :=
    (earlier_split p₀ (hσI _ hy₂I) (hσI _ hy₀I)).trans (by rw [e2])
  have s1 : c.earlier (ω r') ⊆ c.earlier (ω r₂) ∪ c.pos '' Icc (ω r₂) (ω r') :=
    earlier_split pc hr₂c (hdI ⟨by linarith, by linarith⟩)
  -- the last cut time of the helper
  have hcv : ContinuousAt c.pos v := N28_2Fin.localArc_cont (pc.arc v hvI)
  have hKc : IsClosed (a.pos '' Icc y₂ y₀') := by
    rw [← e2]
    exact (isCompact_Icc.image_of_continuousOn (p₀.contIcc (hσI _ hy₂I) (hσI _ hy₀I))).isClosed
  have hKx : c.pos v ∉ a.pos '' Icc y₂ y₀' := by
    rw [← hx, ← e2, ← hF.pos y hyI]
    rintro ⟨w, hw, hwe⟩
    have h7 : w = σ y := hi ⟨(hle _ hy₂I).1.trans hw.1, hw.2.trans (hle _ hy₀I).2⟩ (hle _ hyI) hwe
    exact absurd (h7 ▸ hw.2) (not_le.2 l2)
  have hWv : W ∈ 𝓝 (c.pos v) := by rw [← hx, ← he]; exact hW
  obtain ⟨m, hm, hmv⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem (hcv.preimage_mem_nhds hWv) (hcv.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hKx))) ⟨v + d, by linarith⟩
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show v < min m (v + d) from lt_min hm (by linarith))
  have hq₁m : (q₁ : ℝ) < m := hq₁'.trans_le (min_le_left _ _)
  have hq₁d : (q₁ : ℝ) < v + d := hq₁'.trans_le (min_le_right _ _)
  have hq₁I : (q₁ : ℝ) ∈ c.I := hdI ⟨by linarith, hq₁d.le⟩
  have harc : ∀ w ∈ Icc (ω r') q₁, c.pos w ∈ W ∧ c.pos w ∉ a.pos '' Icc y₂ y₀' := fun w hw => by
    rcases le_total w v with h | h
    · have h7 : c.pos w ∈ a.pos '' Icc r' s := by rw [← e4]; exact ⟨w, ⟨hw.1, h⟩, rfl⟩
      exact ⟨hRW h7, disjoint_left.1 hcut.after h7⟩
    · exact hmv ⟨h, hw.2.trans_lt hq₁m⟩
  refine ⟨q₁, hq₁, l2.trans l3, l5.trans hq₁, hσI _ hy₁I, hq₁I, hi.mono (Icc_subset_Icc (hle _ hy₀I).1 (hle _ hy₁I).2),
    hdi.mono (Icc_subset_Icc (by linarith) hq₁d.le), ?_, ?_, ?_, ?_, ?_, ?_, ⟨z₀, h₀ _ (hσI _ hy₀I), n₀⟩,
    ⟨z₁, h₁ _ (hdI ⟨by linarith, by linarith⟩), n₁⟩, σ y, ⟨l2, l3⟩, v, ⟨l5, hq₁⟩, ?_⟩
  · rw [e1]; exact hYW.trans hWD
  · rintro _ ⟨w, hw, rfl⟩
    exact hWD (harc w hw).1
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h7
    rcases s0 h7 with h8 | h8
    · refine disjoint_left.1 hW₀ (hYW ?_) h8
      rw [← e1]; exact ⟨w, ⟨hw.1.le, hw.2⟩, rfl⟩
    · rw [← e2] at h8
      obtain ⟨w', hw', h9⟩ := h8
      have h10 : w' = w := hi ⟨(hle _ hy₂I).1.trans hw'.1, hw'.2.trans (hle _ hy₀I).2⟩
        ⟨(hle _ hy₀I).1.trans hw.1.le, hw.2.trans (hle _ hy₁I).2⟩ h9
      exact absurd (h10 ▸ hw'.2) (not_le.2 hw.1)
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h7
    rcases s1 h7 with h8 | ⟨w', hw', h9⟩
    · exact disjoint_left.1 hW₁ (harc w ⟨hw.1.le, hw.2⟩).1 h8
    · have h10 : w' = w := hdi ⟨hrd.trans hw'.1, by linarith [hw'.2]⟩ ⟨by linarith [hw.1], by linarith [hw.2]⟩ h9
      exact absurd (h10 ▸ hw'.2) (not_le.2 hw.1)
  · rw [disjoint_left]
    intro x hx1 h7
    rw [e1] at hx1
    rcases s1 h7 with h8 | h8
    · exact disjoint_left.1 hW₁ (hYW hx1) h8
    · rw [e3] at h8
      exact disjoint_left.1 hcut.before hx1 h8
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h7
    rcases s0 h7 with h8 | h8
    · exact disjoint_left.1 hW₀ (harc w hw).1 h8
    · exact (harc w hw).2 h8
  · rw [hF.pos y hyI, hx]

end IGBlueprint.Lib.N28_2P8e

namespace IGBlueprint.Lib.N28_2P8

open IGBlueprint.Lib.N28_2P8e in
/-- **Cuts and frame near a contact.** -/
theorem exists_frame {a c₀ c : Passage} (pa : IsPath a) (p₀ : IsPath c₀) (pc : IsPath c) {V : Window} {u t S s y : ℝ}
    (hC : Contact a u t S s y) (hV : a.pos s ∈ points V) {y₀ y₁ : ℝ} {σ : ℝ → ℝ} (hy : y ∈ Ioo y₀ y₁)
    (hF : Follows a c₀ y₀ y₁ σ) {z₀ z₁ : ℂ} (h₀ : Seeded c₀ z₀) (h₁ : Seeded c z₁) (n₀ : z₀ ≠ a.pos s) (n₁ : z₁ ≠ a.pos s)
    {r₀ v : ℝ} {ω : ℝ → ℝ} (hr₀ : r₀ < s) (hrI : Icc r₀ s ⊆ a.I) (hω : ContinuousOn ω (Icc r₀ s))
    (hωm : StrictMonoOn ω (Icc r₀ s)) (hωp : ∀ r ∈ Icc r₀ s, c.pos (ω r) = a.pos r) (hωs : ω s = v) (hv : c.fresh v) :
    ∃ D₀ ∈ regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points V ∧ ∃ p₀ p₁ q₀ q₁ : ℚ, Frm D₀ c₀ c p₀ p₁ q₀ q₁ ∧
      ∃ y₀' ∈ Ioo y₀ y, ∃ y₁' ∈ Ioo y y₁, ∃ r₀' ∈ Ioo r₀ s, σ y₀' = p₀ ∧ σ y₁' = p₁ ∧ ω r₀' = q₀ ∧ v < q₁ ∧ y₁' < r₀' ∧
        (t < s → t < r₀') ∧ c₀.pos p₁ ∉ c.pos '' Icc q₀ v ∧
        ∃ s' ∈ Ioc r₀' s, ∃ y' ∈ Ioo y₀' y₁', y' ∈ Ico u t ∧ a.pos s' = a.pos y' ∧
          (∀ r ∈ Ioo r₀' s', a.pos r ∉ a.pos '' Icc y₀' y₁') ∧
          ((∃ r < s, ∀ w ∈ Ioo r s, a.pos w ∉ a.pos '' Icc u t) → s' = s) ∧ (s = t → s' = s) := by
  have hyI : y ∈ Icc y₀ y₁ := ⟨hy.1.le, hy.2.le⟩
  have hsI : s ∈ Icc r₀ s := ⟨hr₀.le, le_rfl⟩
  have hinj : InjOn a.pos (Icc y₀ y₁) := fun x hx x' hx' h => by
    rw [← hF.pos x hx, ← hF.pos x' hx'] at h
    refine hF.mono.injOn hx hx' (N28_2Fin.injOn_fresh hF.fresh ?_ ?_ h)
    · exact ⟨hF.mono.monotoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1, hF.mono.monotoneOn hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2⟩
    · exact ⟨hF.mono.monotoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx' hx'.1,
        hF.mono.monotoneOn hx' ⟨hx.1.trans hx.2, le_rfl⟩ hx'.2⟩
  have hvx : c.pos v = a.pos s := by rw [← hωs, hωp s hsI]
  -- the helper is simple around `v`; start late
  obtain ⟨d, hd, hdI, -, hdi, -⟩ := hv.1
  obtain ⟨r₁, hr₁, hr₁d⟩ : ∃ r₁ ∈ Ioo r₀ s, v - d < ω r₁ := by
    have h1 : ∀ᶠ r in 𝓝[<] s, v - d < ω r := by
      have h2 : ContinuousWithinAt ω (Ioo r₀ s) s := (hω s hsI).mono Ioo_subset_Icc_self
      have h3 := h2.tendsto.eventually_const_lt (show v - d < ω s by rw [hωs]; linarith)
      rwa [nhdsWithin_Ioo_eq_nhdsLT hr₀] at h3
    obtain ⟨r, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hr₀)).exists
    exact ⟨r, h3, h2⟩
  obtain ⟨y₂, hy₂, r₂, hr₂, hcuts⟩ := exists_cuts pa hC hy hF.sub hinj hr₁.2 ((Icc_subset_Icc_left hr₁.1.le).trans hrI)
  have hy₂I : y₂ ∈ Icc y₀ y₁ := ⟨hy₂.1.le, (hy₂.2.trans hy.2).le⟩
  have hr₂I : r₂ ∈ Icc r₀ s := ⟨(hr₁.1.trans hr₂.1).le, hr₂.2.le⟩
  -- the small region
  have hx0 : a.pos s ∉ c₀.earlier (σ y₂) := by
    rw [hC.eq, ← hF.pos y hyI]
    refine IGBlueprint.Lib.N27_3K7G.fresh_off_earlier (hF.fresh.2.2 _ ?_) (hF.mono hy₂I hyI hy₂.2)
    exact ⟨hF.mono.monotoneOn ⟨le_rfl, (hy.1.trans hy.2).le⟩ hyI hy.1.le,
      hF.mono.monotoneOn hyI ⟨(hy.1.trans hy.2).le, le_rfl⟩ hy.2.le⟩
  have hx1 : a.pos s ∉ c.earlier (ω r₂) := by
    rw [← hvx]
    exact IGBlueprint.Lib.N27_3K7G.fresh_off_earlier hv (hωs ▸ hωm hr₂I hsI hr₂.2)
  have hE : points V ∩ ((c₀.earlier (σ y₂))ᶜ ∩ ((c.earlier (ω r₂))ᶜ ∩ {z₀, z₁}ᶜ)) ∈ 𝓝 (a.pos s) := by
    refine inter_mem (V.isOpen.mem_nhds hV) (inter_mem (N28_2Fin.isClosed_earlier.isOpen_compl.mem_nhds hx0)
      (inter_mem (N28_2Fin.isClosed_earlier.isOpen_compl.mem_nhds hx1) ?_))
    refine (Set.toFinite {z₀, z₁}).isClosed.isOpen_compl.mem_nhds ?_
    rintro (h | h)
    · exact n₀ h.symm
    · exact n₁ (mem_singleton_iff.1 h).symm
  obtain ⟨ρ, hρ, hρE⟩ := nhds_basis_closedBall.mem_iff.1 hE
  obtain ⟨D₀, hD₀, hD₁, hD₂⟩ := N27_5Fin.exists_region (isCompact_closedBall (a.pos s) (ρ / 2))
    (N74_1Cross.isPreconnected_compl_closedBall _ (by positivity)) (isOpen_ball (x := a.pos s) (ε := ρ))
    (closedBall_subset_ball (by linarith)) isBounded_ball
  have hDE := hD₂.trans (ball_subset_closedBall.trans hρE)
  have hDc : closure D₀ ⊆ points V := fun z hz =>
    (hρE (closure_minimal (hD₂.trans ball_subset_closedBall) isClosed_closedBall hz)).1
  have hW : ball (a.pos s) (ρ / 2) ∈ 𝓝 (a.pos s) := ball_mem_nhds _ (by positivity)
  have hWD : ball (a.pos s) (ρ / 2) ⊆ D₀ := ball_subset_closedBall.trans hD₁
  -- how near the cuts have to be
  have hca : ∀ r ∈ a.I, ContinuousAt a.pos r := fun r hr => N28_2Fin.localArc_cont (pa.arc r hr)
  obtain ⟨ε₁, hε₁, hs1⟩ := Metric.mem_nhds_iff.1 ((hca s (hrI hsI)).preimage_mem_nhds hW)
  obtain ⟨ε₂, hε₂, hs2⟩ := Metric.mem_nhds_iff.1 ((hca y (hF.sub hyI)).preimage_mem_nhds (hC.eq ▸ hW))
  set ε := min (min ε₁ ε₂) (y - y₂) with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (by linarith [hy₂.2])
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ y - y₂ := min_le_right _ _
  obtain ⟨α, β, hαβ, hsub, hcut⟩ := hcuts ε hε
  obtain ⟨hα, hβ⟩ := (Ioo_subset_Ioo_iff hαβ).1 hsub
  obtain ⟨r', hr', q₀, hq₀⟩ := exists_rat_clock hω hωm (hr₂I.1.trans ((le_max_left _ _).trans hα)) hαβ hβ
  have hr₂r : r₂ < r' := ((le_max_left _ _).trans hα).trans_lt hr'.1
  have hr'ε : s - ε < r' := ((le_max_right _ _).trans hα).trans_lt hr'.1
  have hr's : r' < s := hr'.2.trans_le hβ
  obtain ⟨htr, s', hs', y', hy', hy'u, hsy, hgap, hst, Y, hY, Z, hZ, hZr, hcc⟩ := hcut r' hr'
  obtain ⟨y₀', hy₀', p₀', hp₀⟩ := exists_rat_clock hF.cont hF.mono (α := max (max Y y₂) (y - ε)) (β := y')
    (hy₂.1.le.trans ((le_max_right _ _).trans (le_max_left _ _))) (max_lt (max_lt hY (by linarith [hy'.1])) hy'.1)
    (hy'.2.trans hy.2.le)
  obtain ⟨y₁', hy₁', p₁', hp₁⟩ := exists_rat_clock hF.cont hF.mono (α := y) (β := min Z (min y₁ (y + ε)))
    hy.1.le (lt_min hZ (lt_min hy.2 (by linarith))) ((min_le_right _ _).trans (min_le_left _ _))
  have m1 : Y < y₀' := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hy₀'.1
  have m2 : y₂ < y₀' := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hy₀'.1
  have m3 : y - ε < y₀' := (le_max_right _ _).trans_lt hy₀'.1
  have m4 : y₁' < Z := hy₁'.2.trans_le (min_le_left _ _)
  have m5 : y₁' < y₁ := hy₁'.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have m6 : y₁' < y + ε := hy₁'.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have m7 : y₀' < y := hy₀'.2.trans_le hy'.2
  have hc := hcc y₀' ⟨m1, hy₀'.2⟩ m2 y₁' ⟨hy₁'.1, m4⟩
  have hYW : a.pos '' Icc y₀' y₁' ⊆ ball (a.pos s) (ρ / 2) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hC.eq]
    refine hs2 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have hRW : a.pos '' Icc r' s ⊆ ball (a.pos s) (ρ / 2) := by
    rintro _ ⟨w, hw, rfl⟩
    refine hs1 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have hWE := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : ρ / 2 ≤ ρ))).trans hρE
  obtain ⟨q₁, hq₁, hFrm⟩ := frame_of_cut p₀ pc hC.eq hF h₀ h₁ hω hωm hωp hωs hdI hdi hW hWD
    (fun h => (hDE h).2.2.2 (Or.inl rfl)) (fun h => (hDE h).2.2.2 (Or.inr rfl)) hy₂.1.le hr₂I.1
    (hr₁d.le.trans (hωm.monotoneOn ⟨hr₁.1.le, hr₁.2.le⟩ hr₂I hr₂.1.le))
    (disjoint_left.2 fun z hz => (hWE hz).2.1) (disjoint_left.2 fun z hz => (hWE hz).2.2.1) m2 m7 hy₁'.1 m5.le hr₂r hr's
    hYW hRW hc
  rw [hp₀, hp₁, hq₀] at hFrm
  refine ⟨D₀, hD₀, isBounded_ball.subset hD₂, hDc, p₀', p₁', q₀, q₁, hFrm, y₀', ⟨hy₂.1.trans m2, m7⟩, y₁', ⟨hy₁'.1, m5⟩,
    r', ⟨(hr₁.1.trans hr₂.1).trans hr₂r, hr's⟩, hp₀, hp₁, hq₀, hq₁, m4.trans_le hZr, htr, ?_, s', hs', y',
    ⟨hy₀'.2, hy'.2.trans_lt hy₁'.1⟩, hy'u, hsy, hc.first, hgap, hst⟩
  rw [← hp₁, ← hq₀, ← hωs, arc_clock hω hωm hωp (hr₂I.1.trans hr₂r.le) hr's.le le_rfl,
    hF.pos y₁' ⟨(hy.1.trans hy₁'.1).le, m5.le⟩]
  exact hc.tip

end IGBlueprint.Lib.N28_2P8
