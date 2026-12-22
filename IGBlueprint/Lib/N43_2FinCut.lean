import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N28_2P5Loop
import IGBlueprint.Lib.N5_4FinArc

/-!
# Node 43.2: the crosscut made of two boundary arcs and a segment

`exists_cut`: initial pieces of two boundary arcs with different feet, joined by a piece of a segment, form a simple
crosscut of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2P5 (seg seg_mem seg_surj seg_zero seg_one seg_inj arcFrom_seg)
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc)

/-- Two arcs which meet only at the common end form an arc. -/
theorem glue {a b : ℝ → ℂ} {P Q R : ℂ} (ha : IsArcFrom a P Q) (hb : IsArcFrom b Q R)
    (h : arc a ∩ arc b ⊆ {Q}) : ∃ c, IsArcFrom c P R ∧ arc c = arc a ∪ arc b := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  let c : ℝ → ℂ := fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)
  have hl : ∀ t : ℝ, t ≤ 1 / 2 → c t = a (2 * t) := fun t ht => ite_eq_left ht
  have hr : ∀ t : ℝ, 1 / 2 ≤ t → c t = b (2 * t - 1) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hl _ le_rfl]; norm_num [a4, b3]
    · exact ite_eq_right (not_le.2 ht)
  have ml : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have mr : ∀ {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) 1 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have key : ∀ p ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ Icc (1 / 2 : ℝ) 1, c p = c q → p = q := by
    intro p hp q hq he
    rw [hl p hp.2, hr q hq.1] at he
    have h1 : a (2 * p) = Q := h ⟨⟨_, ml hp, rfl⟩, ⟨_, mr hq, he.symm⟩⟩
    have h2 := a2 (ml hp) ⟨zero_le_one, le_rfl⟩ (h1.trans a4.symm)
    have h3 := b2 (mr hq) ⟨le_rfl, zero_le_one⟩ (he.symm.trans (h1.trans b3.symm))
    linarith
  refine ⟨c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (a1.comp (by fun_prop) fun t ht => ml ht).congr fun t ht => hl t ht.2
    · exact (b1.comp (by fun_prop) fun t ht => mr ht).congr fun t ht => hr t ht.1
  · intro p hp q hq he
    rw [hU] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hl p hp.2, hl q hq.2] at he
      have := a2 (ml hp) (ml hq) he; linarith
    · exact key p hp q hq he
    · exact (key q hq p hp he.symm).symm
    · rw [hr p hp.1, hr q hq.1] at he
      have := b2 (mr hp) (mr hq) he; linarith
  · rw [hl 0 (by norm_num), mul_zero, a3]
  · rw [hr 1 (by norm_num)]; norm_num [b4]
  · have e : arc c = c '' Icc 0 (1 / 2) ∪ c '' Icc (1 / 2) 1 := by unfold arc; rw [hU, image_union]
    rw [e]
    congr 1
    · ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, ml ht, (hl t ht.2).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
          rw [hl _ (by linarith [ht.2])]; congr 1; ring⟩
    · ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, mr ht, (hr t ht.1).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
          rw [hr _ (by linarith [ht.1])]; congr 1; ring⟩

theorem arc_seg {f : ℝ → ℂ} {v w : ℝ} (hvw : v ≠ w) : arc (f ∘ seg v w) = f '' uIcc v w := by
  unfold arc
  rw [image_comp]
  congr 1
  ext s
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ seg_mem hx, fun h => seg_surj hvw h⟩

variable {β₁ β₂ : ℝ → ℂ} {x₁ x₂ : ℝ}

/-- **The crosscut.** `K` is the middle piece. -/
theorem exists_cut (h1 : Foot β₁ x₁) (h2 : Foot β₂ x₂) (hx : x₁ ≠ x₂) :
    ∃ (c : ℝ → ℂ) (s₁ s₂ : ℝ) (K : Set ℂ), s₁ ∈ Ioc (0 : ℝ) 1 ∧ s₂ ∈ Ioc (0 : ℝ) 1 ∧ IsCompact K ∧ K ⊆ H ∧
      β₁ s₁ ∈ K ∧ β₂ s₂ ∈ K ∧ IsArcFrom c x₁ x₂ ∧ arc c = β₁ '' Icc 0 s₁ ∪ K ∪ β₂ '' Icc 0 s₂ ∧
      Disjoint (β₁ '' Icc 0 s₁) (β₂ '' Icc 0 s₂) := by
  -- short disjoint pieces
  obtain ⟨ε, hε, hdis⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, Disjoint (β₁ '' Icc 0 ε) (β₂ '' Icc 0 ε) := by
    have hne : (x₁ : ℂ) ≠ x₂ := fun h => hx (Complex.ofReal_injective h)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
    have hn : ∀ {β : ℝ → ℂ} {x : ℝ} {U : Set ℂ}, Foot β x → IsOpen U → (x : ℂ) ∈ U →
        ∃ d > 0, ∀ s ∈ Icc (0 : ℝ) 1, s < d → β s ∈ U := by
      intro β x U hβ hU hx
      have h3 := hβ.cont 0 ⟨le_rfl, zero_le_one⟩
      have h4 : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), β s ∈ U := h3.eventually (hU.mem_nhds (by rwa [hβ.start]))
      obtain ⟨d, hd, h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
      exact ⟨d, hd, fun s hs hsd => h5 ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hsd, hs⟩⟩
    obtain ⟨d, hd, h3⟩ := hn h1 hU hxU
    obtain ⟨d', hd', h4⟩ := hn h2 hV hxV
    have hm : 0 < min (min d d') 1 := lt_min (lt_min hd hd') one_pos
    have m1 : min (min d d') 1 ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min d d') 1 ≤ d' := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨min (min d d') 1 / 2, ⟨by linarith, by linarith [min_le_right (min d d') 1]⟩, ?_⟩
    refine hUV.mono ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact h3 s ⟨hs.1, by linarith [hs.2, min_le_right (min d d') 1]⟩ (by linarith [hs.2])
    · rintro _ ⟨s, hs, rfl⟩
      exact h4 s ⟨hs.1, by linarith [hs.2, min_le_right (min d d') 1]⟩ (by linarith [hs.2])
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hε.2
  have k1 : IsCompact (β₁ '' Icc 0 ε) := isCompact_Icc.image_of_continuousOn (h1.cont.mono hsub)
  have k2 : IsCompact (β₂ '' Icc 0 ε) := isCompact_Icc.image_of_continuousOn (h2.cont.mono hsub)
  have e0 : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  -- the segment
  let L : ℝ → ℂ := fun r => β₁ ε + r * (β₂ ε - β₁ ε)
  have hLc : Continuous L := by fun_prop
  have hne : β₂ ε - β₁ ε ≠ 0 := sub_ne_zero.2 fun h =>
    disjoint_left.1 hdis ⟨ε, e0, rfl⟩ (h ▸ ⟨ε, e0, rfl⟩)
  have hLi : Function.Injective L := fun p q h => by
    have h3 := mul_right_cancel₀ hne (add_left_cancel h)
    exact_mod_cast h3
  have hL0 : L 0 = β₁ ε := by simp [L]
  have hL1 : L 1 = β₂ ε := by simp [L]
  have hLH : ∀ r ∈ Icc (0 : ℝ) 1, L r ∈ H := fun r hr => by
    have p1 : 0 < (β₁ ε).im := h1.up ε hε
    have p2 : 0 < (β₂ ε).im := h2.up ε hε
    show 0 < (L r).im
    have : (L r).im = (1 - r) * (β₁ ε).im + r * (β₂ ε).im := by simp [L]; ring
    rw [this]
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h p2, mul_nonneg (sub_nonneg.2 hr.2) p1.le]
  -- the last visit to the first arc
  obtain ⟨r₁, ⟨hr₁, hr₁'⟩, hmax⟩ : ∃ r₁, IsGreatest (Icc (0 : ℝ) 1 ∩ L ⁻¹' (β₁ '' Icc 0 ε)) r₁ :=
    (isCompact_Icc.inter_right (k1.isClosed.preimage hLc)).exists_isGreatest
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hL0]; exact ⟨ε, e0, rfl⟩⟩
  obtain ⟨r₂, ⟨hr₂, hr₂'⟩, hmin⟩ : ∃ r₂, IsLeast (Icc r₁ 1 ∩ L ⁻¹' (β₂ '' Icc 0 ε)) r₂ :=
    (isCompact_Icc.inter_right (k2.isClosed.preimage hLc)).exists_isLeast
      ⟨1, ⟨hr₁.2, le_rfl⟩, by rw [mem_preimage, hL1]; exact ⟨ε, e0, rfl⟩⟩
  have hlt : r₁ < r₂ := lt_of_le_of_ne hr₂.1 fun h => disjoint_left.1 hdis hr₁' (h ▸ hr₂')
  obtain ⟨s₁, hs₁, e1⟩ := hr₁'
  obtain ⟨s₂, hs₂, e2⟩ := hr₂'
  have hpos : ∀ {β : ℝ → ℂ} {x s r : ℝ}, Foot β x → s ∈ Icc 0 ε → r ∈ Icc (0 : ℝ) 1 → β s = L r → 0 < s := by
    intro β x s r hβ hs hr he
    refine lt_of_le_of_ne hs.1 fun h => ?_
    have h3 : 0 < (L r).im := hLH r hr
    rw [← he, ← h, hβ.start] at h3
    simp at h3
  have p1 := hpos h1 hs₁ hr₁ e1
  have p2 := hpos h2 hs₂ ⟨hr₁.1.trans hr₂.1, hr₂.2⟩ e2
  have i1 : Icc (0 : ℝ) s₁ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hs₁.2
  have i2 : Icc (0 : ℝ) s₂ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hs₂.2
  have u1 : uIcc 0 s₁ = Icc 0 s₁ := uIcc_of_le p1.le
  have u2 : uIcc s₂ 0 = Icc 0 s₂ := uIcc_of_ge p2.le
  have u3 : uIcc r₁ r₂ = Icc r₁ r₂ := uIcc_of_le hlt.le
  have A1 := arcFrom_seg (f := β₁) p1.ne (by rw [u1]; exact h1.cont.mono (i1.trans hsub))
    (by rw [u1]; exact h1.inj.mono (i1.trans hsub))
  have A2 := arcFrom_seg (f := L) hlt.ne hLc.continuousOn hLi.injOn
  have A3 := arcFrom_seg (f := β₂) p2.ne' (by rw [u2]; exact h2.cont.mono (i2.trans hsub))
    (by rw [u2]; exact h2.inj.mono (i2.trans hsub))
  rw [h1.start, e1] at A1
  rw [h2.start, e2] at A3
  obtain ⟨c, hc, hcc⟩ := glue A1 A2 (by
    rw [arc_seg p1.ne, arc_seg hlt.ne, u1, u3]
    rintro _ ⟨⟨s, hs, he⟩, ⟨r, hr, rfl⟩⟩
    have h3 := hmax ⟨⟨hr₁.1.trans hr.1, hr.2.trans hr₂.2⟩, s, i1 hs, he⟩
    rw [le_antisymm h3 hr.1]; rfl)
  obtain ⟨c', hc', hcc'⟩ := glue hc A3 (by
    rw [hcc, arc_seg p1.ne, arc_seg hlt.ne, arc_seg p2.ne', u1, u2, u3]
    rintro w ⟨⟨s, hs, he⟩ | ⟨r, hr, rfl⟩, ⟨s', hs', he'⟩⟩
    · exact absurd ⟨s', i2 hs', he'⟩ (disjoint_left.1 hdis ⟨s, i1 hs, he⟩)
    · have h3 := hmin ⟨⟨hr.1, hr.2.trans hr₂.2⟩, s', i2 hs', he'⟩
      rw [le_antisymm hr.2 h3]; rfl)
  refine ⟨c', s₁, s₂, L '' Icc r₁ r₂, ⟨p1, hs₁.2.trans hε.2⟩, ⟨p2, hs₂.2.trans hε.2⟩, isCompact_Icc.image hLc, ?_,
    ⟨r₁, ⟨le_rfl, hlt.le⟩, e1.symm⟩, ⟨r₂, ⟨hlt.le, le_rfl⟩, e2.symm⟩, hc', ?_,
    hdis.mono (image_mono i1) (image_mono i2)⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hLH r ⟨hr₁.1.trans hr.1, hr.2.trans hr₂.2⟩
  · rw [hcc', hcc, arc_seg p1.ne, arc_seg hlt.ne, arc_seg p2.ne', u1, u2, u3]

end IGBlueprint.Lib.N43_2Fin
