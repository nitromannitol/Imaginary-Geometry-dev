import IGBlueprint.Lib.N28_2P5Past

/-!
# Node 28.2, the landing chart: the landing at the base of the loop

`Past.site_base`: the border case `s = t`. The passage lands when it closes the loop. The two arcs at the corner are
the end and the beginning of the loop, and the cell is outside of the loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve

variable {a : Passage} {u t S : ℝ}

theorem Past.inj_Ioc (h : Past a u t S) : InjOn a.pos (Ioc u t) := by
  have key : ∀ v ∈ Ioc u t, a.pos v = a.pos t → v = t := fun v hv h1 => by
    by_contra h2
    have := h.inj ⟨hv.1.le, lt_of_le_of_ne hv.2 h2⟩ ⟨le_rfl, h.ut⟩ (h1.trans h.base.symm)
    exact hv.1.ne' this
  intro v hv w hw h1
  by_cases h2 : v = t
  · rw [h2] at h1 ⊢; exact (key w hw h1.symm).symm
  by_cases h3 : w = t
  · rw [h3] at h1 ⊢; exact key v hv h1
  · exact h.inj ⟨hv.1.le, lt_of_le_of_ne hv.2 h2⟩ ⟨hw.1.le, lt_of_le_of_ne hw.2 h3⟩ h1

/-- The contacts shortly after the end of the loop are near its beginning. -/
theorem Past.contacts_base (h : Past a u t S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, t + η ≤ S ∧ ∀ v ∈ Ioc t (t + η), ∀ y ∈ Icc u t, a.pos v = a.pos y → y < u + δ := by
  by_cases hex : ∃ v ∈ Ioc t S, ∃ y ∈ Icc u t, a.pos v = a.pos y ∧ y < u + δ
  · obtain ⟨v₁, hv₁, y₁, hy₁, h1, h2⟩ := hex
    refine ⟨v₁ - t, by linarith [hv₁.1], by linarith [hv₁.2], fun v hv y hy h3 => ?_⟩
    have hv' : v ∈ Ioc t S := ⟨hv.1, by linarith [hv.2, hv₁.2]⟩
    rcases (show v ≤ v₁ by linarith [hv.2]).eq_or_lt with h4 | h4
    · have o1 := h.order v hv' v hv' y hy y hy h3 h3
      have o2 := h.order v₁ hv₁ v₁ hv₁ y₁ hy₁ y₁ hy₁ h1 h1
      have h5 := h.inj ⟨hy.1, o1.2.1⟩ ⟨hy₁.1, o2.2.1⟩ (by rw [← h3, ← h1, h4])
      rwa [h5]
    · exact ((h.order v hv' v₁ hv₁ y hy y₁ hy₁ h3 h1).2.2 h4).trans h2
  · push Not at hex
    by_cases hex2 : ∃ v ∈ Ioc t S, ∃ y ∈ Icc u t, a.pos v = a.pos y
    · obtain ⟨v₂, hv₂, y₂, hy₂, h1⟩ := hex2
      have o2 := h.order v₂ hv₂ v₂ hv₂ y₂ hy₂ y₂ hy₂ h1 h1
      have hK : IsCompact (a.pos '' Icc (u + δ) y₂) := isCompact_Icc.image_of_continuousOn
        (h.contL.mono (Icc_subset_Icc (by linarith) hy₂.2))
      have hx : a.pos t ∉ a.pos '' Icc (u + δ) y₂ := by
        rintro ⟨w, hw, h2⟩
        have := h.inj ⟨by linarith [hw.1], hw.2.trans_lt o2.2.1⟩ ⟨le_rfl, h.ut⟩ (h2.trans h.base.symm)
        linarith [hw.1]
      obtain ⟨ε, hε, h3⟩ := exists_near hK.isClosed.isOpen_compl h.cont ⟨h.ut.le, h.tS.le⟩ hx
        (show 0 < v₂ - t by linarith [hv₂.1])
      refine ⟨ε, hε.1, by linarith [hε.2, hv₂.2], fun v hv y hy h4 => ?_⟩
      have hv' : v ∈ Ioc t S := ⟨hv.1, by linarith [hv.2, hε.2, hv₂.2]⟩
      have h5 := (h.order v hv' v₂ hv₂ y hy y₂ hy₂ h4 h1).2.2 (by linarith [hv.2, hε.2])
      exact absurd ⟨y, ⟨hex v hv' y hy h4, h5.le⟩, h4.symm⟩
        (h3 v ⟨h.ut.le.trans hv.1.le, hv'.2⟩ (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hε.1]))
    · push Not at hex2
      refine ⟨S - t, by linarith [h.tS], by linarith, fun v hv y hy h3 => ?_⟩
      exact absurd h3 (hex2 v ⟨hv.1, by linarith [hv.2]⟩ y hy)

/-- The two halves of the loop. -/
theorem Past.halves (h : Past a u t S) {m : ℝ} (hm : m ∈ Ioo u t) :
    IsArcFrom (a.pos ∘ seg m t) (a.pos m) (a.pos t) ∧ IsArcFrom (a.pos ∘ seg m u) (a.pos m) (a.pos t) ∧
      arc (a.pos ∘ seg m t) ∩ arc (a.pos ∘ seg m u) ⊆ {a.pos m, a.pos t} ∧
      arc (a.pos ∘ seg m t) ∪ arc (a.pos ∘ seg m u) = a.pos '' Icc u t := by
  have h1 : uIcc m t = Icc m t := uIcc_of_le hm.2.le
  have h2 : uIcc m u = Icc u m := by rw [uIcc_comm, uIcc_of_le hm.1.le]
  have e1 := arc_seg (f := a.pos) hm.2.ne
  have e2 := arc_seg (f := a.pos) hm.1.ne'
  rw [h1] at e1
  rw [h2] at e2
  refine ⟨arcFrom_seg hm.2.ne (by rw [h1]; exact h.contL.mono (Icc_subset_Icc_left hm.1.le))
    (by rw [h1]; exact h.inj_Ioc.mono fun v (hv : v ∈ Icc m t) => show v ∈ Ioc u t from ⟨hm.1.trans_le hv.1, hv.2⟩), ?_, ?_, ?_⟩
  · rw [← h.base]
    exact arcFrom_seg hm.1.ne' (by rw [h2]; exact h.contL.mono (Icc_subset_Icc_right hm.2.le))
      (by rw [h2]; exact h.inj.mono fun v (hv : v ∈ Icc u m) => show v ∈ Ico u t from ⟨hv.1, hv.2.trans_lt hm.2⟩)
  · rw [e1, e2]
    rintro _ ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
    rcases hv.2.eq_or_lt with h3 | h3
    · right; rw [h3]; rfl
    · have := h.inj ⟨hw.1, hw.2.trans_lt hm.2⟩ ⟨hm.1.le.trans hv.1, h3⟩ hwv
      left; congr 1; linarith [hw.2, hv.1]
  · rw [e1, e2, ← image_union, union_comm, Icc_union_Icc_eq_Icc hm.1.le hm.2.le]

/-- **The landing at the base of the loop.** -/
theorem Past.site_base (h : Past a u t S) {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo u t) (hq : ∀ v ∈ Ioo q₀ t, a.pos v ∉ a.earlier q₀)
    {B : Set ℂ} (hB : B ∈ 𝓝 (a.pos t)) {δ : ℝ} (hδ : 0 < δ) (hδ' : u + δ < t - δ) (hy : Icc (u - δ) (u + δ) ⊆ a.I) :
    ∃ D Γ E j τ η c, Site a u t t u δ D Γ E j τ η c ∧ D ⊆ B := by
  have hut := h.ut
  set m := (u + t) / 2 with hm
  have hmI : m ∈ Ioo u t := ⟨by linarith, by linarith⟩
  have hK : IsCompact (a.pos '' Icc (u + δ) (t - δ)) :=
    isCompact_Icc.image_of_continuousOn (h.contL.mono (Icc_subset_Icc (by linarith) (by linarith)))
  have hx : a.pos t ∉ a.pos '' Icc (u + δ) (t - δ) := by
    rintro ⟨w, hw, h2⟩
    have := h.inj ⟨by linarith [hw.1], by linarith [hw.2]⟩ ⟨le_rfl, h.ut⟩ (h2.trans h.base.symm)
    linarith [hw.1]
  obtain ⟨D, hDr, hxD, hDB, hDb, hDK, hDo, hDc⟩ := exists_small hB hK hx
  obtain ⟨ε₁, hε₁, n1⟩ := exists_near hDo h.cont ⟨le_rfl, h.ut.le.trans h.tS.le⟩ (h.base ▸ hxD) hδ
  obtain ⟨ε₂, hε₂, n2⟩ := exists_near hDo h.cont ⟨h.ut.le, h.tS.le⟩ hxD hε₁.1
  obtain ⟨η₁, hη₁, hη₁S, hcon⟩ := h.contacts_base hε₂.1
  set η := min η₁ ε₂ with hη
  have hη0 : 0 < η := lt_min hη₁ hε₂.1
  have hηS : t + η ≤ S := by linarith [min_le_left η₁ ε₂]
  have hηε : η ≤ ε₂ := min_le_right _ _
  obtain ⟨c1, c2, c3, c4⟩ := h.halves hmI
  have hεd : ε₂ < δ := hε₂.2.trans hε₁.2
  have hε0 := hε₂.1
  have m1 : 0 < t - m := by linarith
  have m2 : 0 < m - u := by linarith
  have he : ε₂ / (t - m) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hε0 m1, (div_lt_one m1).2 (by linarith)⟩
  have he' : ε₂ / (m - u) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hε0 m2, (div_lt_one m2).2 (by linarith)⟩
  set j := turn (a.pos ∘ seg m t) (a.pos ∘ seg m u) (ε₂ / (t - m)) (ε₂ / (m - u)) with hj
  have j1 : ∀ r ≤ 0, j r = a.pos (t + r * ε₂) := fun r hr => by
    rw [hj, turn_neg hr]
    simp only [Function.comp_apply, seg]
    congr 1; field_simp; ring
  have j2 : ∀ r > 0, j r = a.pos (u + r * ε₂) := fun r hr => by
    rw [hj, turn_pos hr]
    simp only [Function.comp_apply, seg]
    congr 1; field_simp; ring
  have hWE : a.earlier t ∩ jordanOut (a.pos '' Icc u t) = ∅ := disjoint_iff_inter_eq_empty.1 h.past
  have htI : t ∈ a.I := h.sub ⟨h.ut.le, h.tS.le⟩
  have hLW : a.pos '' Icc u t ⊆ a.earlier t := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_earlier (h.sub ⟨hv.1, hv.2.trans h.tS.le⟩) hv.2
  have hLD : ∀ v ∈ Icc u t, a.pos v ∈ D → v < u + δ ∨ t - δ < v := fun v hv hvD => by
    by_contra hcon
    push Not at hcon
    exact disjoint_left.1 hDK hvD ⟨v, hcon, rfl⟩
  refine ⟨D, a.pos '' Icc u t, jordanOut (a.pos '' Icc u t), j, t, η, ε₂, ?_, hDB⟩
  constructor
  · constructor
    · exact hDo
    · exact hDc
    · exact hDb
    · exact isClosed_closure
    · exact earlier_conn h.path t
    · intro h1
      exact disjoint_left.1 hDK (h1 (hLW ⟨m, Ioo_subset_Icc_self hmI, rfl⟩)) ⟨m, ⟨by linarith, by linarith⟩, rfl⟩
    · exact h.jordan
    · exact Or.inr rfl
    · exact hLW
    · exact turn_cont c1 c2 he he'
    · exact turn_inj c1 c2 he he' c3
    · intro r hr
      rw [← c4]; exact turn_mem he he' hr
    · rw [← c4]; exact turn_rest c1 c2 he he' c3
    · intro r hr
      rcases le_or_gt r 0 with h1 | h1
      · have : 0 ≤ -r * ε₂ := mul_nonneg (by linarith) hε0.le
        have : -r * ε₂ ≤ 1 * ε₂ := mul_le_mul_of_nonneg_right (by linarith [hr.1]) hε0.le
        rw [j1 r h1]
        exact n2 _ ⟨by linarith, by linarith [h.tS]⟩ (by rw [abs_le]; constructor <;> linarith)
      · have : 0 < r * ε₂ := mul_pos h1 hε0
        have : r * ε₂ ≤ 1 * ε₂ := mul_le_mul_of_nonneg_right hr.2.le hε0.le
        rw [j2 r h1]
        exact n1 _ ⟨by linarith, by linarith [h.tS]⟩ (by rw [abs_le]; constructor <;> linarith [hε₂.2])
    · intro r _
      rw [hWE, closure_empty]; exact notMem_empty _
    · linarith
    · exact h.cont.mono (Icc_subset_Icc h.ut.le hηS)
    · rw [j1 0 le_rfl]; simp
    · intro v hv
      have hvS : v ∈ Ioc t S := ⟨hv.1, hv.2.trans hηS⟩
      refine ⟨n2 v ⟨h.ut.le.trans hv.1.le, hvS.2⟩ (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]), ?_⟩
      rcases h.out_or v hvS with h1 | ⟨y, hyI, h1⟩
      · exact Or.inl ⟨h1, h.not_earlier ⟨le_rfl, h.tS.le⟩ hvS h1⟩
      · have h2 := hcon v ⟨hv.1, by linarith [hv.2, min_le_left η₁ ε₂]⟩ y (Ioo_subset_Icc_self hyI) h1
        have h3 : 0 < (y - u) / ε₂ := div_pos (by linarith [hyI.1]) hε0
        refine Or.inr ⟨(y - u) / ε₂, ⟨by linarith, (div_lt_one hε0).2 (by linarith)⟩, ?_⟩
        rw [j2 _ h3, div_mul_cancel₀ _ hε0.ne', h1]
        congr 1; ring
  · exact hDr
  · exact le_rfl
  · linarith
  · exact le_rfl
  · exact fun h1 => absurd h1 (lt_irrefl _)
  · exact hη0
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hq₀.2
    have hqI : (q : ℝ) ∈ a.I := h.sub ⟨by linarith [hq₀.1], by linarith [h.tS]⟩
    refine ⟨htI, q, hq2, hqI, ?_, fun v hv h1 => ?_⟩
    · rw [← h.base]
      exact mem_earlier (h.sub ⟨le_rfl, h.ut.le.trans h.tS.le⟩) (by linarith [hq₀.1])
    · rcases earlier_sub h.path (fun w hw => h.sub ⟨by linarith [hw.1, hq₀.1], by linarith [hw.2, h.tS]⟩ : Icc q₀ q ⊆ a.I) h1
        with h2 | ⟨w, hw, h2⟩
      · exact hq v ⟨by linarith [hv.1], hv.2⟩ h2
      · have := h.inj ⟨by linarith [hw.1, hq₀.1], by linarith [hw.2]⟩ ⟨by linarith [hv.1, hq₀.1], hv.2⟩ h2
        linarith [hw.2, hv.1]
  · exact hε0
  · exact fun r hr => j1 r hr.2
  · rintro _ ⟨⟨v, hv, rfl⟩, hvD⟩
    rcases hLD v hv hvD with h1 | h1
    · exact Or.inl ⟨v, ⟨by linarith [hv.1], h1.le⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨h1.le, hv.2⟩, rfl⟩
  · rintro z ⟨⟨hz, -⟩, hz'⟩
    exact absurd ⟨hz, hz'⟩ (hWE ▸ notMem_empty z)
  · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact mem_earlier (hy hv) (by linarith [hv.2])
    · exact mem_earlier (h.sub ⟨by linarith [hv.1], hv.2.trans h.tS.le⟩) hv.2
  · exact h.enters ⟨le_rfl, h.tS⟩ subset_union_left
  · exact fun v hv => h.sub ⟨h.ut.le.trans hv.1, hv.2.trans hηS⟩

end IGBlueprint.Lib.N28_2P5
