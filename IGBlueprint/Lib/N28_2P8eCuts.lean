import IGBlueprint.Lib.N28_2FinPerScene
import IGBlueprint.Lib.N28_2FinRay

/-!
# Node 28.2, piece P8e: cut times near a contact

`exists_cuts`: near a contact `a.pos s = a.pos y` of a passage with its last loop there are intervals of cut times
`y₀' < y < y₁'` on the loop and `r' < s` such that the arcs before and after the cuts are disjoint, and the first contact
after `r'` is described. Two cases: the closing time of the loop, and a later contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath)

namespace IGBlueprint.Lib.N28_2P8e

variable {a : Passage} {u t S s y : ℝ}

/-- There is no contact with the last loop shortly before `s`. -/
def Gap (a : Passage) (u t s : ℝ) : Prop := ∃ r < s, ∀ w ∈ Ioo r s, a.pos w ∉ a.pos '' Icc u t

/-- What the cuts do: the arcs around the contact, cut at `y₀'`, `y₁'` and `r'`. -/
structure Cut (a : Passage) (s y₂ r₂ r' s' y₀' y₁' : ℝ) : Prop where
  before : Disjoint (a.pos '' Icc y₀' y₁') (a.pos '' Icc r₂ r')
  after : Disjoint (a.pos '' Icc r' s) (a.pos '' Icc y₂ y₀')
  tip : a.pos y₁' ∉ a.pos '' Icc r' s
  first : ∀ r ∈ Ioo r' s', a.pos r ∉ a.pos '' Icc y₀' y₁'

/-- The cuts at one contact. -/
def Cuts (a : Passage) (u t s y y₀ r₀ : ℝ) : Prop :=
  ∃ y₂ ∈ Ioo y₀ y, ∃ r₂ ∈ Ioo r₀ s, ∀ ε > 0, ∃ α β : ℝ, α < β ∧ Ioo α β ⊆ Ioo (max r₂ (s - ε)) s ∧
    ∀ r' ∈ Ioo α β, (t < s → t < r') ∧ ∃ s' ∈ Ioc r' s, ∃ y' ∈ Ioc (y - ε) y, y' ∈ Ico u t ∧ a.pos s' = a.pos y' ∧
      (Gap a u t s → s' = s) ∧ (s = t → s' = s) ∧ ∃ Y < y', ∃ Z > y, Z ≤ r' ∧
        ∀ y₀' ∈ Ioo Y y', y₂ < y₀' → ∀ y₁' ∈ Ioo y Z, Cut a s y₂ r₂ r' s' y₀' y₁'

/-- **Cuts at the closing time.** -/
theorem cuts_closing (hC : Contact a u t S s y) (hst : s = t) {y₀ y₁ : ℝ} (hy : y ∈ Ioo y₀ y₁)
    (hsub : Icc y₀ y₁ ⊆ a.I) (hi : InjOn a.pos (Icc y₀ y₁)) {r₀ : ℝ} (hr₀ : r₀ < s) : Cuts a u t s y y₀ r₀ := by
  obtain ⟨rfl, q, hq, hoff⟩ := hC.first hst
  subst hst
  have hL := hC.loop.loop
  have key : ∀ w ∈ a.I, w ≤ q → ∀ r ∈ Ioo q s, a.pos r ≠ a.pos w := fun w hw hwq r hr he =>
    hoff r hr (subset_closure ⟨w, ⟨hw, hwq⟩, he.symm⟩)
  have hm : max r₀ q < s := max_lt hr₀ hq.2
  refine ⟨(y₀ + y) / 2, ⟨by linarith [hy.1], by linarith [hy.1]⟩, (max r₀ q + s) / 2,
    ⟨by linarith [le_max_left r₀ q], by linarith⟩, fun ε hε => ?_⟩
  have hr₂ : q < (max r₀ q + s) / 2 := by linarith [le_max_right r₀ q]
  refine ⟨max ((max r₀ q + s) / 2) (s - ε), s, max_lt (by linarith) (by linarith), Subset.rfl, fun r' hr' =>
    ⟨fun h => absurd h (lt_irrefl _), s, ⟨hr'.2, le_rfl⟩, y, ⟨by linarith, le_rfl⟩, hC.old, hC.eq, fun _ => rfl,
      fun _ => rfl, y₀, hy.1, q, hq.1, ?_, fun y₀' hy₀ hy₂ y₁' hy₁ => ?_⟩⟩
  · exact (hr₂.trans_le (le_max_left _ (s - ε))).le.trans hr'.1.le
  have hrq : q < r' := (hr₂.trans_le (le_max_left _ (s - ε))).trans hr'.1
  have hmem : ∀ w ∈ Icc y₀' y₁', w ∈ a.I := fun w hw => by
    rcases le_total w y with h | h
    · exact hsub ⟨hy₀.1.le.trans hw.1, h.trans hy.2.le⟩
    · exact hL.sub ⟨h, (hw.2.trans hy₁.2.le).trans hq.2.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr, he⟩
    exact key w (hmem w hw) (hw.2.trans hy₁.2.le) r ⟨hr₂.trans_le hr.1, hr.2.trans_lt hr'.2⟩ he
  · rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨w, hw, he⟩
    have hwy : w < y := hw.2.trans_lt hy₀.2
    have hwI : w ∈ Icc y₀ y₁ := ⟨by linarith [hw.1, hy.1], (hwy.trans hy.2).le⟩
    rcases hr.2.lt_or_eq with h | h
    · exact key w (hsub hwI) (hwy.le.trans hq.1.le) r ⟨hrq.trans_le hr.1, h⟩ he.symm
    · rw [h, hC.eq] at he
      exact hwy.ne (hi hwI ⟨hy.1.le, hy.2.le⟩ he)
  · rintro ⟨r, hr, he⟩
    rcases hr.2.lt_or_eq with h | h
    · exact key y₁' (hmem _ ⟨(hy₀.2.trans hy₁.1).le, le_rfl⟩) hy₁.2.le r ⟨hrq.trans_le hr.1, h⟩ he
    · rw [h, hC.eq] at he
      exact hy₁.1.ne (hL.inj ⟨le_rfl, hC.old.2⟩ ⟨hy₁.1.le, hy₁.2.trans hq.2⟩ he)
  · rintro r hr ⟨w, hw, he⟩
    exact key w (hmem w hw) (hw.2.trans hy₁.2.le) r ⟨hrq.trans hr.1, hr.2⟩ he.symm

/-- **Cuts at a later contact.** -/
theorem cuts_later (pa : IsPath a) (hC : Contact a u t S s y) (hts : t < s) {y₀ y₁ : ℝ} (hy : y ∈ Ioo y₀ y₁)
    {r₀ : ℝ} (hr₀ : r₀ < s) (hrI : Icc r₀ s ⊆ a.I) : Cuts a u t s y y₀ r₀ := by
  have hP := hC.loop
  have hL := hP.loop
  have hsS : s ≤ S := hC.mem.2.le
  have hin : ∀ r ∈ Ioc t s, r ∈ Ioc t S := fun r hr => ⟨hr.1, hr.2.trans hsS⟩
  have hT : ∀ r ∈ Ioc t s, ∀ w ∈ Icc u t, a.pos r = a.pos w → u < w ∧ w < t := fun r hr w hw he =>
    let h := hP.order r (hin r hr) r (hin r hr) w hw w hw he he
    ⟨h.1, h.2.1⟩
  have hle : ∀ r ∈ Ioc t s, ∀ r' ∈ Ioc t s, ∀ w ∈ Icc u t, ∀ w' ∈ Icc u t, a.pos r = a.pos w → a.pos r' = a.pos w' →
      r ≤ r' → w ≤ w' := fun r hr r' hr' w hw w' hw' he he' h => by
    rcases h.lt_or_eq with h | h
    · exact ((hP.order r (hin r hr) r' (hin r' hr') w hw w' hw' he he').2.2 h).le
    · subst h
      exact (hL.inj ⟨hw.1, (hT r hr w hw he).2⟩ ⟨hw'.1, (hT r hr w' hw' he').2⟩ (he.symm.trans he')).le
  have hslt : ∀ r ∈ Ioc t s, ∀ r' ∈ Ioc t s, ∀ w ∈ Icc u t, ∀ w' ∈ Icc u t, a.pos r = a.pos w → a.pos r' = a.pos w' →
      r < r' → w < w' := fun r hr r' hr' w hw w' hw' he he' =>
    (hP.order r (hin r hr) r' (hin r' hr') w hw w' hw' he he').2.2
  have hyI : y ∈ Icc u t := ⟨hC.old.1, hC.old.2.le⟩
  have hsm : s ∈ Ioc t s := ⟨hts, le_rfl⟩
  have huy : u < y := (hT s hsm y hyI hC.eq).1
  have hcL : ContinuousOn a.pos (Icc u t) := pa.cont.mono hL.sub
  set L := a.pos '' Icc u t with hLdef
  have hLc : IsClosed L := (isCompact_Icc.image_of_continuousOn hcL).isClosed
  have hsI : s ∈ a.I := hrI ⟨hr₀.le, le_rfl⟩
  have hcs : ContinuousAt a.pos s := N28_2Fin.localArc_cont (pa.arc s hsI)
  have hm1 : max y₀ u < y := max_lt hy.1 huy
  have hm2 : max r₀ t < s := max_lt hr₀ hts
  refine ⟨(max y₀ u + y) / 2, ⟨by linarith [le_max_left y₀ u], by linarith⟩, (max r₀ t + s) / 2,
    ⟨by linarith [le_max_left r₀ t], by linarith⟩, fun ε hε => ?_⟩
  have hy₂u : u < (max y₀ u + y) / 2 := by linarith [le_max_right y₀ u]
  have hr₂t : t < (max r₀ t + s) / 2 := by linarith [le_max_right r₀ t]
  have hr₂r : r₀ < (max r₀ t + s) / 2 := by linarith [le_max_left r₀ t]
  have hr₂s : (max r₀ t + s) / 2 < s := by linarith
  set r₂ := (max r₀ t + s) / 2
  set y₂ := (max y₀ u + y) / 2
  -- contacts near `s` have loop times near `y`
  obtain ⟨ρ₁, hρ₁, h1⟩ : ∃ ρ < s, ∀ r ∈ Ioc ρ s, ∀ w ∈ Icc u t, a.pos r = a.pos w → y - ε < w := by
    set M := a.pos '' Icc u (max u (y - ε))
    have hmy : max u (y - ε) < y := max_lt huy (by linarith)
    have hM : IsClosed M :=
      (isCompact_Icc.image_of_continuousOn (hcL.mono (Icc_subset_Icc_right (hmy.le.trans hyI.2)))).isClosed
    have hsM : a.pos s ∉ M := by
      rintro ⟨w, hw, he⟩
      have hwy : w < y := hw.2.trans_lt hmy
      exact hwy.ne (hL.inj ⟨hw.1, hwy.trans hC.old.2⟩ hC.old (he.trans hC.eq))
    obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds (hcs.preimage_mem_nhds (hM.isOpen_compl.mem_nhds hsM)) ⟨r₀, hr₀⟩
    refine ⟨l, hl, fun r hr w hw he => ?_⟩
    by_contra hneg
    exact hls hr ⟨w, ⟨hw.1, le_max_of_le_right (not_lt.1 hneg)⟩, he.symm⟩
  obtain ⟨ρ₂, hρ₂, h2⟩ : ∃ ρ < s, Gap a u t s → ∀ w ∈ Ioo ρ s, a.pos w ∉ L := by
    by_cases hg : Gap a u t s
    · obtain ⟨r, hr, h⟩ := hg
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨r₀, hr₀, fun h => absurd h hg⟩
  set ρ := max (max r₂ (s - ε)) (max ρ₁ ρ₂)
  have hρ : ρ < s := max_lt (max_lt hr₂s (by linarith)) (max_lt hρ₁ hρ₂)
  have hρr : r₂ ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  -- a time without contact, and an interval around it
  obtain ⟨w₀, hw₀, hw₀L⟩ := hP.off ρ s (hr₂t.le.trans hρr) hρ hsS
  have hcw : ContinuousAt a.pos w₀ :=
    N28_2Fin.localArc_cont (pa.arc w₀ (hrI ⟨(hr₂r.trans_le hρr).le.trans hw₀.1.le, hw₀.2.le⟩))
  obtain ⟨α, β, hwαβ, hαβ⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (hcw.preimage_mem_nhds (hLc.isOpen_compl.mem_nhds hw₀L)) (isOpen_Ioo.mem_nhds hw₀))
  refine ⟨α, β, hwαβ.1.trans hwαβ.2, fun r hr => ⟨(le_max_left _ _).trans_lt (hαβ hr).2.1, (hαβ hr).2.2⟩, fun r' hr' => ?_⟩
  obtain ⟨hr'L, hr'ρ, hr's⟩ := hαβ hr'
  have hr₂r' : r₂ < r' := hρr.trans_lt hr'ρ
  have htr' : t < r' := hr₂t.trans hr₂r'
  refine ⟨fun _ => htr', ?_⟩
  have hcr : ContinuousOn a.pos (Icc r₂ s) := pa.cont.mono ((Icc_subset_Icc_left hr₂r.le).trans hrI)
  -- the first contact after the cut
  have hK₂ : IsCompact (Icc r' s ∩ a.pos ⁻¹' L) := isCompact_Icc.of_isClosed_subset
    ((hcr.mono (Icc_subset_Icc_left hr₂r'.le)).preimage_isClosed_of_isClosed isClosed_Icc hLc) inter_subset_left
  obtain ⟨s', ⟨hs', y', hy', hsy⟩, hmin⟩ := hK₂.exists_isLeast ⟨s, ⟨hr's.le, le_rfl⟩, y, hyI, hC.eq.symm⟩
  have hs'r : r' < s' := lt_of_le_of_ne hs'.1 fun h => hr'L (by rw [h]; exact ⟨y', hy', hsy⟩)
  have hs'm : s' ∈ Ioc t s := ⟨htr'.trans hs'r, hs'.2⟩
  have hy'u := hT s' hs'm y' hy' hsy.symm
  have hy'y : y' ≤ y := hle s' hs'm s hsm y' hy' y hyI hsy.symm hC.eq hs'.2
  -- the last contact before the cut
  obtain ⟨Y, hY, hYm⟩ : ∃ Y < y', ∀ r ∈ Icc r₂ r', ∀ w ∈ Icc u t, a.pos r = a.pos w → w ≤ Y := by
    have hK₁ : IsCompact (Icc r₂ r' ∩ a.pos ⁻¹' L) := isCompact_Icc.of_isClosed_subset
      ((hcr.mono (Icc_subset_Icc_right hr's.le)).preimage_isClosed_of_isClosed isClosed_Icc hLc) inter_subset_left
    rcases (Icc r₂ r' ∩ a.pos ⁻¹' L).eq_empty_or_nonempty with he | hne
    · refine ⟨u, hy'u.1, fun r hr w hw h => ?_⟩
      exact absurd (show r ∈ Icc r₂ r' ∩ a.pos ⁻¹' L from ⟨hr, w, hw, h.symm⟩) (by rw [he]; exact notMem_empty r)
    · obtain ⟨r, ⟨hr, Y, hYI, hrY⟩, hmax⟩ := hK₁.exists_isGreatest hne
      have hrm : ∀ r ∈ Icc r₂ r', r ∈ Ioc t s := fun r hr => ⟨hr₂t.trans_le hr.1, hr.2.trans hr's.le⟩
      exact ⟨Y, hslt r (hrm r hr) s' hs'm Y hYI y' hy' hrY.symm hsy.symm (hr.2.trans_lt hs'r), fun x hx w hw h =>
        hle x (hrm x hx) r (hrm r hr) w hw Y hYI h hrY.symm (hmax ⟨hx, w, hw, h.symm⟩)⟩
  refine ⟨s', ⟨hs'r, hs'.2⟩, y', ⟨h1 s' ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hr'ρ.trans hs'r), hs'.2⟩
    y' hy' hsy.symm, hy'y⟩, ⟨hy'.1, hy'u.2⟩, hsy.symm, fun hg => ?_, fun h => absurd h hts.ne', Y, hY, t, hC.old.2,
    htr'.le, fun y₀' hy₀ hy₂ y₁' hy₁ => ?_⟩
  · by_contra hne
    exact h2 hg s' ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hr'ρ.trans hs'r), lt_of_le_of_ne hs'.2 hne⟩
      ⟨y', hy', hsy⟩
  have hw1 : ∀ w ∈ Icc y₀' y₁', w ∈ Icc u t := fun w hw =>
    ⟨(hy₂u.trans hy₂).le.trans hw.1, hw.2.trans hy₁.2.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr, he⟩
    exact absurd (hYm r hr w (hw1 w hw) he) (not_le.2 (hy₀.1.trans_le hw.1))
  · rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨w, hw, he⟩
    have hwI : w ∈ Icc u t := ⟨hy₂u.le.trans hw.1, (hw.2.trans hy₀.2.le).trans hy'.2⟩
    have h3 : s' ≤ r := hmin ⟨hr, w, hwI, he⟩
    have h4 := hle s' hs'm r ⟨htr'.trans_le hr.1, hr.2⟩ y' hy' w hwI hsy.symm he.symm h3
    exact absurd (h4.trans hw.2) (not_le.2 hy₀.2)
  · rintro ⟨r, hr, he⟩
    exact absurd (hle r ⟨htr'.trans_le hr.1, hr.2⟩ s hsm y₁' ⟨huy.le.trans hy₁.1.le, hy₁.2.le⟩ y hyI he hC.eq hr.2)
      (not_le.2 hy₁.1)
  · rintro r hr ⟨w, hw, he⟩
    exact absurd (hmin ⟨⟨hr.1.le, hr.2.le.trans hs'.2⟩, w, hw1 w hw, he⟩) (not_le.2 hr.2)

/-- **Cuts near a contact.** -/
theorem exists_cuts (pa : IsPath a) (hC : Contact a u t S s y) {y₀ y₁ : ℝ} (hy : y ∈ Ioo y₀ y₁) (hsub : Icc y₀ y₁ ⊆ a.I)
    (hi : InjOn a.pos (Icc y₀ y₁)) {r₀ : ℝ} (hr₀ : r₀ < s) (hrI : Icc r₀ s ⊆ a.I) : Cuts a u t s y y₀ r₀ := by
  rcases hC.mem.1.eq_or_lt with h | h
  · exact cuts_closing hC h.symm hy hsub hi hr₀
  · exact cuts_later pa hC h hy hr₀ hrI

end IGBlueprint.Lib.N28_2P8e
