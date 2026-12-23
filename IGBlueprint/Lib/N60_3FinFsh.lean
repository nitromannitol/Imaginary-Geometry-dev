import IGBlueprint.Lib.N60_3FinTai
import IGBlueprint.Lib.N60_3FinRoo
import IGBlueprint.Lib.N46_2FinMeaA

/-!
# Node 60.3: one colour and one tail (`FinishStep`)

The root has one access, so every interval of accesses is free of late tips (`late_free`), and lies on one arm of a late comparison
(`one_arm`); so the chart is injective up to the boundary (`bdry_inj`). One colour occurs for arbitrarily large intervals (`one_col`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {d : Fusion} {B : Set Candidate}

theorem late_free (hF : Fused d) (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish) (a b : ℝ) :
    ∃ t₀ < Fusion.time d, ∀ t, t₀ < t → ∀ y ∈ Icc a b, Fusion.chart d (realPt y) ∉ later d t := by
  have hD := dsc_facts hF
  set K := (fun y : ℝ => dsc d y) '' Icc a b with hK
  have hKc : IsClosed K := (isCompact_Icc.image (dsc_real_cont hD)).isClosed
  have hp : (Fusion.r d).tip (Fusion.time d) ∉ K := by
    rintro ⟨y, -, e⟩
    refine hr y ?_
    rw [← hD.fin, ← show Fusion.chart d (pt y) = Fusion.chart d (realPt y) from rfl, ← hD.back y (real_clH y)]
    exact congrArg (fun z => diskToHalf d.u (pt z)) e
  have hn : (Fusion.r d).tip ⁻¹' Kᶜ ∈ 𝓝 (Fusion.time d) := (hKc.isOpen_compl.preimage hF.whole.tip_cont).mem_nhds hp
  obtain ⟨t₀, ht₀, h⟩ := exists_Ioc_subset_of_mem_nhds hn ⟨0, hF.marked.1.1⟩
  refine ⟨t₀, ht₀, fun t ht y hy hl => ?_⟩
  obtain ⟨s, hs, e⟩ := later_dsc hF hl
  exact h ⟨ht.trans_le hs.1, hs.2⟩ ⟨y, hy, e.symm⟩

theorem one_arm (hF : Fused d) (hlate : ∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t)
    (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish) {a b : ℝ} (hab : a ≤ b) :
    ∃ s, ∃ c ∈ B, ∃ t, Late d c t ∧ Runs (arm d c s) s (Fusion.chart d) (Icc a b) := by
  obtain ⟨t₀, ht₀, h⟩ := late_free hF hr a b
  obtain ⟨c, hc, t, ht, hL⟩ := hlate t₀ ht₀
  obtain ⟨s, hs⟩ := arcStep d c t (Icc a b) hF hL ordConnected_Icc ⟨a, le_rfl, hab⟩ (h t ht.1)
  exact ⟨s, c, hc, t, hL, hs⟩

theorem bdry_inj (hF : Fused d) (hlate : ∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t)
    (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish) :
    (∀ x y : ℝ, Fusion.chart d (realPt x) = Fusion.chart d (realPt y) → x = y) ∧ ∀ x : ℝ, Fusion.chart d (realPt x) ≠ pt 0 := by
  have key : ∀ x y : ℝ, x < y → Fusion.chart d (realPt x) ≠ Fusion.chart d (realPt y) := fun x y h e => by
    obtain ⟨s, c, -, t, hL, τ, h1, h2⟩ := one_arm hF hlate hr h.le
    have hx : x ∈ Icc x y := ⟨le_rfl, h.le⟩
    have hy : y ∈ Icc x y := ⟨h.le, le_rfl⟩
    have h3 := arm_simple hL s (Ioo_subset_Icc_self (h1 x hx).1) (Ioo_subset_Icc_self (h1 y hy).1)
      ((h1 x hx).2.trans (e.trans (h1 y hy).2.symm))
    have h4 : s.sign * τ y < s.sign * τ x := h2 hx hy h
    rw [h3] at h4; exact lt_irrefl _ h4
  refine ⟨fun x y e => ?_, fun x e => ?_⟩
  · rcases lt_trichotomy x y with h | h | h
    exacts [absurd e (key x y h), h, absurd e.symm (key y x h)]
  · obtain ⟨s, c, -, t, hL, τ, h1, -⟩ := one_arm hF hlate hr (le_refl x)
    have h2 := h1 x ⟨le_rfl, le_rfl⟩
    have h3 := arm_simple hL s (Ioo_subset_Icc_self h2.1) ⟨zero_le_one, le_rfl⟩ (h2.2.trans (e.trans (arm_finish hL s).symm))
    exact h2.1.2.ne h3

theorem chart_inj (hF : Fused d) (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish)
    (hi : ∀ x y : ℝ, Fusion.chart d (realPt x) = Fusion.chart d (realPt y) → x = y) : InjOn (Fusion.chart d) (closure half) := by
  have hext := hF.marked.2.1
  have hUh : Fusion.cell d ⊆ half := (cell_half d).trans sdiff_subset
  have hb : ∀ p ∈ half, ∀ q ∈ closure half, Fusion.chart d p = Fusion.chart d q → p = q := fun p hp q hq e => by
    have h1 := hext.1.2.2.1.mapsTo hp
    exact hext.1.2.2.1.injOn hp (N49_2Fin.half_of_img hext hUh hq (e ▸ h1)) e
  intro p hp q hq e
  rcases N5_2Fin.closure_half_cases' hp with h | rfl | ⟨x, rfl⟩
  · exact hb p h q hq e
  · rcases N5_2Fin.closure_half_cases' hq with h | rfl | ⟨y, rfl⟩
    · exact (hb q h _ hp e.symm).symm
    · rfl
    · rw [hF.marked.2.2.1] at e; exact absurd e.symm (hr y)
  · rcases N5_2Fin.closure_half_cases' hq with h | rfl | ⟨y, rfl⟩
    · exact (hb q h _ hp e.symm).symm
    · rw [hF.marked.2.2.1] at e; exact absurd e (hr x)
    · rw [hi x y e]

/-- **One colour for all intervals.** -/
theorem one_col (hF : Fused d) (hlate : ∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t)
    (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish) :
    ∃ s, ∀ a b : ℝ, ∃ c ∈ B, ∃ t, Late d c t ∧ Runs (arm d c s) s (Fusion.chart d) (Icc a b) := by
  by_contra hn
  push Not at hn
  obtain ⟨a, b, h1⟩ := hn .left
  obtain ⟨a', b', h2⟩ := hn .right
  set m := min a a'
  set M := max (max b b') m
  obtain ⟨s, c, hc, t, hL, hs⟩ := one_arm hF hlate hr (a := m) (b := M) (le_max_right _ _)
  cases s
  · exact h1 c hc t hL (hs.mono (Icc_subset_Icc (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _))))
  · exact h2 c hc t hL (hs.mono (Icc_subset_Icc (min_le_right _ _) ((le_max_right _ _).trans (le_max_left _ _))))

/-- A piece of the perimeter in the open half-plane. -/
theorem half_piece (s : Side) (hhalf : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) : ∃ r ∈ Ioo p q, per d s r ∈ half := by
  obtain ⟨p', h1, h2⟩ := exists_between hpq
  obtain ⟨q', h3, h4⟩ := exists_between h2
  have m1 : p' ∈ Ioo (0:ℝ) 1 := ⟨hp.trans_lt h1, h2.trans_le hq⟩
  have m2 : q' ∈ Ioo (0:ℝ) 1 := ⟨m1.1.trans h3, h4.trans_le hq⟩
  have hne : yy s p' ≠ yy s q' := fun e => h3.ne (yy_inj s m1 m2 e)
  obtain ⟨y, hy, hyh⟩ := hhalf (min (yy s p') (yy s q')) (max (yy s p') (yy s q')) (by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [(min_le_left _ _).trans_lt (h.trans_le (le_max_right _ _)), (min_le_right _ _).trans_lt (h.trans_le (le_max_left _ _))])
  have hsub : Icc p' q' ⊆ Ioo (0:ℝ) 1 := fun r hr => ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (a := p') (b := q') (f := yy s)
    (by rw [uIcc_of_le h3.le]; exact (yy_cont s).mono hsub) (show y ∈ uIcc _ _ from ⟨hy.1.le, hy.2.le⟩)
  rw [uIcc_of_le h3.le] at hr
  exact ⟨r, ⟨h1.trans_le hr.1, hr.2.trans_lt h4⟩, by rw [per_in (hsub hr), e]; exact hyh⟩

end IGBlueprint.Lib.N60_3Fin
