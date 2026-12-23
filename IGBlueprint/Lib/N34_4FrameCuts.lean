import IGBlueprint.Lib.N27_3K10
import IGBlueprint.Lib.N28_4FinRule

/-!
# Node 34.4: the rational frame at a contact

`frame_cuts` is a statement on two paths only. The path `x` reaches the path `w` at `x p = w q`, both
first visits; `x` leaves `w` arbitrarily late before `p`, and the contacts before are met in the same
order. Then there are rational cuts with a frame in a bounded listed region, and a first contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (pass)

private theorem extend_right {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hab : a ≤ b) (h : ∀ r ∈ Icc a b, f r ∈ U) :
    ∃ c > b, ∀ r ∈ Icc a c, f r ∈ U := by
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1
    (hf.continuousAt.preimage_mem_nhds (hU.mem_nhds (h b ⟨hab, le_rfl⟩)))
  refine ⟨b + e/2, by linarith, fun r hr => ?_⟩
  rcases le_or_gt r b with h1 | h1
  · exact h r ⟨hr.1, h1⟩
  · exact hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hr.2])

private theorem past_sub {x : ℝ → ℂ} (xc : Continuous x) (a b : ℝ) :
    (pass x).earlier b ⊆ closure (x '' Iic a) ∪ x '' Icc a b := by
  refine closure_minimal ?_ (isClosed_closure.union (isCompact_Icc.image xc).isClosed)
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total r a with h | h
  · exact Or.inl (subset_closure ⟨r, h, rfl⟩)
  · exact Or.inr ⟨r, ⟨h, hr.2⟩, rfl⟩

/-- FACT 3 (the rational frame; two paths only, no field). -/
theorem frame_cuts {x w : ℝ → ℂ} {p q : ℝ} (xc : Continuous x) (wc : Continuous w)
    (xa : N28_2Fin.LocArc x p) (wa : N28_2Fin.LocArc w q) (hm : w q = x p)
    (hfx : ∀ r < p, x p ∉ (pass x).earlier r) (hfw : ∀ r < q, w q ∉ (pass w).earlier r)
    (hoff : ∃ η > 0, ∀ r < p, ∃ r' ∈ Ioo r p, x r' ∉ w '' Icc (q - η) (q + η))
    (hmono : ∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η),
      ∀ ρ' ∈ Icc (q - η) (q + η), x r = w ρ → x r' = w ρ' → r < r' → ρ < ρ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₀ s₁ t₀ t₁ : ℚ) (T s' t' : ℝ), (s₀ : ℝ) ∈ Ioo (q - ε) q ∧ (s₁ : ℝ) ∈ Ioo q (q + ε) ∧
      (t₀ : ℝ) ∈ Ioo (p - ε) p ∧ (t₁ : ℝ) ∈ Ioo p (p + ε) ∧
      (∃ D₀ ∈ N27_5Fin.regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points (⊤ : Window) ∧
        N27_3Fin.Frm D₀ (pass w) (pass x) s₀ s₁ t₀ t₁) ∧
      T ∈ Ioo (t₀ : ℝ) t₁ ∧ w s₁ ∉ x '' Icc (t₀ : ℝ) T ∧ s' ∈ Ioo (s₀ : ℝ) s₁ ∧
      t' ∈ Ioc (t₀ : ℝ) T ∧ w s' = x t' ∧
      (∀ v ∈ Ioo (t₀ : ℝ) t', x v ∉ w '' Icc (s₀ : ℝ) s₁) ∧ p ∈ Icc (t₀ : ℝ) T := by
  obtain ⟨dx, hdx, -, hxi⟩ := xa
  obtain ⟨dw, hdw, -, hwi⟩ := wa
  obtain ⟨η1, hη1, hoff⟩ := hoff
  obtain ⟨η2, hη2, hmono⟩ := hmono
  obtain ⟨δ0, hδ0, d1, d2, d3, d4, d5⟩ : ∃ δ0 > 0, δ0 ≤ dx ∧ δ0 ≤ dw ∧ δ0 ≤ η1 ∧ δ0 < η2 ∧
      δ0 < ε := by
    refine ⟨min (min (min dx dw) (min η1 (η2/2))) (ε/2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (lt_min hdx hdw) (lt_min hη1 (by linarith))) (by linarith)
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact lt_of_le_of_lt
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hxi' : InjOn x (Icc (p - δ0) (p + δ0)) :=
    hxi.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hwi' : InjOn w (Icc (q - δ0) (q + δ0)) :=
    hwi.mono (Icc_subset_Icc (by linarith) (by linarith))
  set F := closure (w '' Iic (q - δ0)) with hFdef
  set G := closure (x '' Iic (p - δ0)) with hGdef
  have hF : x p ∉ F := fun h => by
    refine hfw (q - δ0) (by linarith) (closure_mono ?_ (hm ▸ h))
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, ⟨mem_univ _, hr⟩, rfl⟩
  have hG : x p ∉ G := fun h => by
    refine hfx (p - δ0) (by linarith) (closure_mono ?_ h)
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, ⟨mem_univ _, hr⟩, rfl⟩
  have hU : (F ∪ G)ᶜ ∈ 𝓝 (x p) :=
    (isClosed_closure.union isClosed_closure).isOpen_compl.mem_nhds (fun h => h.elim hF hG)
  obtain ⟨D, hD, hDo, hpD, hDW⟩ := N27_3K10.exists_small_region (c := x p)
    (W := ball (x p) 1 ∩ (F ∪ G)ᶜ) (inter_mem (ball_mem_nhds _ one_pos) hU)
  have hDb : Bornology.IsBounded D :=
    isBounded_ball.subset ((subset_closure.trans hDW).trans inter_subset_left)
  have hDF : ∀ z ∈ D, z ∉ F ∧ z ∉ G := fun z hz =>
    ⟨fun h => (hDW (subset_closure hz)).2 (Or.inl h),
      fun h => (hDW (subset_closure hz)).2 (Or.inr h)⟩
  -- short intervals inside the region
  obtain ⟨a1, ha1, h1⟩ := Metric.mem_nhds_iff.1
    (xc.continuousAt.preimage_mem_nhds (hDo.mem_nhds hpD))
  obtain ⟨a2, ha2, h2⟩ := Metric.mem_nhds_iff.1
    (wc.continuousAt.preimage_mem_nhds (hDo.mem_nhds (show w q ∈ D by rw [hm]; exact hpD)))
  obtain ⟨δ1, hδ1, e1, e2, e3⟩ : ∃ δ1 > 0, δ1 < a1 ∧ δ1 < a2 ∧ δ1 < δ0 := by
    have h12 : 0 < min a1 a2 := lt_min ha1 ha2
    refine ⟨min (min a1 a2 / 2) (δ0/2), lt_min (by linarith) (by linarith), ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left a1 a2])
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right a1 a2])
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hx1 : ∀ r ∈ Icc (p - δ1) (p + δ1), x r ∈ D := fun r hr => h1 (by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hr.1, hr.2])
  have hw1 : ∀ r ∈ Icc (q - δ1) (q + δ1), w r ∈ D := fun r hr => h2 (by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hr.1, hr.2])
  -- near `p`, the contacts are near `q`
  have hfar : ∀ᶠ r in 𝓝 p, x r ∉ w '' (Icc (q - δ0) (q + δ0) \ Ioo (q - δ1) (q + δ1)) := by
    have hK : IsCompact (w '' (Icc (q - δ0) (q + δ0) \ Ioo (q - δ1) (q + δ1))) :=
      (isCompact_Icc.diff isOpen_Ioo).image wc
    refine xc.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨ρ, hρ, e⟩
    have : ρ = q := hwi' hρ.1 ⟨by linarith, by linarith⟩ (by rw [e, hm])
    exact hρ.2 (this ▸ ⟨by linarith, by linarith⟩)
  obtain ⟨a3, ha3, h3⟩ := Metric.mem_nhds_iff.1 hfar
  obtain ⟨δ2, hδ2, f1, f2⟩ : ∃ δ2 > 0, δ2 < a3 ∧ δ2 ≤ δ1 :=
    ⟨min (a3/2) δ1, lt_min (by linarith) hδ1,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  -- the first cut of `x`, off `w`
  obtain ⟨t0, ht0a, ht0b⟩ : ∃ t0 : ℚ, (t0 : ℝ) ∈ Ioo (p - δ2) p ∧
      x t0 ∉ w '' Icc (q - δ0) (q + δ0) := by
    obtain ⟨r', hr', hr'w⟩ := hoff (p - δ2) (by linarith)
    have hne : (Ioo (p - δ2) p ∩ x ⁻¹' (w '' Icc (q - δ0) (q + δ0))ᶜ).Nonempty :=
      ⟨r', hr', fun h => hr'w (image_mono (Icc_subset_Icc (by linarith) (by linarith)) h)⟩
    have hop : IsOpen (Ioo (p - δ2) p ∩ x ⁻¹' (w '' Icc (q - δ0) (q + δ0))ᶜ) :=
      isOpen_Ioo.inter ((isCompact_Icc.image wc).isClosed.isOpen_compl.preimage xc)
    obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open hop hne
    exact ⟨t, ht.1, ht.2⟩
  set A := Icc (q - δ0) (q + δ0) ∩ w ⁻¹' (x '' Icc (p - δ0) t0) with hAdef
  set B := Icc (q - δ0) (q + δ0) ∩ w ⁻¹' (x '' Icc (t0 : ℝ) p) with hBdef
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right ((isCompact_Icc.image xc).isClosed.preimage wc)
  have hBc : IsCompact B :=
    isCompact_Icc.inter_right ((isCompact_Icc.image xc).isClosed.preimage wc)
  have hqB : q ∈ B := ⟨⟨by linarith, by linarith⟩, p, ⟨ht0a.2.le, le_rfl⟩, hm.symm⟩
  have hBmem : sInf B ∈ B := hBc.sInf_mem ⟨q, hqB⟩
  set b0 := sInf B with hb0def
  have hb0q : b0 ≤ q := csInf_le hBc.bddBelow hqB
  have hb0 : q - δ1 < b0 := by
    obtain ⟨hI, r, hr, e⟩ := hBmem
    by_contra hle
    refine h3 (show r ∈ ball p a3 by
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hr.1, hr.2, ht0a.1]) ⟨b0, ⟨hI, fun h => hle h.1⟩, e.symm⟩
  have hAB : ∀ a ∈ A, a < b0 := by
    rintro a ⟨haI, r, hr, e⟩
    obtain ⟨hbI, r1, hr1, e'⟩ := hBmem
    have hrr : r < r1 := by
      rcases (hr.2.trans hr1.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have er : r = t0 := le_antisymm hr.2 (hr1.1.trans h.ge)
        exact ht0b ⟨a, haI, by rw [← e, er]⟩
    exact hmono r ⟨by linarith [hr.1], by linarith [hr.2, ht0a.2]⟩
      r1 ⟨by linarith [hr1.1, ht0a.1], hr1.2⟩
      a ⟨by linarith [haI.1], by linarith [haI.2]⟩
      b0 ⟨by linarith [hbI.1], by linarith [hbI.2]⟩ e e' hrr
  -- the first cut of `w`, between the earlier and the later contacts
  have hMc : IsCompact (insert (q - δ1) A) := hAc.insert _
  have hM : sSup (insert (q - δ1) A) < b0 := by
    rcases hMc.sSup_mem (insert_nonempty _ _) with h | h
    · rw [h]; exact hb0
    · exact hAB _ h
  obtain ⟨s0, hs0a, hs0b⟩ := exists_rat_btwn hM
  have hs0A : ∀ a ∈ A, a < s0 := fun a ha =>
    (le_csSup hMc.bddAbove (mem_insert_of_mem _ ha)).trans_lt hs0a
  have hs0l : q - δ1 < s0 := (le_csSup hMc.bddAbove (mem_insert _ _)).trans_lt hs0a
  have hs0q : (s0 : ℝ) < q := hs0b.trans_le hb0q
  have sep1 : ∀ r ∈ Icc (t0 : ℝ) p, x r ∉ w '' Icc (q - δ0) s0 := by
    rintro r hr ⟨ρ, hρ, e⟩
    have : ρ ∈ B := ⟨⟨hρ.1, by linarith [hρ.2]⟩, r, hr, e.symm⟩
    exact (hs0b.trans_le (csInf_le hBc.bddBelow this)).not_ge hρ.2
  have sep2 : ∀ ρ ∈ Icc (s0 : ℝ) q, w ρ ∉ x '' Icc (p - δ0) t0 := fun ρ hρ h =>
    (hs0A ρ ⟨⟨by linarith [hρ.1], by linarith [hρ.2]⟩, h⟩).not_ge hρ.1
  -- the second cuts
  obtain ⟨c1, hc1, h1x⟩ := extend_right xc (U := (w '' Icc (q - δ0) s0)ᶜ)
    (isCompact_Icc.image wc).isClosed.isOpen_compl ht0a.2.le sep1
  obtain ⟨t1, ht1a, ht1b⟩ := exists_rat_btwn (lt_min hc1 (show p < p + δ1 by linarith))
  obtain ⟨c2, hc2, h2w⟩ := extend_right wc (U := (x '' Icc (p - δ0) t0)ᶜ)
    (isCompact_Icc.image xc).isClosed.isOpen_compl hs0q.le sep2
  obtain ⟨s1, hs1a, hs1b⟩ := exists_rat_btwn (lt_min hc2 (show q < q + δ1 by linarith))
  rw [lt_min_iff] at ht1b hs1b
  have hxD : ∀ r ∈ Icc (t0 : ℝ) t1, x r ∈ D := fun r hr =>
    hx1 r ⟨by linarith [hr.1, ht0a.1], by linarith [hr.2, ht1b.2]⟩
  have hwD : ∀ r ∈ Icc (s0 : ℝ) s1, w r ∈ D := fun r hr =>
    hw1 r ⟨by linarith [hr.1], by linarith [hr.2, hs1b.2]⟩
  have sep1' : ∀ r ∈ Icc (t0 : ℝ) t1, x r ∉ w '' Icc (q - δ0) s0 := fun r hr =>
    h1x r ⟨hr.1, hr.2.trans ht1b.1.le⟩
  have sep2' : ∀ r ∈ Icc (s0 : ℝ) s1, w r ∉ x '' Icc (p - δ0) t0 := fun r hr =>
    h2w r ⟨hr.1, hr.2.trans hs1b.1.le⟩
  have hwI : Icc (s0 : ℝ) s1 ⊆ Icc (q - δ0) (q + δ0) :=
    Icc_subset_Icc (by linarith) (by linarith [hs1b.2])
  have hxI : Icc (t0 : ℝ) t1 ⊆ Icc (p - δ0) (p + δ0) :=
    Icc_subset_Icc (by linarith [ht0a.1]) (by linarith [ht1b.2])
  have pastw : (pass w).earlier s0 ⊆ F ∪ w '' Icc (q - δ0) s0 := past_sub wc _ _
  have pastx : (pass x).earlier t0 ⊆ G ∪ x '' Icc (p - δ0) t0 := past_sub xc _ _
  have frm : N27_3Fin.Frm D (pass w) (pass x) s0 s1 t0 t1 := by
    refine ⟨hs0q.trans hs1a, ht0a.2.trans ht1a, mem_univ _, mem_univ _, hwi'.mono hwI,
      hxi'.mono hxI, image_subset_iff.2 hwD, image_subset_iff.2 hxD, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨q, ⟨hs0q, hs1a⟩, p, ⟨ht0a.2, ht1a⟩, hm⟩⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ h
      rcases pastw h with h | ⟨ρ, hρ, e⟩
      · exact (hDF _ (hwD v ⟨hv.1.le, hv.2⟩)).1 h
      · have : ρ = v := hwi' ⟨hρ.1, by linarith [hρ.2]⟩ (hwI ⟨hv.1.le, hv.2⟩) e
        linarith [hv.1, hρ.2]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ h
      rcases pastx h with h | ⟨ρ, hρ, e⟩
      · exact (hDF _ (hxD v ⟨hv.1.le, hv.2⟩)).2 h
      · have : ρ = v := hxi' ⟨hρ.1, by linarith [hρ.2, ht0a.2]⟩ (hxI ⟨hv.1.le, hv.2⟩) e
        linarith [hv.1, hρ.2]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ h
      rcases pastx h with h | h
      · exact (hDF _ (hwD v hv)).2 h
      · exact sep2' v hv h
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ h
      rcases pastw h with h | h
      · exact (hDF _ (hxD v hv)).1 h
      · exact sep1' v hv h
    · refine ⟨w (q - δ0), subset_closure ⟨q - δ0, ⟨mem_univ _, ?_⟩, rfl⟩, fun h =>
        (hDF _ h).1 (subset_closure ⟨q - δ0, le_refl (q - δ0), rfl⟩)⟩
      show q - δ0 ≤ (s0 : ℝ)
      linarith
    · refine ⟨x (p - δ0), subset_closure ⟨p - δ0, ⟨mem_univ _, ?_⟩, rfl⟩, fun h =>
        (hDF _ h).2 (subset_closure ⟨p - δ0, le_refl (p - δ0), rfl⟩)⟩
      show p - δ0 ≤ (t0 : ℝ)
      linarith [ht0a.1]
  -- the first contact
  set C := Icc (t0 : ℝ) p ∩ x ⁻¹' (w '' Icc (s0 : ℝ) s1) with hCdef
  have hCc : IsCompact C :=
    isCompact_Icc.inter_right ((isCompact_Icc.image wc).isClosed.preimage xc)
  have hpC : p ∈ C := ⟨⟨ht0a.2.le, le_rfl⟩, q, ⟨hs0q.le, hs1a.le⟩, hm⟩
  obtain ⟨⟨ht'1, ht'2⟩, s', hs', e'⟩ := hCc.sInf_mem ⟨p, hpC⟩
  have hs1out : w s1 ∉ x '' Icc (t0 : ℝ) p := by
    rintro ⟨r, hr, e⟩
    rcases hr.2.lt_or_eq with h | h
    · have := hmono r ⟨by linarith [hr.1, ht0a.1], hr.2⟩ p ⟨by linarith, le_rfl⟩
        s1 ⟨by linarith, by linarith [hs1b.2]⟩ q ⟨by linarith, by linarith⟩ e hm.symm h
      linarith
    · have : (s1 : ℝ) = q := hwi' (hwI ⟨(hs0q.trans hs1a).le, le_rfl⟩)
        ⟨by linarith, by linarith⟩ (by rw [← e, h, hm])
      linarith
  obtain ⟨c3, hc3, h3x⟩ := extend_right xc (U := {w s1}ᶜ) isOpen_compl_singleton ht0a.2.le
    (fun r hr h => hs1out ⟨r, hr, h⟩)
  have h4 : p < min c3 t1 := lt_min hc3 ht1a
  set T := (p + min c3 t1) / 2 with hT
  have hpT : p < T := by rw [hT]; linarith
  have hTc : T < c3 := by rw [hT]; linarith [min_le_left c3 (t1 : ℝ)]
  have hTt : T < t1 := by rw [hT]; linarith [min_le_right c3 (t1 : ℝ)]
  refine ⟨s0, s1, t0, t1, T, s', sInf C, ⟨by linarith, hs0q⟩, ⟨hs1a, by linarith [hs1b.2]⟩,
    ⟨by linarith [ht0a.1], ht0a.2⟩, ⟨ht1a, by linarith [ht1b.2]⟩,
    ⟨D, hD, hDb, fun _ _ => trivial, frm⟩, ⟨ht0a.2.trans hpT, hTt⟩, ?_, ⟨?_, ?_⟩,
    ⟨?_, ht'2.trans hpT.le⟩, e', ?_, ⟨ht0a.2.le, hpT.le⟩⟩
  · rintro ⟨r, hr, e⟩
    exact h3x r ⟨hr.1, hr.2.trans hTc.le⟩ e
  · exact lt_of_le_of_ne hs'.1 fun h => sep1 (sInf C) ⟨ht'1, ht'2⟩
      ⟨s0, ⟨by linarith, le_rfl⟩, by rw [h, e']⟩
  · exact lt_of_le_of_ne hs'.2 fun h => hs1out ⟨sInf C, ⟨ht'1, ht'2⟩, by rw [← e', h]⟩
  · exact lt_of_le_of_ne ht'1 fun h => ht0b (image_mono hwI ⟨s', hs', by rw [e', ← h]⟩)
  · intro v hv h
    exact (csInf_le hCc.bddBelow ⟨⟨hv.1.le, hv.2.le.trans ht'2⟩, h⟩).not_gt hv.2

end IGBlueprint.Lib.N34_4
