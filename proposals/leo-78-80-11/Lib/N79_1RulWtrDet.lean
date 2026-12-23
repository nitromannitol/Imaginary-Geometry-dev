import IGBlueprint.Lib.N79_1RulWtrRod

/-!
# Step 1b of 79.1, `TrackStep`: a complete disk, and the outer edge in the chart

`track_complete`: in the chart of a complete disk the line is on a half path. `real_gap`: a connected set of real points and infinity, which
contains infinity, has no point between two missing points. `edge_set`: the outer edge in the chart of the last disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulMov N79_1RulWll

variable {I : AnnularCut} {A L M : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ} {D : Chamber}

/-- The conclusion for one line. -/
def OnPath (D : Chamber) (L : Curve) : Prop := ∃ X : HalfPath, X.valid ∧ Function.Injective X.η ∧ ∃ c : ℝ≥0∞, 0 < c ∧
  ∃ t ∈ Ioc (0 : ℝ) 1, (t = 1 ∨ c = ⊤) ∧ (onward D L).part 0 t = (upTo X c).map D.chart

/-- The times of an initial piece. -/
theorem piece_times (hM : M.Simple) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (e : L = M.part 0 r) (he : D.enter ∈ L.trace) (hf : L.finish ≠ D.enter) :
    D.first L ∈ Ico (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter ∧ D.first M = r * D.first L ∧ ∀ s ∈ Icc (0 : ℝ) 1, L.run s = M.run (r * s) := by
  obtain ⟨h1, h2⟩ : D.first L ∈ Icc (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter := N17_2Step.firstTime_spec he
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, L.run s = M.run (r * s) := fun s hs => by rw [e]; exact N48_3Fin.part_run M ⟨hr.1.le, hr.2⟩ hs
  refine ⟨⟨h1.1, lt_of_le_of_ne h1.2 fun h => hf ?_⟩, h2, ?_, hrun⟩
  · rw [← h2, h]; rfl
  · have h3 : M.run (r * D.first L) = D.enter := by rw [← hrun _ h1]; exact h2
    show M.firstTime {D.enter} = _
    rw [← h3]
    exact first_eq hM ⟨mul_nonneg hr.1.le h1.1, by nlinarith [hr.1, hr.2, h1.1, h1.2]⟩

/-- **A complete disk.** -/
theorem track_complete (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hD : D ∈ complete I A second) (hm : D.marked)
    (hM : Walk I A second M) (hfar : ρ < (value (M.run 1)).re) (hT : Loose I A second M) (hL : L.Simple)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hLe : L = M.part 0 r) (he : D.enter ∈ L.trace) (hf : L.finish ≠ D.enter) : OnPath D L := by
  obtain ⟨u0, b1, hu, hb, hub, hin⟩ := walk_complete S hM hfar hD
  obtain ⟨a0, -, ha, hrun⟩ := piece_times hM.1 hr hLe he hf
  set u := D.first M
  set b := D.last M
  have hur : u < r := by rw [ha]; nlinarith [hr.1, a0.2]
  obtain ⟨sp, bc, bi, hroad⟩ := read_chart hm hM.1 u0.1 b1.2 hu hub fun x y hx hxy hy => by
    obtain ⟨t, ht, ht'⟩ := walk_loose S hM hfar hT (u0.1.trans hx) hxy (hy.trans b1.2)
    exact ⟨t, ht, hin t ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩ ht'⟩
  have huI : u ∈ Icc u b := ⟨le_rfl, hub.le⟩
  have hbI : b ∈ Icc u b := ⟨hub.le, le_rfl⟩
  have hbp : back D M b = pole := chart_inj hm (sp b hbI).1 N1_1.pole_mem_closure_half
    ((sp b hbI).2.trans (hb.trans (chart_strip hm).1.2.2.symm))
  obtain ⟨hv, Z⟩ := hroad (Ico u b) Ico_subset_Icc_self fun t ht h =>
    ht.2.ne (hM.1 ⟨u0.1.trans ht.1, ht.2.le.trans b1.2⟩ b1 (h.trans hb.symm))
  obtain ⟨X, hX, hi, hX1, hXw⟩ := path_through hub Z (by
    have h1 := (bc b hbI).mono_left (nhdsWithin_mono b (Ico_subset_Icc_self : Ico u b ⊆ Icc u b))
    rw [hbp, nhdsWithin_Ico_eq_nhdsLT hub] at h1
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hub] with t ht using (hv t ht).symm)
  have hpl : ∀ w ∈ Icc (0 : ℝ) 1, place X w = back D M (u + (b - u) * w) := fun w hw => by
    rcases hw.2.lt_or_eq with h | rfl
    · rw [hXw w ⟨hw.1, h⟩, hv _ ⟨by nlinarith [hw.1], by nlinarith⟩]
    · rw [hX1, mul_one, add_sub_cancel, hbp]
  have hd : 0 < b - u := by linarith
  set v := min 1 ((r - u) / (b - u)) with hvd
  have hv0 : 0 < v := lt_min one_pos (div_pos (by linarith) hd)
  have hv1 : v ≤ 1 := min_le_left _ _
  have hv2 : (b - u) * v ≤ r - u := by
    have := min_le_right 1 ((r - u) / (b - u))
    rw [← hvd, le_div_iff₀ hd] at this; linarith
  obtain ⟨c, hc, hc'⟩ := track_curve (D := D) (L := L) (v := v) (θ := fun w => (u + (b - u) * w) / r) hL hX hi (chart_cont hm) ⟨hv0, hv1⟩
    (by show (u + (b - u) * 0) / r = _; rw [mul_zero, add_zero, ha, mul_div_cancel_left₀ _ hr.1.ne'])
    (by fun_prop) (fun x _ y _ hxy => by
      show (u + (b - u) * x) / r < (u + (b - u) * y) / r
      exact div_lt_div_of_pos_right (by nlinarith) hr.1) a0.1
    (by show (u + (b - u) * v) / r ≤ 1; rw [div_le_one hr.1]; linarith)
    (by
      rcases min_choice 1 ((r - u) / (b - u)) with h | h
      · exact Or.inl h
      · right; show (u + (b - u) * v) / r = 1
        rw [hvd, h, mul_div_cancel₀ _ hd.ne', add_sub_cancel, div_self hr.1.ne'])
    fun w hw => by
      have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hv1⟩
      have h1 : 0 ≤ u + (b - u) * w := add_nonneg u0.1 (mul_nonneg hd.le hw.1)
      have h2 : u + (b - u) * w ≤ r := by nlinarith [hw.2]
      rw [hrun _ ⟨div_nonneg h1 hr.1.le, (div_le_one hr.1).2 h2⟩, mul_div_cancel₀ _ hr.1.ne', hpl w hw1]
      exact (sp _ ⟨by nlinarith [hw.1], by nlinarith [hw1.2]⟩).2.symm
  exact ⟨X, hX, hi, c, hc, hc'⟩

/-! ### The outer edge in the chart -/

/-- Real points and infinity: no point between two missing points. -/
theorem real_gap {T : Set Sph} (hT : IsPreconnected T) (hp : pole ∈ T) (hr : ∀ z : ℂ, pt z ∈ T → z.im = 0) {a c x : ℝ} (ha : pt (a : ℂ) ∉ T)
    (hc : pt (c : ℂ) ∉ T) (hx : x ∈ Ioo a c) : pt (x : ℂ) ∉ T := by
  intro hxT
  have hO : IsOpen (pt '' {z : ℂ | a < z.re ∧ z.re < c}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
  have hC : IsClosed ((fun y : ℝ => pt (y : ℂ)) '' Icc a c) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have real : ∀ z : ℂ, pt z ∈ T → z = (z.re : ℂ) := fun z hz => Complex.ext (by simp) (by simpa using hr z hz)
  obtain ⟨y, hy, ⟨z, hz, rfl⟩, hy2⟩ := hT _ _ hO hC.isOpen_compl (fun y hy => by
    rcases eq_or_ne y pole with rfl | h
    · exact Or.inr fun ⟨t, _, ht⟩ => OnePoint.coe_ne_infty _ ht
    · obtain ⟨z, rfl⟩ := exists_pt h
      have hz := real z hy
      by_cases h1 : z.re ∈ Icc a c
      · refine Or.inl ⟨z, ⟨lt_of_le_of_ne h1.1 fun h' => ha ?_, lt_of_le_of_ne h1.2 fun h' => hc ?_⟩, rfl⟩
        · rw [h', ← hz]; exact hy
        · rw [← h', ← hz]; exact hy
      · refine Or.inr fun ⟨t, ht, ht'⟩ => h1 ?_
        have : (t : ℂ) = z := OnePoint.coe_injective ht'
        rw [← this]; exact ht) ⟨_, hxT, x, ⟨by simpa using hx.1, by simpa using hx.2⟩, rfl⟩
    ⟨pole, hp, fun ⟨t, _, ht⟩ => OnePoint.coe_ne_infty _ ht⟩
  exact hy2 ⟨z.re, ⟨hz.1.le, hz.2.le⟩, by show pt _ = _; rw [← real z hy]⟩

/-- The real points of the outer edge in the chart. -/
def edgeSet (I : AnnularCut) (D : Chamber) : Set ℝ := {x | D.chart (pt (x : ℂ)) ∈ I.oneEdge}

/-- **The outer edge in the chart** of the last disk consists of real points, and it is a neighbourhood of infinity cut off on each side. -/
theorem edge_set (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hD : IsLast I A second D) (hm : D.marked) :
    IsClosed (edgeSet I D) ∧ (0 : ℝ) ∉ edgeSet I D ∧ (∀ x ∈ edgeSet I D, 0 < x → ∀ y, x ≤ y → y ∈ edgeSet I D) ∧
      (∀ x ∈ edgeSet I D, x < 0 → ∀ y ≤ x, y ∈ edgeSet I D) ∧ ∀ z : ℂ, 0 ≤ z.im → D.chart (pt z) ∈ I.oneEdge → z.im = 0 ∧ z.re ∈ edgeSet I D := by
  obtain ⟨-, hp, hn⟩ := S.last_spec hD
  obtain ⟨V, -, -, -, hU, -⟩ := last_region S hD
  have hre : ∀ x : ℝ, pt (x : ℂ) ∈ closure half := fun x => N59_2Fin.pt_mem_closure (by simp)
  have him : ∀ z : ℂ, pt z ∈ closure half → D.chart (pt z) ∈ I.oneEdge → z.im = 0 := fun z hz h => by
    refine le_antisymm (not_lt.1 fun h' => ?_) (N59_2Fin.closure_half_im hz)
    have h1 : D.chart (pt z) ∈ D.U := by rw [← (chart_strip hm).1.1.1.2.2.1.image_eq]; exact ⟨_, ⟨z, h', rfl⟩, rfl⟩
    rw [hU] at h1
    obtain ⟨w, hw, hw'⟩ := h1
    obtain ⟨w', h2, h3⟩ := h
    have h4 : w = w' := OnePoint.coe_injective (hw'.trans h3.symm)
    have h5 : w'.re = I.modulus := h2
    have h6 : w.re < I.modulus := hw.2
    rw [h4, h5] at h6; exact lt_irrefl _ h6
  have h0 : (0 : ℝ) ∉ edgeSet I D := fun h => hn (by
    have h' : D.chart (pt ((0 : ℝ) : ℂ)) ∈ I.oneEdge := h
    rwa [Complex.ofReal_zero, chart_zero hm] at h')
  -- the connected set
  set T : Set Sph := InverseOn D.chart (closure half) '' (closure D.U ∩ I.oneEdge) with hTd
  have hTm : ∀ z ∈ closure half, z ∈ T ↔ D.chart z ∈ I.oneEdge := fun z hz => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : D.chart (InverseOn D.chart (closure half) w) = w := (N14_1.inverseOn_spec (by rw [chart_onto hm]; exact hw.1)).2
      rw [h1]; exact hw.2
    · intro h
      have h1 : D.chart z ∈ D.chart '' closure half := ⟨z, hz, rfl⟩
      obtain ⟨h2, h3⟩ := N14_1.inverseOn_spec h1
      exact ⟨_, ⟨chart_image hm h1, h⟩, chart_inj hm h2 hz h3⟩
  have hTh : T ⊆ closure half := by
    rintro _ ⟨w, hw, rfl⟩
    exact (N14_1.inverseOn_spec (by rw [chart_onto hm]; exact hw.1)).1
  have hTc : IsPreconnected T := (edge_conn S hD).image _
    ((N14_1.continuousOn_inverseOn isCompact_half (chart_cont hm) (chart_inj hm)).mono (by rw [chart_onto hm]; exact inter_subset_left))
  have hTp : pole ∈ T := (hTm _ N1_1.pole_mem_closure_half).2 (by rw [(chart_strip hm).1.2.2]; exact hD.2)
  have hTr : ∀ z : ℂ, pt z ∈ T → z.im = 0 := fun z hz => him z (hTh hz) ((hTm _ (hTh hz)).1 hz)
  have mem : ∀ x : ℝ, pt (x : ℂ) ∈ T ↔ x ∈ edgeSet I D := fun x => hTm _ (hre x)
  refine ⟨?_, h0, fun x hx h y hy => ?_, fun x hx h y hy => ?_, fun z hz h => ?_⟩
  · have e1 : edgeSet I D = (fun x : ℝ => D.chart (pt (x : ℂ))) ⁻¹' edge' I := by
      ext x
      constructor
      · exact fun h => Or.inr h
      · intro h
        refine Or.resolve_left h fun h' => hp ?_
        have h' : D.chart (pt (x : ℂ)) = pole := h'
        rw [← h']; exact chart_image hm ⟨_, hre x, rfl⟩
    rw [e1]
    exact (isClosed_edge' I).preimage ((chart_cont hm).comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hre)
  · by_contra hn'
    exact real_gap hTc hTp hTr ((mem 0).not.2 h0) ((mem y).not.2 hn') ⟨h, lt_of_le_of_ne hy fun h' => hn' (h' ▸ hx)⟩ ((mem x).2 hx)
  · by_contra hn'
    exact real_gap hTc hTp hTr ((mem y).not.2 hn') ((mem 0).not.2 h0) ⟨lt_of_le_of_ne hy fun h' => hn' (h' ▸ hx), h⟩ ((mem x).2 hx)
  · have h1 := him z (N59_2Fin.pt_mem_closure hz) h
    have h2 : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h1)
    exact ⟨h1, by show D.chart (pt (z.re : ℂ)) ∈ I.oneEdge; rw [← h2]; exact h⟩

end IGBlueprint.Lib.N79_1RulWtr
