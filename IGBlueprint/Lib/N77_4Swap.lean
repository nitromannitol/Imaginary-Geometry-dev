import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.S29LiftsData

/-! # 77.4, first half: exchanging the arc between the two stubs

A line `a1` which agrees with the line `a2` outside a middle stretch, where the middle stretch
misses the line `b`, is ordered with `b` if `a2` is. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Swap

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

theorem isClosedEmbedding_of_proper {f : ℝ → ℂ} (h : ProperLine f) : IsClosedEmbedding f := by
  have key : ∀ l : Filter ℝ, Tendsto (fun t => |(f t).re|) l atTop → Tendsto f l (cocompact ℂ) := by
    intro l hl
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (f t)) hl
  have hp : IsProperMap f := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨h.cont, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    exact (key _ (tendsto_abs_atBot_atTop.comp h.lo)).sup (key _ (tendsto_abs_atTop_atTop.comp h.hi))
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap h.cont h.inj hp.isClosedMap

/-- A continuous injective time correspondence on a closed unit interval becomes an
increasing reparametrization after rescaling its two endpoint values. The endpoints may
be in either order. -/
private theorem exists_normalized_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval)
    (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval,
      R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Function.Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring


/-- An arc of one line which lies on a second proper line is an arc of the second one. -/
theorem arc_transfer {f1 f2 : ℝ → ℂ} (h1 : ProperLine f1) (h2 : ProperLine f2) {x y : ℝ} (hxy : x < y)
    (hin : ∀ u ∈ Icc x y, f1 u ∈ range f2) : ∃ x' y', x' < y' ∧ f1 '' Icc x y = f2 '' Icc x' y' := by
  set K := f1 '' Icc x y with hK
  have hKr : K ⊆ range f2 := by
    rintro z ⟨u, hu, rfl⟩
    exact hin u hu
  have hKc : IsCompact K := isCompact_Icc.image h1.cont
  have hKp : IsPreconnected K := isPreconnected_Icc.image _ h1.cont.continuousOn
  have hemb := isClosedEmbedding_of_proper h2
  have himg : f2 '' (f2 ⁻¹' K) = K := image_preimage_eq_of_subset hKr
  have hne : (f2 ⁻¹' K).Nonempty := by
    obtain ⟨t, ht⟩ := hin x (left_mem_Icc.2 hxy.le)
    exact ⟨t, by rw [mem_preimage, ht]; exact mem_image_of_mem _ (left_mem_Icc.2 hxy.le)⟩
  have hpc : IsPreconnected (f2 ⁻¹' K) := by
    rw [← hemb.isInducing.isPreconnected_image, himg]; exact hKp
  have hcpt : IsCompact (f2 ⁻¹' K) := hemb.isCompact_preimage hKc
  have heq := eq_Icc_of_connected_compact ⟨hne, hpc⟩ hcpt
  refine ⟨sInf (f2 ⁻¹' K), sSup (f2 ⁻¹' K), ?_, ?_⟩
  · have hle : sInf (f2 ⁻¹' K) ≤ sSup (f2 ⁻¹' K) := csInf_le_csSup hne hcpt.bddBelow hcpt.bddAbove
    refine lt_of_le_of_ne hle fun he => ?_
    rw [he, Icc_self] at heq
    have e : ∀ u ∈ Icc x y, f1 u = f2 (sSup (f2 ⁻¹' K)) := by
      intro u hu
      have : f1 u ∈ f2 '' (f2 ⁻¹' K) := by rw [himg]; exact mem_image_of_mem _ hu
      rw [heq, image_singleton] at this
      exact this
    exact hxy.ne (h1.inj (by rw [e x (left_mem_Icc.2 hxy.le), e y (right_mem_Icc.2 hxy.le)]))
  · rw [← heq, himg]

/-- No arc of `f` runs along `g`. -/
def NoRun (f g : ℝ → ℂ) : Prop := ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g

theorem noRun_of_no_sharedAny {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hIa : a.I = univ) (hIb : b.I = univ) (h : ¬ a.sharedAny b) : NoRun a.pos b.pos := by
  intro s t hst hsub
  apply h
  let R := Function.invFun b.pos ∘ a.pos
  have hs : b.pos (R s) = a.pos s := Function.invFun_eq (hsub (mem_image_of_mem _ ⟨le_rfl, hst.le⟩))
  have ht : b.pos (R t) = a.pos t := Function.invFun_eq (hsub (mem_image_of_mem _ ⟨hst.le, le_rfl⟩))
  refine ⟨s, by simp [hIa], t, by simp [hIa], R s, by simp [hIb], R t, by simp [hIb], hst, ?_, ?_⟩
  · intro he
    exact hst.ne (ha.inj (by rw [← hs, ← ht, he]))
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Function.Injective ATime := by
    intro u v he
    exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have hst' : 0 ≤ t-s := sub_nonneg.2 hst.le
    have h1 : 0 ≤ (t-s)*u := mul_nonneg hst' hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right hst' hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let Q := Function.invFun b.pos ∘ a.pos ∘ ATime
  have hQ (u : ℝ) (hu : u ∈ unitInterval) : b.pos (Q u) = a.pos (ATime u) :=
    Function.invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hQc : ContinuousOn Q unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu =>
      hsub (mem_image_of_mem _ (hMap hu))
  have hQi : InjOn Q unitInterval := by
    intro u hu v hv he
    apply hAi
    apply ha.inj
    rw [← hQ u hu, ← hQ v hv, he]
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_normalized_clock hQc hQi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)),
    hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (Q 0 + (Q 1 - Q 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (Q 0 + (Q 1 - Q 0) * (e u : ℝ)))
    rw [← he u, hQ u u.2]
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (Q 0) (Q 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  have e0 : Q 0 = R s := by simp [Q, R, ATime]
  have e1 : Q 1 = R t := by
    have he : ATime 1 = t := by dsimp [ATime]; ring
    exact congrArg (Function.invFun b.pos ∘ a.pos) he
  rw [← e0, ← e1, haeq, hbeq]
  exact Quot.sound hcost

/-- Equal pieces of two proper lines: the first arc lies on the second line. -/
theorem arc_of_piece_eq {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) {x y x' y' : ℝ}
    (hxy : x < y) (he : a.piece x y = b.piece x' y') : a.pos '' Icc x y ⊆ range b.pos := by
  have hc : ∀ (c : Passage), ProperLine c.pos → ∀ p q : ℝ,
      (c.piece p q).trace = (fun u => pt (c.pos (p+(q-p)*u))) '' unitInterval := by
    intro c hc p q
    have hpt : Continuous pt := OnePoint.continuous_coe
    exact N4_1.trace_ofFun_closed (hpt.comp (hc.cont.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  rintro z ⟨u, hu, rfl⟩
  have hd : 0 < y - x := sub_pos.2 hxy
  have hw : (u - x)/(y - x) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.2 hu.1) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  have hm : pt (a.pos u) ∈ (a.piece x y).trace := by
    rw [hc a ha]
    refine ⟨_, hw, ?_⟩
    show pt (a.pos (x + (y - x) * ((u - x)/(y - x)))) = pt (a.pos u)
    rw [mul_div_cancel₀ _ hd.ne']; congr 2; ring
  rw [he, hc b hb] at hm
  obtain ⟨v, -, hv⟩ := hm
  exact ⟨_, OnePoint.coe_injective hv⟩

/-- One side of the line `g`, extended to the line itself, takes all of `f1`. -/
theorem side_swap {f1 f2 g : ℝ → ℂ} (h1 : ProperLine f1) {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T)
    (hST : Disjoint S T) (hU : S ∪ T = (range g)ᶜ) {s t : ℝ} (hst : s ≤ t)
    (hl : ∀ u ≤ s, f1 u ∈ range f2) (hr : ∀ u, t ≤ u → f1 u ∈ range f2)
    (hm : ∀ u ∈ Icc s t, f1 u ∉ range g) (hbel : range f2 ⊆ S ∪ range g) : range f1 ⊆ S ∪ range g := by
  have hmid : f1 '' Icc s t ⊆ S := by
    refine (isPreconnected_Icc.image _ h1.cont.continuousOn).subset_left_of_subset_union hS hT hST ?_ ?_
    · rintro z ⟨u, hu, rfl⟩
      rw [hU]; exact hm u hu
    · have hs : s ∈ Icc s t := left_mem_Icc.2 hst
      refine ⟨f1 s, mem_image_of_mem _ hs, ?_⟩
      exact (hbel (hl s le_rfl)).resolve_right (hm s hs)
  rintro z ⟨u, rfl⟩
  rcases le_total u s with h | h
  · exact hbel (hl u h)
  rcases le_total t u with h' | h'
  · exact hbel (hr u h')
  exact Or.inl (hmid (mem_image_of_mem _ ⟨h, h'⟩))

/-- A part of the arc argument: the exchanged line has no common arc with `g`. -/
theorem noRun_swap {f1 f2 g : ℝ → ℂ} (h1 : ProperLine f1) (h2 : ProperLine f2) {s t : ℝ} (hst : s ≤ t)
    (hl : ∀ u ≤ s, f1 u ∈ range f2) (hr : ∀ u, t ≤ u → f1 u ∈ range f2)
    (hm : ∀ u ∈ Icc s t, f1 u ∉ range g) (hn : NoRun f2 g) : NoRun f1 g := by
  intro x y hxy hsub
  have hout : ∀ u ∈ Icc x y, f1 u ∈ range f2 := by
    intro u hu
    rcases lt_or_ge y s with h | h
    · exact hl u (hu.2.trans h.le)
    rcases lt_or_ge t x with h' | h'
    · exact hr u (h'.le.trans hu.1)
    exfalso
    have hw : max x s ∈ Icc s t := ⟨le_max_right _ _, max_le h' hst⟩
    exact hm _ hw (hsub (mem_image_of_mem _ ⟨le_max_left _ _, max_le hxy.le h⟩))
  obtain ⟨x', y', h', e⟩ := arc_transfer h1 h2 hxy hout
  exact hn x' y' h' (e ▸ hsub)

theorem noRun_swap' {k1 k2 g : ℝ → ℂ} (hg : ProperLine g) (h1 : ProperLine k1) (h2 : ProperLine k2)
    {s t : ℝ} (hst : s ≤ t) (hl : ∀ u ≤ s, k1 u ∈ range k2) (hr : ∀ u, t ≤ u → k1 u ∈ range k2)
    (hm : ∀ u ∈ Icc s t, k1 u ∉ range g) (hn : NoRun g k2) : NoShare k1 g := by
  intro x y x' y' hxy hxy' he
  have hsub : k1 '' Icc x y ⊆ range g := by rw [he]; exact image_subset_range _ _
  have hout : ∀ u ∈ Icc x y, k1 u ∈ range k2 := by
    intro u hu
    rcases lt_or_ge y s with h | h
    · exact hl u (hu.2.trans h.le)
    rcases lt_or_ge t x with h' | h'
    · exact hr u (h'.le.trans hu.1)
    exfalso
    have hw : max x s ∈ Icc s t := ⟨le_max_right _ _, max_le h' hst⟩
    exact hm _ hw (hsub (mem_image_of_mem _ ⟨le_max_left _ _, max_le hxy.le h⟩))
  obtain ⟨x'', y'', _, e⟩ := arc_transfer h1 h2 hxy hout
  refine hn x' y' hxy' ?_
  rw [← he, e]
  exact image_subset_range _ _

/-- The sides of two proper lines from the position of the first one. -/
theorem sides_of_left {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : range f ⊆ downSet g ∪ range g) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ closure (downSet g) ∧
      range g ⊆ closure (upSet f) := by
  obtain ⟨hUf, hDf, hdf, hcf, -, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hcl : range f ⊆ closure (downSet g) := fun z hz =>
    (h hz).elim (fun h => subset_closure h) fun h => (hg.subset_closure_sides h).2
  have hup : upSet g ⊆ upSet f := by
    refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I,
      hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩
    rw [hcf]
    intro z hz hzf
    rcases h hzf with h | h
    · exact hdg.le_bot ⟨hz, h⟩
    · exact (hcg.le (Or.inl hz)) h
  have hg' : range g ⊆ closure (upSet f) :=
    fun z hz => closure_mono hup (hg.subset_closure_sides hz).1
  refine ⟨?_, hup, hcl, hg'⟩
  have hDU : Disjoint (downSet f) (closure (upSet g)) :=
    (hdf.symm.mono_right hup).closure_right hDf
  refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I,
    hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  rw [hcg]
  intro z hz hzg
  exact hDU.le_bot ⟨hz, (hg.subset_closure_sides hzg).1⟩

/-- The sides of two proper lines from the position of the second one. -/
theorem sides_of_right {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : range g ⊆ upSet f ∪ range f) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ closure (downSet g) ∧
      range g ⊆ closure (upSet f) := by
  obtain ⟨hUf, hDf, hdf, hcf, hPUf, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, hPDg, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hcl : range g ⊆ closure (upSet f) := fun z hz =>
    (h hz).elim (fun h => subset_closure h) fun h => (hf.subset_closure_sides h).1
  have hdn : downSet f ⊆ downSet g := by
    refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I,
      hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
    rw [hcg]
    intro z hz hzg
    rcases h hzg with h | h
    · exact hdf.le_bot ⟨h, hz⟩
    · exact (hcf.le (Or.inr hz)) h
  have hf' : range f ⊆ closure (downSet g) :=
    fun z hz => closure_mono hdn (hf.subset_closure_sides hz).2
  refine ⟨hdn, ?_, hf', hcl⟩
  have hUD : Disjoint (upSet g) (closure (downSet f)) :=
    (hdg.mono_right hdn).closure_right hUg
  refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I,
    hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩
  rw [hcf]
  intro z hz hzf
  exact hUD.le_bot ⟨hz, (hf.subset_closure_sides hzf).2⟩

/-- The order of two sheets, as in the ordered data. -/
def Low (a b : Passage) : Prop :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧ range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

/-- **The exchange.** `c1`, `c2` are the next sheets of `a1`, `a2`. -/
theorem ordered_swap {a1 a2 b c1 c2 : Passage} (h1 : a1.line) (h2 : a2.line) (hb : b.line)
    (k1 : c1.line) (k2 : c2.line) (e1 : c1.pos = deck 1 ∘ a1.pos) (e2 : c2.pos = deck 1 ∘ a2.pos)
    {s t : ℝ} (hst : s ≤ t) (hl : ∀ u ≤ s, a1.pos u ∈ range a2.pos)
    (hr : ∀ u, t ≤ u → a1.pos u ∈ range a2.pos)
    (hm : ∀ u ∈ Icc s t, ∀ k : ℤ, a1.pos u ∉ range (deck k ∘ b.pos))
    (low1 : Low a2 b) (low2 : Low b c2) (n1 : ¬ a2.sharedAny b) (n2 : ¬ b.sharedAny c2) :
    Low a1 b ∧ Low b c1 ∧ ¬ a1.sharedAny b ∧ ¬ b.sharedAny c1 ∧ logPartition a1 b c1 := by
  have A1 := N29_5.properLine_of_line h1
  have A2 := N29_5.properLine_of_line h2
  have B := N29_5.properLine_of_line hb
  have C1 := N29_5.properLine_of_line k1
  have C2 := N29_5.properLine_of_line k2
  obtain ⟨-, -, hUD, hcov, -⟩ := B.sides
  have hUo := B.sides.1
  have hDo := B.sides.2.1
  have m0 : ∀ u ∈ Icc s t, a1.pos u ∉ range b.pos := by
    intro u hu ⟨v, hv⟩
    exact hm u hu 0 ⟨v, by simp [deck, hv]⟩
  have m1 : ∀ u ∈ Icc s t, c1.pos u ∉ range b.pos := by
    intro u hu ⟨v, hv⟩
    refine hm u hu (-1) ⟨v, ?_⟩
    rw [e1] at hv
    simp only [Function.comp, deck] at hv ⊢
    rw [hv]; push_cast; ring
  have hl1 : ∀ u ≤ s, c1.pos u ∈ range c2.pos := by
    intro u hu
    obtain ⟨v, hv⟩ := hl u hu
    exact ⟨v, by simp [e1, e2, hv]⟩
  have hr1 : ∀ u, t ≤ u → c1.pos u ∈ range c2.pos := by
    intro u hu
    obtain ⟨v, hv⟩ := hr u hu
    exact ⟨v, by simp [e1, e2, hv]⟩
  have closure_down : closure (downSet b.pos) ⊆ downSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have hzU : z ∈ upSet b.pos := by
      have : z ∈ upSet b.pos ∪ downSet b.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_right fun h => hc (Or.inl h)
    exact (hUD.symm.closure_left hUo).le_bot ⟨hz, hzU⟩
  have closure_up : closure (upSet b.pos) ⊆ upSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have hzD : z ∈ downSet b.pos := by
      have : z ∈ upSet b.pos ∪ downSet b.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_left fun h => hc (Or.inl h)
    exact (hUD.closure_left hDo).le_bot ⟨hz, hzD⟩
  have r1 : range a1.pos ⊆ downSet b.pos ∪ range b.pos :=
    side_swap A1 hDo hUo hUD.symm (by rw [union_comm]; exact hcov) hst hl hr m0
      (low1.2.2.1.trans closure_down)
  have r2 : range c1.pos ⊆ upSet b.pos ∪ range b.pos :=
    side_swap C1 hUo hDo hUD hcov hst hl1 hr1 m1 (low2.2.2.2.trans closure_up)
  have S1 := sides_of_left A1 B r1
  have S2 := sides_of_right B C1 r2
  have q1 : NoRun a2.pos b.pos := noRun_of_no_sharedAny A2 B h2.1 hb.1 n1
  have q2 : NoRun b.pos c2.pos := noRun_of_no_sharedAny B C2 hb.1 k2.1 n2
  have p1 : NoRun a1.pos b.pos := noRun_swap A1 A2 hst hl hr m0 q1
  have p2 : NoShare c1.pos b.pos := noRun_swap' B C1 C2 hst hl1 hr1 m1 q2
  have p1' : NoShare a1.pos b.pos := by
    intro x y x' y' hxy _ he
    exact p1 x y hxy (he ▸ image_subset_range _ _)
  refine ⟨⟨S1.1, S1.2.1, S1.2.2.1, S1.2.2.2⟩, ⟨S2.1, S2.2.1, S2.2.2.1, S2.2.2.2⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    refine p1 x y hxy ?_
    exact arc_of_piece_eq A1 B hxy he
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    have := arc_of_piece_eq B C1 hxy he
    obtain ⟨u, v, huv, e⟩ := arc_transfer B C1 hxy fun w hw => this (mem_image_of_mem _ hw)
    have hsub : c1.pos '' Icc u v ⊆ range b.pos := by rw [← e]; exact image_subset_range _ _
    refine noRun_swap C1 C2 hst hl1 hr1 m1 (g := b.pos) (fun x y hxy hs => ?_) u v huv hsub
    obtain ⟨x2, y2, h2', e'⟩ := arc_transfer C2 B hxy fun w hw => hs (mem_image_of_mem _ hw)
    exact q2 x2 y2 h2' (e' ▸ image_subset_range _ _)
  · exact logPartition_of A1 B e1 ⟨S1.1, S1.2.1⟩ ⟨S2.1, S2.2.1⟩ p1' p2

/-- An arc of `f1` in `g` leaves the common ends, so only the middle stretch has to be checked. -/
theorem noRun_swap_touch {f1 f2 g : ℝ → ℂ} (h1 : ProperLine f1) (h2 : ProperLine f2) {s t : ℝ}
    (hl : ∀ u ≤ s, f1 u ∈ range f2) (hr : ∀ u, t ≤ u → f1 u ∈ range f2)
    (hmid : ∀ x y, x < y → s ≤ x → y ≤ t → ¬ f1 '' Icc x y ⊆ range g)
    (hn : NoRun f2 g) : NoRun f1 g := by
  intro x y hxy hsub
  have key : ∀ x' y', x' < y' → x ≤ x' → y' ≤ y → (∀ u ∈ Icc x' y', f1 u ∈ range f2) → False := by
    intro x' y' h' hx hy hout
    obtain ⟨p, q, hpq, e⟩ := arc_transfer h1 h2 h' hout
    refine hn p q hpq (e ▸ ?_)
    exact (image_mono (Icc_subset_Icc hx hy)).trans hsub
  rcases lt_or_ge x s with h | h
  · exact key x (min y s) (lt_min hxy h) le_rfl (min_le_left _ _)
      fun u hu => hl u (hu.2.trans (min_le_right _ _))
  rcases lt_or_ge t y with h' | h'
  · exact key (max x t) y (max_lt hxy h') (le_max_left _ _) le_rfl
      fun u hu => hr u ((le_max_right _ _).trans hu.1)
  exact hmid x y hxy h h' hsub

/-- **The exchange with contact.** The middle arc may touch the line `b`: it is enough that it
stays weakly on its side and runs along no arc of it. -/
theorem ordered_swap_touch {a1 a2 b c1 c2 : Passage} (h1 : a1.line) (h2 : a2.line) (hb : b.line)
    (k1 : c1.line) (k2 : c2.line) (e1 : c1.pos = deck 1 ∘ a1.pos) (e2 : c2.pos = deck 1 ∘ a2.pos)
    {s t : ℝ} (hl : ∀ u ≤ s, a1.pos u ∈ range a2.pos)
    (hr : ∀ u, t ≤ u → a1.pos u ∈ range a2.pos)
    (m0 : ∀ u ∈ Icc s t, a1.pos u ∈ downSet b.pos ∪ range b.pos)
    (m1 : ∀ u ∈ Icc s t, c1.pos u ∈ upSet b.pos ∪ range b.pos)
    (d0 : ∀ x y, x < y → s ≤ x → y ≤ t → ¬ a1.pos '' Icc x y ⊆ range b.pos)
    (d1 : ∀ x y, x < y → s ≤ x → y ≤ t → ¬ c1.pos '' Icc x y ⊆ range b.pos)
    (low1 : Low a2 b) (low2 : Low b c2) (n1 : ¬ a2.sharedAny b) (n2 : ¬ b.sharedAny c2) :
    Low a1 b ∧ Low b c1 ∧ ¬ a1.sharedAny b ∧ ¬ b.sharedAny c1 ∧ logPartition a1 b c1 := by
  have A1 := N29_5.properLine_of_line h1
  have A2 := N29_5.properLine_of_line h2
  have B := N29_5.properLine_of_line hb
  have C1 := N29_5.properLine_of_line k1
  have C2 := N29_5.properLine_of_line k2
  obtain ⟨-, -, hUD, hcov, -⟩ := B.sides
  have hUo := B.sides.1
  have hDo := B.sides.2.1
  have hl1 : ∀ u ≤ s, c1.pos u ∈ range c2.pos := by
    intro u hu
    obtain ⟨v, hv⟩ := hl u hu
    exact ⟨v, by simp [e1, e2, hv]⟩
  have hr1 : ∀ u, t ≤ u → c1.pos u ∈ range c2.pos := by
    intro u hu
    obtain ⟨v, hv⟩ := hr u hu
    exact ⟨v, by simp [e1, e2, hv]⟩
  have closure_down : closure (downSet b.pos) ⊆ downSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have hzU : z ∈ upSet b.pos := by
      have : z ∈ upSet b.pos ∪ downSet b.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_right fun h => hc (Or.inl h)
    exact (hUD.symm.closure_left hUo).le_bot ⟨hz, hzU⟩
  have closure_up : closure (upSet b.pos) ⊆ upSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have hzD : z ∈ downSet b.pos := by
      have : z ∈ upSet b.pos ∪ downSet b.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_left fun h => hc (Or.inl h)
    exact (hUD.closure_left hDo).le_bot ⟨hz, hzD⟩
  have r1 : range a1.pos ⊆ downSet b.pos ∪ range b.pos := by
    rintro z ⟨u, rfl⟩
    rcases le_total u s with h | h
    · exact closure_down (low1.2.2.1 (hl u h))
    rcases le_total t u with h' | h'
    · exact closure_down (low1.2.2.1 (hr u h'))
    exact m0 u ⟨h, h'⟩
  have r2 : range c1.pos ⊆ upSet b.pos ∪ range b.pos := by
    rintro z ⟨u, rfl⟩
    rcases le_total u s with h | h
    · exact closure_up (low2.2.2.2 (hl1 u h))
    rcases le_total t u with h' | h'
    · exact closure_up (low2.2.2.2 (hr1 u h'))
    exact m1 u ⟨h, h'⟩
  have S1 := sides_of_left A1 B r1
  have S2 := sides_of_right B C1 r2
  have q1 : NoRun a2.pos b.pos := noRun_of_no_sharedAny A2 B h2.1 hb.1 n1
  have q2 : NoRun b.pos c2.pos := noRun_of_no_sharedAny B C2 hb.1 k2.1 n2
  have q2' : NoRun c2.pos b.pos := by
    intro x y hxy hs
    obtain ⟨x2, y2, h2', e'⟩ := arc_transfer C2 B hxy fun w hw => hs (mem_image_of_mem _ hw)
    exact q2 x2 y2 h2' (e' ▸ image_subset_range _ _)
  have p1 : NoRun a1.pos b.pos := noRun_swap_touch A1 A2 hl hr d0 q1
  have p2 : NoRun c1.pos b.pos := noRun_swap_touch C1 C2 hl1 hr1 d1 q2'
  have p1' : NoShare a1.pos b.pos := by
    intro x y x' y' hxy _ he
    exact p1 x y hxy (he ▸ image_subset_range _ _)
  have p2' : NoShare c1.pos b.pos := by
    intro x y x' y' hxy _ he
    exact p2 x y hxy (he ▸ image_subset_range _ _)
  refine ⟨⟨S1.1, S1.2.1, S1.2.2.1, S1.2.2.2⟩, ⟨S2.1, S2.2.1, S2.2.2.1, S2.2.2.2⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    exact p1 x y hxy (arc_of_piece_eq A1 B hxy he)
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    have := arc_of_piece_eq B C1 hxy he
    obtain ⟨u, v, huv, e⟩ := arc_transfer B C1 hxy fun w hw => this (mem_image_of_mem _ hw)
    exact p2 u v huv (e ▸ image_subset_range _ _)
  · exact logPartition_of A1 B e1 ⟨S1.1, S1.2.1⟩ ⟨S2.1, S2.2.1⟩ p1' p2'

end IGBlueprint.Lib.N77_4Swap
