import IGBlueprint.Lib.N27_3CrossDefs
import InteractingSLE.Spec.Supplement.S9BSide

/-! Node 27.3, negative gap: after the first crossing there is no further change of side. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE InteractingSLE.Supp9B QuantumZipper

theorem liveParam_image_Icc {a : Passage} (A : LiveParam a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    A.η '' Icc 0 (A.q x) = a.pos '' Icc 0 x := by
  have hsub : ∀ w ∈ Icc (0 : ℝ) x, w ∈ Ico (0 : ℝ) 1 := fun w hw => ⟨hw.1, hw.2.trans_lt hx.2⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  apply subset_antisymm
  · rintro z ⟨r, hr, rfl⟩
    have hrl : (r : ℝ≥0∞) < A.life :=
      (ENNReal.coe_le_coe.2 hr.2).trans_lt (A.onto.mapsTo hx)
    obtain ⟨w, hw, rfl⟩ := A.onto.surjOn hrl
    exact ⟨w, ⟨hw.1, (A.mono.le_iff_le hw hx).1 hr.2⟩, (A.pos w hw).symm⟩
  · rintro z ⟨w, hw, rfl⟩
    exact ⟨A.q w, ⟨zero_le, (A.mono.le_iff_le (hsub w hw) hx).2 hw.2⟩, A.pos w (hsub w hw)⟩

theorem mem_unboundedPart_of_closure {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O)
    (hc : z ∈ closure (unboundedPart O)) : z ∈ unboundedPart O := by
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hc _ (hO.connectedComponentIn (x := z))
    (mem_connectedComponentIn hz)
  refine ⟨hz, ?_⟩
  rw [connectedComponentIn_eq hw1]
  exact hw2.2

theorem isOpen_unboundedPart {O : Set ℂ} (hO : IsOpen O) : IsOpen (unboundedPart O) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  refine mem_of_superset ((hO.connectedComponentIn (x := z)).mem_nhds
    (mem_connectedComponentIn hz.1)) fun w hw => ?_
  refine ⟨connectedComponentIn_subset _ _ hw, ?_⟩
  rw [← connectedComponentIn_eq hw]
  exact hz.2

/-- The data of the active chart, read on the two passages at two later visits. -/
theorem crossing_chart {a b : Passage} (X : LiveParam a) (Y : LiveParam b) {x0 y0 x1 y1 : ℝ}
    (hx0 : x0 ∈ Ico (0 : ℝ) 1) (hy0 : y0 ∈ Ico (0 : ℝ) 1) (hx1 : x1 < 1) (hy1 : y1 < 1)
    (hx : x0 < x1) (hy : y0 < y1) (hXH : ∀ u ∈ Ioc x0 x1, a.pos u ∈ H)
    (hYH : ∀ v ∈ Ioc y0 y1, b.pos v ∈ H)
    (hfc : IsFirstContact X.η X.life Y.η Y.life (X.q x0) (Y.q y0))
    (hcr : CrossesFromRightAt X.η X.life (X.q x0) Y.η Y.life (Y.q y0)) :
    ∃ D : Set ℂ, IsOpen D ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ InjOn φ D ∧ MapsTo φ D H ∧
      ∃ α β : ℝ≥0 → ℂ, IsProperCurve α ∧ IsProperCurve β ∧ α 0 = 0 ∧ β 0 = 0 ∧
        (∀ u ∈ Ioc x0 x1, a.pos u ∈ D ∧ φ (a.pos u) = α (X.q u - X.q x0)) ∧
        (∀ v ∈ Ioc y0 y1, b.pos v ∈ D ∧ φ (b.pos v) = β (Y.q v - Y.q y0)) ∧
        range α ⊆ closedLeftSide β ∧
        D = unboundedPart (H \ (a.pos '' Icc 0 x0 ∪ b.pos '' Icc 0 y0)) ∧
        Tendsto φ (𝓝[D] (a.pos x0)) (𝓝 0) := by
  obtain ⟨φ, ⟨hbij, hdiff, h0, -⟩, γ₁, γ₂, h1, h2, hord⟩ := hcr
  set p : ℂ := X.η (X.q x0) with hp
  have hx1I : x1 ∈ Ico (0 : ℝ) 1 := ⟨hx0.1.trans hx.le, hx1⟩
  have hy1I : y1 ∈ Ico (0 : ℝ) 1 := ⟨hy0.1.trans hy.le, hy1⟩
  have hpX : p = a.pos x0 := X.pos x0 hx0
  have hpY : p = b.pos y0 := hfc.2.2.1.trans (Y.pos y0 hy0)
  set O : Set ℂ := H \ (X.η '' Icc 0 (X.q x0) ∪ Y.η '' Icc 0 (Y.q y0)) with hOdef
  set D : Set ℂ := activeDomain X.η (X.q x0) Y.η (Y.q y0) with hD
  have hDO : D = unboundedPart O := rfl
  have harcs : X.η '' Icc 0 (X.q x0) ∪ Y.η '' Icc 0 (Y.q y0) =
      a.pos '' Icc 0 x0 ∪ b.pos '' Icc 0 y0 := by
    rw [liveParam_image_Icc X hx0, liveParam_image_Icc Y hy0]
  have hOo : IsOpen O := by
    refine QuantumZipper.isOpen_H.sdiff ?_
    rw [harcs]
    refine IsClosed.union ?_ ?_
    · exact (isCompact_Icc.image_of_continuousOn
        (X.path.mono fun w hw => ⟨hw.1, hw.2.trans_lt hx0.2⟩)).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        (Y.path.mono fun w hw => ⟨hw.1, hw.2.trans_lt hy0.2⟩)).isClosed
  have hDo : IsOpen D := hDO ▸ isOpen_unboundedPart hOo
  have hXO : ∀ u ∈ Ioc x0 x1, a.pos u ∈ O := by
    intro u hu
    have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hx0.1.trans hu.1.le, hu.2.trans_lt hx1⟩
    refine ⟨hXH u hu, ?_⟩
    rw [harcs]
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · have := X.simple ⟨hw.1, hw.2.trans_lt hx0.2⟩ huI he
      exact absurd (this ▸ hw.2) (not_le.2 hu.1)
    · have hwI : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1, hw.2.trans_lt hy0.2⟩
      have heq : X.η (X.q u) = Y.η (Y.q w) := by rw [X.pos u huI, Y.pos w hwI, he]
      have h3 := (hfc.2.2.2 _ _ (X.onto.mapsTo huI).le (Y.onto.mapsTo hwI).le heq).2
      have hw0 : w = y0 := le_antisymm hw.2 ((Y.mono.le_iff_le hy0 hwI).1 h3)
      rw [hw0, ← hpY, hpX] at he
      have := X.simple hx0 huI he
      exact hu.1.ne this
  have hYO : ∀ v ∈ Ioc y0 y1, b.pos v ∈ O := by
    intro v hv
    have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨hy0.1.trans hv.1.le, hv.2.trans_lt hy1⟩
    refine ⟨hYH v hv, ?_⟩
    rw [harcs]
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · have hwI : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1, hw.2.trans_lt hx0.2⟩
      have heq : X.η (X.q w) = Y.η (Y.q v) := by rw [X.pos w hwI, Y.pos v hvI, he]
      have h3 := (hfc.2.2.2 _ _ (X.onto.mapsTo hwI).le (Y.onto.mapsTo hvI).le heq).1
      have hw0 : w = x0 := le_antisymm hw.2 ((X.mono.le_iff_le hx0 hwI).1 h3)
      rw [hw0, ← hpX, hpY] at he
      have := Y.simple hy0 hvI he
      exact hv.1.ne this
    · have := Y.simple ⟨hw.1, hw.2.trans_lt hy0.2⟩ hvI he
      exact absurd (this ▸ hw.2) (not_le.2 hv.1)
  have hcont : ∀ z ∈ D, ∀ w : ℂ, Tendsto φ (𝓝[D] z) (𝓝 w) → φ z = w := by
    intro z hz w hw
    rw [hDo.nhdsWithin_eq hz] at hw
    exact tendsto_nhds_unique (hdiff.differentiableAt (hDo.mem_nhds hz)).continuousAt hw
  have hXv : ∀ u ∈ Ioc x0 x1, a.pos u ∈ D ∧ φ (a.pos u) = γ₁ (X.q u - X.q x0) := by
    intro u hu
    have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hx0.1.trans hu.1.le, hu.2.trans_lt hx1⟩
    have hle : X.q x0 ≤ X.q u := (X.mono.le_iff_le hx0 huI).2 hu.1.le
    have hsum : X.q x0 + (X.q u - X.q x0) = X.q u := add_tsub_cancel_of_le hle
    obtain ⟨hc, ht⟩ := h1 (X.q u - X.q x0) (by rw [hsum]; exact X.onto.mapsTo huI)
    rw [hsum, X.pos u huI] at hc ht
    have hmem : a.pos u ∈ D := by
      rw [hDO]
      exact mem_unboundedPart_of_closure hOo (hXO u hu) (hDO ▸ hc)
    exact ⟨hmem, hcont _ hmem _ ht⟩
  have hYv : ∀ v ∈ Ioc y0 y1, b.pos v ∈ D ∧ φ (b.pos v) = γ₂ (Y.q v - Y.q y0) := by
    intro v hv
    have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨hy0.1.trans hv.1.le, hv.2.trans_lt hy1⟩
    have hle : Y.q y0 ≤ Y.q v := (Y.mono.le_iff_le hy0 hvI).2 hv.1.le
    have hsum : Y.q y0 + (Y.q v - Y.q y0) = Y.q v := add_tsub_cancel_of_le hle
    obtain ⟨hc, ht⟩ := h2 (Y.q v - Y.q y0) (by rw [hsum]; exact Y.onto.mapsTo hvI)
    rw [hsum, Y.pos v hvI] at hc ht
    have hmem : b.pos v ∈ D := by
      rw [hDO]
      exact mem_unboundedPart_of_closure hOo (hYO v hv) (hDO ▸ hc)
    exact ⟨hmem, hcont _ hmem _ ht⟩
  have hxq : ((X.q x0 + (X.q x1 - X.q x0) : ℝ≥0) : ℝ≥0∞) < X.life := by
    rw [add_tsub_cancel_of_le ((X.mono.le_iff_le hx0 hx1I).2 hx.le)]
    exact X.onto.mapsTo hx1I
  have hyq : ((Y.q y0 + (Y.q y1 - Y.q y0) : ℝ≥0) : ℝ≥0∞) < Y.life := by
    rw [add_tsub_cancel_of_le ((Y.mono.le_iff_le hy0 hy1I).2 hy.le)]
    exact Y.onto.mapsTo hy1I
  obtain ⟨α', β', hα', hβ', hsub⟩ := hord _ _ hxq hyq
  -- both image arms start at the origin
  have hpc : p ∈ closure D := by
    have h3 := (h1 0 (by simpa using X.onto.mapsTo hx0)).1
    rwa [add_zero] at h3
  have : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpc
  have hγ1 : γ₁ 0 = 0 := by
    have h3 := (h1 0 (by simpa using X.onto.mapsTo hx0)).2
    rw [add_zero] at h3
    exact tendsto_nhds_unique h3 h0
  have hγ2 : γ₂ 0 = 0 := by
    have h3 := (h2 0 (by simpa using Y.onto.mapsTo hy0)).2
    rw [add_zero, show Y.η (Y.q y0) = p from hfc.2.2.1.symm] at h3
    exact tendsto_nhds_unique h3 h0
  have hβ0 : β' 0 = 0 := (hβ'.2.2.2.2 0 zero_le).trans hγ1
  have hα0 : α' 0 = 0 := (hα'.2.2.2.2 0 zero_le).trans hγ2
  refine ⟨D, hDo, φ, hdiff, hbij.injOn, hbij.mapsTo, β', α', isProperCurve_of_isProperCompletion hβ',
    isProperCurve_of_isProperCompletion hα', hβ0, hα0, fun u hu => ?_, fun v hv => ?_, hsub,
    by rw [hDO, hOdef, harcs], hpX ▸ h0⟩
  · refine ⟨(hXv u hu).1, (hXv u hu).2.trans (hβ'.2.2.2.2 _ ?_).symm⟩
    have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hx0.1.trans hu.1.le, hu.2.trans_lt hx1⟩
    exact tsub_le_tsub_right ((X.mono.le_iff_le huI hx1I).2 hu.2) _
  · refine ⟨(hYv v hv).1, (hYv v hv).2.trans (hα'.2.2.2.2 _ ?_).symm⟩
    have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨hy0.1.trans hv.1.le, hv.2.trans_lt hy1⟩
    exact tsub_le_tsub_right ((Y.mono.le_iff_le hvI hy1I).2 hv.2) _

/-- If the first curve is on the closed left side of the second, the second misses the left side
of the first. -/
theorem disjoint_range_leftSide {α β : ℝ≥0 → ℂ} (hα : IsProperCurve α) (hβ : IsProperCurve β)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (h : range α ⊆ closedLeftSide β) :
    Disjoint (range β) (leftSide α) := by
  have hα0i : (α 0).im = 0 := by rw [hα0]; rfl
  have hβ0i : (β 0).im = 0 := by rw [hβ0]; rfl
  have hdis := disjoint_leftSide_rightSide hα hα0i
  have hdisβ := disjoint_leftSide_rightSide hβ hβ0i
  have hsub : rightSide β ⊆ (seedRayClosure α)ᶜ := by
    intro z hz hzS
    have hznot : z ∉ seedRayClosure β := connectedComponentIn_subset _ _ hz
    rcases hzS with hzr | hzray
    · rcases h hzr with hL | hS
      · exact Set.disjoint_left.1 hdisβ hL hz
      · exact hznot hS
    · exact hznot (Or.inr (by rw [hβ0, ← hα0]; exact hzray))
  have hbase : α 0 + 1 - Complex.I ∈ rightSide β := by
    rw [hα0, ← hβ0]
    refine mem_connectedComponentIn ?_
    rintro (⟨t, ht⟩ | ⟨hre, -⟩)
    · have h1 := hβ.2.2.1 t
      rw [ht, hβ0] at h1
      norm_num at h1
    · rw [hβ0] at hre
      norm_num at hre
  have hRR : rightSide β ⊆ rightSide α :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hbase hsub
  have hcl : range β ⊆ closure (rightSide α) := fun z hz =>
    closure_mono hRR (seedRayClosure_subset_closure_rightSide hβ hβ0i (Or.inl hz))
  refine Set.disjoint_left.2 fun z hz hL => ?_
  have hLo : IsOpen (leftSide α) :=
    (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
  exact Set.disjoint_left.1 (hdis.closure_right hLo) hL (hcl hz)

/-- Containment on one closed side of the receiver, in the form used at a later visit. -/
theorem exists_avoided_side {α β : ℝ≥0 → ℂ} (hα : IsProperCurve α) (hβ : IsProperCurve β)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (h : range β ⊆ closedLeftSide α ∨ range α ⊆ closedLeftSide β) :
    ∃ T, (T = leftSide α ∨ T = rightSide α) ∧ Disjoint (range β) T := by
  have hα0i : (α 0).im = 0 := by rw [hα0]; rfl
  have hβ0i : (β 0).im = 0 := by rw [hβ0]; rfl
  have hdis := disjoint_leftSide_rightSide hα hα0i
  rcases h with h | h
  · refine ⟨rightSide α, Or.inr rfl, Set.disjoint_left.2 fun z hz hR => ?_⟩
    rcases h hz with hL | hS
    · exact Set.disjoint_left.1 hdis hL hR
    · exact (connectedComponentIn_subset _ _ hR) hS
  · exact ⟨leftSide α, Or.inl rfl, disjoint_range_leftSide hα hβ hα0 hβ0 h⟩

theorem noLaterSwitch {k : ℝ} {g : GatePair} {h : HField} {e : Side} {T s t : ℝ}
    (hor : Oriented k g h e T s t) (hd : CrossData k g h e s t) :
    ∀ p ∈ (g.first k h).gateContacts (g.second k h), p ≠ (s,t) →
      p ∉ (g.first k h).crossPairs (g.second k h) := by
  obtain ⟨-, -, -, hfirst, -⟩ := hor
  have hs : s ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.1.2.1.1
  have ht : t ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.2.1.2.1.1
  unfold CrossData at hd
  dsimp only at hd
  generalize g.first k h = a at hd ⊢
  generalize g.second k h = b at hd ⊢
  obtain ⟨A, B, -, -, hfc, hcr, -⟩ := hd
  rintro ⟨s', t'⟩ ⟨haT, hbT, hab⟩ hne ⟨e', -, F, hF, hsw⟩
  dsimp only at haT hbT hab hF hsw
  have hsI := Ioo_subset_Ico_self hs
  have htI := Ioo_subset_Ico_self ht
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := ⟨haT.1, haT.2.1⟩
  have ht' : t' ∈ Ioo (0 : ℝ) 1 := ⟨hbT.1, hbT.2.1⟩
  have hs'I := Ioo_subset_Ico_self hs'
  have ht'I := Ioo_subset_Ico_self ht'
  have heq' : A.η (A.q s') = B.η (B.q t') := by rw [A.pos s' hs'I, B.pos t' ht'I, hab]
  have hle := hfc.2.2.2 _ _ (A.onto.mapsTo hs'I).le (B.onto.mapsTo ht'I).le heq'
  have hss : s ≤ s' := (A.mono.le_iff_le hsI hs'I).1 hle.1
  have htt : t ≤ t' := (B.mono.le_iff_le htI ht'I).1 hle.2
  have hst : a.pos s = b.pos t := by
    rw [← A.pos s hsI, ← B.pos t htI]; exact hfc.2.2.1
  have hss' : s < s' := by
    refine lt_of_le_of_ne hss fun he => hne ?_
    have : b.pos t = b.pos t' := by rw [← hst, ← hab, he]
    rw [he, B.simple htI ht'I this]
  have htt' : t < t' := by
    refine lt_of_le_of_ne htt fun he => hne ?_
    have : a.pos s = a.pos s' := by rw [hst, hab, he]
    rw [he, A.simple hsI hs'I this]
  -- short extensions beyond the later visit stay in the upper half plane
  have hext : ∀ {c : Passage} (C : LiveParam c) {r r' : ℝ}, c.gateArc r' → 0 ≤ r → r < r' →
      r' < 1 → ∃ r2, r' < r2 ∧ r2 < 1 ∧ ∀ v ∈ Ioc r r2, c.pos v ∈ H := by
    intro c C r r' hg h0 hr hr1
    have hr'0 : 0 < r' := h0.trans_lt hr
    have hc : ContinuousAt c.pos r' := C.path.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hr'0, hr1⟩) Ioo_subset_Ico_self)
    have hH : c.pos r' ∈ H := hg.2.2.2 ⟨hr'0, le_rfl⟩
    have hev : ∀ᶠ v in 𝓝 r', c.pos v ∈ H ∧ v < 1 :=
      Filter.Eventually.and (hc.eventually_mem (QuantumZipper.isOpen_H.mem_nhds hH))
        (Iio_mem_nhds hr1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : ∀ v, r' ≤ v → v < r' + δ → c.pos v ∈ H ∧ v < 1 := fun v h1 h2 =>
      hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have h2 := hmem (r' + δ / 2) (by linarith) (by linarith)
    refine ⟨r' + δ / 2, by linarith, h2.2, fun v hv => ?_⟩
    by_cases hvr : v ≤ r'
    · exact hg.2.2.2 ⟨h0.trans_lt hv.1, hvr⟩
    · exact (hmem v (le_of_not_ge hvr) (hv.2.trans_lt (by linarith))).1
  obtain ⟨u2, hu2, hu21, haH⟩ := hext A haT hs.1.le hss' hs'.2
  obtain ⟨v2, hv2, hv21, hbH⟩ := hext B hbT ht.1.le htt' ht'.2
  have hsu2 : s < u2 := hss'.trans hu2
  have htv2 : t < v2 := htt'.trans hv2
  -- the chart, with the two completions and the avoided side of the receiver
  have hchart : ∃ D : Set ℂ, IsOpen D ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ InjOn φ D ∧
      MapsTo φ D H ∧ ∃ α β : ℝ≥0 → ℂ, IsProperCurve α ∧ IsProperCurve β ∧ α 0 = 0 ∧ β 0 = 0 ∧
        (∀ u ∈ Ioc s u2, a.pos u ∈ D ∧ φ (a.pos u) = α (A.q u - A.q s)) ∧
        (∀ v ∈ Ioc t v2, b.pos v ∈ D ∧ φ (b.pos v) = β (B.q v - B.q t)) ∧
        (range β ⊆ closedLeftSide α ∨ range α ⊆ closedLeftSide β) := by
    cases e
    case right =>
      obtain ⟨D, hD, φ, h1, h2, h3, β, α, hβ, hα, hβ0, hα0, hb, ha, hsub, -, -⟩ :=
        crossing_chart B A htI hsI hv21 hu21 htv2 hsu2 hbH haH
          ⟨hfc.2.1, hfc.1, hfc.2.2.1.symm, fun s' t' h1 h2 h3 =>
            (hfc.2.2.2 t' s' h2 h1 h3.symm).symm⟩ hcr
      exact ⟨D, hD, φ, h1, h2, h3, α, β, hα, hβ, hα0, hβ0, ha, hb, Or.inl hsub⟩
    case left =>
      obtain ⟨D, hD, φ, h1, h2, h3, α, β, hα, hβ, hα0, hβ0, ha, hb, hsub, -, -⟩ :=
        crossing_chart A B hsI htI hu21 hv21 hsu2 htv2 haH hbH hfc hcr
      exact ⟨D, hD, φ, h1, h2, h3, α, β, hα, hβ, hα0, hβ0, ha, hb, Or.inr hsub⟩
  obtain ⟨D, hD, φ, hdiff, hinj, hmaps, α, β, hα, hβ, hα0, hβ0, haD, hbD, hsub⟩ := hchart
  obtain ⟨S, hS, hdisS⟩ := exists_avoided_side hα hβ hα0 hβ0 hsub
  have hα0i : (α 0).im = 0 := by rw [hα0]; rfl
  have hSo : IsOpen S := by
    rcases hS with rfl | rfl <;>
      exact (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
  have hScomp : S ⊆ (seedRayClosure α)ᶜ := by
    rcases hS with rfl | rfl <;> exact connectedComponentIn_subset _ _
  have hScl : seedRayClosure α ⊆ closure S := by
    rcases hS with rfl | rfl
    · exact seedRayClosure_subset_closure_leftSide hα hα0i
    · exact seedRayClosure_subset_closure_rightSide hα hα0i
  set z : ℂ := a.pos s' with hz
  -- the window of the receiver which is straightened
  obtain ⟨-, hF0, N, hN, hmono, hflat⟩ := hF
  obtain ⟨d, hd0, hdN⟩ : ∃ d : ℝ, 0 < d ∧ Icc (s' - d) (s' + d) ⊆ N ∩ Ioo s u2 := by
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
      (inter_mem hN (isOpen_Ioo.mem_nhds (show s' ∈ Ioo s u2 from ⟨hss', hu2⟩)))
    refine ⟨ε / 2, by positivity, fun u hu => hεN ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlo : s' - d ∈ Icc (s' - d) (s' + d) := ⟨le_rfl, by linarith⟩
  have hmid : s' ∈ Icc (s' - d) (s' + d) := ⟨by linarith, by linarith⟩
  have hhi : s' + d ∈ Icc (s' - d) (s' + d) := ⟨by linarith, le_rfl⟩
  have hsub01 : Icc (s' - d) (s' + d) ⊆ Ico (0 : ℝ) 1 := fun u hu =>
    ⟨hs.1.le.trans (hdN hu).2.1.le, (hdN hu).2.2.trans hu21⟩
  set r : ℝ → ℝ := fun u => (F.F (a.pos u)).re with hr
  have hrs : r s' = 0 := by
    show (F.F (a.pos s')).re = 0
    rw [hF0, Complex.zero_re]
  have hr1 : r (s' - d) < 0 := hrs ▸ hmono (hdN hlo).1 (hdN hmid).1 (by linarith)
  have hr2 : 0 < r (s' + d) := hrs ▸ hmono (hdN hmid).1 (hdN hhi).1 (by linarith)
  have hrc : ContinuousOn r (Icc (s' - d) (s' + d)) :=
    Complex.continuous_re.comp_continuousOn (F.F.continuous.comp_continuousOn (A.path.mono hsub01))
  set τ1 : ℝ≥0 := A.q (s' - d) - A.q s with hτ1
  set τ2 : ℝ≥0 := A.q (s' + d) - A.q s with hτ2
  set K : Set ℂ := α '' (Iic τ1 ∪ Ici τ2) with hK
  have hKc : IsClosed K := by
    have hp : IsProperMap α := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hα.1, ?_⟩
      rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
      exact tendsto_comap_iff.2 hα.2.2.2
    exact hp.isClosedMap _ (isClosed_Iic.union isClosed_Ici)
  have hsle : ∀ u ∈ Icc (s' - d) (s' + d), A.q s ≤ A.q u := fun u hu =>
    (A.mono.le_iff_le hsI (hsub01 hu)).2 (hdN hu).2.1.le
  have hIoc : ∀ u ∈ Icc (s' - d) (s' + d), u ∈ Ioc s u2 := fun u hu =>
    ⟨(hdN hu).2.1, (hdN hu).2.2.le⟩
  have hzD : z ∈ D := (haD s' ⟨hss', hu2.le⟩).1
  have hφz : φ z = α (A.q s' - A.q s) := (haD s' ⟨hss', hu2.le⟩).2
  have hzK : φ z ∉ K := by
    rintro ⟨τ, hτ, hτe⟩
    have hτ' : τ = A.q s' - A.q s := hα.2.1 (hτe.trans hφz)
    rcases hτ with hτ | hτ
    · have h1 : A.q (s' - d) < A.q s' := A.mono (hsub01 hlo) (hsub01 hmid) (by linarith)
      exact absurd (hτ' ▸ hτ) (not_le.2 (tsub_lt_tsub_right_of_le (hsle _ hlo) h1))
    · have h1 : A.q s' < A.q (s' + d) := A.mono (hsub01 hmid) (hsub01 hhi) (by linarith)
      exact absurd (hτ' ▸ hτ) (not_le.2 (tsub_lt_tsub_right_of_le (hsle _ hmid) h1))
  have hφc : ContinuousAt φ z := (hdiff.differentiableAt (hD.mem_nhds hzD)).continuousAt
  have hW : D ∩ φ ⁻¹' Kᶜ ∈ 𝓝 z :=
    inter_mem (hD.mem_nhds hzD) (hφc.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hzK))
  have hFz : F.F.symm 0 = z := by rw [← hF0]; exact F.F.symm_apply_apply _
  have hpre : F.F.symm ⁻¹' (D ∩ φ ⁻¹' Kᶜ) ∈ 𝓝 (0 : ℂ) :=
    F.F.symm.continuous.continuousAt.preimage_mem_nhds (by rw [hFz]; exact hW)
  obtain ⟨ρ0, hρ0, hρ0sub⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ : ℝ := min ρ0 (min (-r (s' - d)) (r (s' + d))) with hρdef
  have hρ : 0 < ρ := lt_min hρ0 (lt_min (by linarith) hr2)
  have hball : ∀ w ∈ ball (0 : ℂ) ρ, F.F.symm w ∈ D ∧ φ (F.F.symm w) ∉ K := fun w hw =>
    hρ0sub (ball_subset_ball (min_le_left _ _) hw)
  -- real points of the ball lie on the receiver
  have hreal : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → φ (F.F.symm w) ∈ seedRayClosure α := by
    intro w hw him
    have hwn : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
    have hwre : |w.re| < ρ := (Complex.abs_re_le_norm w).trans_lt hwn
    rw [abs_lt] at hwre
    have h1 : ρ ≤ -r (s' - d) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ρ ≤ r (s' + d) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith : s' - d ≤ s' + d) hrc
      (show w.re ∈ Icc (r (s' - d)) (r (s' + d)) from ⟨by linarith, by linarith⟩)
    have hpos : F.F.symm w = a.pos u := by
      apply F.F.injective
      rw [F.F.apply_symm_apply]
      apply Complex.ext
      · exact hue.symm
      · rw [hflat u (hdN hu).1, him]
    rw [hpos, (haD u (hIoc u hu)).2]
    exact Or.inl (mem_range_self _)
  -- off the real axis the images miss the closed receiver
  have hoff : ∀ w ∈ ball (0 : ℂ) ρ, w.im ≠ 0 → φ (F.F.symm w) ∉ seedRayClosure α := by
    rintro w hw him (⟨τ, hτ⟩ | ⟨-, hray⟩)
    · have hτK : τ ∈ Ioo τ1 τ2 := by
        refine ⟨lt_of_not_ge fun hc => (hball w hw).2 ⟨τ, Or.inl hc, hτ⟩,
          lt_of_not_ge fun hc => (hball w hw).2 ⟨τ, Or.inr hc, hτ⟩⟩
      have h1 : A.q (s' - d) < A.q s + τ := by
        have := add_lt_add_right hτK.1 (A.q s)
        rwa [hτ1, add_tsub_cancel_of_le (hsle _ hlo)] at this
      have h2 : A.q s + τ < A.q (s' + d) := by
        have := add_lt_add_right hτK.2 (A.q s)
        rwa [hτ2, add_tsub_cancel_of_le (hsle _ hhi)] at this
      have hlife : ((A.q s + τ : ℝ≥0) : ℝ≥0∞) < A.life :=
        (ENNReal.coe_lt_coe.2 h2).trans (A.onto.mapsTo (hsub01 hhi))
      obtain ⟨u, hu, hue⟩ := A.onto.surjOn hlife
      have hu1 : s' - d < u := (A.mono.lt_iff_lt (hsub01 hlo) hu).1 (hue ▸ h1)
      have hu2' : u < s' + d := (A.mono.lt_iff_lt hu (hsub01 hhi)).1 (hue ▸ h2)
      have huI : u ∈ Icc (s' - d) (s' + d) := ⟨hu1.le, hu2'.le⟩
      have hval := (haD u (hIoc u huI)).2
      rw [hue, add_tsub_cancel_left, hτ] at hval
      have hpt := hinj (haD u (hIoc u huI)).1 (hball w hw).1 hval
      have hw' : w = F.F (a.pos u) := by rw [hpt, F.F.apply_symm_apply]
      exact him (by rw [hw']; exact hflat u (hdN huI).1)
    · have h1 : 0 < (φ (F.F.symm w)).im := hmaps (hball w hw).1
      rw [hα0, Complex.zero_im] at hray
      exact absurd hray (not_le.2 h1)
  -- one half disc is carried into the avoided side
  have hhalf : ∀ U : Set ℂ, U ⊆ ball 0 ρ → Convex ℝ U → (∀ w ∈ U, w.im ≠ 0) →
      (∃ w ∈ U, φ (F.F.symm w) ∈ S) → ∀ w ∈ U, φ (F.F.symm w) ∈ S := by
    intro U hU hconv him ⟨w0, hw0, hw0S⟩ w hw
    have hco : ContinuousOn (fun w => φ (F.F.symm w)) U :=
      hdiff.continuousOn.comp F.F.symm.continuous.continuousOn fun w hw => (hball w (hU hw)).1
    have hpc : IsPreconnected ((fun w => φ (F.F.symm w)) '' U) :=
      hconv.isPreconnected.image _ hco
    have hcov : (fun w => φ (F.F.symm w)) '' U ⊆ leftSide α ∪ rightSide α := by
      rw [← compl_seedRayClosure_eq hα hα0i]
      rintro _ ⟨v, hv, rfl⟩
      exact hoff v (hU hv) (him v hv)
    have hLo : IsOpen (leftSide α) := (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
    have hRo : IsOpen (rightSide α) := (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
    have hdis := disjoint_leftSide_rightSide hα hα0i
    have hsubS : (fun w => φ (F.F.symm w)) '' U ⊆ S := by
      rcases hpc.subset_or_subset hLo hRo hdis hcov with hc | hc <;> rcases hS with rfl | rfl
      · exact hc
      · exact absurd hw0S (Set.disjoint_left.1 hdis (hc ⟨w0, hw0, rfl⟩))
      · exact absurd (hc ⟨w0, hw0, rfl⟩) (Set.disjoint_left.1 hdis hw0S)
      · exact hc
    exact hsubS ⟨w, hw, rfl⟩
  set Up : Set ℂ := ball 0 ρ ∩ {w | 0 < w.im} with hUp
  set Dn : Set ℂ := ball 0 ρ ∩ {w | w.im < 0} with hDn
  have hside : (∀ w ∈ Up, φ (F.F.symm w) ∈ S) ∨ (∀ w ∈ Dn, φ (F.F.symm w) ∈ S) := by
    have han : AnalyticAt ℂ φ z := hdiff.analyticAt (hD.mem_nhds hzD)
    have hopen : 𝓝 (φ z) ≤ map φ (𝓝 z) := by
      refine (han.eventually_constant_or_nhds_le_map_nhds).resolve_left fun hc => ?_
      have h1 : ∀ᶠ x in 𝓝[≠] z, φ x = φ z ∧ x ∈ D :=
        (hc.and (hD.mem_nhds hzD)).filter_mono nhdsWithin_le_nhds
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact hx3 (hinj hx2 hzD hx1)
    have himg : φ '' (F.F.symm '' ball 0 ρ) ∈ 𝓝 (φ z) := by
      refine hopen (mem_map.2 (mem_of_superset ?_ (subset_preimage_image _ _)))
      rw [← hFz]
      exact F.F.symm.isOpenMap.image_mem_nhds (ball_mem_nhds _ hρ)
    have hzS : φ z ∈ closure S := hScl (hφz ▸ Or.inl (mem_range_self _))
    obtain ⟨y, hyn, hyS⟩ := mem_closure_iff_nhds.1 hzS _ himg
    obtain ⟨x, ⟨w, hw, rfl⟩, rfl⟩ := hyn
    have him : w.im ≠ 0 := fun hc => hScomp hyS (hreal w hw hc)
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact Or.inr (hhalf Dn inter_subset_left
        ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)) (fun v hv => hv.2.ne)
        ⟨w, ⟨hw, hlt⟩, hyS⟩)
    · exact Or.inl (hhalf Up inter_subset_left
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)) (fun v hv => hv.2.ne')
        ⟨w, ⟨hw, hgt⟩, hyS⟩)
  -- the incoming line visits both half discs near the later visit
  have hbc : ContinuousAt b.pos t' := B.path.continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Ico_self)
  have hnear : ∀ᶠ v in 𝓝 t', F.F (b.pos v) ∈ ball (0 : ℂ) ρ ∧ v ∈ Ioc t v2 := by
    have h1 : ContinuousAt (fun v => F.F (b.pos v)) t' := F.F.continuous.continuousAt.comp hbc
    have h2 : F.F (b.pos t') = 0 := by rw [← hab]; exact hF0
    have h3 : ∀ᶠ v in 𝓝 t', F.F (b.pos v) ∈ ball (0 : ℂ) ρ :=
      h1.eventually_mem (by rw [h2]; exact ball_mem_nhds _ hρ)
    exact h3.and (mem_of_superset (isOpen_Ioo.mem_nhds ⟨htt', hv2⟩) Ioo_subset_Ioc_self)
  have hboth : (∃ᶠ v in 𝓝 t', 0 < (F.F (b.pos v)).im) ∧
      (∃ᶠ v in 𝓝 t', (F.F (b.pos v)).im < 0) := by
    obtain ⟨h1, h2⟩ := hsw
    unfold Flattening.height at h1 h2
    have h1' := h1.filter_mono nhdsWithin_le_nhds
    have h2' := h2.filter_mono nhdsWithin_le_nhds
    cases e'
    case right =>
      refine ⟨h2'.mono fun v hv => ?_, h1'.mono fun v hv => ?_⟩
      · simpa [Side.sign, Side.opp] using hv
      · simpa [Side.sign, Side.opp] using hv
    case left =>
      refine ⟨h1'.mono fun v hv => ?_, h2'.mono fun v hv => ?_⟩
      · simpa [Side.sign, Side.opp] using hv
      · simpa [Side.sign, Side.opp] using hv
  have hnot : ∀ v, F.F (b.pos v) ∈ ball (0 : ℂ) ρ → v ∈ Ioc t v2 →
      φ (F.F.symm (F.F (b.pos v))) ∉ S := by
    intro v _ hv hmem
    rw [F.F.symm_apply_apply, (hbD v hv).2] at hmem
    exact Set.disjoint_left.1 hdisS (mem_range_self _) hmem
  rcases hside with hsd | hsd
  · obtain ⟨v, him, hv1, hv2'⟩ := (hboth.1.and_eventually hnear).exists
    exact hnot v hv1 hv2' (hsd _ ⟨hv1, him⟩)
  · obtain ⟨v, him, hv1, hv2'⟩ := (hboth.2.and_eventually hnear).exists
    exact hnot v hv1 hv2' (hsd _ ⟨hv1, him⟩)

end IGBlueprint.Lib.N27_3
