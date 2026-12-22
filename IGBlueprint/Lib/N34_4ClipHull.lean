import IGBlueprint.Lib.N34_4ObstTools
import IGBlueprint.Lib.N27_3TipFiber
import IGBlueprint.Lib.HydroTrack

/-! Node 34.4, the obstacle which two arcs leave in a compact window `G`, seen through a map `T`
into the closed half-plane. Where an arc enters or leaves the window its image is on the real line.
The image is an obstacle in the sense of `Obstacle44`, and when the end of the second arc lies on
the first one, no single point separates it, so that the boundary extension is injective. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- A compact window with its interior part and a map into the closed half-plane. -/
structure ClipBox (G U : Set ℂ) (T : ℂ → ℂ) : Prop where
  compG : IsCompact G
  openU : IsOpen U
  sub : U ⊆ G
  cont : ContinuousOn T G
  inj : InjOn T G
  im : ∀ z ∈ G, 0 ≤ (T z).im

/-- An arc which starts outside the window and crosses its edge only at real image points. -/
structure ClipArc (G U : Set ℂ) (T : ℂ → ℂ) (γ : ℝ → ℂ) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  cont : ContinuousOn γ (Icc 0 q)
  inj : InjOn γ (Icc 0 q)
  out : γ 0 ∉ G
  edge : ∀ l ∈ Icc 0 q, γ l ∈ G → γ l ∉ U → (T (γ l)).im = 0

variable {G U : Set ℂ} {T : ℂ → ℂ} {γ α β : ℝ → ℂ} {q u τ : ℝ}

theorem clip_isCompact (hG : ClipBox G U T) (hγ : ContinuousOn γ (Icc 0 q)) :
    IsCompact (T '' (G ∩ γ '' Icc 0 q)) :=
  (hG.compG.inter_right (isCompact_Icc.image_of_continuousOn hγ).isClosed).image_of_continuousOn
    (hG.cont.mono inter_subset_left)

theorem clip_union (X Y : Set ℂ) : T '' (G ∩ (X ∪ Y)) = T '' (G ∩ X) ∪ T '' (G ∩ Y) := by
  rw [inter_union_distrib_left, image_union]

/-- Going back in time along the arc one reaches the real line inside the window. -/
theorem clip_back (hG : ClipBox G U T) (h : ClipArc G U T γ q) {l : ℝ} (hl : l ∈ Icc 0 q)
    (hlG : γ l ∈ G) :
    ∃ m ∈ Icc 0 l, (∀ x ∈ Icc m l, γ x ∈ G) ∧ (T (γ m)).im = 0 := by
  have hc : ContinuousOn γ (Icc 0 l) := h.cont.mono (Icc_subset_Icc_right hl.2)
  have hS : IsCompact (Icc 0 l ∩ γ ⁻¹' Uᶜ) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hG.openU.isClosed_compl) inter_subset_left
  obtain ⟨m, hm, hmax⟩ := hS.exists_isGreatest
    ⟨0, left_mem_Icc.2 hl.1, fun h0 => h.out (hG.sub h0)⟩
  have hin : ∀ x ∈ Ioc m l, γ x ∈ G := fun x hx => by
    by_contra hx'
    exact absurd (hmax ⟨⟨hm.1.1.trans hx.1.le, hx.2⟩, fun hU => hx' (hG.sub hU)⟩) (not_le.2 hx.1)
  have hmG : γ m ∈ G := by
    rcases hm.1.2.eq_or_lt with he | hlt
    · rwa [he]
    · have hcl : m ∈ closure (Ioc m l) := by
        rw [closure_Ioc hlt.ne]; exact left_mem_Icc.2 hlt.le
      have hw : ContinuousWithinAt γ (Ioc m l) m :=
        (hc m hm.1).mono fun x hx => ⟨hm.1.1.trans hx.1.le, hx.2⟩
      exact hG.compG.isClosed.closure_subset_iff.2 (image_subset_iff.2 hin)
        (hw.mem_closure_image hcl)
  refine ⟨m, hm.1, fun x hx => ?_, h.edge m ⟨hm.1.1, hm.1.2.trans hl.2⟩ hmG hm.2⟩
  rcases hx.1.eq_or_lt with he | hlt
  · rwa [← he]
  · exact hin x ⟨hlt, hx.2⟩

/-- Going forward one reaches the real line inside the window, or stays in the window. -/
theorem clip_fwd (hG : ClipBox G U T) (h : ClipArc G U T γ q) {l : ℝ} (hl : l ∈ Icc 0 q)
    (hlG : γ l ∈ G) :
    (∃ m ∈ Icc l q, (∀ x ∈ Icc l m, γ x ∈ G) ∧ (T (γ m)).im = 0) ∨ ∀ x ∈ Icc l q, γ x ∈ G := by
  have hc : ContinuousOn γ (Icc l q) := h.cont.mono (Icc_subset_Icc_left hl.1)
  have hS : IsCompact (Icc l q ∩ γ ⁻¹' Uᶜ) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hG.openU.isClosed_compl) inter_subset_left
  rcases (Icc l q ∩ γ ⁻¹' Uᶜ).eq_empty_or_nonempty with he | hne
  · refine Or.inr fun x hx => ?_
    by_contra hx'
    exact (Set.ext_iff.1 he x).1 ⟨hx, fun hU => hx' (hG.sub hU)⟩
  obtain ⟨m, hm, hmin⟩ := hS.exists_isLeast hne
  have hin : ∀ x ∈ Ico l m, γ x ∈ G := fun x hx => by
    by_contra hx'
    exact absurd (hmin ⟨⟨hx.1, hx.2.le.trans hm.1.2⟩, fun hU => hx' (hG.sub hU)⟩) (not_le.2 hx.2)
  have hmG : γ m ∈ G := by
    rcases hm.1.1.eq_or_lt with he | hlt
    · rwa [← he]
    · have hcl : m ∈ closure (Ico l m) := by
        rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hlt.le
      have hw : ContinuousWithinAt γ (Ico l m) m :=
        (hc m hm.1).mono fun x hx => ⟨hx.1, hx.2.le.trans hm.1.2⟩
      exact hG.compG.isClosed.closure_subset_iff.2 (image_subset_iff.2 hin)
        (hw.mem_closure_image hcl)
  refine Or.inl ⟨m, hm.1, fun x hx => ?_, h.edge m ⟨hl.1.trans hm.1.1, hm.1.2⟩ hmG hm.2⟩
  rcases hx.2.eq_or_lt with he | hlt
  · rwa [he]
  · exact hin x ⟨hx.1, hlt⟩

/-- A piece of the arc inside the window has a connected image in the obstacle. -/
theorem clip_piece (hG : ClipBox G U T) (hγ : ContinuousOn γ (Icc 0 q)) {m n : ℝ} (hm : 0 ≤ m)
    (hn : n ≤ q) (hin : ∀ x ∈ Icc m n, γ x ∈ G) :
    IsPreconnected ((fun x => T (γ x)) '' Icc m n) ∧
      (fun x => T (γ x)) '' Icc m n ⊆ T '' (G ∩ γ '' Icc 0 q) := by
  have hs : Icc m n ⊆ Icc 0 q := Icc_subset_Icc hm hn
  refine ⟨isPreconnected_Icc.image _ (hG.cont.comp (hγ.mono hs) hin), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨γ x, ⟨hin x hx, x, hs hx, rfl⟩, rfl⟩

/-- Up to real points, the trace of one arc is a Peano continuum. -/
theorem clip_peano (hG : ClipBox G U T) (h : ClipArc G U T γ q) :
    ∃ E : Set ℂ, IsCompact E ∧ LocConn E ∧ IsConnected E ∧ (∀ z ∈ E, 0 ≤ z.im) ∧
      (∃ z ∈ E, z.im = 0) ∧ E ∩ H = T '' (G ∩ γ '' Icc 0 q) ∩ H := by
  set Z : Set ℝ := Icc 0 q ∩ γ ⁻¹' G with hZ
  have hZc : IsClosed Z := h.cont.preimage_isClosed_of_isClosed isClosed_Icc hG.compG.isClosed
  have hψ : ContinuousOn (fun l => T (γ l)) Z :=
    hG.cont.comp (h.cont.mono inter_subset_left) fun l hl => hl.2
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq hZc
    ⟨fun l : Z => (T (γ l)).re, continuous_re.comp (continuousOn_iff_continuous_domRestrict.1 hψ)⟩
  have hR' : ∀ l ∈ Z, R l = (T (γ l)).re := fun l hl => by
    simpa using DFunLike.congr_fun hR ⟨l, hl⟩
  set m : ℝ → ℝ := fun l => if l ∈ Z then (T (γ l)).im else 0 with hm
  have hmZ : ∀ l ∈ Z, m l = (T (γ l)).im := fun l hl => by simp only [hm, hl, ↓reduceIte]
  have hmN : ∀ l, l ∉ Z → m l = 0 := fun l hl => by simp only [hm, hl, ↓reduceIte]
  have hm0 : ∀ l, 0 ≤ m l := fun l => by
    by_cases hl : l ∈ Z
    · rw [hmZ l hl]; exact hG.im _ hl.2
    · rw [hmN l hl]
  have hmc : ContinuousOn m (Icc 0 q) := by
    intro l hl
    by_cases hlZ : l ∈ Z
    · have hi : ContinuousWithinAt (fun l => (T (γ l)).im) Z l :=
        (continuous_im.comp_continuousOn hψ) l hlZ
      by_cases hU : γ l ∈ U
      · have hn : ∀ᶠ x in 𝓝[Icc 0 q] l, γ x ∈ U := (h.cont l hl) (hG.openU.mem_nhds hU)
        have hn' : ∀ᶠ x in 𝓝[Icc 0 q] l, x ∈ Z := by
          filter_upwards [hn, self_mem_nhdsWithin] with x hx hx'
          exact ⟨hx', hG.sub hx⟩
        have hi' : ContinuousWithinAt (fun l => (T (γ l)).im) (Icc 0 q) l :=
          hi.mono_of_mem_nhdsWithin hn'
        exact hi'.congr_of_eventuallyEq (hn'.mono hmZ) (hmZ l hlZ)
      · have h0 : (T (γ l)).im = 0 := h.edge l hl hlZ.2 hU
        have hi0 : Tendsto (fun l => (T (γ l)).im) (𝓝[Z] l) (𝓝 0) := by
          have := hi.tendsto; rwa [h0] at this
        rw [ContinuousWithinAt, hmZ l hlZ, h0, Metric.tendsto_nhds]
        intro ε hε
        have he := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hi0 ε hε)
        filter_upwards [mem_nhdsWithin_of_mem_nhds he] with x hx
        by_cases hxZ : x ∈ Z
        · rw [hmZ x hxZ]; exact hx hxZ
        · rw [hmN x hxZ, dist_self]; exact hε
    · have hn : ∀ᶠ x in 𝓝[Icc 0 q] l, x ∉ Z :=
        mem_nhdsWithin_of_mem_nhds (hZc.isOpen_compl.mem_nhds hlZ)
      exact (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq (hn.mono hmN) (hmN l hlZ)
  set g : ℝ → ℂ := fun l => (R l : ℂ) + (m l : ℂ) * I with hg
  have hgc : ContinuousOn g (Icc 0 q) :=
    (continuous_ofReal.comp R.continuous).continuousOn.add
      ((continuous_ofReal.comp_continuousOn hmc).mul continuousOn_const)
  have hgim : ∀ l, (g l).im = m l := fun l => by simp [hg]
  have hgZ : ∀ l ∈ Z, g l = T (γ l) := fun l hl => by
    simp only [hg]; rw [hR' l hl, hmZ l hl]; exact re_add_im _
  have h0 : (0:ℝ) ∈ Icc 0 q := left_mem_Icc.2 h.nonneg
  refine ⟨g '' Icc 0 q, isCompact_Icc.image_of_continuousOn hgc,
    IGBlueprint.Lib.N27_3.locConn_image_Icc hgc, ⟨⟨g 0, 0, h0, rfl⟩, isPreconnected_Icc.image _ hgc⟩,
    ?_, ⟨g 0, ⟨0, h0, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨l, -, rfl⟩
    rw [hgim]; exact hm0 l
  · rw [hgim]; exact hmN 0 fun h' => h.out h'.2
  · ext z
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, hz⟩
      have hz' : 0 < m l := by rw [← hgim]; exact hz
      have hlZ : l ∈ Z := by
        by_contra hlZ; rw [hmN l hlZ] at hz'; exact lt_irrefl _ hz'
      refine ⟨?_, hz⟩
      rw [hgZ l hlZ]
      exact ⟨γ l, ⟨hlZ.2, l, hl, rfl⟩, rfl⟩
    · rintro ⟨⟨_, ⟨hzG, l, hl, rfl⟩, rfl⟩, hz⟩
      exact ⟨⟨l, hl, hgZ l ⟨hl, hzG⟩⟩, hz⟩

/-- Two arcs in the window leave an obstacle. -/
theorem clip_obstacle (hG : ClipBox G U T) (h1 : ClipArc G U T α u) (h2 : ClipArc G U T β τ) :
    Obstacle44 (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ))) := by
  have hB := clip_union (G := G) (T := T) (α '' Icc 0 u) (β '' Icc 0 τ)
  have hcB : IsCompact (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ))) := by
    rw [hB]; exact (clip_isCompact hG h1.cont).union (clip_isCompact hG h2.cont)
  refine ⟨hcB.isBounded, ob_preconnected ?_, ?_⟩
  · rw [hB]
    rintro _ (⟨_, ⟨hz, l, hl, rfl⟩, rfl⟩ | ⟨_, ⟨hz, l, hl, rfl⟩, rfl⟩)
    · obtain ⟨m, hm, hin, h0⟩ := clip_back hG h1 hl hz
      obtain ⟨hp, hs⟩ := clip_piece hG h1.cont hm.1 hl.2 hin
      exact ⟨_, hs.trans subset_union_left, hp, ⟨l, right_mem_Icc.2 hm.2, rfl⟩, _,
        ⟨m, left_mem_Icc.2 hm.2, rfl⟩, h0⟩
    · obtain ⟨m, hm, hin, h0⟩ := clip_back hG h2 hl hz
      obtain ⟨hp, hs⟩ := clip_piece hG h2.cont hm.1 hl.2 hin
      exact ⟨_, hs.trans subset_union_right, hp, ⟨l, right_mem_Icc.2 hm.2, rfl⟩, _,
        ⟨m, left_mem_Icc.2 hm.2, rfl⟩, h0⟩
  obtain ⟨E1, c1, l1, n1, i1, ⟨z1, hz1, r1⟩, e1⟩ := clip_peano hG h1
  obtain ⟨E2, c2, l2, n2, i2, ⟨z2, hz2, r2⟩, e2⟩ := clip_peano hG h2
  set L : ℝ := max |z1.re| |z2.re| with hL
  have hLc : IsCompact (lineSeg L) := isCompact_lineSeg L
  have hline : ∀ z : ℂ, z.im = 0 → |z.re| ≤ L → z ∈ lineSeg L := fun z hz hr =>
    ⟨z.re, abs_le.1 hr, Complex.ext (by simp) (by simp [hz])⟩
  have m1 : z1 ∈ lineSeg L := hline z1 r1 (le_max_left _ _)
  have m2 : z2 ∈ lineSeg L := hline z2 r2 (le_max_right _ _)
  have hLn : IsPreconnected (lineSeg L) := isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have hLl : LocConn (lineSeg L) :=
    IGBlueprint.Lib.N27_3.locConn_image_Icc continuous_ofReal.continuousOn
  have hLi : ∀ z ∈ lineSeg L, z.im = 0 := by rintro _ ⟨x, -, rfl⟩; simp
  have hA1 : IsPreconnected (lineSeg L ∪ E1) := hLn.union z1 m1 hz1 n1.isPreconnected
  have hA2 : IsPreconnected (lineSeg L ∪ E1 ∪ E2) :=
    hA1.union z2 (Or.inl m2) hz2 n2.isPreconnected
  have hcA : IsCompact (lineSeg L ∪ E1 ∪ E2) := (hLc.union c1).union c2
  refine ⟨lineSeg L ∪ E1 ∪ E2, hcA, ⟨⟨z1, Or.inl (Or.inl m1)⟩, hA2⟩,
    HydroTrack.locConn_union (hLc.union c1).isClosed c2.isClosed
      (HydroTrack.locConn_union hLc.isClosed c1.isClosed hLl l1) l2, ?_,
    ⟨z1, Or.inl (Or.inl m1), r1⟩, ?_⟩
  · rintro z ((hz | hz) | hz)
    exacts [(hLi z hz).ge, i1 z hz, i2 z hz]
  · refine InteractingSLE.Sec4.fillH_congr hcA.isClosed hcB.isClosed ?_
    have h0 : lineSeg L ∩ QuantumZipper.H = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have : (0:ℝ) < z.im := hz.2
      exact this.ne' (hLi z hz.1)
    rw [hB, union_inter_distrib_right, union_inter_distrib_right, h0, empty_union,
      union_inter_distrib_right]
    exact congrArg₂ _ e1 e2

/-- Of the two pieces of an arc before and after a time, a given point is on at most one. -/
theorem clip_split (hG : ClipBox G U T) (h : ClipArc G U T γ q) {l m n : ℝ} {p : ℂ} (hm : 0 ≤ m)
    (hn : n ≤ q) (hml : m ≤ l) (hln : l ≤ n) (h1 : ∀ x ∈ Icc m l, γ x ∈ G)
    (h2 : ∀ x ∈ Icc l n, γ x ∈ G) (hp : p ≠ T (γ l)) :
    p ∉ (fun x => T (γ x)) '' Icc m l ∨ p ∉ (fun x => T (γ x)) '' Icc l n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩ := hcon
  have hxy' : γ y = γ x := hG.inj (h2 y hy) (h1 x hx) hxy
  have : y = x := h.inj ⟨hm.trans (hml.trans hy.1), hy.2.trans hn⟩
    ⟨hm.trans hx.1, hx.2.trans (hln.trans hn)⟩ hxy'
  have hxl : x = l := le_antisymm hx.2 (this ▸ hy.1)
  exact hp (by rw [hxl])

/-- From a point of an arc which ends outside the window one reaches the real line without
passing through a given other point. -/
theorem clip_escape (hG : ClipBox G U T) (h : ClipArc G U T γ q) (hq : γ q ∉ G) {l : ℝ}
    (hl : l ∈ Icc 0 q) (hlG : γ l ∈ G) {p : ℂ} (hp : p ≠ T (γ l)) :
    ∃ S ⊆ T '' (G ∩ γ '' Icc 0 q), IsPreconnected S ∧ T (γ l) ∈ S ∧ p ∉ S ∧ ∃ r ∈ S, r.im = 0 := by
  obtain ⟨m, hm, hin, h0⟩ := clip_back hG h hl hlG
  rcases clip_fwd hG h hl hlG with ⟨n, hn, hin', h0'⟩ | hall
  · obtain ⟨hp1, hs1⟩ := clip_piece hG h.cont hm.1 hl.2 hin
    obtain ⟨hp2, hs2⟩ := clip_piece hG h.cont hl.1 hn.2 hin'
    rcases clip_split hG h hm.1 hn.2 hm.2 hn.1 hin hin' hp with hn1 | hn2
    · exact ⟨_, hs1, hp1, ⟨l, right_mem_Icc.2 hm.2, rfl⟩, hn1, _, ⟨m, left_mem_Icc.2 hm.2, rfl⟩, h0⟩
    · exact ⟨_, hs2, hp2, ⟨l, left_mem_Icc.2 hn.1, rfl⟩, hn2, _,
        ⟨n, right_mem_Icc.2 hn.1, rfl⟩, h0'⟩
  · exact absurd (hall q (right_mem_Icc.2 hl.2)) hq

/-- When the second arc ends on the first one, the boundary extension is injective. -/
theorem clip_injOn (hG : ClipBox G U T) (h1 : ClipArc G U T α u) (h2 : ClipArc G U T β τ)
    (hu : α u ∉ G) {s₀ : ℝ} (hs : s₀ ∈ Icc 0 u) (hc : β τ = α s₀) {h : ℂ → ℂ}
    (hh : Ext44 (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ))) h) : InjOn h Hbar := by
  have hB := clip_union (G := G) (T := T) (α '' Icc 0 u) (β '' Icc 0 τ)
  have hcB : IsCompact (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ))) := by
    rw [hB]; exact (clip_isCompact hG h1.cont).union (clip_isCompact hG h2.cont)
  refine ob_injOn hh hcB.isClosed ?_ fun p hp => ob_robust hp ?_
  · rintro _ ⟨z, hz, rfl⟩; exact hG.im z hz.1
  rw [hB]
  rintro _ (⟨_, ⟨hz, l, hl, rfl⟩, rfl⟩ | ⟨_, ⟨hz, l, hl, rfl⟩, rfl⟩) hqp
  · obtain ⟨S, hS, h'⟩ := clip_escape hG h1 hu hl hz hqp.symm
    exact ⟨S, hS.trans subset_union_left, h'⟩
  obtain ⟨m, hm, hin, h0⟩ := clip_back hG h2 hl hz
  obtain ⟨hp1, hs1⟩ := clip_piece hG h2.cont hm.1 hl.2 hin
  by_cases hpb : p ∈ (fun x => T (β x)) '' Icc m l
  swap
  · exact ⟨_, hs1.trans subset_union_right, hp1, ⟨l, right_mem_Icc.2 hm.2, rfl⟩, hpb, _,
      ⟨m, left_mem_Icc.2 hm.2, rfl⟩, h0⟩
  rcases clip_fwd hG h2 hl hz with ⟨n, hn, hin', h0'⟩ | hall
  · obtain ⟨hp2, hs2⟩ := clip_piece hG h2.cont hl.1 hn.2 hin'
    have hn2 := (clip_split hG h2 hm.1 hn.2 hm.2 hn.1 hin hin' hqp.symm).resolve_left
      (not_not.2 hpb)
    exact ⟨_, hs2.trans subset_union_right, hp2, ⟨l, left_mem_Icc.2 hn.1, rfl⟩, hn2, _,
      ⟨n, right_mem_Icc.2 hn.1, rfl⟩, h0'⟩
  · obtain ⟨hp2, hs2⟩ := clip_piece hG h2.cont hl.1 le_rfl hall
    have hn2 := (clip_split hG h2 hm.1 le_rfl hm.2 hl.2 hin hall hqp.symm).resolve_left
      (not_not.2 hpb)
    have hτ : β τ ∈ G := hall τ (right_mem_Icc.2 hl.2)
    have hpτ : p ≠ T (α s₀) := by
      rw [← hc]; exact fun he => hn2 ⟨τ, right_mem_Icc.2 hl.2, he.symm⟩
    obtain ⟨S, hS, hSp, hSm, hpS, r, hr, hr0⟩ := clip_escape hG h1 hu hs (hc ▸ hτ) hpτ
    refine ⟨(fun x => T (β x)) '' Icc l τ ∪ S, union_subset (hs2.trans subset_union_right)
      (hS.trans subset_union_left), ?_, Or.inl ⟨l, left_mem_Icc.2 hl.2, rfl⟩, ?_, r, Or.inr hr, hr0⟩
    · refine hp2.union (T (α s₀)) ⟨τ, right_mem_Icc.2 hl.2, ?_⟩ hSm hSp
      change T (β τ) = _
      rw [hc]
    · rintro (h' | h')
      exacts [hn2 h', hpS h']

end IGBlueprint.Lib.N34_4
