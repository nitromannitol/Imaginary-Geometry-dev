import IGBlueprint.Lib.N4_1FieldHull
import IGBlueprint.Lib.N4_1FieldSect
import IGBlueprint.Lib.N4_1DiffGap
import IGBlueprint.Lib.N4_1GapForce

/-! # Node 4.1, fact 7: one side near a real point that the hull does not reach

`SideAt N A l r a S`: the stage `a` of the launch `A` at its last time `S`. The real points between the
middle cap and `l`, `r` are at a positive distance from the hull (`SideAt.off`). Near such a point the
Loewner map read in the common coordinate is an upper chart (`SideAt.chart_near`) and the active mean
has one angle term (`SideAt.sect_mean`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap

/-- A real segment that the trace avoids and with one end off the closed hull is off the closed hull. -/
theorem off_segment {a : Stage} {S : ℝ≥0} (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated)
    (hS : (S : ℝ≥0∞) ≤ a.life) {x y : ℝ} (hT : ∀ t ∈ uIcc x y, (t : ℂ) ∉ a.track S)
    (hy : (y : ℂ) ∉ closure (a.toDrive.hull S)) : (x : ℂ) ∉ closure (a.toDrive.hull S) := by
  set T := a.track S
  set K := a.toDrive.hull S
  have hTc : IsCompact T := isCompact_track hg hS
  set J : Set ℂ := (fun t : ℝ => (t : ℂ)) '' uIcc x y with hJ
  have hJc : IsCompact J := isCompact_uIcc.image Complex.continuous_ofReal
  have hJv : Convex ℝ J := by
    have := (convex_uIcc x y).linear_image Complex.ofRealCLM.toLinearMap
    exact this
  have hdis : Disjoint J T := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ h
    exact hT t ht h
  obtain ⟨ε, hε, hd⟩ := hdis.exists_thickenings hJc hTc.isClosed
  set G : Set ℂ := thickening ε J ∩ QuantumZipper.H with hG
  have hGc : IsPreconnected G :=
    ((hJv.thickening ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hTG : ∀ z ∈ G, z ∉ T := fun z hz h =>
    Set.disjoint_left.1 hd hz.1 (self_subset_thickening hε T h)
  have hO1 : IsOpen (QuantumZipper.H \ K) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull
    (hW.comp continuous_real_toNNReal) S.coe_nonneg
  have hO2 : IsOpen (K \ T) := isOpen_sealed hW h0 hg hS
  have hxJ : (x : ℂ) ∈ thickening ε J := self_subset_thickening hε _ ⟨x, left_mem_uIcc, rfl⟩
  have hyJ : (y : ℂ) ∈ thickening ε J := self_subset_thickening hε _ ⟨y, right_mem_uIcc, rfl⟩
  have hoff : G ⊆ QuantumZipper.H \ K := by
    refine hGc.subset_left_of_subset_union hO1 hO2 ?_ ?_ ?_
    · exact Set.disjoint_left.2 fun z h1 h2 => h1.2 h2.1
    · intro z hz
      by_cases h : z ∈ K
      · exact Or.inr ⟨h, hTG z hz⟩
      · exact Or.inl ⟨hz.2, h⟩
    · have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (y : ℂ), z ∈ thickening ε J ∧ z ∉ closure K := by
        refine (mem_nhdsWithin_of_mem_nhds ?_)
        exact inter_mem (isOpen_thickening.mem_nhds hyJ) (isClosed_closure.isOpen_compl.mem_nhds hy)
      obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨z, ⟨h1, h3⟩, h3, fun h => h2 (subset_closure h)⟩
  intro hx
  obtain ⟨z, hz, hzK⟩ := mem_closure_iff.1 hx _ isOpen_thickening hxJ
  exact (hoff ⟨hz, hzK.1⟩).2 hzK

/-- The stage of one launch at its last time. -/
structure SideAt (N : Nest) (A : Launch) (l r : ℝ) (a : Stage) (S : ℝ≥0) : Prop where
  hN : N.valid
  hA : A.valid N
  out : Outside N l r
  tr : Traced A.word a
  life : (S : ℝ≥0∞) ≤ a.life
  trace : ∀ t ≤ S, ∃ p ∈ closure (onSphere N.inner.inside), pt (a.η t) = A.embed p
  hull_sub : a.toDrive.hull S ⊆ localCoord A.embed '' points N.middle.inside
  endl : a.toDrive.exposed (A.wall l) S
  endr : a.toDrive.exposed (A.wall r) S

theorem sideA {N : Nest} {A B : Launch} {l r K : ℝ} (hN : N.valid) (hA : A.valid N)
    (ho : Outside N l r) {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ}
    (ha : Traced A.word a) (h : ImageChart N A B l r K a b S s f) : SideAt N A l r a S :=
  ⟨hN, hA, ho, ha, h.life, fun t ht => by
    obtain ⟨p, hp, h1, -⟩ := h.trace t ht
    exact ⟨p, hp, h1⟩, h.hull_sub S le_rfl, (h.ends l (Or.inl rfl)).1, (h.ends r (Or.inr rfl)).1⟩

theorem sideB {N : Nest} {A B : Launch} {l r K : ℝ} (hN : N.valid) (hB : B.valid N)
    (ho : Outside N l r) {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ}
    (hb : Traced B.word b) (h : ImageChart N A B l r K a b S s f) : SideAt N B l r b (s S) := by
  refine ⟨hN, hB, ho, hb, h.life', fun u hu => ?_, h.hull_sub' S le_rfl,
    (h.ends l (Or.inl rfl)).2.1, (h.ends r (Or.inr rfl)).2.1⟩
  have hc : ContinuousOn s (Icc 0 S) := h.cont.mono fun t ht => ht.2
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc bot_le hc (show u ∈ Icc (s 0) (s S) from
    ⟨by rw [h.zero]; exact bot_le, hu⟩)
  obtain ⟨p, hp, -, h2⟩ := h.trace t ht.2
  exact ⟨p, hp, h2⟩

namespace SideAt

variable {N : Nest} {A : Launch} {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S)

include H

theorem cont : Continuous a.toDrive.realDriver := H.tr.frozen.1.comp continuous_real_toNNReal

/-- The trace does not reach the real points off the inner cap. -/
theorem track_off {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hx' : x ∉ N.inner.flat) :
    (A.wall x : ℂ) ∉ a.track S := by
  rintro ⟨t, ht, he⟩
  obtain ⟨p, hp, h1⟩ := H.trace t ht.2
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  have h2 : A.embed (realPt x) = A.embed p := by
    rw [← h1, he, H.hA.2.2.2.2.2.2.2.2.2 x hxf]
    rfl
  have h3 : realPt x = p := H.hA.2.2.2.1 (realPt_mem_closure H.hN.2.2.1 hxf)
    (closure_inner_subset H.hN hp) h2
  rw [← h3, closure_eq_self_union_frontier, frontier_of_valid H.hN.1] at hp
  rcases hp with hp | hp | ⟨y, hy, hyx⟩
  · exact real_not_onSphere_cap H.hN.1 x hp
  · rcases realPt_edge H.hN.1 hp with h | h
    · exact hx' (h ▸ ⟨le_rfl, (H.hN.1.1.trans H.hN.1.2.1).le⟩)
    · exact hx' (h ▸ ⟨(H.hN.1.1.trans H.hN.1.2.1).le, le_rfl⟩)
  · rw [Complex.ofReal_injective (pt_inj hyx)] at hy
    exact hx' hy

/-- **The closed hull does not reach the points between the middle cap and `l`, `r`.** -/
theorem off {x : ℝ} (hx : x ∈ Icc l N.middle.l ∨ x ∈ Icc N.middle.r r) :
    (A.wall x : ℂ) ∉ closure (a.toDrive.hull S) := by
  have hW := H.tr.frozen.1
  have h1 := H.hN.2.2.2.1.1
  have h2 := H.hN.2.2.2.1.2.1
  have h3 := H.hN.2.1.1
  have h4 := H.hN.2.1.2.1
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := H.out
  have hseg : ∀ {u v : ℝ}, u < v → Icc u v ⊆ Ioo N.outer.l N.outer.r →
      uIcc (A.wall u) (A.wall v) ⊆ A.wall '' Icc u v := by
    intro u v huv hsub
    have hc : ContinuousOn A.wall (Icc u v) := fun t ht =>
      (wall_continuous H.hN H.hA (hsub ht)).continuousWithinAt
    have := intermediate_value_uIcc (a := u) (b := v) (f := A.wall) (by rwa [uIcc_of_le huv.le])
    rwa [uIcc_of_le huv.le] at this
  rcases hx with hx | hx
  · have hsub : Icc l N.middle.l ⊆ Ioo N.outer.l N.outer.r := fun t ht =>
      ⟨o1.trans_le ht.1, by linarith [ht.2]⟩
    refine off_segment hW H.tr.zero H.tr.generated H.life (y := A.wall l) (fun t ht => ?_)
      (InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive H.cont S.coe_nonneg H.endl)
    rw [uIcc_comm] at ht
    obtain ⟨u, hu, rfl⟩ := hseg o2 hsub (uIcc_subset_uIcc left_mem_uIcc (by
      have hm := H.hA.2.2.2.2.2.2.2.2.1.monotoneOn
      have e := fun {t} (ht : t ∈ Icc l N.middle.l) => Ioo_subset_Icc_self (hsub ht)
      rw [mem_uIcc]
      exact Or.inl ⟨hm (e ⟨le_rfl, o2.le⟩) (e hx) hx.1, hm (e hx) (e ⟨o2.le, le_rfl⟩) hx.2⟩) ht)
    exact H.track_off (hsub hu) fun h => absurd h.1 (by linarith [hu.2])
  · have hsub : Icc N.middle.r r ⊆ Ioo N.outer.l N.outer.r := fun t ht =>
      ⟨by linarith [ht.1], ht.2.trans_lt o4⟩
    refine off_segment hW H.tr.zero H.tr.generated H.life (y := A.wall r) (fun t ht => ?_)
      (InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive H.cont S.coe_nonneg H.endr)
    obtain ⟨u, hu, rfl⟩ := hseg o3 hsub (uIcc_subset_uIcc (by
      have hm := H.hA.2.2.2.2.2.2.2.2.1.monotoneOn
      have e := fun {t} (ht : t ∈ Icc N.middle.r r) => Ioo_subset_Icc_self (hsub ht)
      rw [mem_uIcc]
      exact Or.inl ⟨hm (e ⟨le_rfl, o3.le⟩) (e hx) hx.1, hm (e hx) (e ⟨o3.le, le_rfl⟩) hx.2⟩)
        right_mem_uIcc ht)
    exact H.track_off (hsub hu) fun h => absurd h.2 (by linarith [hu.1])

/-- **The Loewner map in the common coordinate is an upper chart** near a real point off the hull. -/
theorem chart_near {c : ℝ} (hc : c ∈ Ioo N.outer.l N.outer.r) (hc0 : c ≠ 0)
    (hoff : (A.wall c : ℂ) ∉ closure (a.toDrive.hull S)) :
    ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ F (ball (c : ℂ) δ) ∧
      (∀ z ∈ ball (c : ℂ) δ, 0 < z.im → 0 < (F z).im) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ → (F t).im = 0) ∧ deriv F c ≠ 0 ∧
      ∀ z ∈ ball (c : ℂ) δ, 0 < z.im → z ∈ points N.outer.inside ∧
        localCoord A.embed z ∉ a.toDrive.hull S ∧ F z = a.toDrive.centered S (localCoord A.embed z) := by
  obtain ⟨δ₁, g, hδ₁, hup, hd, hi, hgf, -⟩ := flat_nhd H.hN H.hA hc
  have hcb : (c : ℂ) ∈ ball (c : ℂ) δ₁ := mem_ball_self hδ₁
  have hW := H.cont
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using H.tr.zero
  have hgr : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ₁ → t ∈ N.outer.flat → g t = (A.wall t : ℂ) :=
    fun t ht ht' => by rw [hgf t ht (by simp), local_real H.hA ht']
  have hgc := hgr c hcb (Ioo_subset_Icc_self hc)
  have hal := (alive_iff hW hW0 S.coe_nonneg (wall_ne H.hA hc
    ⟨by linarith [H.hN.2.2.1.1], H.hN.2.2.1.2.1⟩ hc0)).2 hoff
  obtain ⟨u, hu⟩ := id hal
  obtain ⟨ε, hε, hlow, hwb⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu S.coe_nonneg
  set D := ball (A.wall c : ℂ) (InteractingSLE.ZhanGT4.aliveRad S ε) with hD
  have hfd : ∀ w ∈ D, DifferentiableAt ℂ (QuantumZipper.fwdMap a.toDrive.realDriver S) w :=
    fun w hw => (InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc hW hu hε hlow hw
      ⟨S.coe_nonneg, le_rfl⟩).differentiableAt
  have hgcont : ContinuousAt g c := (hd.differentiableAt (isOpen_ball.mem_nhds hcb)).continuousAt
  have hnh : ∀ᶠ z in 𝓝 (c : ℂ), z ∈ ball (c : ℂ) δ₁ ∧ g z ∈ D ∧ g z ∉ closure (a.toDrive.hull S) ∧
      z.re ∈ Ioo N.outer.l N.outer.r := by
    refine inter_mem (isOpen_ball.mem_nhds hcb) (inter_mem ?_ (inter_mem ?_ ?_))
    · exact hgcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hgc]))
    · exact hgcont.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds (by rwa [hgc]))
    · exact Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hnh
  have hpos : ∀ z ∈ ball (c : ℂ) δ, 0 < z.im → z ∈ points N.outer.inside ∧
      localCoord A.embed z ∈ QuantumZipper.H \ a.toDrive.hull S ∧ g z = localCoord A.embed z := by
    intro z hz hzi
    obtain ⟨h1, -, h3, -⟩ := hb z hz
    have h4 := hup z h1 hzi
    have h5 := hgf z h1 hzi.le
    refine ⟨h4, ⟨(embed_pt H.hA h4).2, fun h => h3 (subset_closure (by rwa [h5]))⟩, h5⟩
  refine ⟨δ, fun z => QuantumZipper.fwdMap a.toDrive.realDriver S (g z), hδ, fun z hz => ?_,
    fun z hz hzi => ?_, fun t ht => ?_, ?_, fun z hz hzi => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hb z hz
    exact ((hfd _ h2).comp z (hd.differentiableAt (isOpen_ball.mem_nhds h1))).differentiableWithinAt
  · obtain ⟨-, h2, h3⟩ := hpos z hz hzi
    beta_reduce
    rw [h3]
    exact N4_1Diff.im_centered_pos H.tr.frozen.1 h2.1 h2.2
  · obtain ⟨h1, -, -, h4⟩ := hb _ ht
    beta_reduce
    rw [hgr t h1 (Ioo_subset_Icc_self (by simpa using h4))]
    exact InteractingSLE.Exist.StagedLaw.im_fwdMap_ofReal _ S.coe_nonneg _
  · have h1 : HasDerivAt g (deriv g c) (c : ℂ) :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hcb)).hasDerivAt
    have h2 := InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc hW hu hε hlow hwb
      (t := S) ⟨S.coe_nonneg, le_rfl⟩
    rw [← hgc] at h2
    have h3 := (h2.comp (c : ℂ) h1).deriv
    rw [show (fun z => QuantumZipper.fwdMap a.toDrive.realDriver S (g z)) =
      QuantumZipper.fwdMap a.toDrive.realDriver S ∘ g from rfl, h3]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hcb)
  · obtain ⟨h1, h2, h3⟩ := hpos z hz hzi
    exact ⟨h1, h2.2, by beta_reduce; rw [h3]; rfl⟩

end SideAt

end IGBlueprint.Lib.N4_1Field
