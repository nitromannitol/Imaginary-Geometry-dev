import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N27_5FinHRDet

/-!
# Node 28.2, piece P8c: the contacts of a passage with its last loop

`mem_outer`, `sub_outer`: the outside of a closed set. `loop_visit`: a point of the past which is a limit of the
outside is on the loop or on the passage after it. `loop_root`: if contacts accumulate at a time `τ` from the
right, the position at `τ` is on the loop, at a loop time `y`, and the later contacts have loop times after `y`.
`loop_off_own`: the later contacts are off the passage just before `τ`. `loop_near`: near the position at `τ`
only the loop up to a time after `y` and the passage just before `τ` are visited.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2P8c

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N27_5FinHR (earlier_split)

/-- A continuous path in the image of a compact set is read continuously. -/
theorem read_cont {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℂ} (hc : ContinuousOn f K)
    (hi : InjOn f K) {q : ℝ → X} {s : Set ℝ} (hq : MapsTo q s K) (h : ContinuousOn (f ∘ q) s) : ContinuousOn q s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding (K.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  have h2 : Continuous fun t : s => (⟨q t, hq t.2⟩ : K) := by
    rw [h1.isInducing.continuous_iff]; exact h
  exact continuous_subtype_val.comp h2

/-! ### The outside of a closed set -/

theorem outer_off {C : Set ℂ} {z : ℂ} (h : z ∈ outer C) : z ∉ C := by
  obtain ⟨U, h1, -, h2, -⟩ := h
  exact h1 h2

/-- A connected set off `C` which meets the outside lies in it. -/
theorem sub_outer {C S : Set ℂ} (hS : IsPreconnected S) (h : S ⊆ Cᶜ) {z : ℂ} (hz : z ∈ S) (ho : z ∈ outer C) :
    S ⊆ outer C := fun w hw => by
  obtain ⟨U, h1, h2, h3, h4⟩ := ho
  exact ⟨S ∪ U, union_subset h h1, hS.union z hz h3 h2, Or.inl hw, fun hb => h4 (hb.subset subset_union_right)⟩

/-- A limit of the outside off `C` is outside. -/
theorem mem_outer {C : Set ℂ} (hC : IsClosed C) {z : ℂ} (hz : z ∈ closure (outer C)) (h : z ∉ C) : z ∈ outer C := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z h
  obtain ⟨w, h1, h2⟩ := Metric.mem_closure_iff.1 hz r hr
  exact sub_outer (convex_ball z r).isPreconnected hb (mem_ball'.2 h2) h1 (mem_ball_self hr)

/-! ### Contacts -/

variable {a : Passage} {u t S τ : ℝ}

theorem loop_memI (pa : IsPath a) (hP : PastLoop a u t S) {s : ℝ} (hs : s ∈ Icc u S) : s ∈ a.I :=
  pa.ord.out (hP.loop.sub ⟨le_rfl, hP.loop.lt.le⟩) hP.mem hs

theorem loop_cont (pa : IsPath a) (hP : PastLoop a u t S) : ContinuousOn a.pos (Icc u S) :=
  pa.contIcc (hP.loop.sub ⟨le_rfl, hP.loop.lt.le⟩) hP.mem

theorem loop_contAt (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S) : ContinuousAt a.pos τ :=
  N28_2Fin.localArc_cont (pa.arc τ (loop_memI pa hP ⟨hP.loop.lt.le.trans hτ.1, hτ.2.le⟩))

theorem loop_closed (pa : IsPath a) (hP : PastLoop a u t S) : IsClosed (a.pos '' Icc u t) :=
  (isCompact_Icc.image_of_continuousOn ((loop_cont pa hP).mono (Icc_subset_Icc_right hP.lt.le))).isClosed

/-- The loop is in the past. -/
theorem loop_sub (hP : PastLoop a u t S) (hτ : t ≤ τ) : a.pos '' Icc u t ⊆ a.earlier τ :=
  (image_mono (show Icc u t ⊆ a.I ∩ Iic τ from fun _ hs => ⟨hP.loop.sub hs, hs.2.trans hτ⟩)).trans subset_closure

/-- **A point of the past which is a limit of the outside.** -/
theorem loop_visit (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S) {z : ℂ} (hz : z ∈ a.earlier τ)
    (ho : z ∈ closure (outer (a.pos '' Icc u t))) : z ∈ a.pos '' Icc u t ∨ z ∈ a.pos '' Icc t τ := by
  have hut := hP.loop.lt
  rw [earlier_split pa (loop_memI pa hP ⟨hut.le, hP.lt.le⟩) (loop_memI pa hP ⟨hut.le.trans hτ.1, hτ.2.le⟩) hτ.1] at hz
  refine hz.imp_left fun h1 => ?_
  by_contra h2
  exact Set.disjoint_left.1 hP.loop.past h1 (mem_outer (loop_closed pa hP) ho h2)

/-- A later contact is on the loop. -/
theorem loop_contact (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S) {v : ℝ} (hv : v ∈ Ioc τ S)
    (h : a.pos v ∈ a.earlier τ) : ∃ y ∈ Icc u t, a.pos v = a.pos y := by
  have htv : t < v := hτ.1.trans_lt hv.1
  rcases loop_visit pa hP hτ h (hP.loop.future v (loop_memI pa hP ⟨hP.loop.lt.le.trans htv.le, hv.2⟩) htv) with
    ⟨y, hy, he⟩ | ⟨s, hs, he⟩
  · exact ⟨y, hy, he.symm⟩
  · have := hP.inj ⟨hs.1, hs.2.trans hτ.2.le⟩ ⟨htv.le, hv.2⟩ he
    exact absurd (this ▸ hs.2) (not_le.2 hv.1)

/-- **The contact at `τ`.** -/
theorem loop_root (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hr : ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ a.earlier τ) : ∃ y ∈ Ico u t, a.pos y = a.pos τ ∧
      ∀ v ∈ Ioc τ S, ∀ y' ∈ Icc u t, a.pos v = a.pos y' → y < y' := by
  have hut := hP.loop.lt
  have h1 : a.pos τ ∈ a.pos '' Icc u t := by
    refine (loop_closed pa hP).mem_of_frequently_of_tendsto (b := 𝓝[>] τ) ?_
      ((loop_contAt pa hP hτ).tendsto.mono_left nhdsWithin_le_nhds)
    refine (hr.and_eventually (Ioc_mem_nhdsGT hτ.2)).mono fun v hv => ?_
    obtain ⟨y, hy, he⟩ := loop_contact pa hP hτ hv.2 hv.1
    exact ⟨y, hy, he.symm⟩
  rcases hτ.1.eq_or_lt with rfl | h2
  · exact ⟨u, ⟨le_rfl, hut⟩, hP.loop.base, fun v hv y' hy' he => (hP.order v hv v hv y' hy' y' hy' he he).1⟩
  · obtain ⟨y, hy, he⟩ := h1
    have h3 : τ ∈ Ioc t S := ⟨h2, hτ.2.le⟩
    obtain ⟨-, h4, -⟩ := hP.order τ h3 τ h3 y hy y hy he.symm he.symm
    exact ⟨y, ⟨hy.1, h4⟩, he, fun v hv y' hy' he' =>
      (hP.order τ h3 v ⟨h2.trans hv.1, hv.2⟩ y hy y' hy' he.symm he').2.2 hv.1⟩

/-- **Later contacts are off the passage just before `τ`.** -/
theorem loop_off_own (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hr : ∃ᶠ v in 𝓝[>] τ, a.pos v ∈ a.earlier τ) : ∃ m, u ≤ m ∧ m < τ ∧ ∀ᶠ v in 𝓝[>] τ, ∀ s ∈ Icc m τ, a.pos v ≠ a.pos s := by
  have hut := hP.loop.lt
  rcases hτ.1.eq_or_lt with rfl | h2
  · obtain ⟨v₀, h1, hv₀⟩ := (hr.and_eventually (Ioc_mem_nhdsGT hτ.2)).exists
    obtain ⟨y₀, hy₀, he₀⟩ := loop_contact pa hP hτ hv₀ h1
    obtain ⟨h3, h4, -⟩ := hP.order v₀ hv₀ v₀ hv₀ y₀ hy₀ y₀ hy₀ he₀ he₀
    refine ⟨y₀, hy₀.1, h4, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hv₀.1] with v hv s hs he
    have h5 := (hP.order v ⟨hv.1, hv.2.le.trans hv₀.2⟩ v₀ hv₀ s ⟨hy₀.1.trans hs.1, hs.2⟩ y₀ hy₀ he he₀).2.2 hv.2
    exact absurd hs.1 (not_le.2 h5)
  · refine ⟨t, hut.le, h2, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hτ.2] with v hv s hs he
    have := hP.inj ⟨h2.le.trans hv.1.le, hv.2⟩ ⟨hs.1, hs.2.trans hτ.2.le⟩ he
    exact absurd (this ▸ hs.2) (not_le.2 hv.1)

/-- **The visits near the contact.** -/
theorem loop_near (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S) {y d m : ℝ} (hy : y ∈ Ico u t)
    (he : a.pos y = a.pos τ) (hd : y < d) (hm : m < τ) : ∀ᶠ z in 𝓝 (a.pos τ),
      (z ∈ a.pos '' Icc u t ∨ z ∈ a.pos '' Icc t τ) → z ∈ a.pos '' Icc u d ∨ z ∈ a.pos '' Ioc m τ := by
  have hut := hP.loop.lt
  have hsub : Icc u τ ⊆ Icc u S := Icc_subset_Icc_right hτ.2.le
  have hJ : IsCompact (Icc u τ ∩ Icc d m) := isCompact_Icc.inter isCompact_Icc
  have h1 : a.pos τ ∉ a.pos '' (Icc u τ ∩ Icc d m) := by
    rintro ⟨s, ⟨hs, hs'⟩, h⟩
    rcases lt_or_ge s t with h2 | h2
    · have := hP.loop.inj ⟨hs.1, h2⟩ hy (h.trans he.symm)
      exact absurd (this ▸ hs'.1) (not_le.2 hd)
    · have := hP.inj ⟨h2, hs.2.trans hτ.2.le⟩ ⟨hτ.1, hτ.2.le⟩ h
      exact absurd (this ▸ hs'.2) (not_le.2 hm)
  have h2 := (hJ.image_of_continuousOn ((loop_cont pa hP).mono (inter_subset_left.trans hsub))).isClosed
  filter_upwards [h2.isOpen_compl.mem_nhds h1] with z hz hz'
  have h3 : ∃ s ∈ Icc u τ, a.pos s = z := by
    rcases hz' with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · exact ⟨s, ⟨hs.1, hs.2.trans hτ.1⟩, h⟩
    · exact ⟨s, ⟨hut.le.trans hs.1, hs.2⟩, h⟩
  obtain ⟨s, hs, rfl⟩ := h3
  rcases le_or_gt s d with h4 | h4
  · exact Or.inl ⟨s, ⟨hs.1, h4⟩, rfl⟩
  · rcases le_or_gt s m with h5 | h5
    · exact absurd ⟨s, ⟨hs, h4.le, h5⟩, rfl⟩ hz
    · exact Or.inr ⟨s, ⟨h5, hs.2⟩, rfl⟩

end IGBlueprint.Lib.N28_2P8c
