import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N4_1ChainTopo
import IGBlueprint.Lib.N4_1PartsDefs

/-!
# The picture of a launch

For the image chain (`N4_1Chain`). For a launch `T` of a nest `N`, in the local coordinate `e = localCoord T.embed`:
`dom N T` is the image of the outer cap with its open base, `cor N T` the image of the closed inner cap, and `side` says
that these are a `Side` with marked points `T.wall l`, `T.wall r`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexConjugate
open InteractingSLE (fillH)
open IGBlueprint IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1Chain

/-- The outer cap with its open base. -/
def base (N : Nest) : Set ℂ := points N.outer.inside ∪ Complex.ofReal '' Ioo N.outer.l N.outer.r

/-- Its image under a launch. -/
def dom (N : Nest) (T : Launch) : Set ℂ := localCoord T.embed '' base N

/-- The image of the closed inner cap under a launch. -/
def cor (N : Nest) (T : Launch) : Set ℂ := localCoord T.embed '' clos N.inner

theorem points_sub_clos (A : Cap) : points A.inside ⊆ clos A := fun _ hz => subset_closure (mem_onSphere.2 hz)

theorem flat_sub_clos {A : Cap} (hA : A.valid) : Complex.ofReal '' A.flat ⊆ clos A := by
  rintro _ ⟨x, hx, rfl⟩; exact realPt_mem_closure hA hx

theorem im_pos_of_mem {A : Cap} (hA : A.valid) {z : ℂ} (hz : z ∈ points A.inside) : 0 < z.im := inside_le_hWin hA hz

theorem mem_clos_iff {A : Cap} (hA : A.valid) {x : ℝ} : (x : ℂ) ∈ clos A ↔ x ∈ A.flat := by
  refine ⟨fun hx => ?_, fun hx => flat_sub_clos hA ⟨x, hx, rfl⟩⟩
  obtain ⟨γ, -, -, -, -, htr⟩ := exists_edge hA
  rw [clos_eq hA htr] at hx
  rcases hx with h | h | ⟨y, hy, hyx⟩
  · exact absurd (im_pos_of_mem hA h) (by simp)
  · have hlr : A.l < A.r := hA.1.trans hA.2.1
    rcases real_edge hA (x := x) (htr ▸ mem_image_of_mem pt h) with rfl | rfl
    · exact ⟨le_rfl, hlr.le⟩
    · exact ⟨hlr.le, le_rfl⟩
  · exact Complex.ofReal_injective hyx ▸ hy

section Nest

variable {N : Nest} (hN : N.valid)
include hN

/-- The closed inner cap lies in the middle cap with its base. -/
theorem clos_inner_middle : clos N.inner ⊆ points N.middle.inside ∪ Complex.ofReal '' N.middle.flat := by
  intro z hz
  obtain ⟨γ, -, -, -, -, htr⟩ := exists_edge hN.2.1
  have hw := hN.2.2.2.1
  have h1 : z ∈ clos N.middle := closure_mono hw.2.2.1 hz
  rw [clos_eq hN.2.1 htr] at h1
  rcases h1 with h | h | h
  · exact Or.inl h
  · exact absurd (htr ▸ mem_image_of_mem pt h) (Set.disjoint_left.1 hw.2.2.2 hz)
  · exact Or.inr h

theorem middle_flat_sub {x : ℝ} (hx : x ∈ N.middle.flat) : x ∈ Ioo N.outer.l N.outer.r :=
  ⟨hN.2.2.2.2.1.trans_le hx.1, hx.2.trans_lt hN.2.2.2.2.2.1⟩

theorem clos_inner_base : clos N.inner ⊆ base N := fun z hz => by
  rcases clos_inner_middle hN hz with h | ⟨x, hx, rfl⟩
  · exact Or.inl (middle_subset_outer hN h)
  · exact Or.inr ⟨x, middle_flat_sub hN hx, rfl⟩

theorem base_sub_clos : base N ⊆ clos N.outer := by
  rintro z (h | ⟨x, hx, rfl⟩)
  · exact points_sub_clos _ h
  · exact flat_sub_clos hN.2.2.1 ⟨x, Ioo_subset_Icc_self hx, rfl⟩

variable {T : Launch} (hT : T.valid N)
include hT

omit hN in
theorem coord_real {x : ℝ} (hx : x ∈ N.outer.flat) : localCoord T.embed x = (T.wall x : ℂ) := by
  have h := hT.2.2.2.2.2.2.2.2.2 x hx
  show value (T.embed (realPt x)) = _
  rw [h]; rfl

omit hN in
theorem coord_im_pos {z : ℂ} (hz : z ∈ points N.outer.inside) : 0 < (localCoord T.embed z).im := (embed_pt hT hz).2

/-- **Near a point of the open outer base, the image is a neighborhood in the closed half-plane.** -/
theorem base_nhd_outer {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    ∃ ε > 0, ∀ w ∈ ball ((T.wall x : ℝ) : ℂ) ε, 0 ≤ w.im → w ∈ dom N T := by
  have hC := hN.2.2.1
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  have hxE : realPt x ∉ N.outer.edge.trace := fun h => by
    rcases real_edge hC h with h | h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  obtain ⟨ε0, hε0, hup0, -⟩ := nhd_inside hC hxf hxE
  obtain ⟨hxl, hxr⟩ := hx
  set δ := min ε0 (min (x - N.outer.l) (N.outer.r - x)) with hδdef
  have hδ : 0 < δ := lt_min hε0 (lt_min (by linarith) (by linarith))
  have hre : ∀ w ∈ ball (x : ℂ) δ, w.re ∈ Ioo N.outer.l N.outer.r := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - x)).trans_lt hw
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    have h1 : δ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hre
    exact ⟨by linarith, by linarith⟩
  set f := localCoord T.embed with hfdef
  have hmono := hT.2.2.2.2.2.2.2.2.1
  have hupP : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → w ∈ points N.outer.inside := fun w hw hwi =>
    mem_onSphere.1 (hup0 w (ball_subset_ball (min_le_left _ _) hw) hwi)
  have hrw : ∀ w : ℂ, w.im = 0 → w = (w.re : ℂ) := fun w hw => Complex.ext (by simp) (by simp [hw])
  have hreal : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 → f w = (T.wall w.re : ℂ) := fun w hw hwi => by
    conv_lhs => rw [hrw w hwi]
    exact coord_real hT (Ioo_subset_Icc_self (hre w hw))
  have hupI : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → 0 < (f w).im := fun w hw hwi => coord_im_pos hT (hupP w hw hwi)
  have hr : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 → (f w).im = 0 := fun w hw hwi => by
    rw [hreal w hw hwi, Complex.ofReal_im]
  have hbase : ball (x : ℂ) δ ∩ {z | 0 ≤ z.im} ⊆ base N := fun w hw => by
    rcases eq_or_lt_of_le (show 0 ≤ w.im from hw.2) with h | h
    · exact Or.inr ⟨w.re, hre w hw.1, (hrw w h.symm).symm⟩
    · exact Or.inl (hupP w hw.1 h)
  have hsub := hbase.trans (base_sub_clos hN)
  have hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := (continuousOn_coord hT).mono hsub
  have hd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}) :=
    hT.2.2.2.2.2.2.1.mono fun w' hw' => hupP w' hw'.1 hw'.2
  have hinj : InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := (injOn_coord hT).mono hsub
  obtain ⟨g, hg, hgf, hgc⟩ := reflection_conj f x δ hδ hc hd hr
  have hginj : InjOn g (ball (x : ℂ) δ) := injOn_reflection hupI hr hinj hgf hgc
  have hgo : IsOpen (g '' ball (x : ℂ) δ) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hg hginj
  have hxb : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hgx : g x = (T.wall x : ℂ) := by
    rw [hgf _ hxb (Complex.ofReal_im x).ge]; exact coord_real hT hxf
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hgo _ (hgx ▸ mem_image_of_mem g hxb)
  refine ⟨ε, hε, fun w hw hw0 => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hb hw
  have hzi : 0 ≤ z.im := by
    by_contra hneg
    exact absurd (im_neg_of_lower hupI hgc hz (not_le.1 hneg)) (not_lt.2 hw0)
  exact ⟨z, hbase ⟨hz, hzi⟩, (hgf z hz hzi).symm⟩

omit hN in
theorem isOpen_coord_image : IsOpen (localCoord T.embed '' points N.outer.inside) :=
  SmallGammaGeodesics.CC.isOpen_image_conf N.outer.inside.2 hT.2.2.2.2.2.2.1 (injOn_localCoord hT)

omit hN in
/-- Real points of the image come from the base. -/
theorem real_of_coord {z : ℂ} (hz : z ∈ base N) (h0 : (localCoord T.embed z).im = 0) :
    ∃ x ∈ Ioo N.outer.l N.outer.r, z = x ∧ localCoord T.embed z = (T.wall x : ℂ) := by
  rcases hz with h | ⟨x, hx, rfl⟩
  · exact absurd (coord_im_pos hT h) (by rw [h0]; exact lt_irrefl 0)
  · exact ⟨x, hx, rfl, coord_real hT (Ioo_subset_Icc_self hx)⟩

omit hN in
theorem coord_zero (h0 : (0 : ℂ) ∈ clos N.outer) : localCoord T.embed 0 = 0 := by
  have h1 := embed_eq hT h0
  rw [hT.2.1] at h1
  exact (pt_injective h1).symm

omit hT in
theorem isPreconnected_clos_inner : IsPreconnected (clos N.inner) := by
  obtain ⟨z₀, hz₀, h⟩ := hN.1.2.2.2.2.2.1
  have h1 : IsPreconnected (onSphere N.inner.inside) := by rw [h]; exact isPreconnected_connectedComponentIn
  have h2 : closure (onSphere N.inner.inside) ⊆ range pt := fun y hy => by
    obtain ⟨z, -, rfl⟩ := exists_pt hN.1 hy
    exact ⟨z, rfl⟩
  exact h1.closure.preimage_of_isOpenMap pt_injective OnePoint.isOpenEmbedding_coe.isOpenMap h2

omit hT in
theorem zero_mem_inner : (0 : ℂ) ∈ clos N.inner :=
  (mem_clos_iff hN.1 (x := 0)).2 ⟨hN.1.1.le, hN.1.2.1.le⟩

end Nest

end IGBlueprint.Lib.N4_1Chain
