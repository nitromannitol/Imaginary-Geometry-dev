import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N11_4Transfer
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N11_4TfrDom
import InteractingSLE.Foundations.Topology.ThetaCurve

/-! # Node 11.4, the middle comparison: the two sides of a gate

`side_or`: in a connected open set which a gate crosses, everything is joined to one of the two halves of the gate. `cross_sep`: a gate of the half plane whose
rails lie on the line separates its two halves (Jordan curve: its arc and a segment of the line). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

/-- The half of the rectangle before the arc. -/
def Lo : Set ℂ := {z ∈ rect | z.re < 0}
/-- The half of the rectangle behind the arc. -/
def Hi : Set ℂ := {z ∈ rect | 0 < z.re}

theorem rect_open : IsOpen rect :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩
theorem trans_sub : transverse ⊆ withRails := fun _ h => h.1
theorem lo_sub : Lo ⊆ rect := fun _ h => h.1
theorem hi_sub : Hi ⊆ rect := fun _ h => h.1

theorem rect_conv : Convex ℝ rect := by
  have : rect = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
    ext z
    show |z.re| < 4 ∧ z.im ∈ Ioo 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Ioo 0 1
    rw [abs_lt]; rfl
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

theorem lo_conn : IsPreconnected Lo := (rect_conv.inter (convex_halfSpace_re_lt 0)).isPreconnected
theorem hi_conn : IsPreconnected Hi := (rect_conv.inter (convex_halfSpace_re_gt 0)).isPreconnected

theorem mid_lo : (⟨-2, 1/2⟩ : ℂ) ∈ Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
theorem mid_hi : (⟨2, 1/2⟩ : ℂ) ∈ Hi := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
theorem mid_rect : (⟨0, 1/2⟩ : ℂ) ∈ rect := ⟨by norm_num, by norm_num⟩
theorem mid_trans : (⟨0, 1/2⟩ : ℂ) ∈ transverse := ⟨rect_sub mid_rect, rfl⟩

theorem rect_cases {z : ℂ} (h : z ∈ rect) : z ∈ Lo ∨ z ∈ transverse ∨ z ∈ Hi := by
  rcases lt_trichotomy z.re 0 with k | k | k
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr (Or.inl ⟨rect_sub h, k⟩)
  · exact Or.inr (Or.inr ⟨h, k⟩)

theorem half_fin {p : Sph} (h : p ∈ half) : p ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h)

theorem half_im {p : Sph} (h : p ∈ half) : 0 < (value p).im := by
  obtain ⟨w, hw, rfl⟩ := h; exact hw

theorem real_off (y : ℝ) : realPt y ∉ half := by
  rintro ⟨w, hw, e⟩
  have h : w = y := OnePoint.coe_injective e
  rw [h] at hw
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((y : ℝ) : ℂ).im from hw))

/-- An injective continuous map of an open set of the plane into the half plane is open. -/
theorem open_img {g : ℂ → Sph} {O : Set ℂ} (hO : IsOpen O) (hc : ContinuousOn g O) (hi : InjOn g O) (hf : ∀ z ∈ O, g z ∈ half) :
    IsOpen (g '' O) := by
  have hp : pole ∉ half := N17_2Comp.pole_not_mem_half
  have h1 : IsOpen ((fun z => value (g z)) '' O) := by
    refine isOpen_image hO ((N10_8Fin.Wc.value_cont hp).comp hc hf) fun z hz w hw e => hi hz hw ?_
    rw [← N17_2Chart.pt_value (half_fin (hf z hz)), ← N17_2Chart.pt_value (half_fin (hf w hw))]; exact congrArg pt e
  have h2 : g '' O = pt '' ((fun z => value (g z)) '' O) := by
    rw [image_image]
    exact image_congr fun z hz => (N17_2Chart.pt_value (half_fin (hf z hz))).symm
  rw [h2]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1

theorem lo_off {g : Gate} (hi : InjOn g withRails) {z : ℂ} (hz : z ∈ rect) (h0 : z.re ≠ 0) : g z ∉ g '' transverse := by
  rintro ⟨w, hw, e⟩
  exact h0 (hi (trans_sub hw) (rect_sub hz) e ▸ hw.2)

theorem arc_closed {g : Gate} (hc : ContinuousOn g withRails) : IsClosed (g '' transverse) :=
  (isCompact_transverse.image_of_continuousOn (hc.mono trans_sub)).isClosed

/-- **In a connected open set which a gate crosses, everything is joined to one of the halves of the gate.** -/
theorem side_or {U : Set Sph} (hU : IsOpen U) (hc : IsPreconnected U) {g : Gate} (gc : ContinuousOn g withRails) (gi : InjOn g withRails)
    (go : IsOpen (g '' rect)) (hs : g '' rect ⊆ U) (hr : ∀ z ∈ withRails \ rect, g z ∉ U) {q : Sph} (hq : q ∈ U \ g '' transverse) :
    g '' Lo ⊆ connectedComponentIn (U \ g '' transverse) q ∨ g '' Hi ⊆ connectedComponentIn (U \ g '' transverse) q := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hA : IsOpen (U \ g '' transverse) := hU.sdiff (arc_closed gc)
  set Y := connectedComponentIn (U \ g '' transverse) q with hY
  have part : ∀ S ⊆ rect, IsPreconnected S → (∀ z ∈ S, z.re ≠ 0) → ∀ z ∈ S, g z ∈ Y → g '' S ⊆ Y := by
    intro S h1 h2 h3 z hz h4
    rw [hY, connectedComponentIn_eq h4]
    refine (h2.image _ (gc.mono (h1.trans rect_sub))).subset_connectedComponentIn ⟨z, hz, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hs ⟨w, h1 hw, rfl⟩, lo_off gi (h1 hw) (h3 w hw)⟩
  by_contra hn
  push Not at hn
  have n1 : ∀ z ∈ Lo, g z ∉ Y := fun z hz k => hn.1 (part Lo lo_sub lo_conn (fun w hw => hw.2.ne) z hz k)
  have n2 : ∀ z ∈ Hi, g z ∉ Y := fun z hz k => hn.2 (part Hi hi_sub hi_conn (fun w hw => hw.2.ne') z hz k)
  have h1 : U ∩ closure Y ⊆ Y := by
    rintro p ⟨hp, hp'⟩
    by_cases k : p ∈ g '' transverse
    · exfalso
      obtain ⟨z, hz, rfl⟩ := k
      have hz' : z ∈ rect := by_contra fun k => hr z ⟨trans_sub hz, k⟩ hp
      obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := mem_closure_iff.1 hp' _ go ⟨z, hz', rfl⟩
      rcases rect_cases hw with k | k | k
      · exact n1 w k h
      · exact (connectedComponentIn_subset _ _ h).2 ⟨w, k, rfl⟩
      · exact n2 w k h
    · have hO : IsOpen (connectedComponentIn (U \ g '' transverse) p) := hA.connectedComponentIn
      obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hp' _ hO (mem_connectedComponentIn ⟨hp, k⟩)
      rw [hY, connectedComponentIn_eq hr', ← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn ⟨hp, k⟩
  have h2 : U ⊆ Y := hc.subset_of_closure_inter_subset hA.connectedComponentIn ⟨q, hq.1, mem_connectedComponentIn hq⟩
    fun p hp => h1 ⟨hp.2, hp.1⟩
  exact (connectedComponentIn_subset _ _ (h2 (hs ⟨_, mid_rect, rfl⟩))).2 ⟨_, mid_trans, rfl⟩

/-- **A gate whose rails lie on the line separates its halves.** -/
theorem cross_sep {g : Gate} (gc : ContinuousOn g withRails) (gi : InjOn g withRails) (gm : MapsTo g rect half)
    (gr : ∀ z ∈ withRails \ rect, ∃ y : ℝ, g z = realPt y) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ half \ g '' transverse)
    {a b : ℂ} (ha : a ∈ Lo) (hb : b ∈ Hi) (ga : g a ∈ S) (gb : g b ∈ S) : False := by
  have fin : ∀ z ∈ withRails, g z ≠ pole := fun z hz => by
    by_cases k : z ∈ rect
    · exact half_fin (gm k)
    · obtain ⟨y, e⟩ := gr z ⟨hz, k⟩
      rw [e]; exact OnePoint.coe_ne_infty _
  set c : ℂ → ℂ := fun z => value (g z) with hcdef
  have ce : ∀ z ∈ withRails, g z = pt (c z) := fun z hz => (N17_2Chart.pt_value (fin z hz)).symm
  have cc : ContinuousOn c withRails :=
    (N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp gc fin
  have ci : InjOn c withRails := fun z hz w hw e => gi hz hw (by rw [ce z hz, ce w hw, e])
  have cp : ∀ z ∈ rect, 0 < (c z).im := fun z hz => half_im (gm hz)
  have tm : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * Complex.I ∈ transverse := fun s hs => ⟨⟨by simp, by simpa using hs⟩, by simp⟩
  have cn : ∀ s : ℝ, s = 0 ∨ s = 1 → ∃ y : ℝ, c ((s : ℂ) * Complex.I) = y := by
    intro s hs
    have h1 : (s : ℂ) * Complex.I ∈ withRails \ rect := by
      refine ⟨trans_sub (tm s (by rcases hs with rfl | rfl <;> simp)), fun k => ?_⟩
      have := k.2
      rcases hs with rfl | rfl <;> simp at this
    obtain ⟨y, e⟩ := gr _ h1
    exact ⟨y, by simp only [hcdef, e]; rfl⟩
  obtain ⟨y₀, e₀⟩ := cn 0 (Or.inl rfl)
  obtain ⟨y₁, e₁⟩ := cn 1 (Or.inr rfl)
  have ty : ∀ s t : ℝ, (s : ℂ) * Complex.I = (t : ℂ) * Complex.I → s = t := fun s t h =>
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  set u : ℝ → ℂ := fun s => c ((s : ℂ) * Complex.I) with hu
  have hu' : IsArcFrom u y₀ y₁ := by
    refine ⟨cc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun s hs => trans_sub (tm s hs), fun s hs t ht e => ty s t (ci (trans_sub (tm s hs)) (trans_sub (tm t ht)) e), ?_, ?_⟩
    · exact e₀
    · exact e₁
  have hy : y₀ ≠ y₁ := fun e => hu'.ne (by rw [e])
  set v : ℝ → ℂ := fun s => ((y₀ + s * (y₁ - y₀) : ℝ) : ℂ) with hv
  have hv' : IsArcFrom v y₀ y₁ := by
    refine ⟨(Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn, fun s _ t _ e => ?_, by simp [hv], by simp [hv]⟩
    have := Complex.ofReal_injective e
    exact mul_right_cancel₀ (sub_ne_zero.2 hy.symm) (add_left_cancel this)
  have ui : ∀ s ∈ Icc (0 : ℝ) 1, (u s).im = 0 → s = 0 ∨ s = 1 := by
    intro s hs h
    by_contra k
    push Not at k
    exact (cp ((s : ℂ) * Complex.I) ⟨by simp, by simpa using ⟨lt_of_le_of_ne hs.1 k.1.symm, lt_of_le_of_ne hs.2 k.2⟩⟩).ne' h
  have huv : arc u ∩ arc v ⊆ {(y₀ : ℂ), (y₁ : ℂ)} := by
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
    rcases ui s hs (by rw [← e]; exact Complex.ofReal_im _) with rfl | rfl
    · exact Or.inl hu'.2.2.1
    · exact Or.inr hu'.2.2.2
  have hJ := isJordanCurve_arc_union hu' hv' huv
  set J := arc u ∪ arc v with hJdef
  have au : ∀ z ∈ transverse, c z ∈ arc u := fun z hz => ⟨z.im, hz.1.2, by
    show c _ = c z
    congr 1
    exact Complex.ext (by simp [hz.2]) (by simp)⟩
  have ua : arc u ⊆ c '' transverse := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨_, tm s hs, rfl⟩
  have va : ∀ z ∈ arc v, z.im = 0 := by rintro _ ⟨s, _, rfl⟩; exact Complex.ofReal_im _
  have off : ∀ z ∈ rect, z.re ≠ 0 → c z ∉ J := by
    rintro z hz h0 (h | h)
    · obtain ⟨w, hw, e⟩ := ua h
      exact h0 (ci (trans_sub hw) (rect_sub hz) e ▸ hw.2)
    · exact (cp z hz).ne' (va _ h)
  have ho : IsOpen (c '' rect) := isOpen_image rect_open (cc.mono rect_sub) (ci.mono rect_sub)
  have hm : c ⟨0, 1/2⟩ ∈ J := Or.inl (au _ mid_trans)
  have side : ∀ T ⊆ rect, IsPreconnected T → (∀ z ∈ T, z.re ≠ 0) → c '' T ⊆ jordanIn J ∨ c '' T ⊆ jordanOut J := fun T h1 h2 h3 =>
    InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ (h2.image _ (cc.mono (h1.trans rect_sub)))
      (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact off z (h1 hz) (h3 z hz)))
  obtain ⟨_, ⟨z, hz, rfl⟩, zi⟩ := mem_closure_iff.1 (mem_closure_jordanIn hJ hm) _ ho ⟨_, mid_rect, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, wo⟩ := mem_closure_iff.1 (mem_closure_jordanOut hJ hm) _ ho ⟨_, mid_rect, rfl⟩
  have dis := disjoint_left.1 (disjoint_jordanIn_jordanOut J)
  have hz0 : z.re ≠ 0 := fun h => zi.1 (Or.inl (au z ⟨rect_sub hz, h⟩))
  have hw0 : w.re ≠ 0 := fun h => wo.1 (Or.inl (au w ⟨rect_sub hw, h⟩))
  have sL := side Lo lo_sub lo_conn fun z hz => hz.2.ne
  have sH := side Hi hi_sub hi_conn fun z hz => hz.2.ne'
  -- the connected set in the plane
  have hp : pole ∉ half := N17_2Comp.pole_not_mem_half
  have sS : value '' S ⊆ jordanIn J ∨ value '' S ⊆ jordanOut J := by
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ
      (hS.image _ ((N10_8Fin.Wc.value_cont hp).mono (hs.trans sdiff_subset))) (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ (h | h)
    · obtain ⟨w, hw, e⟩ := ua h
      refine (hs hp).2 ⟨w, hw, ?_⟩
      rw [ce w (trans_sub hw), e, N17_2Chart.pt_value (half_fin (hs hp).1)]
    · exact (half_im (hs hp).1).ne' (va _ h)
  have mz : c z ∈ c '' Lo ∨ c z ∈ c '' Hi := (lt_or_gt_of_ne hz0).imp (fun k => ⟨z, ⟨hz, k⟩, rfl⟩) fun k => ⟨z, ⟨hz, k⟩, rfl⟩
  have mw : c w ∈ c '' Lo ∨ c w ∈ c '' Hi := (lt_or_gt_of_ne hw0).imp (fun k => ⟨w, ⟨hw, k⟩, rfl⟩) fun k => ⟨w, ⟨hw, k⟩, rfl⟩
  have xa : c a ∈ value '' S := ⟨_, ga, rfl⟩
  have xb : c b ∈ value '' S := ⟨_, gb, rfl⟩
  have ya : c a ∈ c '' Lo := ⟨a, ha, rfl⟩
  have yb : c b ∈ c '' Hi := ⟨b, hb, rfl⟩
  rcases sL with l | l <;> rcases sH with h | h
  · rcases mw with k | k
    · exact dis (l k) wo
    · exact dis (h k) wo
  · rcases sS with k | k
    · exact dis (k xb) (h yb)
    · exact dis (l ya) (k xa)
  · rcases sS with k | k
    · exact dis (k xa) (l ya)
    · exact dis (h yb) (k xb)
  · rcases mz with k | k
    · exact dis zi (l k)
    · exact dis zi (h k)

end IGBlueprint.Lib.N11_4Tfr
