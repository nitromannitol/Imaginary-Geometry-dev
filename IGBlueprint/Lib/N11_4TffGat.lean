import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4SemiPartition
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-! # Node 11.4, the middle comparison: gates of the half plane

`Gt g`: a gate of the half plane, without marks. It covers a neighbourhood of each of its points in the half plane, also on the rails (`Gt.cover`,
invariance of domain after a reflection). A component of the half plane without some arcs is a neighbourhood of the points of its closure off the arcs
(`comp_nhds`). In a connected open set which a gate crosses, everything is joined to the near side or to the far side of the gate (`sides`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

/-- A gate of the half plane, without marks. -/
structure Gt (g : Gate) : Prop where
  cont : ContinuousOn g withRails
  inj : InjOn g withRails
  maps : MapsTo g rect half
  rim : ∀ z ∈ withRails \ rect, ∃ y : ℝ, g z = realPt y

theorem half_open : IsOpen half := N17_2Far.isOpen_half

theorem real_off (y : ℝ) : realPt y ∉ half := fun h => by
  have := N17_2Chart.mem_half.1 h
  simp at this

theorem real_cl (y : ℝ) : realPt y ∈ closure half := N7_3Fin.realPt_mem y

theorem half_fin {p : Sph} (h : p ∈ half) : p ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h)

theorem cont_value {p : Sph} (h : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact OnePoint.continuousAt_coe.2 continuousAt_id

/-- A boundary point of the half plane which is not the pole. -/
theorem bdry_real {p : Sph} (h : p ∈ closure half) (h' : p ∉ half) (hp : p ≠ pole) : ∃ y : ℝ, p = realPt y := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have h1 : 0 ≤ z.im := Lib.N11_4.im_nonneg_of_mem_closure_half h
  have h2 : z.im = 0 := le_antisymm (not_lt.1 fun k => h' ⟨z, k, rfl⟩) h1
  exact ⟨z.re, congrArg pt (Complex.ext (by simp) (by simpa using h2))⟩

theorem rect_open : IsOpen rect :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩

theorem trans_sub : transverse ⊆ withRails := fun _ h => h.1

theorem rail_im {z : ℂ} (h : z ∈ withRails \ rect) : z.im = 0 ∨ z.im = 1 := by
  by_contra k
  push Not at k
  exact h.2 ⟨h.1.1, lt_of_le_of_ne h.1.2.1 (Ne.symm k.1), lt_of_le_of_ne h.1.2.2 k.2⟩

theorem trans_cpt : IsCompact transverse := isCompact_transverse

theorem re_conv : Convex ℝ rect := by
  have : rect = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
    ext z
    show |z.re| < 4 ∧ z.im ∈ Ioo 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Ioo 0 1
    rw [abs_lt]; rfl
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

/-- The near side of the rectangle. -/
def nea : Set ℂ := {z ∈ rect | z.re < 0}
/-- The far side of the rectangle. -/
def fa : Set ℂ := {z ∈ rect | 0 < z.re}

theorem nea_conn : IsPreconnected nea := (re_conv.inter (convex_halfSpace_re_lt 0)).isPreconnected
theorem fa_conn : IsPreconnected fa := (re_conv.inter (convex_halfSpace_re_gt 0)).isPreconnected

theorem mid_near : (⟨-2, 1/2⟩ : ℂ) ∈ nea := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
theorem mid_far : (⟨2, 1/2⟩ : ℂ) ∈ fa := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
theorem mid_trans : (⟨0, 1/2⟩ : ℂ) ∈ transverse := ⟨⟨by norm_num, by norm_num⟩, rfl⟩
theorem mid_rect : (⟨0, 1/2⟩ : ℂ) ∈ rect := ⟨by norm_num, by norm_num⟩

theorem nea_off {z : ℂ} (h : z ∈ nea) : z ∉ transverse := fun k => (show z.re < 0 from h.2).ne k.2
theorem fa_off {z : ℂ} (h : z ∈ fa) : z ∉ transverse := fun k => (show 0 < z.re from h.2).ne' k.2

theorem rect_cases {z : ℂ} (h : z ∈ rect) : z ∈ nea ∨ z ∈ transverse ∨ z ∈ fa := by
  rcases lt_trichotomy z.re 0 with k | k | k
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr (Or.inl ⟨rect_sub h, k⟩)
  · exact Or.inr (Or.inr ⟨h, k⟩)

/-- Each point of the closed frame is a limit of points of the open rectangle. -/
theorem rails_cl : withRails ⊆ closure rect := by
  intro z hz
  have h1 : ContinuousWithinAt (fun t : ℝ => (z.re : ℂ) + (t : ℂ) * Complex.I) (Ioo 0 1) z.im := by fun_prop
  have h2 : z.im ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hz.2
  have h3 := h1.mem_closure (t := rect) h2 fun t ht => ⟨by simpa using hz.1, by simpa using ht⟩
  simpa using h3

/-- An injective continuous map of an open set of the plane into the finite part of the sphere is open. -/
theorem open_img {g : ℂ → Sph} {O : Set ℂ} (hO : IsOpen O) (hc : ContinuousOn g O) (hi : InjOn g O) (hf : ∀ z ∈ O, g z ≠ pole) :
    IsOpen (g '' O) := by
  have h1 : IsOpen ((fun z => value (g z)) '' O) := by
    refine N14_1FinTrcInn.open_image hO (fun z hz => ?_) fun z hz w hw e => hi hz hw ?_
    · exact (cont_value (hf z hz)).comp_continuousWithinAt (hc z hz)
    · rw [← N17_2Chart.pt_value (hf z hz), ← N17_2Chart.pt_value (hf w hw)]; exact congrArg pt e
  have h2 : g '' O = pt '' ((fun z => value (g z)) '' O) := by
    rw [image_image]
    exact image_congr fun z hz => (N17_2Chart.pt_value (hf z hz)).symm
  rw [h2]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1

namespace Gt
variable {g : Gate}

theorem fin (h : Gt g) {z : ℂ} (hz : z ∈ withRails) : g z ≠ pole := by
  by_cases k : z ∈ rect
  · exact half_fin (h.maps k)
  · obtain ⟨y, e⟩ := h.rim z ⟨hz, k⟩
    rw [e]; exact OnePoint.coe_ne_infty _

theorem rim_off (h : Gt g) {z : ℂ} (hz : z ∈ withRails \ rect) : g z ∉ half := by
  obtain ⟨y, e⟩ := h.rim z hz
  rw [e]; exact real_off y

theorem mem_rect (h : Gt g) {z : ℂ} (hz : z ∈ withRails) (k : g z ∈ half) : z ∈ rect :=
  by_contra fun k' => h.rim_off ⟨hz, k'⟩ k

theorem cl (h : Gt g) : MapsTo g withRails (closure half) := fun z hz => by
  by_cases k : z ∈ rect
  · exact subset_closure (h.maps k)
  · obtain ⟨y, e⟩ := h.rim z ⟨hz, k⟩
    rw [e]; exact real_cl y

theorem open_rect (h : Gt g) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ rect) : IsOpen (g '' O) :=
  open_img hO (h.cont.mono (hs.trans rect_sub)) (h.inj.mono (hs.trans rect_sub)) fun _ hz => h.fin (rect_sub (hs hz))

theorem closed_trans (h : Gt g) : IsClosed (g '' transverse) :=
  (trans_cpt.image_of_continuousOn (h.cont.mono trans_sub)).isClosed

/-- The gate read from the other rail. -/
def flip (z : ℂ) : ℂ := Complex.I - z

theorem flip_rails : MapsTo flip withRails withRails := fun z hz => by
  refine ⟨?_, ?_, ?_⟩
  · simpa [flip] using hz.1
  · simpa [flip] using hz.2.2
  · simpa [flip] using hz.2.1

theorem flip_rect : MapsTo flip rect rect := fun z hz => by
  refine ⟨?_, ?_, ?_⟩
  · simpa [flip] using hz.1
  · simpa [flip] using hz.2.2
  · simpa [flip] using hz.2.1

theorem flip_flip (z : ℂ) : flip (flip z) = z := sub_sub_cancel _ _

theorem flip_cont : Continuous flip := continuous_const.sub continuous_id

theorem flipped (h : Gt g) : Gt (g ∘ flip) where
  cont := h.cont.comp flip_cont.continuousOn flip_rails
  inj := fun z hz w hw e => by
    have := h.inj (flip_rails hz) (flip_rails hw) e
    rw [← flip_flip z, this, flip_flip]
  maps := h.maps.comp flip_rect
  rim := fun z hz => h.rim _ ⟨flip_rails hz.1, fun k => hz.2 (by have := flip_rect k; rwa [flip_flip] at this)⟩

/-- The frame reflected at the lower rail. -/
def dbl : Set ℂ := {z | |z.re| < 4 ∧ |z.im| < 1}

theorem dbl_open : IsOpen dbl :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- The fold of the reflected frame. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_cont : Continuous fold := by
  have : fold = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z; exact Complex.ext (by simp [fold]) (by simp [fold])
  rw [this]; fun_prop

theorem fold_mem {z : ℂ} (hz : z ∈ dbl) : fold z ∈ withRails := ⟨hz.1, abs_nonneg _, le_of_lt hz.2⟩

theorem fold_eq {z : ℂ} (h : 0 ≤ z.im) : fold z = z := Complex.ext rfl (abs_of_nonneg h)

/-- The gate continued by reflection. -/
def refl (g : Gate) (z : ℂ) : ℂ := ⟨(value (g (fold z))).re, if 0 ≤ z.im then (value (g (fold z))).im else -(value (g (fold z))).im⟩

theorem im_nonneg (h : Gt g) {z : ℂ} (hz : z ∈ withRails) : 0 ≤ (value (g z)).im := by
  refine Lib.N11_4.im_nonneg_of_mem_closure_half ?_
  rw [N17_2Chart.pt_value (h.fin hz)]; exact h.cl hz

theorem im_pos (h : Gt g) {z : ℂ} (hz : z ∈ rect) : 0 < (value (g z)).im := by
  have := h.maps hz
  rw [← N17_2Chart.pt_value (h.fin (rect_sub hz))] at this
  exact N17_2Chart.mem_half.1 this

theorem im_zero (h : Gt g) {z : ℂ} (hz : z ∈ withRails \ rect) : (value (g z)).im = 0 := by
  obtain ⟨y, e⟩ := h.rim z hz
  rw [e]; exact Complex.ofReal_im y

theorem zero_im {z : ℂ} (h : z.im = 0) : z ∉ rect := fun k => (show 0 < z.im from k.2.1).ne' h

theorem refl_cont (h : Gt g) : ContinuousOn (refl g) dbl := by
  have h1 : ContinuousOn (fun z => value (g (fold z))) dbl := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (f := g ∘ fold) (cont_value (h.fin (fold_mem hz)))
      ((h.cont _ (fold_mem hz)).comp fold_cont.continuousWithinAt fun _ hw => fold_mem hw)
  have h2 : ContinuousOn (fun z => (value (g (fold z))).im) dbl := Complex.continuous_im.comp_continuousOn h1
  have h3 : ContinuousOn (fun z : ℂ => if 0 ≤ z.im then (value (g (fold z))).im else -(value (g (fold z))).im) dbl := by
    refine ContinuousOn.if (fun a ha => ?_) (h2.mono inter_subset_left) (h2.neg.mono inter_subset_left)
    have e : a.im = 0 := by
      have := ha.2
      rw [Complex.frontier_setOfPred_le_im] at this
      exact this
    have e' := h.im_zero ⟨fold_mem ha.1, zero_im (show |a.im| = 0 by rw [e, abs_zero])⟩
    rw [e', neg_zero]
  have : refl g = fun z => (((value (g (fold z))).re : ℝ) : ℂ) +
      ((if 0 ≤ z.im then (value (g (fold z))).im else -(value (g (fold z))).im : ℝ) : ℂ) * Complex.I := by
    funext z; exact Complex.ext (by simp [refl]) (by simp [refl])
  rw [this]
  exact (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn h1)).add
    ((Complex.continuous_ofReal.comp_continuousOn h3).mul continuousOn_const)

theorem val_inj (h : Gt g) {z w : ℂ} (hz : z ∈ withRails) (hw : w ∈ withRails) (e : value (g z) = value (g w)) : z = w :=
  h.inj hz hw (by rw [← N17_2Chart.pt_value (h.fin hz), ← N17_2Chart.pt_value (h.fin hw), e])

theorem fold_neg {z : ℂ} (hz : z ∈ dbl) (h : z.im < 0) : fold z ∈ rect := ⟨hz.1, abs_pos.2 h.ne, hz.2⟩

theorem refl_inj (h : Gt g) : InjOn (refl g) dbl := by
  intro z hz w hw e
  have er : (value (g (fold z))).re = (value (g (fold w))).re := (Complex.ext_iff.1 e).1
  have ei : (if 0 ≤ z.im then (value (g (fold z))).im else -(value (g (fold z))).im) =
      if 0 ≤ w.im then (value (g (fold w))).im else -(value (g (fold w))).im := (Complex.ext_iff.1 e).2
  by_cases k : 0 ≤ z.im <;> by_cases k' : 0 ≤ w.im
  · rw [ite_eq_left k, ite_eq_left k'] at ei
    have := h.val_inj (fold_mem hz) (fold_mem hw) (Complex.ext er ei)
    rwa [fold_eq k, fold_eq k'] at this
  · rw [ite_eq_left k, ite_eq_right k'] at ei
    have h1 := h.im_nonneg (fold_mem hz)
    have h2 := h.im_pos (fold_neg hw (not_le.1 k'))
    linarith
  · rw [ite_eq_right k, ite_eq_left k'] at ei
    have h1 := h.im_nonneg (fold_mem hw)
    have h2 := h.im_pos (fold_neg hz (not_le.1 k))
    linarith
  · rw [ite_eq_right k, ite_eq_right k'] at ei
    have := h.val_inj (fold_mem hz) (fold_mem hw) (Complex.ext er (neg_injective ei))
    have h1 := congrArg Complex.re this
    have h2 : |z.im| = |w.im| := congrArg Complex.im this
    rw [abs_of_neg (not_le.1 k), abs_of_neg (not_le.1 k')] at h2
    exact Complex.ext h1 (neg_injective h2)

theorem cover_low (h : Gt g) {z : ℂ} (hz : z ∈ withRails) (h0 : z.im = 0) {O : Set ℂ} (hO : IsOpen O) (hzO : z ∈ O) :
    g '' (O ∩ rect) ∈ 𝓝[half] (g z) := by
  have hd : z ∈ dbl := ⟨hz.1, by rw [h0]; norm_num⟩
  have h1 : IsOpen (pt '' (refl g '' (O ∩ dbl))) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (N14_1FinTrcInn.open_image (hO.inter dbl_open) (h.refl_cont.mono inter_subset_right) (h.refl_inj.mono inter_subset_right))
  have up : ∀ w ∈ dbl, 0 ≤ w.im → pt (refl g w) = g w := fun w hw k => by
    have : refl g w = value (g w) := Complex.ext (by simp [refl, fold_eq k]) (by simp [refl, fold_eq k, k])
    rw [this]
    refine N17_2Chart.pt_value (h.fin ?_)
    have := fold_mem hw
    rwa [fold_eq k] at this
  have h2 : g z ∈ pt '' (refl g '' (O ∩ dbl)) := ⟨_, ⟨z, ⟨hzO, hd⟩, rfl⟩, up z hd h0.ge⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), self_mem_nhdsWithin] with p hp hh
  obtain ⟨_, ⟨w, ⟨hwO, hwd⟩, rfl⟩, rfl⟩ := hp
  have h3 : 0 < (refl g w).im := N17_2Chart.mem_half.1 hh
  have k : 0 ≤ w.im := by
    by_contra k
    have h4 := h.im_pos (fold_neg hwd (not_le.1 k))
    simp only [refl, ite_eq_right k] at h3
    linarith
  have hw : w ∈ withRails := by have := fold_mem hwd; rwa [fold_eq k] at this
  rw [up w hwd k] at hh ⊢
  exact ⟨w, ⟨hwO, h.mem_rect hw hh⟩, rfl⟩

/-- **A gate covers a neighbourhood of each of its points in the half plane.** -/
theorem cover (h : Gt g) {z : ℂ} (hz : z ∈ withRails) {O : Set ℂ} (hO : IsOpen O) (hzO : z ∈ O) :
    g '' (O ∩ rect) ∈ 𝓝[half] (g z) := by
  by_cases k : z ∈ rect
  · exact mem_nhdsWithin_of_mem_nhds ((h.open_rect (hO.inter rect_open) inter_subset_right).mem_nhds ⟨z, ⟨hzO, k⟩, rfl⟩)
  rcases rail_im ⟨hz, k⟩ with h0 | h0
  · exact h.cover_low hz h0 hO hzO
  · have h1 := h.flipped.cover_low (z := flip z) (flip_rails hz) (by simp [flip, h0]) (hO.preimage flip_cont)
      (show flip (flip z) ∈ O by rwa [flip_flip])
    simp only [Function.comp, flip_flip] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨flip w, ⟨hw, flip_rect hw'⟩, rfl⟩

theorem cover' (h : Gt g) {z : ℂ} (hz : z ∈ withRails) : g '' rect ∈ 𝓝[half] (g z) := by
  have := h.cover hz isOpen_univ (mem_univ z)
  rwa [univ_inter] at this

end Gt

/-! ### Components -/

/-- A component of an open set is relatively closed in it. -/
theorem comp_closed {A : Set Sph} (hA : IsOpen A) {b p : Sph} (hp : p ∈ closure (connectedComponentIn A b)) (h : p ∈ A) :
    p ∈ connectedComponentIn A b := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hO : IsOpen (connectedComponentIn A p) := hA.connectedComponentIn
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hp _ hO (mem_connectedComponentIn h)
  rw [connectedComponentIn_eq hq', ← connectedComponentIn_eq hq]
  exact mem_connectedComponentIn h

theorem comp_nhds {W : Set Sph} (hW : IsClosed W) {b q : Sph} (hq : q ∈ closure (connectedComponentIn (half \ W) b)) (h : q ∉ W) :
    connectedComponentIn (half \ W) b ∈ 𝓝[half] q := by
  obtain ⟨T, hT, hT', hc, hh⟩ := half_local (q := q) (s := Wᶜ) (mem_nhdsWithin_of_mem_nhds (hW.isOpen_compl.mem_nhds h))
  obtain ⟨O, hO, hqO, hs⟩ := mem_nhdsWithin.1 hT'
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hq O hO hqO
  have h1 : r ∈ T := hs ⟨hr, ((connectedComponentIn_subset _ _) hr').1⟩
  have h2 : T ⊆ connectedComponentIn (half \ W) b := by
    rw [connectedComponentIn_eq hr']
    exact hc.subset_connectedComponentIn h1 fun p hp => ⟨hh hp, hT hp⟩
  exact mem_of_superset hT' h2

/-- **Two sides.** In a connected open set which a gate crosses, everything off its arc is joined to one side of the gate. -/
theorem sides {Ω : Set Sph} (hO : IsOpen Ω) (hc : IsPreconnected Ω) {Γ : ℂ → Sph} (ho : IsOpen (Γ '' rect)) (hs : Γ '' rect ⊆ Ω)
    (hcl : IsClosed (Γ '' transverse)) (hr : ∀ z ∈ withRails \ rect, Γ z ∉ Ω) {y : Sph} (hy : y ∈ Ω \ Γ '' transverse) :
    (∃ z ∈ nea, Γ z ∈ connectedComponentIn (Ω \ Γ '' transverse) y) ∨ ∃ z ∈ fa, Γ z ∈ connectedComponentIn (Ω \ Γ '' transverse) y := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hA : IsOpen (Ω \ Γ '' transverse) := hO.sdiff hcl
  set Y := connectedComponentIn (Ω \ Γ '' transverse) y with hY
  by_contra hn
  push Not at hn
  have h1 : Ω ∩ closure Y ⊆ Y := by
    rintro p ⟨hp, hp'⟩
    by_cases k : p ∈ Γ '' transverse
    · exfalso
      obtain ⟨z, hz, rfl⟩ := k
      have hz' : z ∈ rect := by_contra fun k => hr z ⟨trans_sub hz, k⟩ hp
      obtain ⟨_, ⟨w, hw, rfl⟩, hq⟩ := mem_closure_iff.1 hp' _ ho ⟨z, hz', rfl⟩
      rcases rect_cases hw with k | k | k
      · exact hn.1 w k hq
      · exact (connectedComponentIn_subset _ _ hq).2 ⟨w, k, rfl⟩
      · exact hn.2 w k hq
    · exact comp_closed hA hp' ⟨hp, k⟩
  have h2 : Ω ⊆ Y := hc.subset_of_closure_inter_subset hA.connectedComponentIn ⟨y, hy.1, mem_connectedComponentIn hy⟩
    fun p hp => h1 ⟨hp.2, hp.1⟩
  exact (connectedComponentIn_subset _ _ (h2 (hs ⟨_, mid_rect, rfl⟩))).2 ⟨_, mid_trans, rfl⟩

end IGBlueprint.Lib.N11_4Tff
