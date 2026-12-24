import IGBlueprint.Lib.N11_4FrGMap
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 11.4, the gate step: the core and the gate

The core is the chart of the half disc of radius `ρ < 1`, carried over by `gmap`, and the gate is the half annulus
about the half circle of radius `ρ`, carried over by `gmap`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4FrG

open Lib.N11_4

variable {α β ρ a : ℝ}

/-- The map of the disc, with values in the sphere. -/
def gsph (α β : ℝ) (w : ℂ) : Sph := pt (gmap α β w)

def upd (r : ℝ) : Set ℂ := {w | 0 < w.im ∧ ‖w‖ < r}

def gcore (α β ρ : ℝ) : SphereMap := (gsph α β ∘ value ∘ semiCore 0 ρ 1 0) ∘ exchange

def ggate (α β ρ a : ℝ) : Gate := fun z => gsph α β (semiPt 0 ρ 1 a z)

theorem gsph_inj (hα : 0 < α) (hβ : |β| < 2) {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (h : gsph α β v = gsph α β w) : v = w :=
  gmap_injOn hα hβ (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) (OnePoint.coe_injective h)

theorem gsph_open (hα : 0 < α) (hβ : |β| < 2) {s : Set ℂ} (hs : IsOpen s) (h1 : s ⊆ ball 0 1) :
    IsOpen (gsph α β '' s) := by
  have : gsph α β '' s = pt '' (gmap α β '' s) := by rw [image_image]; rfl
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (gmap_open hα hβ hs h1)

theorem continuousOn_gsph (hβ : |β| < 2) : ContinuousOn (gsph α β) (ball 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn (continuousOn_gmap hβ)

theorem gsph_mem_half (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) :
    gsph α β w ∈ half ↔ 0 < w.im := by
  rw [← gmap_im_pos hα hβ hw]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun h => mem_image_of_mem pt h⟩
  rw [← (OnePoint.coe_injective e : z = gmap α β w)]
  exact hz

theorem half_eq (hα : 0 < α) (hβ : |β| < 2) : half = gsph α β '' upd 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := gmap_surj hα hβ (Or.inl hz)
    exact ⟨w, ⟨(gmap_im_pos hα hβ hw).1 (e ▸ hz), hw⟩, congrArg pt e⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (gsph_mem_half hα hβ hw.2).2 hw.1

theorem isOpen_upd (r : ℝ) : IsOpen (upd r) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)

theorem upd_sub {r : ℝ} (hr : r ≤ 1) : upd r ⊆ ball 0 1 := fun _ hw =>
  mem_ball_zero_iff.2 (hw.2.trans_le hr)

theorem semiSide_zero : semiSide 0 ρ 1 = upd ρ := by
  ext w
  simp [semiSide, upd]

/-- The chart of the half disc, with the two ends exchanged. -/
theorem strip_semi (hρ : 0 < ρ) :
    StripChart (semiCore 0 ρ 1 0) (pt '' upd ρ) (semiCore 0 ρ 1 0 (pt 0)) (pt 0) := by
  have hbij : BijOn (semiCore 0 ρ 1 0) half (pt '' upd ρ) :=
    semiSide_zero (ρ := ρ) ▸ semiCore_bijOn (Or.inl rfl) hρ
  have hcont : ContinuousOn (semiCore 0 ρ 1 0) (closure half) := continuousOn_semiCore (Or.inl rfl) hρ
  have hhalf : IsRegion half := ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H,
    ((convex_halfSpace_im_gt 0).isConnected ⟨I, by show (0 : ℝ) < I.im; simp⟩).image _
      OnePoint.continuous_coe.continuousOn⟩
  refine ⟨⟨⟨⟨hhalf, ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_upd ρ),
    hbij.image_eq ▸ hhalf.2.image _ (hcont.mono subset_closure)⟩, hbij, hcont.mono subset_closure, ?_⟩,
    hcont⟩, rfl, ?_⟩, injOn_semiCore (Or.inl rfl) hρ⟩
  · rintro z ⟨z', hz', e⟩ -
    obtain rfl := OnePoint.coe_injective e
    have e2 : localCoord (semiCore 0 ρ 1 0) =
        fun z => ((0 : ℝ) : ℂ) + (ρ : ℂ) * semiRoot 1 (z + ((0 : ℝ) : ℂ)) := rfl
    rw [e2]
    have hi : 0 < (z' + ((0 : ℝ) : ℂ)).im := by
      rw [add_im, ofReal_im, add_zero]
      exact hz'
    exact (((differentiableAt_semiRoot hi).comp z' (differentiableAt_id.add_const ((0 : ℝ) : ℂ))
      ).const_mul (ρ : ℂ)).const_add ((0 : ℝ) : ℂ)
  · show (if (1 : ℝ) = 1 then pt ((0 : ℝ) : ℂ) else pole) = pt 0
    rw [ite_eq_left rfl, ofReal_zero]

theorem closure_pt_upd {r : ℝ} : closure (pt '' upd r) ⊆ pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ r} := by
  have hc : IsCompact {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ r} := by
    have : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ r} = closedBall 0 r ∩ {w | 0 ≤ w.im} := by
      ext w
      simp [and_comm]
    rw [this]
    exact (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const continuous_im)
  exact closure_minimal (image_mono fun w hw => ⟨hw.1.le, hw.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed

/-- A chart of a part of the disc is carried over by `gmap`. -/
theorem strip_gsph (hα : 0 < α) (hβ : |β| < 2) (h1 : ρ < 1) {f : SphereMap} {x y : Sph}
    (hf : StripChart f (pt '' upd ρ) x y) :
    StripChart (gsph α β ∘ value ∘ f) (gsph α β '' upd ρ) (gsph α β (value x)) (gsph α β (value y)) := by
  obtain ⟨⟨⟨⟨hH, hU, hbij, -, hdiff⟩, hcont⟩, hf0, hf1⟩, hinj⟩ := hf
  have hcl : ∀ q ∈ closure half, ∃ w : ℂ, ‖w‖ < 1 ∧ f q = pt w := by
    intro q hq
    have h2 : f q ∈ closure (pt '' upd ρ) := by
      rw [← hbij.image_eq]
      exact hcont.image_closure (mem_image_of_mem f hq)
    obtain ⟨w, hw, e⟩ := closure_pt_upd h2
    exact ⟨w, hw.2.trans_lt h1, e.symm⟩
  have hval : ContinuousOn (value ∘ f) (closure half) := by
    intro q hq
    obtain ⟨w, -, e⟩ := hcl q hq
    have h3 : ContinuousAt value (f q) := by
      rw [e]
      exact (OnePoint.continuousAt_coe (f := value)).2 continuousAt_id
    exact h3.comp_continuousWithinAt (hcont q hq)
  have hmaps : MapsTo (value ∘ f) (closure half) (ball 0 1) := by
    intro q hq
    obtain ⟨w, hw, e⟩ := hcl q hq
    show value (f q) ∈ ball (0 : ℂ) 1
    rw [e]
    exact mem_ball_zero_iff.2 hw
  have hcont' : ContinuousOn (gsph α β ∘ value ∘ f) (closure half) :=
    (continuousOn_gsph hβ).comp hval hmaps
  have hinj' : InjOn (gsph α β ∘ value ∘ f) (closure half) := by
    intro p hp q hq h
    have h4 := gsph_inj hα hβ (mem_ball_zero_iff.1 (hmaps hp)) (mem_ball_zero_iff.1 (hmaps hq)) h
    obtain ⟨v, -, ev⟩ := hcl p hp
    obtain ⟨w, -, ew⟩ := hcl q hq
    refine hinj hp hq ?_
    have h5 : value (f p) = value (f q) := h4
    rw [ev, ew] at h5 ⊢
    exact congrArg pt h5
  have himg : (gsph α β ∘ value ∘ f) '' half = gsph α β '' upd ρ := by
    rw [image_comp, image_comp, hbij.image_eq, image_image, image_image]
    rfl
  have hbij' : BijOn (gsph α β ∘ value ∘ f) half (gsph α β '' upd ρ) :=
    himg ▸ (hinj'.mono subset_closure).bijOn_image
  refine ⟨⟨⟨⟨hH, ⟨gsph_open hα hβ (isOpen_upd ρ) (upd_sub h1.le),
    himg ▸ hH.2.image _ (hcont'.mono subset_closure)⟩, hbij', hcont'.mono subset_closure, ?_⟩, hcont'⟩,
    ?_, ?_⟩, hinj'⟩
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hcl _ (subset_closure hz)
    have hd := hdiff z hz (by rw [e]; exact OnePoint.coe_ne_infty w)
    have e2 : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [e]
      rfl
    exact (e2 ▸ (hasDerivAt_gmap (α := α) hβ hw).differentiableAt :
      DifferentiableAt ℂ (gmap α β) (localCoord f z)).comp z hd
  · show gsph α β (value (f (pt 0))) = _
    rw [hf0]
  · show gsph α β (value (f pole)) = _
    rw [hf1]

theorem strip_gcore (hα : 0 < α) (hβ : |β| < 2) (hρ : 0 < ρ) (h1 : ρ < 1) :
    StripChart (gcore α β ρ) (gsph α β '' upd ρ) (pt 0) (gcore α β ρ pole) := by
  have h := DefectA03.stripChart_exchange (strip_gsph hα hβ h1 (strip_semi hρ))
  have e : gsph α β (value (pt 0)) = pt 0 := congrArg pt gmap_zero
  rw [e] at h
  obtain ⟨⟨h2, h3, -⟩, h4⟩ := h
  exact ⟨⟨h2, h3, rfl⟩, h4⟩

theorem norm_gpt (hρ : 0 < ρ) (z : ℂ) :
    ‖semiPt 0 ρ 1 a z‖ = ρ * Real.exp (Real.pi * (a * z.re)) := by
  have h := norm_semiPt_sub (p := 0) (ε := 1) (a := a) (Or.inl rfl) hρ.le z
  rwa [ofReal_zero, sub_zero, one_mul] at h

theorem im_gpt (z : ℂ) :
    (semiPt 0 ρ 1 a z).im = ρ * Real.exp (Real.pi * (a * z.re)) * Real.sin (Real.pi * z.im) := by
  have h := semiPt_im (p := 0) (ρ := ρ) (ε := 1) (a := a) (Or.inl rfl) z
  rwa [one_mul] at h

/-- The half circle is in the wall. -/
theorem mem_wall_of_norm {w : ℂ} (hi : 0 ≤ w.im) (hn : ‖w‖ = ρ) :
    gsph α β w ∈ ggate α β ρ a '' transverse := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ arg w / Real.pi := div_nonneg (arg_nonneg_iff.2 hi) hpi.le
  have h1 : arg w / Real.pi ≤ 1 := (div_le_one hpi).2 (arg_le_pi _)
  refine ⟨⟨0, arg w / Real.pi⟩, ⟨⟨by norm_num, h0, h1⟩, rfl⟩, congrArg (gsph α β) ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have h2 := norm_mul_exp_arg_mul_I w
  rw [hn] at h2
  rw [semiPt]
  conv_rhs => rw [← h2]
  push_cast
  rw [mul_zero, zero_add, zero_add, one_mul, one_mul]
  congr 2
  field_simp

theorem norm_of_mem_wall (hρ : 0 < ρ) {q : Sph} (h : q ∈ ggate α β ρ a '' transverse) :
    ∃ w : ℂ, ‖w‖ = ρ ∧ gsph α β w = q := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨_, ?_, rfl⟩
  rw [norm_gpt hρ, hz.2, mul_zero, mul_zero, Real.exp_zero, mul_one]

/-- The half disc is a component of the complement of the half circle. -/
theorem isComp_upd (hα : 0 < α) (hβ : |β| < 2) (hρ : 0 < ρ) (h1 : ρ < 1) :
    IsComp (half \ ggate α β ρ a '' transverse) (gsph α β '' upd ρ) := by
  have hreg := (strip_gcore hα hβ hρ h1).1.1.1.2.1
  have hsub : gsph α β '' upd ρ ⊆ half \ ggate α β ρ a '' transverse := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(gsph_mem_half hα hβ (hw.2.trans h1)).2 hw.1, fun h => ?_⟩
    obtain ⟨v, hv, e⟩ := norm_of_mem_wall hρ h
    have := gsph_inj hα hβ (hv ▸ h1) (hw.2.trans h1) e
    exact hw.2.ne (this ▸ hv)
  obtain ⟨z0, hz0⟩ := hreg.2.nonempty
  refine ⟨z0, hsub hz0, Subset.antisymm
    (hreg.2.isPreconnected.subset_connectedComponentIn hz0 hsub) ?_⟩
  have hO : IsOpen {w : ℂ | (0 < w.im ∧ ρ < ‖w‖) ∧ ‖w‖ < 1} :=
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const continuous_norm)).inter
      (isOpen_lt continuous_norm continuous_const)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hreg.1
    (gsph_open hα hβ hO fun w hw => mem_ball_zero_iff.2 hw.2) ?_ ?_
    ⟨z0, mem_connectedComponentIn (hsub hz0), hz0⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    have := gsph_inj hα hβ hw.2 (hv.2.trans h1) e
    rw [this] at hw
    exact lt_asymm hv.2 hw.1.2
  · intro q hq
    obtain ⟨hqh, hqw⟩ := connectedComponentIn_subset _ _ hq
    rw [half_eq hα hβ] at hqh
    obtain ⟨w, hw, rfl⟩ := hqh
    rcases lt_trichotomy ‖w‖ ρ with h | h | h
    · exact Or.inl (mem_image_of_mem _ ⟨hw.1, h⟩)
    · exact absurd (mem_wall_of_norm hw.1.le h) hqw
    · exact Or.inr (mem_image_of_mem _ ⟨⟨hw.1, h⟩, hw.2⟩)

end Lib.N11_4FrG
end IGBlueprint
