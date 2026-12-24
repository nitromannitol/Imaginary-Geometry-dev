import IGBlueprint.Lib.N11_4FrGAsm
import IGBlueprint.Lib.N62_4SymmetricDisk

/-!
# Node 11.4, the uniform gate: the gate in a symmetric chart of the disc

`Dsk L`: `L` is a univalent map of the unit disc into the plane with `L 0 = 0` which takes the upper half of the disc,
and nothing else, into the upper half plane. The core is the image of the half disc of radius `ρ < 1`, the gate the
image of a half annulus about the half circle of radius `ρ`. (For the maps `gmap` this is `N11_4FrGCore`, `N11_4FrGClear`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG

structure Dsk (L : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ L (ball 0 1)
  inj : InjOn L (ball 0 1)
  zero : L 0 = 0
  up : ∀ w ∈ ball (0 : ℂ) 1, 0 < (L w).im ↔ 0 < w.im
  low : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ w.im → 0 ≤ (L w).im

variable {L : ℂ → ℂ} {ρ a r s : ℝ}

/-- The map of the disc, with values in the sphere. -/
def lsph (L : ℂ → ℂ) (w : ℂ) : Sph := pt (L w)

def lcore (L : ℂ → ℂ) (ρ : ℝ) : SphereMap := (lsph L ∘ value ∘ semiCore 0 ρ 1 0) ∘ exchange

def lgate (L : ℂ → ℂ) (ρ a : ℝ) : Gate := fun z => lsph L (semiPt 0 ρ 1 a z)

theorem Dsk.scale (h : Dsk L) {t : ℝ} (ht : 0 < t) : Dsk fun w => (t : ℂ) * L w where
  diff := h.diff.const_mul _
  inj := fun v hv w hw e => h.inj hv hw (mul_left_cancel₀ (ofReal_ne_zero.2 ht.ne') e)
  zero := by simp [h.zero]
  up := fun w hw => by rw [im_ofReal_mul, ← h.up w hw]; exact mul_pos_iff_of_pos_left ht
  low := fun w hw hi => by rw [im_ofReal_mul]; exact mul_nonneg ht.le (h.low w hw hi)

theorem Dsk.lin (h : Dsk L) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hi : w.im = 0) : (L w).im = 0 :=
  le_antisymm (not_lt.1 fun k => ((h.up w hw).1 k).ne' hi) (h.low w hw hi.ge)

theorem lsph_inj (h : Dsk L) {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (e : lsph L v = lsph L w) : v = w :=
  h.inj (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) (OnePoint.coe_injective e)

theorem lsph_open (h : Dsk L) {A : Set ℂ} (hA : IsOpen A) (h1 : A ⊆ ball 0 1) : IsOpen (lsph L '' A) := by
  have : lsph L '' A = pt '' (L '' A) := by rw [image_image]; rfl
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.diff h.inj hA h1)

theorem lsph_cont (h : Dsk L) : ContinuousOn (lsph L) (ball 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn h.diff.continuousOn

theorem lsph_mem_half (h : Dsk L) {w : ℂ} (hw : ‖w‖ < 1) : lsph L w ∈ half ↔ 0 < w.im := by
  rw [← h.up w (mem_ball_zero_iff.2 hw)]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun h => mem_image_of_mem pt h⟩
  rw [← (OnePoint.coe_injective e : z = L w)]
  exact hz

theorem lsph_mem_cl (h : Dsk L) {w : ℂ} (hw : ‖w‖ < 1) (hi : 0 ≤ w.im) : lsph L w ∈ closure half :=
  N6_1.pt_mem_closure_half' (h.low w (mem_ball_zero_iff.2 hw) hi)

/-- The closure of the common part. -/
theorem lclosure (h : Dsk L) (h1 : ρ < 1) : closure (lsph L '' upd ρ) ⊆ lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} := by
  have hc : IsCompact {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} := by
    have : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} = closedBall 0 ρ ∩ {w | 0 ≤ w.im} := by
      ext w
      simp [and_comm]
    rw [this]
    exact (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const continuous_im)
  exact closure_minimal (image_mono fun w hw => ⟨hw.1.le, hw.2.le⟩) (hc.image_of_continuousOn
    ((lsph_cont h).mono fun w hw => mem_ball_zero_iff.2 (hw.2.trans_lt h1))).isClosed

/-- A chart of a part of the disc is carried over by `L`. -/
theorem strip_lsph (h : Dsk L) (h1 : ρ < 1) {f : SphereMap} {x y : Sph} (hf : StripChart f (pt '' upd ρ) x y) :
    StripChart (lsph L ∘ value ∘ f) (lsph L '' upd ρ) (lsph L (value x)) (lsph L (value y)) := by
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
  have hcont' : ContinuousOn (lsph L ∘ value ∘ f) (closure half) := (lsph_cont h).comp hval hmaps
  have hinj' : InjOn (lsph L ∘ value ∘ f) (closure half) := by
    intro p hp q hq e
    have h4 := lsph_inj h (mem_ball_zero_iff.1 (hmaps hp)) (mem_ball_zero_iff.1 (hmaps hq)) e
    obtain ⟨v, -, ev⟩ := hcl p hp
    obtain ⟨w, -, ew⟩ := hcl q hq
    refine hinj hp hq ?_
    have h5 : value (f p) = value (f q) := h4
    rw [ev, ew] at h5 ⊢
    exact congrArg pt h5
  have himg : (lsph L ∘ value ∘ f) '' half = lsph L '' upd ρ := by
    rw [image_comp, image_comp, hbij.image_eq, image_image, image_image]
    rfl
  have hbij' : BijOn (lsph L ∘ value ∘ f) half (lsph L '' upd ρ) := himg ▸ (hinj'.mono subset_closure).bijOn_image
  refine ⟨⟨⟨⟨hH, ⟨lsph_open h (isOpen_upd ρ) (upd_sub h1.le),
    himg ▸ hH.2.image _ (hcont'.mono subset_closure)⟩, hbij', hcont'.mono subset_closure, ?_⟩, hcont'⟩,
    ?_, ?_⟩, hinj'⟩
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hcl _ (subset_closure hz)
    have hd := hdiff z hz (by rw [e]; exact OnePoint.coe_ne_infty w)
    have e2 : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [e]
      rfl
    exact (e2 ▸ h.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)) :
      DifferentiableAt ℂ L (localCoord f z)).comp z hd
  · show lsph L (value (f (pt 0))) = _
    rw [hf0]
  · show lsph L (value (f pole)) = _
    rw [hf1]

theorem strip_lcore (h : Dsk L) (hρ : 0 < ρ) (h1 : ρ < 1) :
    StripChart (lcore L ρ) (lsph L '' upd ρ) (pt 0) (lcore L ρ pole) := by
  have h' := DefectA03.stripChart_exchange (strip_lsph h h1 (strip_semi hρ))
  have e : lsph L (value (pt 0)) = pt 0 := congrArg pt h.zero
  rw [e] at h'
  obtain ⟨⟨h2, h3, -⟩, h4⟩ := h'
  exact ⟨⟨h2, h3, rfl⟩, h4⟩

/-- The wall is the half circle. -/
theorem lwall_eq (hρ : 0 < ρ) : lgate L ρ a '' transverse = lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ} := by
  have hpi := Real.pi_pos
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, ⟨im_gpt_nonneg hρ hz.1, ?_⟩, rfl⟩
    rw [norm_gpt hρ, hz.2, mul_zero, mul_zero, Real.exp_zero, mul_one]
  · rintro _ ⟨w, ⟨hi, hn⟩, rfl⟩
    have h0 : 0 ≤ arg w / Real.pi := div_nonneg (arg_nonneg_iff.2 hi) hpi.le
    have h1 : arg w / Real.pi ≤ 1 := (div_le_one hpi).2 (arg_le_pi _)
    refine ⟨⟨0, arg w / Real.pi⟩, ⟨⟨by norm_num, h0, h1⟩, rfl⟩, congrArg (lsph L) ?_⟩
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    have h2 := norm_mul_exp_arg_mul_I w
    rw [hn] at h2
    rw [semiPt]
    conv_rhs => rw [← h2]
    push_cast
    rw [mul_zero, zero_add, zero_add, one_mul, one_mul]
    congr 2
    field_simp

/-- The image of the half disc is a component of the complement of the wall. -/
theorem isComp_lsph (h : Dsk L) (hρ : 0 < ρ) (h1 : ρ < 1) :
    IsComp (half \ lgate L ρ a '' transverse) (lsph L '' upd ρ) := by
  rw [lwall_eq hρ]
  have hreg := (strip_lcore h hρ h1).1.1.1.2.1
  have hsub : lsph L '' upd ρ ⊆ half \ lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ} := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(lsph_mem_half h (hw.2.trans h1)).2 hw.1, ?_⟩
    rintro ⟨v, hv, e⟩
    have := lsph_inj h (hv.2 ▸ h1) (hw.2.trans h1) e
    exact hw.2.ne (this ▸ hv.2)
  obtain ⟨z0, hz0⟩ := hreg.2.nonempty
  refine ⟨z0, hsub hz0, Subset.antisymm (hreg.2.isPreconnected.subset_connectedComponentIn hz0 hsub) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hreg.1 (isClosed_closure.isOpen_compl)
    (disjoint_left.2 fun q hq hq' => hq' (subset_closure hq)) ?_ ⟨z0, mem_connectedComponentIn (hsub hz0), hz0⟩
  intro q hq
  obtain ⟨hqh, hqw⟩ := connectedComponentIn_subset _ _ hq
  by_cases hc : q ∈ closure (lsph L '' upd ρ)
  · obtain ⟨w, hw, rfl⟩ := lclosure h h1 hc
    refine Or.inl ⟨w, ⟨(lsph_mem_half h (hw.2.trans_lt h1)).1 hqh, lt_of_le_of_ne hw.2 fun e => hqw ⟨w, ⟨hw.1, e⟩, rfl⟩⟩, rfl⟩
  · exact Or.inr hc

/-- Which points of the gate lie in the core. -/
theorem lside (h : Dsk L) (hρ : 0 < ρ) (h1 : ρ < 1) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) {z : ℂ}
    (hz : z ∈ rect) : lgate L ρ a z ∈ lsph L '' upd ρ ↔ z.re < 0 := by
  have hk : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  have hn := (norm_gpt_mem hρ ha (⟨hz.1, hz.2.1.le, hz.2.2.le⟩ : z ∈ withRails)).2.trans hout
  have h2 : lgate L ρ a z ∈ lsph L '' upd ρ ↔ ‖semiPt 0 ρ 1 a z‖ < ρ := by
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨_, ⟨im_gpt_pos hρ hz, h⟩, rfl⟩⟩
    exact lsph_inj h (hw.2.trans h1) hn e ▸ hw.2
  rw [h2, norm_gpt hρ, mul_lt_iff_lt_one_right hρ, Real.exp_lt_one_iff, ← mul_assoc]
  exact ⟨fun h => neg_of_mul_neg_right h hk.le, fun h => mul_neg_of_pos_of_neg hk h⟩

end IGBlueprint.Lib.N11_4Rga
