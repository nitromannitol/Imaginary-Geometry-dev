import IGBlueprint.Lib.N29_7FinSlit

/-!
# Node 29.14: the complement of a simple ray is connected

`slit_preconnected`: if the canonical ray is simple, the complement of the ray and of the origin is connected. The ray
from `0` to infinity is an arc of the sphere; an inversion at a point of the complement makes it an arc of the plane,
which does not separate the plane.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin

variable {e : PlaneRay}

/-- The ray seen from the point `b` by an inversion, on the unit interval. -/
def invArc (e : PlaneRay) (b : ℂ) (t : ℝ) : ℂ := if t ≤ 0 then (0 - b)⁻¹ else if 1 ≤ t then 0 else (e.η (lt t) - b)⁻¹

theorem invArc_zero (b : ℂ) : invArc e b 0 = (0 - b)⁻¹ := ite_eq_left le_rfl
theorem invArc_one (b : ℂ) : invArc e b 1 = 0 := by
  unfold invArc; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]
theorem invArc_mid (b : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : invArc e b t = (e.η (lt t) - b)⁻¹ := by
  unfold invArc; rw [ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]

theorem slit_ne {b : ℂ} (hb : b ∈ slit e) : b ≠ 0 ∧ ∀ t, e.η t ≠ b :=
  ⟨fun h => hb (Or.inl h), fun t h => hb (Or.inr ⟨t, h⟩)⟩

theorem invArc_cont (h : Nice e) (hf : Fine e) {b : ℂ} (hb : b ∈ slit e) :
    ContinuousOn (invArc e b) (Icc 0 1) := by
  obtain ⟨hb0, hbt⟩ := slit_ne hb
  intro t ht
  rcases Icc_cases ht with rfl | rfl | ht'
  · have h1 : Tendsto (invArc e b) (𝓝[>] 0) (𝓝 (invArc e b 0)) := by
      rw [invArc_zero]
      have h2 : Tendsto (fun t => (e.η (lt t) - b)⁻¹) (𝓝[>] 0) (𝓝 (0 - b)⁻¹) :=
        (((eta_atBot h).comp tendsto_lt_zero).sub_const b).inv₀ (by simpa using hb0)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (invArc_mid b ht).symm
    have h2 : ContinuousWithinAt (invArc e b) (Ioi 0) 0 := h1
    exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono Icc_subset_Ici_self
  · have h1 : Tendsto (invArc e b) (𝓝[<] 1) (𝓝 (invArc e b 1)) := by
      rw [invArc_one]
      have h3 : Tendsto (fun t => e.η (lt t) - b) (𝓝[<] 1) (cobounded ℂ) := by
        have h4 := h.top.comp tendsto_lt_one
        rw [← tendsto_norm_atTop_iff_cobounded] at h4 ⊢
        refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖b‖) h4)
        have := norm_sub_norm_le (e.η (lt t)) b
        show ‖e.η (lt t)‖ + -‖b‖ ≤ _
        linarith
      have h2 : Tendsto (fun t => (e.η (lt t) - b)⁻¹) (𝓝[<] 1) (𝓝 0) := tendsto_inv₀_cobounded.comp h3
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (invArc_mid b ht).symm
    have h2 : ContinuousWithinAt (invArc e b) (Iio 1) 1 := h1
    exact (continuousWithinAt_Iio_iff_Iic.1 h2).mono Icc_subset_Iic_self
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t => (e.η (lt t) - b)⁻¹) t :=
      (((eta_cont hf).continuousAt.comp (continuousOn_lt.continuousAt (isOpen_Ioo.mem_nhds ht'))).sub
        continuousAt_const).inv₀ (sub_ne_zero.2 (hbt _))
    refine h1.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with t ht
    exact (invArc_mid b ht).symm

theorem invArc_inj (hf : Fine e) (hi : Function.Injective e.η) {b : ℂ} (hb : b ∈ slit e) :
    InjOn (invArc e b) (Icc 0 1) := by
  obtain ⟨hb0, hbt⟩ := slit_ne hb
  have n0 : (0 - b)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hb0)
  have nm : ∀ {t : ℝ}, (e.η t - b)⁻¹ ≠ 0 := fun {t} => inv_ne_zero (sub_ne_zero.2 (hbt t))
  have n1 : ∀ {t : ℝ}, (e.η t - b)⁻¹ ≠ (0 - b)⁻¹ := fun {t} h => hf.ne t (sub_left_injective (inv_injective h))
  intro s hs t ht hst
  rcases Icc_cases hs with rfl | rfl | hs' <;> rcases Icc_cases ht with rfl | rfl | ht'
  · rfl
  · rw [invArc_zero, invArc_one] at hst; exact absurd hst n0
  · rw [invArc_zero, invArc_mid b ht'] at hst; exact absurd hst.symm n1
  · rw [invArc_zero, invArc_one] at hst; exact absurd hst.symm n0
  · rfl
  · rw [invArc_one, invArc_mid b ht'] at hst; exact absurd hst.symm nm
  · rw [invArc_zero, invArc_mid b hs'] at hst; exact absurd hst n1
  · rw [invArc_one, invArc_mid b hs'] at hst; exact absurd hst nm
  · rw [invArc_mid b hs', invArc_mid b ht'] at hst
    exact lt_strictMono.injOn hs' ht' (hi (sub_left_injective (inv_injective hst)))

theorem invArc_image (e : PlaneRay) (b : ℂ) :
    invArc e b '' Icc 0 1 = insert 0 ((fun z => (z - b)⁻¹) '' (slit e)ᶜ) := by
  unfold slit
  rw [compl_compl]
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Icc_cases ht with rfl | rfl | ht'
    · exact Or.inr ⟨0, Or.inl rfl, (invArc_zero b).symm⟩
    · exact Or.inl (invArc_one b)
    · exact Or.inr ⟨_, Or.inr ⟨lt t, rfl⟩, (invArc_mid b ht').symm⟩
  · rintro (rfl | ⟨z, rfl | ⟨u, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, invArc_one b⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, invArc_zero b⟩
    · obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u
      exact ⟨t, Ioo_subset_Icc_self ht, invArc_mid b ht⟩

/-- **The complement of a simple ray and of the origin is connected.** -/
theorem slit_preconnected (h : Nice e) (hf : Fine e) (hi : Function.Injective e.η) : IsPreconnected (slit e) := by
  rcases (slit e).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · rw [h0]; exact isPreconnected_empty
  have ho : IsOpen (slit e) := (slit_compl_closed h hf).isOpen_compl
  set A := invArc e b '' Icc 0 1 with hA
  have h0A : (0 : ℂ) ∈ A := ⟨1, ⟨zero_le_one, le_rfl⟩, invArc_one b⟩
  have hc : IsPreconnected Aᶜ := by
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    exact ⟨connectedComponentIn Aᶜ x, connectedComponentIn_subset _ _, mem_connectedComponentIn hx,
      N24_5Ray.mem_cc_of_arc (invArc_cont h hf hb) (invArc_inj hf hi hb) hx hy, isPreconnected_connectedComponentIn⟩
  have him : (fun w : ℂ => w⁻¹ + b) '' Aᶜ = slit e \ {b} := by
    have hA' : A = insert 0 ((fun z => (z - b)⁻¹) '' (slit e)ᶜ) := invArc_image e b
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hA'] at hw
      have hw0 : w ≠ 0 := fun h => hw (Or.inl h)
      refine ⟨by_contra fun hz => hw (Or.inr ⟨_, hz, by simp⟩), fun hz => ?_⟩
      have : w⁻¹ + b = b := hz
      exact inv_ne_zero hw0 (by simpa using this)
    · rintro ⟨hz, hzb⟩
      have hzb' : z - b ≠ 0 := sub_ne_zero.2 hzb
      refine ⟨(z - b)⁻¹, fun hw => ?_, by simp⟩
      rw [hA'] at hw
      rcases hw with hw | ⟨z', hz', he⟩
      · exact inv_ne_zero hzb' hw
      · exact hz' (sub_left_injective (inv_injective he) ▸ hz)
  have h1 : IsPreconnected (slit e \ {b}) := by
    rw [← him]
    refine hc.image _ fun w hw => ?_
    have hw0 : w ≠ 0 := fun h => hw (by rw [h]; exact h0A)
    exact ((continuousAt_inv₀ hw0).add continuousAt_const).continuousWithinAt
  refine h1.subset_closure sdiff_subset fun z hz => ?_
  have h2 : Dense ({b}ᶜ : Set ℂ) := dense_compl_singleton b
  exact h2.open_subset_closure_inter ho hz

end IGBlueprint.Lib.N29_14Fin
