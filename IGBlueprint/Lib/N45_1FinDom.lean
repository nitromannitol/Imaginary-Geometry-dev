import IGBlueprint.Lib.N45_1FinDefs
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N74_1Circle

/-! # Node 45.1: the regions of an inward path

The past with the point at infinity is the image of a compact interval in the sphere, and the region is a component of its
complement. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib InwardLift

/-- The past with the point at infinity. -/
def spast (d : InwardLift) (t : ℝ) : Set Sph := insert pole (pt '' (d.X '' Iic t))

variable {d : InwardLift} (hd : d.valid)
include hd

theorem exists_path (t : ℝ) : ∃ e : unitInterval → Sph, Continuous e ∧ range e = spast d t := by
  classical
  let e : unitInterval → Sph := fun u => if (u : ℝ) = 0 then pole else pt (d.X (t + 1 - (u : ℝ)⁻¹))
  have he : ∀ u : unitInterval, (u : ℝ) ≠ 0 → e u = pt (d.X (t + 1 - (u : ℝ)⁻¹)) := fun u hu => by
    show (if _ then _ else _) = _; rw [ite_eq_right hu]
  refine ⟨e, continuous_iff_continuousAt.2 fun u => ?_, ?_⟩
  · by_cases hu : (u : ℝ) = 0
    · have h0 : e u = pole := by show (if _ then _ else _) = _; rw [ite_eq_left hu]
      rw [continuousAt_iff_punctured_nhds, h0]
      have h1 : Tendsto (fun v : unitInterval => (v : ℝ)) (𝓝[≠] u) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← hu]; exact (continuous_subtype_val.tendsto u).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact lt_of_le_of_ne v.2.1 fun h => hv (Subtype.ext (h.symm.trans hu.symm))
      have h2 : Tendsto (fun v : unitInterval => t + 1 - (v : ℝ)⁻¹) (𝓝[≠] u) atBot :=
        tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp h1))
      refine (hd.2.1.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (he v fun h => hv (Subtype.ext (h.trans hu.symm))).symm
    · have h1 : ContinuousAt (fun v : unitInterval => pt (d.X (t + 1 - (v : ℝ)⁻¹))) u :=
        (OnePoint.continuous_coe.comp hd.1).continuousAt.comp
          (continuousAt_const.sub (continuous_subtype_val.continuousAt.inv₀ hu))
      refine h1.congr ?_
      filter_upwards [(isOpen_ne.preimage continuous_subtype_val).mem_nhds hu] with v hv
      exact (he v hv).symm
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : (u : ℝ) = 0
      · left; show (if _ then _ else _) = _; rw [ite_eq_left hu]
      · rw [he u hu]
        refine Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ?_))
        have : 1 ≤ (u : ℝ)⁻¹ := (one_le_inv₀ (lt_of_le_of_ne u.2.1 (Ne.symm hu))).2 u.2.2
        rw [mem_Iic]; linarith
    · rintro (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
      · refine ⟨0, ?_⟩
        show (if _ then _ else _) = _
        rw [ite_eq_left (by simp)]
      · have hr' : 1 ≤ t + 1 - r := by rw [mem_Iic] at hr; linarith
        have h0 : 0 < (t + 1 - r)⁻¹ := inv_pos.2 (by linarith)
        refine ⟨⟨(t + 1 - r)⁻¹, h0.le, inv_le_one_of_one_le₀ hr'⟩, ?_⟩
        rw [he _ h0.ne']; congr 2; simp

theorem spast_compact (t : ℝ) : IsCompact (spast d t) := by
  obtain ⟨e, he, h⟩ := exists_path hd t
  rw [← h]; exact isCompact_range he

theorem spast_connected (t : ℝ) : IsConnected (spast d t) := by
  obtain ⟨e, he, h⟩ := exists_path hd t
  rw [← h]; exact isConnected_range he

theorem spast_locConn (t : ℝ) : LocallyConnectedSpace (spast d t) := by
  obtain ⟨e, he, h⟩ := exists_path hd t
  rw [← h]
  have := N74_1Full.locallyConnectedSpace_unitInterval
  have hc : Continuous (rangeFactorization e) := he.rangeFactorization
  exact (hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective).isCoinducing.locallyConnectedSpace

omit hd in
theorem spast_nontrivial (t : ℝ) : (spast d t).Nontrivial :=
  ⟨pole, Or.inl rfl, pt (d.X t), Or.inr (mem_image_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))),
    (OnePoint.coe_ne_infty _).symm⟩

omit hd in
theorem spast_compl (t : ℝ) : (spast d t)ᶜ = pt '' (d.X '' Iic t)ᶜ := by
  ext x
  constructor
  · intro hx
    have h0 : x ≠ pole := fun h => hx (Or.inl h)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h0
    exact ⟨z, fun hz => hx (Or.inr (mem_image_of_mem pt hz)), rfl⟩
  · rintro ⟨z, hz, rfl⟩ (h | ⟨y, hy, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · exact hz (OnePoint.coe_injective h ▸ hy)

theorem past_closed (t : ℝ) : IsClosed (d.X '' Iic t) := by
  have h : d.X '' Iic t = pt ⁻¹' spast d t := by
    ext z
    refine ⟨fun hz => Or.inr (mem_image_of_mem pt hz), ?_⟩
    rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact OnePoint.coe_injective h ▸ hy
  rw [h]; exact (spast_compact hd t).isClosed.preimage OnePoint.continuous_coe

theorem zero_out (t : ℝ) : (0 : ℂ) ∈ (d.X '' Iic t)ᶜ := by
  rintro ⟨r, -, hr⟩; exact (hd.2.2.2.2.1 r).2 hr

theorem dom_open (t : ℝ) : IsOpen (d.dom t) := (past_closed hd t).isOpen_compl.connectedComponentIn

theorem zero_dom (t : ℝ) : (0 : ℂ) ∈ d.dom t := mem_connectedComponentIn (zero_out hd t)

theorem dom_conn (t : ℝ) : IsConnected (d.dom t) := ⟨⟨0, zero_dom hd t⟩, isPreconnected_connectedComponentIn⟩

omit hd in
theorem dom_out (t : ℝ) {r : ℝ} (hr : r ≤ t) : d.X r ∉ d.dom t := fun h =>
  connectedComponentIn_subset _ _ h (mem_image_of_mem _ hr)

theorem points_dom (t : ℝ) : points (win (d.dom t)) = d.dom t := (dom_open hd t).interior_eq

theorem points_region (s : ℝ) : points (win (d.regionAt s)) = d.regionAt s := points_dom hd _

theorem dom_anti {s t : ℝ} (h : s ≤ t) : d.dom t ⊆ d.dom s := by
  rcases h.eq_or_lt with rfl | h'
  · exact subset_rfl
  · exact (hd.2.2.2.2.2.1 s t h').1

/-- The region is a component of the complement of the past on the sphere. -/
theorem dom_comp (t : ℝ) : IsComp (spast d t)ᶜ (onSphere (win (d.dom t))) := by
  rw [onSphere, points_dom hd, spast_compl]
  refine ⟨pt 0, mem_image_of_mem _ (zero_out hd t), ?_⟩
  have h0 := mem_image_of_mem pt (zero_out hd t)
  refine subset_antisymm ?_ fun x hx => ?_
  · exact ((dom_conn hd t).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (zero_dom hd t)) (image_mono (connectedComponentIn_subset _ _))
  · have h1 := connectedComponentIn_subset (pt '' (d.X '' Iic t)ᶜ) (pt 0)
    obtain ⟨z, hz, rfl⟩ := h1 hx
    have h2 : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' (d.X '' Iic t)ᶜ) (pt 0)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
        OnePoint.isOpenEmbedding_coe.isOpenMap fun y hy => by
          obtain ⟨a, -, ha⟩ := h1 hy; exact ⟨a, ha⟩
    refine mem_image_of_mem _ (h2.subset_connectedComponentIn (mem_connectedComponentIn h0) (fun a ha => ?_) hx)
    obtain ⟨b, hb, he⟩ := h1 ha
    exact OnePoint.coe_injective he ▸ hb

end IGBlueprint.Lib.N45_1Fin
