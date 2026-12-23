import IGBlueprint.Lib.S2_N11_4FreDefs

/-!
# Node 11.4: the window of the alternative domain, and where its chart sends the line
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

theorem near_sub (e : End) {d d' : ℝ} (h : d' ≤ d) : e.near d ⊆ e.near d' := by
  rw [near_eq_preimage, near_eq_preimage]
  exact preimage_mono (image_mono (Metric.ball_subset_ball (Real.exp_le_exp.2 (neg_le_neg h))))

/-- A compact part of a window stays away from its rim. -/
theorem compact_near (e : End) {D : ℝ} {G : Set Sph} (hG : IsCompact G) (h : G ⊆ e.near (-D)) :
    ∃ d < D, G ⊆ e.near (-d) := by
  have hcov : G ⊆ ⋃ d : Iio D, e.near (-(d : ℝ)) := by
    intro p hp
    have h1 := h hp
    rw [near_eq_preimage, neg_neg] at h1
    obtain ⟨z, hz, e1⟩ := h1
    rw [mem_ball_zero_iff] at hz
    obtain ⟨t, ht1, ht2⟩ := exists_between hz
    have ht0 : 0 < t := (norm_nonneg z).trans_lt ht1
    refine mem_iUnion.2 ⟨⟨Real.log t, (Real.log_lt_iff_lt_exp ht0).2 ht2⟩, ?_⟩
    rw [near_eq_preimage, neg_neg]
    exact ⟨z, mem_ball_zero_iff.2 (by rwa [Real.exp_log ht0]), e1⟩
  have hdir : Directed (· ⊆ ·) fun d : Iio D => e.near (-(d : ℝ)) := by
    intro a b
    refine ⟨max a b, near_sub e (neg_le_neg ?_), near_sub e (neg_le_neg ?_)⟩
    · exact_mod_cast le_max_left a b
    · exact_mod_cast le_max_right a b
  have : Nonempty (Iio D) := ⟨⟨D - 1, show D - 1 < D by linarith⟩⟩
  obtain ⟨d, hd⟩ := hG.elim_directed_cover _ (fun d => isOpen_near e _) hcov hdir
  exact ⟨d, d.2, hd⟩

theorem closure_near (e : End) {d D : ℝ} (h : d < D) : closure (e.near (-d)) ⊆ e.near (-D) := by
  refine (closure_near_subset e (-d)).trans ?_
  rw [near_eq_preimage, neg_neg, neg_neg]
  exact preimage_mono (image_mono (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 h)))

theorem win_sub {J : Junction} (hJ : J.OK) : Win J ⊆ J.e.near (-(20 * J.L)) :=
  near_sub _ (by linarith [hJ.pos])

theorem seg_boundary {ℓ : Side → ℝ} {u : Sph} (h : u ∈ seg ℓ) : u ∈ closure half ∧ u ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  refine ⟨N2_9.realPt_mem_closure_half x, ?_⟩
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)

/-- The turned pole lies outside every window and below. -/
theorem goal_out (e : End) (D : ℝ) : e.turn pole ∉ e.near (-D) := by
  rw [near_eq_preimage]
  rintro ⟨w, -, h⟩
  have : turnHomeo e (e.turn pole) = pole :=
    (turnHomeo e).symm.injective (by rw [(turnHomeo e).symm_apply_apply]; rfl)
  exact OnePoint.coe_ne_infty w (h.trans this)

section Domain

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

theorem region_sub (D : FreeDomain J r₀ K₁ U S) : U ⊆ (halfᶜ ∪ K₁)ᶜ := by
  obtain ⟨z, -, h⟩ := D.comp
  exact h ▸ connectedComponentIn_subset _ _

theorem off_cut_win (D : FreeDomain J r₀ K₁ U S) {p : Sph} (h : p ∉ K₁) : p ∈ Win J := by
  by_contra k
  exact h (D.far k)

/-- The chart sends the half plane and the short segment off the cut. -/
theorem chart_off (D : FreeDomain J r₀ K₁ U S) (C : FreeChart J r r₀ K₁ U a b ℓ) {u : Sph}
    (hu : u ∈ half ∪ seg ℓ) : a.f u ∉ K₁ := by
  rcases hu with hu | hu
  · have h : a.f u ∈ U := C.region ▸ mem_image_of_mem _ hu
    exact fun k => region_sub D h (Or.inr k)
  · obtain ⟨h1, h2⟩ := seg_boundary hu
    exact (C.shore u h1 h2).2 hu

/-- A point of the line which the chart sends off the cut lies on the short segment. -/
theorem off_seg (C : FreeChart J r r₀ K₁ U a b ℓ) {u : Sph} (hu : u ∈ closure half) (h : a.f u ∉ K₁) :
    u ∈ half ∪ seg ℓ := by
  by_cases k : u ∈ half
  · exact Or.inl k
  · exact Or.inr ((C.shore u hu k).1 h)

/-- The part of the chart over the hull of the fronts. -/
theorem hull_compact (D : FreeDomain J r₀ K₁ U S) (C : FreeChart J r r₀ K₁ U a b ℓ) :
    IsCompact (closure half ∩ a.f ⁻¹' S) :=
  (C.good.2.1.2.preimage_isClosed_of_isClosed isClosed_closure D.hull.isClosed).isCompact

theorem hull_seg (D : FreeDomain J r₀ K₁ U S) (C : FreeChart J r r₀ K₁ U a b ℓ) :
    closure half ∩ a.f ⁻¹' S ⊆ half ∪ seg ℓ := fun _ hu =>
  off_seg C hu.1 fun k => disjoint_left.1 D.hull_off hu.2 k

/-- Taking a point of the line inside the window away leaves the cut connected. -/
theorem cut_punctured (D : FreeDomain J r₀ K₁ U S) {p : Sph} (hp : p ∈ closure half) (hpK : p ∉ K₁) :
    IsPreconnected ((halfᶜ ∪ K₁) \ {p}) := by
  have hlow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    intro hl
    obtain ⟨q, ⟨y, hy, rfl⟩, w, hw, e⟩ := mem_closure_iff.1 hp _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)) hl
    obtain rfl := OnePoint.coe_injective e
    exact lt_asymm (show w.im < 0 from hy) hw
  have h := punctured_preconnected hlow (fun _ : Unit => K₁) fun _ y hy _ =>
    ⟨K₁, fun z hz => ⟨hz, fun e => hpK ((show z = p from e) ▸ hz)⟩, D.conn.isPreconnected, hy, J.e.turn pole,
      D.far (goal_out _ _), turn_pole_notMem _⟩
  rwa [iUnion_const] at h

end Domain

end Lib.N11_4Fre
end IGBlueprint
