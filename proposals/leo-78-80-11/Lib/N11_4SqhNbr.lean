import IGBlueprint.Lib.N11_4SqdTop
import IGBlueprint.Lib.N11_4SqaPln

/-! # Node 11.4, the middle of a walk: the boundary of the gate in a chart

`nbr`: near a boundary point of the gate which lies on the line the half plane is the gate. `nbr_lim`: there two charts of the gate correspond. `line_side`: a connected part of
the boundary of the gate on the line lies on one side of each other point. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

variable {F F' : ℂ → Sph} {p : ℂ}

theorem rp_emb : IsEmbedding realPt := OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isUniformEmbedding_ofReal.isEmbedding
theorem rp_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := rp_emb.injective h

/-- Near `F p` the half plane is the open gate. -/
theorem nbr (fc : ContinuousOn F long) (fi : InjOn F long) (fu : MapsTo F rect half) (hp : p ∈ long) {C : Set ℂ} (hC : IsClosed C) (hpC : p ∉ C)
    (hq : ∀ q ∈ long, q ∉ C → q ∈ rect ∨ F q ∉ half) : F '' rect ∈ 𝓝[half] F p := by
  have hK : IsClosed (F '' (long ∩ C)) := ((N11_4Sqa.long_compact.inter_right hC).image_of_continuousOn (fc.mono inter_subset_left)).isClosed
  have hn : F p ∉ F '' (long ∩ C) := by
    rintro ⟨q, hq, e⟩
    exact hpC (fi hq.1 hp e ▸ hq.2)
  obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (nhdsWithin_le_nhds (s := half) (hK.isOpen_compl.mem_nhds hn))
  have hr : rect ⊆ long := N11_4Scw.rect_sub_long
  have hcl : F p ∈ closure (F '' rect) := (fc.mono (closure_minimal hr N11_4Sqa.long_compact.isClosed)).image_closure ⟨p, N11_4Sqa.long_closure hp, rfl⟩
  have hne : (W ∩ F '' rect).Nonempty := by
    have h1 : (𝓝[F '' rect] F p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h2 : W ∈ 𝓝[F '' rect] F p := nhdsWithin_mono _ fu.image_subset hWn
    exact h1.nonempty_of_mem (inter_mem h2 self_mem_nhdsWithin)
  have ho : IsOpen (F '' rect) := N11_4Sqa.open_rect (fc.mono hr) (fi.mono hr) fu
  have hl : IsClosed (F '' long) := (N11_4Sqa.long_compact.image_of_continuousOn fc).isClosed
  refine mem_of_superset hWn (hWc.subset_left_of_subset_union ho hl.isOpen_compl (disjoint_compl_right_iff_subset.2 (image_mono hr)) (fun w hw => ?_) hne)
  by_cases h : w ∈ F '' long
  · obtain ⟨q, hql, rfl⟩ := h
    by_cases hc : q ∈ C
    · exact absurd ⟨q, ⟨hql, hc⟩, rfl⟩ (hWs hw)
    · exact Or.inl ⟨q, (hq q hql hc).resolve_right fun h => h (hWh hw), rfl⟩
  · exact Or.inr h

/-- Two charts of the gate correspond at `p`. -/
theorem nbr_lim (fc : ContinuousOn F long) (fi : InjOn F long) (fc' : ContinuousOn F' long) (hp : p ∈ long) (h : F '' rect ∈ 𝓝[half] F p) {A : Set Sph} (hA : A ⊆ half)
    {τ : Sph → Sph} (e : ∀ z ∈ rect, τ (F z) = F' z) : Tendsto τ (𝓝[A] F p) (𝓝 (F' p)) := by
  intro S hS
  obtain ⟨S', hS', hSo, hpS⟩ := mem_nhds_iff.1 hS
  obtain ⟨O, hO, hOe⟩ := (continuousOn_iff'.1 fc') S' hSo
  have hpO : p ∈ O := (hOe.subset (⟨hpS, hp⟩ : p ∈ F' ⁻¹' S' ∩ long)).1
  have hK : IsClosed (F '' (long ∩ Oᶜ)) := ((N11_4Sqa.long_compact.inter_right hO.isClosed_compl).image_of_continuousOn (fc.mono inter_subset_left)).isClosed
  have hn : F p ∉ F '' (long ∩ Oᶜ) := by
    rintro ⟨q, hq, e⟩
    exact hq.2 (fi hq.1 hp e ▸ hpO)
  rw [mem_map]
  filter_upwards [nhdsWithin_mono _ hA h, nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hn)] with q hq hq'
  obtain ⟨z, hz, rfl⟩ := hq
  have hzl := N11_4Scw.rect_sub_long hz
  have hzO : z ∈ O := by by_contra h; exact hq' ⟨z, ⟨hzl, h⟩, rfl⟩
  show τ (F z) ∈ S
  rw [e z hz]
  exact hS' (hOe.symm.subset (⟨hzO, hzl⟩ : z ∈ O ∩ long)).1

/-- The places of a connected part of the boundary of the gate on the line. -/
def spot (F : ℂ → Sph) (S : Set ℂ) : Set ℝ := {r | realPt r ∈ F '' S}

theorem spot_conn {S : Set ℂ} (fc : ContinuousOn F S) (hS : IsPreconnected S) (hr : ∀ q ∈ S, ∃ r, F q = realPt r) : (spot F S).OrdConnected := by
  have e : realPt '' spot F S = F '' S := by
    apply subset_antisymm
    · rintro _ ⟨r, hr, rfl⟩; exact hr
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr⟩ := hr q hq
      exact ⟨r, ⟨q, hq, hr⟩, hr.symm⟩
  exact (rp_emb.isInducing.isPreconnected_image.1 (e ▸ hS.image _ fc)).ordConnected

theorem line_side {S : Set ℂ} (fc : ContinuousOn F S) (hS : IsPreconnected S) (hr : ∀ q ∈ S, ∃ r, F q = realPt r) {w : ℝ} (hw : ∀ q ∈ S, F q ≠ realPt w)
    {q q' : ℂ} (hq : q ∈ S) (hq' : q' ∈ S) {r r' : ℝ} (e : F q = realPt r) (e' : F q' = realPt r') : (r < w ↔ r' < w) ∧ (w < r ↔ w < r') := by
  have O := spot_conn fc hS hr
  have h1 : r ∈ spot F S := ⟨q, hq, e⟩
  have h2 : r' ∈ spot F S := ⟨q', hq', e'⟩
  have h3 : w ∉ spot F S := by rintro ⟨q, hq, e⟩; exact hw q hq e
  have n1 : r ≠ w := by rintro rfl; exact h3 h1
  have n2 : r' ≠ w := by rintro rfl; exact h3 h2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra k; exact h3 (O.out h1 h2 ⟨h.le, not_lt.1 k⟩)
  · by_contra k; exact h3 (O.out h2 h1 ⟨h.le, not_lt.1 k⟩)
  · by_contra k; exact h3 (O.out h2 h1 ⟨not_lt.1 k, h.le⟩)
  · by_contra k; exact h3 (O.out h1 h2 ⟨not_lt.1 k, h.le⟩)

/-- A connected part which comes from the pole does not lie between two other points. -/
theorem line_far {S : Set ℂ} (fc : ContinuousOn F S) (hS : IsPreconnected S) (hr : ∀ q ∈ S, ∃ r, F q = realPt r) (hf : pole ∈ closure (F '' S)) {v w : ℝ}
    (hv : ∀ q ∈ S, F q ≠ realPt v) (hw : ∀ q ∈ S, F q ≠ realPt w) {q : ℂ} (hq : q ∈ S) {r : ℝ} (e : F q = realPt r) : ¬(v < r ∧ r < w) := by
  rintro ⟨h1, h2⟩
  have hs : F '' S ⊆ realPt '' Icc v w := by
    rintro _ ⟨q', hq', rfl⟩
    obtain ⟨r', e'⟩ := hr q' hq'
    exact ⟨r', ⟨((line_side fc hS hr hv hq hq' e e').2.1 h1).le, ((line_side fc hS hr hw hq hq' e e').1.1 h2).le⟩, e'.symm⟩
  obtain ⟨x, -, hx⟩ := closure_minimal hs (isCompact_Icc.image rp_emb.continuous).isClosed hf
  exact OnePoint.coe_ne_infty _ hx

end IGBlueprint.Lib.N11_4Sqh
