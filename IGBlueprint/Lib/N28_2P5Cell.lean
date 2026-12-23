import IGBlueprint.Lib.N28_2P5Side
import IGBlueprint.Lib.N28_2P5Path
import IGBlueprint.Lib.N29_5FinUnif
import IGBlueprint.Lib.N30_2FinCell

/-!
# Node 28.2, the landing chart: the cell at a corner

`Corner D W Γ E j p τ b`: near the point `j 0` the wall `W` is, on the side `E` of the Jordan curve `Γ ⊆ W`, only
the arc `j` of the curve, and the path `p` runs from `j 0` in `E` and this arc. `Corner.exists_cell`: the component
of `D \ W` at the arc has a Riemann map which extends to the arc, and the path runs in this component and the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

/-- A corner of a wall at the start of a path. -/
structure Corner (D W Γ E : Set ℂ) (j p : ℝ → ℂ) (τ b : ℝ) : Prop where
  Dopen : IsOpen D
  Dc : IsPreconnected Dᶜ
  Dbdd : IsBounded D
  Wcl : IsClosed W
  Wconn : IsPreconnected W
  Wout : ¬ W ⊆ D
  jor : IsJordanCurve Γ
  side : E = jordanIn Γ ∨ E = jordanOut Γ
  sub : Γ ⊆ W
  jc : ContinuousOn j (Icc (-1) 1)
  ji : InjOn j (Icc (-1) 1)
  jΓ : ∀ r ∈ Icc (-1 : ℝ) 1, j r ∈ Γ
  rest : IsClosed (Γ \ j '' Ioo (-1) 1)
  jD : ∀ r ∈ Ioo (-1 : ℝ) 1, j r ∈ D
  free : ∀ r ∈ Ioo (-1 : ℝ) 1, j r ∉ closure (W ∩ E)
  lt : τ < b
  pc : ContinuousOn p (Icc τ b)
  p0 : p τ = j 0
  pm : ∀ v ∈ Ioc τ b, p v ∈ D ∧ ((p v ∈ E ∧ p v ∉ W) ∨ p v ∈ j '' Ioo (-1) 1)

/-- A connected set off the curve which meets a side lies in it. -/
theorem side_sub {Γ E S : Set ℂ} (hΓ : IsJordanCurve Γ) (hE : E = jordanIn Γ ∨ E = jordanOut Γ)
    (hS : IsPreconnected S) (hSΓ : S ⊆ Γᶜ) {z : ℂ} (hz : z ∈ S) (hzE : z ∈ E) : S ⊆ E := by
  have h1 := hS.subset_connectedComponentIn hz hSΓ
  rcases hE with rfl | rfl
  · rwa [InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hΓ hzE] at h1
  · rwa [InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanOut hΓ hzE] at h1

theorem side_off {Γ E : Set ℂ} (hE : E = jordanIn Γ ∨ E = jordanOut Γ) {z : ℂ} (hz : z ∈ E) : z ∉ Γ := by
  rcases hE with rfl | rfl
  · exact hz.1
  · exact hz.1

/-- The components of `D \ W` are simply connected. -/
theorem cell_simply {D W : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected Dᶜ) (hDb : IsBounded D) (hW : IsClosed W)
    (hWc : IsPreconnected W) (hWo : ¬ W ⊆ D) {u : ℂ} (hu : u ∈ D \ W) : IsSimplyConnected (cellOf D W u) := by
  obtain ⟨w, hw, hwD⟩ := not_subset.1 hWo
  have h1 : IsPreconnected (D \ W)ᶜ := by
    rw [sdiff_eq, compl_inter, compl_compl]
    exact hDc.union w hwD hw hWc
  have h2 : ¬ IsBounded (D \ W)ᶜ := fun h => by
    have h3 := h.union (hDb.subset sdiff_subset : IsBounded (D \ W))
    rw [compl_union_self] at h3
    exact NormedSpace.unbounded_univ ℝ ℂ h3
  exact N30_2Fin.isSimplyConnected_component (hD.sdiff hW) ⟨w, fun h => h.2 hw⟩ (fun z hz hb =>
    h2 (hb.subset (h1.subset_connectedComponentIn hz subset_rfl))) hu

variable {D W Γ E : Set ℂ} {j p : ℝ → ℂ} {τ b : ℝ}

/-- The arc in the coordinates of a chart of the side. -/
theorem Corner.exists_kappa (h : Corner D W Γ E j p τ b) {φ : ℂ → ℂ} (hφ : SideChart Γ E φ) :
    ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc (-1) 1) ∧ InjOn κ (Icc (-1) 1) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, κ r ∈ sphere (0 : ℂ) 1 ∧ φ (κ r) = j r) ∧
      ∃ Z : Set ℂ, IsClosed Z ∧ (∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∉ Z) ∧
        ∀ x ∈ sphere (0 : ℂ) 1, x ∉ Z → ∃ r ∈ Ioo (-1 : ℝ) 1, κ r = x := by
  have hs : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := fun x hx => sphere_punct hx
  have hc := hφ.cont.mono hs
  have hi := hφ.inj.mono hs
  have h1 : ∀ r ∈ Icc (-1 : ℝ) 1, invFunOn φ (sphere 0 1) (j r) ∈ sphere (0 : ℂ) 1 ∧
      φ (invFunOn φ (sphere 0 1) (j r)) = j r := fun r hr => invFunOn_pos (by
    have := h.jΓ r hr
    rw [← hφ.circle] at this
    exact this)
  refine ⟨fun r => invFunOn φ (sphere 0 1) (j r), ?_, fun r hr r' hr' he => ?_, h1, sphere 0 1 ∩ φ ⁻¹' (Γ \ j '' Ioo (-1) 1),
    hc.preimage_isClosed_of_isClosed isClosed_sphere h.rest, ?_, ?_⟩
  · refine (N29_5Fin.continuousOn_invFunOn (isCompact_sphere _ _) hc hi).comp h.jc fun r hr => ?_
    rw [hφ.circle]; exact h.jΓ r hr
  · refine h.ji hr hr' ?_
    rw [← (h1 r hr).2, ← (h1 r' hr').2]
    exact congrArg φ he
  · rintro r hr ⟨-, h2⟩
    refine h2.2 ?_
    rw [(h1 r (Ioo_subset_Icc_self hr)).2]
    exact ⟨r, hr, rfl⟩
  · intro x hx hxZ
    have h2 : φ x ∈ Γ := hφ.circle ▸ mem_image_of_mem φ hx
    have h3 : φ x ∈ j '' Ioo (-1) 1 := by
      by_contra hcon
      exact hxZ ⟨hx, h2, hcon⟩
    obtain ⟨r, hr, he⟩ := h3
    exact ⟨r, hr, hi (h1 r (Ioo_subset_Icc_self hr)).1 hx ((h1 r (Ioo_subset_Icc_self hr)).2.trans he)⟩

theorem half_mem {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) {N : Set ℂ} (hN : N ∈ 𝓝 x) : (N ∩ ball (0 : ℂ) 1).Nonempty := by
  have h1 : x ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hx
  exact mem_closure_iff_nhds.1 h1 N hN

/-- **The cell at a corner.** The open set `O` is a neighbourhood of the arc in the chart. -/
theorem Corner.exists_cell (h : Corner D W Γ E j p τ b) {φ : ℂ → ℂ} (hφ : SideChart Γ E φ) {κ : ℝ → ℂ}
    (κc : ContinuousOn κ (Icc (-1) 1)) (κs : ∀ r ∈ Icc (-1 : ℝ) 1, κ r ∈ sphere (0 : ℂ) 1 ∧ φ (κ r) = j r)
    {Z : Set ℂ} (hZ : IsClosed Z) (hZ1 : ∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∉ Z) :
    ∃ (O : Set ℂ) (u : ℂ), IsOpen O ∧ (0 : ℂ) ∉ O ∧ (∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∈ O) ∧ Disjoint O Z ∧ u ∈ D \ W ∧
      u ∈ E ∧ MapsTo φ (O ∩ ball 0 1) (cellOf D W u) := by
  have key : ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ ρ > 0, (0 : ℂ) ∉ ball (κ r) ρ ∧ Disjoint (ball (κ r) ρ) Z ∧
      MapsTo φ (ball (κ r) ρ ∩ ball 0 1) (D \ W) := by
    intro r hr
    obtain ⟨h1, h2⟩ := κs r (Ioo_subset_Icc_self hr)
    have h3 := sphere_punct h1
    have h4 : D ∩ (closure (W ∩ E))ᶜ ∈ 𝓝 (φ (κ r)) := by
      rw [h2]
      exact (h.Dopen.inter isClosed_closure.isOpen_compl).mem_nhds ⟨h.jD r hr, h.free r hr⟩
    have h5 := hφ.cont _ h3 h4
    rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h5
    obtain ⟨N, hN, h5⟩ := h5
    obtain ⟨ρ, hρ, h6⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (inter_mem (isOpen_ne.mem_nhds h3.2)
      (hZ.isOpen_compl.mem_nhds (hZ1 r hr))))
    refine ⟨ρ, hρ, fun h7 => (h6 h7).2.1 rfl, disjoint_left.2 fun z hz => (h6 hz).2.2, fun z hz => ?_⟩
    have h7 : z ≠ 0 := (h6 hz.1).2.1
    have h8 := h5 ⟨(h6 hz.1).1, ball_subset_closedBall hz.2, h7⟩
    exact ⟨h8.1, fun hW => h8.2 (subset_closure ⟨hW, hφ.inside ⟨hz.2, h7⟩⟩)⟩
  choose! ρ hρ h0 hdZ hmap using key
  have h0m : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨w₀, hw₀⟩ := half_mem (κs 0 (Ioo_subset_Icc_self h0m)).1 (ball_mem_nhds _ (hρ 0 h0m))
  have hsame : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ w ∈ ball (κ r) (ρ r) ∩ ball 0 1, ∀ w' ∈ ball (κ r) (ρ r) ∩ ball 0 1,
      cellOf D W (φ w) = cellOf D W (φ w') := fun r hr w hw w' hw' => by
    have h1 : IsPreconnected (φ '' (ball (κ r) (ρ r) ∩ ball 0 1)) := by
      refine ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ (hφ.diff.continuousOn.mono fun z hz => ?_)
      exact ⟨hz.2, fun h2 => h0 r hr (mem_singleton_iff.1 h2 ▸ hz.1)⟩
    exact connectedComponentIn_eq (h1.subset_connectedComponentIn (mem_image_of_mem φ hw)
      (hmap r hr).image_subset (mem_image_of_mem φ hw'))
  have hall : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ w ∈ ball (κ 0) (ρ 0) ∩ ball 0 1, ∀ w' ∈ ball (κ r) (ρ r) ∩ ball 0 1,
      cellOf D W (φ w) = cellOf D W (φ w') := fun r hr => by
    refine isPreconnected_Ioo.induction₂ (s := Ioo (-1 : ℝ) 1) (fun r r' => ∀ w ∈ ball (κ r) (ρ r) ∩ ball 0 1,
      ∀ w' ∈ ball (κ r') (ρ r') ∩ ball 0 1, cellOf D W (φ w) = cellOf D W (φ w')) ?_ ?_ ?_ h0m hr
    · intro r hr
      have h1 := (κc.mono Ioo_subset_Icc_self) r hr (ball_mem_nhds _ (hρ r hr))
      filter_upwards [h1, self_mem_nhdsWithin] with r' hr' hr'I w hw w' hw'
      obtain ⟨z, hz⟩ := half_mem (κs r' (Ioo_subset_Icc_self hr'I)).1
        (inter_mem (isOpen_ball.mem_nhds hr') (ball_mem_nhds _ (hρ r' hr'I)))
      exact (hsame r hr w hw z ⟨hz.1.1, hz.2⟩).trans (hsame r' hr'I z ⟨hz.1.2, hz.2⟩ w' hw')
    · intro x y z _ hy _ h1 h2 w hw w' hw'
      obtain ⟨v, hv⟩ := half_mem (κs y (Ioo_subset_Icc_self hy)).1 (ball_mem_nhds _ (hρ y hy))
      exact (h1 w hw v hv).trans (h2 v hv w' hw')
    · exact fun x y _ _ h1 w hw w' hw' => (h1 w' hw' w hw).symm
  refine ⟨⋃ r ∈ Ioo (-1 : ℝ) 1, ball (κ r) (ρ r), φ w₀, isOpen_biUnion fun _ _ => isOpen_ball, ?_, ?_, ?_,
    hmap 0 h0m hw₀, hφ.inside ⟨hw₀.2, fun h2 => h0 0 h0m (mem_singleton_iff.1 h2 ▸ hw₀.1)⟩, ?_⟩
  · intro h1
    obtain ⟨r, hr, h1⟩ := mem_iUnion₂.1 h1
    exact h0 r hr h1
  · exact fun r hr => mem_iUnion₂.2 ⟨r, hr, mem_ball_self (hρ r hr)⟩
  · refine disjoint_left.2 fun z hz => ?_
    obtain ⟨r, hr, h1⟩ := mem_iUnion₂.1 hz
    exact disjoint_left.1 (hdZ r hr) h1
  · rintro z ⟨hz, hzb⟩
    obtain ⟨r, hr, h1⟩ := mem_iUnion₂.1 hz
    rw [hall r hr w₀ hw₀ z ⟨h1, hzb⟩]
    exact mem_connectedComponentIn (hmap r hr ⟨h1, hzb⟩)

end IGBlueprint.Lib.N28_2P5
