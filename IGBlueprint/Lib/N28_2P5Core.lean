import IGBlueprint.Lib.N28_2P5Cell

/-!
# Node 28.2, the landing chart: the chart at a corner

`Corner.chart`: at a corner of a wall the component of `D \ W` has a normalized chart of the half-plane,
with a nest of the family `Kn`, which extends to the arc and covers the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (ratC)
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

variable {D W Γ E : Set ℂ} {j p : ℝ → ℂ} {τ b : ℝ}

theorem Corner.cell_sub (h : Corner D W Γ E j p τ b) {u : ℂ} (hu : u ∈ D \ W) (huE : u ∈ E) : cellOf D W u ⊆ E :=
  side_sub h.jor h.side isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans fun _ hz hΓ => hz.2 (h.sub hΓ)) (mem_connectedComponentIn hu) huE

/-- The path stays in the cell and its arc. -/
theorem Corner.path_mem (h : Corner D W Γ E j p τ b) {u : ℂ}
    (hloc : ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ V ∈ 𝓝 (j r), ∀ z ∈ V, z ∈ E ∪ Γ → z ∈ cellOf D W u ∪ j '' Ioo (-1) 1) :
    ∀ v ∈ Icc τ b, p v ∈ cellOf D W u ∪ j '' Ioo (-1) 1 := by
  have h0m : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hjW : ∀ z ∈ j '' Ioo (-1) 1, z ∈ W := by
    rintro _ ⟨r, hr, rfl⟩; exact h.sub (h.jΓ r (Ioo_subset_Icc_self hr))
  have hpE : ∀ v ∈ Ioc τ b, p v ∈ E ∪ Γ := fun v hv => by
    rcases (h.pm v hv).2 with h1 | ⟨r, hr, h1⟩
    · exact Or.inl h1.1
    · exact Or.inr (h1 ▸ h.jΓ r (Ioo_subset_Icc_self hr))
  set A := {v | v ∈ Icc τ b ∧ p v ∈ cellOf D W u ∪ j '' Ioo (-1) 1} with hA
  have h1 : Icc τ b ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨⟨le_rfl, h.lt.le⟩, Or.inr ⟨0, h0m, h.p0.symm⟩⟩ ?_
    · refine isClosed_of_closure_subset fun v hv => ?_
      have hvI : v ∈ Icc τ b := by
        have := closure_mono (inter_subset_right (s := A)) hv
        rwa [isClosed_Icc.closure_eq] at this
      refine ⟨⟨hvI, ?_⟩, hvI⟩
      rcases hvI.1.eq_or_lt with h2 | h2
      · rw [← h2, h.p0]; exact Or.inr ⟨0, h0m, rfl⟩
      rcases h.pm v ⟨h2, hvI.2⟩ with ⟨h3, h4 | h4⟩
      · have h5 : p v ∈ D \ W := ⟨h3, h4.2⟩
        have h6 : IsOpen (cellOf D W (p v)) := (h.Dopen.sdiff h.Wcl).connectedComponentIn
        have h7 := h.pc v hvI (h6.mem_nhds (mem_connectedComponentIn h5))
        rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h7
        obtain ⟨N, hN, h7⟩ := h7
        obtain ⟨v', hv', hv'A⟩ := mem_closure_iff_nhds.1 hv N hN
        have h8 := h7 ⟨hv', hv'A.2⟩
        rcases hv'A.1.2 with h9 | h9
        · refine Or.inl ?_
          have e1 : cellOf D W (p v) = cellOf D W (p v') := connectedComponentIn_eq h8
          have e2 : cellOf D W u = cellOf D W (p v') := connectedComponentIn_eq h9
          rw [e2, ← e1]
          exact mem_connectedComponentIn h5
        · exact absurd (hjW _ h9) (connectedComponentIn_subset _ _ h8).2
      · exact Or.inr h4
    · rintro v ⟨⟨hvI, hv⟩, hv2⟩
      have hr : Icc τ b ∈ 𝓝[>] v := mem_of_superset (Ioc_mem_nhdsGT hv2.2) fun w hw => ⟨hv2.1.trans hw.1.le, hw.2⟩
      have hsub : 𝓝[>] v ≤ 𝓝[Icc τ b] v := le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 hr)
      rcases hv with h2 | ⟨r, hr', h2⟩
      · have h6 : IsOpen (cellOf D W u) := (h.Dopen.sdiff h.Wcl).connectedComponentIn
        have h7 := hsub (h.pc v hvI (h6.mem_nhds h2))
        filter_upwards [h7, hr] with w hw hwI using ⟨hwI, Or.inl hw⟩
      · obtain ⟨V, hV, h3⟩ := hloc r hr'
        rw [h2] at hV
        have h7 := hsub (h.pc v hvI hV)
        filter_upwards [h7, hr, self_mem_nhdsWithin] with w hw hwI hw'
        exact ⟨hwI, h3 _ hw (hpE w ⟨hv2.1.trans_lt hw', hwI.2⟩)⟩
  exact fun v hv => (h1 hv).2

/-- **The chart at a corner.** -/
theorem Corner.chart (h : Corner D W Γ E j p τ b) :
    ∃ (i : ℚ × ℚ) (e : Side), ∃ N ∈ Kn, ∃ χ : ℂ → ℂ, ratC i ∈ D \ W ∧ ratC i ∈ E ∧
      DifferentiableOn ℂ χ H ∧ BijOn χ H (cellOf D W (ratC i)) ∧ χ Complex.I = ratC i ∧
      ContinuousOn χ (closure (points N.outer.inside)) ∧ InjOn χ (closure (points N.outer.inside)) ∧
      (∀ w ∈ closure (points N.outer.inside), χ w ∈ cellOf D W (ratC i) ∨ χ w ∈ j '' Ioo (-1) 1) ∧
      (∀ x ∈ N.outer.flat, χ x ∈ j '' Ioo (-1) 1) ∧
      (∃ x : ℝ → ℝ, ∃ ρ ∈ Ioo (0 : ℝ) 1, ContinuousOn x (Icc (-ρ) ρ) ∧ x 0 = 0 ∧
        (∀ r ∈ Ico (-ρ) 0, x r ∈ e.opp.ray) ∧ ∀ r ∈ Icc (-ρ) ρ, χ (x r) = j r) ∧
      (∃ y : ℝ → ℂ, ContinuousOn y (Icc τ b) ∧ y τ = 0 ∧ ∀ v ∈ Icc τ b, 0 ≤ (y v).im ∧ χ (y v) = p v ∧
        y v ∈ closure (points N.inner.inside) ∧ y v ∉ value '' N.inner.edge.trace) ∧
      ∀ v ∈ Icc τ b, p v ∈ cellOf D W (ratC i) ∪ j '' Ioo (-1) 1 := by
  obtain ⟨φ, hφ⟩ := exists_sideChart h.jor h.side
  obtain ⟨κ, κc, κi, κs, Z, hZ, hZ1, hZ2⟩ := h.exists_kappa hφ
  obtain ⟨O, u, hO, hO0, hOκ, hOZ, hu, huE, hOC⟩ := h.exists_cell hφ κc κs hZ hZ1
  have hCo : IsOpen (cellOf D W u) := (h.Dopen.sdiff h.Wcl).connectedComponentIn
  have hCs := cell_simply h.Dopen h.Dc h.Dbdd h.Wcl h.Wconn h.Wout hu
  have hCE := h.cell_sub hu huE
  have hCne : cellOf D W u ≠ univ := fun h1 => NormedSpace.unbounded_univ ℝ ℂ
    (h1 ▸ h.Dbdd.subset ((connectedComponentIn_subset _ _).trans sdiff_subset))
  obtain ⟨G, ⟨hGd, hGb⟩, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hCo
    ⟨⟨u, mem_connectedComponentIn hu⟩, isPreconnected_connectedComponentIn⟩ hCs hCne (mem_connectedComponentIn hu)
  have hOs : O ∩ closedBall (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨hz.2, fun h1 => hO0 (mem_singleton_iff.1 h1 ▸ hz.1)⟩
  have hB : Bdry φ G O (cellOf D W u) := ⟨hO, hφ.cont.mono hOs, hφ.inj.mono hOs,
    hφ.diff.mono fun z hz => ⟨hz.2, (hOs ⟨hz.1, ball_subset_closedBall hz.2⟩).2⟩, hOC, fun x hx h1 =>
      (connectedComponentIn_subset _ _ h1).2 (h.sub (hφ.circle ▸ mem_image_of_mem φ hx.2)), hGd, hGb⟩
  have κO : ∀ r ∈ Ioo (-1 : ℝ) 1, κ r ∈ O ∩ sphere 0 1 := fun r hr => ⟨hOκ r hr, (κs r (Ioo_subset_Icc_self hr)).1⟩
  have κs' : ∀ x ∈ O ∩ sphere 0 1, ∃ r ∈ Ioo (-1 : ℝ) 1, κ r = x := fun x hx =>
    hZ2 x hx.2 (disjoint_left.1 hOZ hx.1)
  have himg : (φ ∘ κ) '' Ioo (-1) 1 = j '' Ioo (-1) 1 := image_congr fun r hr => (κs r (Ioo_subset_Icc_self hr)).2
  have h0m : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hopn : ∀ x ∈ O ∩ sphere 0 1, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 (φ x), ∀ z ∈ V, z ∈ E ∪ Γ →
      z ∈ φ '' (N ∩ (O ∩ closedBall 0 1)) := fun x hx N hN => by
    obtain ⟨V, hV, h1⟩ := hφ.opn x hx.2 _ (inter_mem hN (hO.mem_nhds hx.1))
    refine ⟨V, hV, fun z hz hzE => ?_⟩
    obtain ⟨w, hw, he⟩ := h1 z hz hzE
    exact ⟨w, ⟨hw.1.1, hw.1.2, hw.2.1⟩, he⟩
  have hφO : ∀ w ∈ O ∩ closedBall 0 1, φ w ∈ cellOf D W u ∪ j '' Ioo (-1) 1 := fun w hw => by
    rcases norm_cases hw.2 with h1 | h1
    · exact Or.inl (hOC ⟨hw.1, h1⟩)
    · obtain ⟨r, hr, rfl⟩ := κs' w ⟨hw.1, h1⟩
      exact Or.inr ⟨r, hr, (κs r (Ioo_subset_Icc_self hr)).2.symm⟩
  have hpm := h.path_mem (u := u) fun r hr => by
    obtain ⟨V, hV, h1⟩ := hopn _ (κO r hr) univ univ_mem
    rw [(κs r (Ioo_subset_Icc_self hr)).2] at hV
    refine ⟨V, hV, fun z hz hzE => ?_⟩
    obtain ⟨w, hw, rfl⟩ := h1 z hz hzE
    exact hφO w hw.2
  obtain ⟨i, e, N, hN, χ, a1, a2, a3, a4, a5, a6, a7, ⟨x, ρ, hρ, b1, b2, b3, b4⟩, a9⟩ :=
    _root_.IGBlueprint.Lib.N28_2P5.exists_chart (b := b) hB κc κi κO κs' h.lt h.pc
      (h.p0.trans (κs 0 (Ioo_subset_Icc_self h0m)).2.symm) (himg ▸ hpm) (fun x hx N hN => by
        obtain ⟨V, hV, h1⟩ := hopn x hx N hN
        refine ⟨V, hV, fun z hz hz1 => h1 z hz ?_⟩
        rw [himg] at hz1
        rcases hz1 with h2 | ⟨r, hr, rfl⟩
        · exact Or.inl (hCE h2)
        · exact Or.inr (h.jΓ r (Ioo_subset_Icc_self hr)))
  have hi : ratC i ∈ cellOf D W u := a3 ▸ a2.mapsTo (show Complex.I ∈ H from (by simp : (0 : ℝ) < Complex.I.im))
  have hcell : cellOf D W u = cellOf D W (ratC i) := connectedComponentIn_eq hi
  rw [himg, hcell] at a6
  rw [himg] at a7
  rw [hcell] at a2 hpm
  exact ⟨i, e, N, hN, χ, connectedComponentIn_subset _ _ hi, hCE hi, a1, a2, a3, a4, a5, a6, a7,
    ⟨x, ρ, hρ, b1, b2, b3, fun r hr => (b4 r hr).trans (κs r ⟨by linarith [hr.1, hρ.2], by linarith [hr.2, hρ.2]⟩).2⟩,
    a9, hpm⟩

end IGBlueprint.Lib.N28_2P5
