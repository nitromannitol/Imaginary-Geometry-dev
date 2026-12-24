import IGBlueprint.Lib.N78_MvrClk
import IGBlueprint.Lib.N62_2FinFrm
import IGBlueprint.Lib.N29_7FinSwal

/-!
# Node 78.1, one seed line alone: a chart lies in the exterior of the past

`f` maps the half-plane into the complement of the whole ray. If the ray runs along an interval of the boundary, then at every point of the interval
the image of `f` lies in the exterior of the past up to a time which is strictly later than the time of the point (`exists_out`): otherwise the ray
would stay in its past for a while. This holds for ALL components of the complement, also for the pockets of the ray.
`frm_of`: the chart is read in the cover of this past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times)
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge exists_zeta zeta_im pt_cl)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm log_holo)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {p : Sph} {f : ℂ → ℂ} {e : PlaneRay} {q s t a b u : ℝ} {d : Side} {r : ℝ → ℝ}

/-- The past up to `u`, seen from `z`. -/
def past (z : ℂ) (γ : Ray) (u : ℝ) : Set ℂ := insert 0 ((fun t => N43_1Fin.pos hWin z γ t - z) '' Iic u)

theorem past_mono {u v : ℝ} (h : u ≤ v) : past z γ u ⊆ past z γ v := insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

theorem pos_plane (he : Fine e) (hR : Reads hWin z γ e q) {t : ℝ} (ht : t ≤ q) : N43_1Fin.pos hWin z γ t = e.η t + z := by
  rw [← hR.pos (k := 0) (θ := 0) he ht, N43_1Fin.ray_pos_eq hR.fine (hR.low (k := 0) (θ := 0) ht)]

theorem trace_eq (he : Fine e) (hR : Reads hWin z γ e q) (hu : u ≤ q) : e.trace u = past z γ u := by
  unfold past PlaneRay.trace
  congr 1
  refine image_congr fun t ht => ?_
  rw [pos_plane he hR (le_trans ht hu)]; ring

/-- The image of `f` lies in the exterior of the past up to `u`. -/
def Out (z : ℂ) (γ : Ray) (f : ℂ → ℂ) (u : ℝ) : Prop := ∀ y ∈ QH, pt (f y - z) ∈ unboundedComp (past z γ u)

theorem Out.anti {v : ℝ} (h : Out z γ f v) (huv : u ≤ v) : Out z γ f u := fun y hy =>
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (past_mono huv))) (h y hy)

/-- A chart: univalent, off the ray, and continuous up to an interval. -/
structure Cht (z : ℂ) (γ : Ray) (f : ℂ → ℂ) (s t : ℝ) : Prop where
  fine : N28_2Fin.Fine (around hWin z) γ
  diff : DifferentiableOn ℂ f QH
  inj : InjOn f QH
  off : ∀ y ∈ QH, f y ≠ z ∧ ∀ u ∈ Alive (around hWin z) γ, f y ≠ N43_1Fin.pos hWin z γ u
  cont : ContinuousOn f (QH ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)

theorem Cht.sub (h : Cht z γ f s t) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : Cht z γ f s' t' :=
  ⟨h.fine, h.diff, h.inj, h.off, h.cont.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo hs ht)))⟩

theorem Cht.lim (h : Cht z γ f s t) {x : ℝ} (hx : x ∈ Ioo s t) : Tendsto f (𝓝[QH] (x : ℂ)) (𝓝 (f x)) :=
  (h.cont x (Or.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)

theorem Cht.off_past (h : Cht z γ f s t) (hu : u ∈ Alive (around hWin z) γ) {y : ℂ} (hy : y ∈ QH) : f y - z ∉ past z γ u := by
  rintro (h1 | ⟨v, hv, h1⟩)
  · exact (h.off y hy).1 (sub_eq_zero.1 h1)
  · exact (h.off y hy).2 v (N28_2Fin.low_alive hu hv) (sub_left_injective h1).symm

/-- A rational live time after a given one. -/
theorem exists_rat (hf : N28_2Fin.Fine (around hWin z) γ) {u : ℝ} (hu : u ∈ Alive (around hWin z) γ) :
    ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ u < q := by
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (path_of_fine hf).op _ hu
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u < u + ε by linarith)
  exact ⟨q, h3 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), hq1⟩

/-- **The exterior at a time after the point.** -/
theorem exists_out (h : Cht z γ f s t) (hpl : Pl z γ) (hT : Tm z γ f d s t r) {x : ℝ} (hx : x ∈ Ioo s t) :
    ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ r x < q ∧ Out z γ f q := by
  -- a later point
  obtain ⟨x₁, hx₁, hlt⟩ : ∃ y ∈ Ioo s t, r x < r y := by
    obtain ⟨y1, a1, a2⟩ := exists_between hx.1
    obtain ⟨y2, b1, b2⟩ := exists_between hx.2
    cases d
    · exact ⟨y2, ⟨hx.1.trans b1, b2⟩, hT.dir _ hx _ ⟨hx.1.trans b1, b2⟩ b1⟩
    · exact ⟨y1, ⟨a1, a2.trans hx.2⟩, hT.dir _ hx _ ⟨a1, a2.trans hx.2⟩ a2⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqa : (q : ℝ) ∈ Alive (around hWin z) γ := N28_2Fin.low_alive (hT.mem _ hx₁) hq2.le
  refine ⟨q, hqa, hq1, ?_⟩
  obtain ⟨q', hq', hq''⟩ := exists_rat h.fine (hT.mem _ hx₁)
  obtain ⟨e, he, hR⟩ := hpl q' hq'
  have hg := he.gen
  have hle : ∀ v ≤ r x₁, v ≤ (q' : ℝ) := fun v hv => hv.trans hq''.le
  rw [show Out z γ f q ↔ ∀ y ∈ QH, pt (f y - z) ∈ e.domain q by unfold Out PlaneRay.domain; rw [trace_eq he hR (hle _ hq2.le)]]
  obtain ⟨v, hvI, hvn⟩ := exists_new hg (s := (q : ℝ)) le_rfl hq2
  obtain ⟨y, hy, hyv⟩ : ∃ y ∈ Ioo s t, r y = v := by
    have hsub : uIcc x x₁ ⊆ Ioo s t := ordConnected_Ioo.uIcc_subset hx hx₁
    obtain ⟨y, hy, h1⟩ := intermediate_value_uIcc (hT.cont.mono hsub) (show v ∈ uIcc (r x) (r x₁) from by
      rw [uIcc_of_le hlt.le]; exact ⟨hq1.le.trans hvI.1, hvI.2⟩)
    exact ⟨y, hsub hy, h1⟩
  have hO : IsOpen (pt '' e.trace q)ᶜ := (N28_1Fin.isClosed_pt_trace hg q).isOpen_compl
  have hmem : pt (e.η v) ∈ (pt '' e.trace q)ᶜ := by
    rintro ⟨w, hw, he'⟩
    exact hvn (OnePoint.coe_injective he' ▸ hw)
  set V := connectedComponentIn (pt '' e.trace q)ᶜ (pt (e.η v)) with hV
  have hVo : IsOpen V := hO.connectedComponentIn
  have hVn : V ∈ 𝓝 (pt (e.η v)) := hVo.mem_nhds (mem_connectedComponentIn hmem)
  obtain ⟨y', hyV, hyd⟩ := mem_closure_iff_nhds.1 (later_closure hg hvI.1) V hVn
  have hVd : V = e.domain q := (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyd).symm
  have hlim : Tendsto (fun w => pt (f w - z)) (𝓝[QH] (y : ℂ)) (𝓝 (pt (e.η v))) := by
    have h1 := (h.lim hy).sub_const z
    rw [hT.val y hy, hyv, pos_plane he hR (hle _ hvI.2), add_sub_cancel_right] at h1
    exact (OnePoint.continuous_coe.tendsto _).comp h1
  have : (𝓝[QH] (y : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨w, hw1, hw2⟩ := ((hlim.eventually hVn).and self_mem_nhdsWithin).exists
  -- all of the image lies in one component
  have hpre : IsPreconnected ((fun w => pt (f w - z)) '' QH) := N29_7Fin.convex_H.isPreconnected.image _
    (OnePoint.continuous_coe.comp_continuousOn (h.diff.continuousOn.sub continuousOn_const))
  have hsub : (fun w => pt (f w - z)) '' QH ⊆ (pt '' e.trace q)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he'⟩
    rw [trace_eq he hR (hle _ hq2.le)] at hw'
    exact h.off_past hqa hw (OnePoint.coe_injective he' ▸ hw')
  intro w' hw'
  have h1 := hpre.subset_connectedComponentIn (mem_image_of_mem _ hw2) hsub
  have h2 : pt (f w - z) ∈ e.domain q := by rw [← hVd]; exact hw1
  have h3 : connectedComponentIn (pt '' e.trace q)ᶜ (pt (f w - z)) = e.domain q := (connectedComponentIn_eq h2).symm
  rw [← h3]
  exact h1 (mem_image_of_mem _ hw')

/-- **The chart read in the cover of a past.** (`N43_3Fin.Rst.exists_frm` for a chart which is not normalized at `∞`.) -/
theorem frm_of (h : Cht z γ f a b) (he : Fine e) (hR : Reads hWin z γ e q) (hx : Out z γ f q)
    (hv : ∀ t ∈ Ioo a b, f t - z ∈ e.trace q) : ∃ gL ζ Z, Frm f z e q a b gL ζ Z := by
  have hx : ∀ y ∈ QH, pt (f y - z) ∈ unboundedComp (e.trace q) := by rw [trace_eq he hR le_rfl]; exact hx
  have h0 : ∀ y ∈ QH, f y - z ≠ 0 := fun y hy => sub_ne_zero.2 (h.off y hy).1
  have hd : DifferentiableOn ℂ (fun y => f y - z) QH := h.diff.sub_const z
  obtain ⟨gL, hg, hge⟩ := N29_5Fin.exists_log_convex N29_7Fin.convex_H H_open N29_7Fin.H_nonempty hd.continuousOn h0
  have hgi : InjOn gL QH := fun u hu v hv h' => h.inj hu hv (by
    have h1 := hge u hu; rw [h', hge v hv] at h1; exact (sub_left_injective h1).symm)
  obtain ⟨ζ, zd, zm, zi, hz⟩ := exists_zeta he.gen q (log_holo hg hd hge) hgi fun y hy => by
    rw [hge y hy]; exact hx y hy
  have hlim : ∀ x ∈ Ioo a b, Tendsto (fun y => f y - z) (𝓝[QH] (x : ℂ)) (𝓝 (f x - z)) := fun x hx => (h.lim hx).sub_const z
  obtain ⟨Z, hZ⟩ := exists_edge zd zm zi (a := a) (b := b) fun x hx =>
    zeta_im he.gen q zm hz inf_le_right (hv x hx) ((hlim x hx).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hge y hy).symm))
  refine ⟨gL, ζ, Z, log_holo hg hd hge, hge, zd, zm, zi, hz, hZ, fun t ht => ?_⟩
  have hnb : (𝓝[QH] (t : ℂ)).NeBot := nhds_H_neBot (y := (t : ℂ)) (by simp)
  have h1 : Tendsto (fun y => e.inv q (pt (cexp (I * ζ y)))) (𝓝[QH] (t : ℂ)) (𝓝 (e.inv q (pt (cexp (I * (Z t : ℂ)))))) := by
    have h2 := ((gen_disk he.gen q).1.2 (pt (cexp (I * (Z t : ℂ)))) (pt_cl (exp_mem_cl (by simp)))).tendsto
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).comp
        ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp (hZ.lim t ht))
    · filter_upwards [self_mem_nhdsWithin] with y hy using subset_closure ⟨_, exp_mem_D (zm hy), rfl⟩
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((OnePoint.continuous_coe.tendsto _).comp (hlim t ht)))
  filter_upwards [self_mem_nhdsWithin] with y hy
  show pt (f y - z) = _
  rw [inv_exp he.gen (vis_of_pos he.gen q (zm hy)), hz y hy, hge y hy]

end IGBlueprint.Lib.N78_Mvr
