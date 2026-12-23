import IGBlueprint.Lib.N34_5FinChDefs
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Node 34.5, step `RadStep`: the component of the origin

Before the time `b` the past is closed, connected and unbounded, so `Srv γ t` is an open simply connected domain, not the plane
(`srv_simply`). Along increasing times the domains decrease to the domain of the limit (`srv_left`), along decreasing times they
increase to it (`srv_right`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {γ : ℝ → ℂ} {b t : ℝ}

theorem Inc.closed (h : Inc γ b) (t : ℝ) : IsClosed (γ '' Iic t) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : ∀ᶠ s in atBot, ‖z‖ + 1 < ‖γ s‖ := (tendsto_norm_cobounded_atTop.comp h.bot).eventually (eventually_gt_atTop _)
  obtain ⟨s, hs⟩ := eventually_atBot.1 h1
  have h2 : γ '' Iic t ⊆ γ '' Iic s ∪ γ '' Icc s t := by
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r s with h3 | h3
    · exact Or.inl ⟨r, h3, rfl⟩
    · exact Or.inr ⟨r, ⟨h3, hr⟩, rfl⟩
  have h3 := closure_mono h2 hz
  rw [closure_union, (isCompact_Icc.image h.cont).isClosed.closure_eq] at h3
  rcases h3 with h3 | h3
  · have h4 : γ '' Iic s ⊆ {w | ‖z‖ + 1 ≤ ‖w‖} := by rintro _ ⟨r, hr, rfl⟩; exact (hs r hr).le
    have h5 : ‖z‖ + 1 ≤ ‖z‖ := closure_minimal h4 (isClosed_le continuous_const continuous_norm) h3
    linarith
  · exact image_mono Icc_subset_Iic_self h3

theorem Inc.unbounded (h : Inc γ b) (t : ℝ) : ¬ Bornology.IsBounded (γ '' Iic t) := fun hb => by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have h1 : ∀ᶠ s in atBot, C < ‖γ s‖ := (tendsto_norm_cobounded_atTop.comp h.bot).eventually (eventually_gt_atTop _)
  obtain ⟨s, hs, hst⟩ := (h1.and (eventually_le_atBot t)).exists
  exact absurd (hC _ ⟨s, hst, rfl⟩) (not_le.2 hs)

theorem Inc.zero_off (h : Inc γ b) (ht : t < b) : (0 : ℂ) ∈ (γ '' Iic t)ᶜ := by
  rintro ⟨s, hs, h0⟩
  exact (lt_of_le_of_lt hs ht).ne ((h.zero s).1 h0)

theorem srv_open (h : Inc γ b) (t : ℝ) : IsOpen (Srv γ t) := (h.closed t).isOpen_compl.connectedComponentIn

theorem srv_conn (h : Inc γ b) (ht : t < b) : IsConnected (Srv γ t) := isConnected_connectedComponentIn_iff.2 (h.zero_off ht)

theorem srv_zero (h : Inc γ b) (ht : t < b) : (0 : ℂ) ∈ Srv γ t := mem_connectedComponentIn (h.zero_off ht)

theorem srv_off (γ : ℝ → ℂ) {s t : ℝ} (hs : s ≤ t) : γ s ∉ Srv γ t := fun h =>
  connectedComponentIn_subset _ _ h ⟨s, hs, rfl⟩

theorem srv_ne (γ : ℝ → ℂ) (t : ℝ) : Srv γ t ≠ univ := fun h => srv_off γ le_rfl (h ▸ mem_univ (γ t))

theorem srv_mono (γ : ℝ → ℂ) {s t : ℝ} (h : s ≤ t) : Srv γ t ⊆ Srv γ s :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h)))

/-- **The component of the origin is simply connected.** -/
theorem srv_simply (h : Inc γ b) (ht : t < b) : IsSimplyConnected (Srv γ t) := by
  have hKo := (h.closed t).isOpen_compl
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded (srv_open h t) (srv_conn h ht) fun a ha hb => ?_
  have hKW : γ '' Iic t ⊆ (Srv γ t)ᶜ := by rintro _ ⟨s, hs, rfl⟩; exact srv_off γ hs
  have hKc : IsPreconnected (γ '' Iic t) := isPreconnected_Iic.image _ h.cont.continuousOn
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ γ '' Iic t, y ∈ connectedComponentIn (Srv γ t)ᶜ a := by
    by_cases haK : a ∈ γ '' Iic t
    · exact ⟨a, haK, mem_connectedComponentIn ha⟩
    have haV : a ∈ connectedComponentIn (γ '' Iic t)ᶜ a := mem_connectedComponentIn haK
    have hVne : connectedComponentIn (γ '' Iic t)ᶜ a ≠ univ := fun e =>
      connectedComponentIn_subset _ _ (e ▸ mem_univ (γ t) : γ t ∈ connectedComponentIn (γ '' Iic t)ᶜ a) ⟨t, mem_Iic.2 le_rfl, rfl⟩
    have hdis : Disjoint (Srv γ t) (connectedComponentIn (γ '' Iic t)ᶜ a) := by
      refine disjoint_left.2 fun w hw hw' => ha ?_
      have e1 : Srv γ t = connectedComponentIn (γ '' Iic t)ᶜ w := connectedComponentIn_eq hw
      rw [e1, ← connectedComponentIn_eq hw']
      exact haV
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨⟨a, haV⟩, hVne⟩
    refine ⟨y, by_contra fun hyK => ?_, ?_⟩
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy) _
        (hKo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyK))
      rw [frontier, hKo.connectedComponentIn.interior_eq] at hy
      refine hy.2 ?_
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hyK
    · exact (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure haV)
        fun z hz hzW => disjoint_left.1 (hdis.closure_right (srv_open h t)) hzW hz) (frontier_subset_closure hy)
  refine h.unbounded t (hb.subset ?_)
  rw [connectedComponentIn_eq hy]
  exact hKc.subset_connectedComponentIn hyK hKW

/-- **Increasing times**: the domains decrease to the domain of the limit. -/
theorem srv_left (h : Inc γ b) (ht : t < b) {u : ℕ → ℝ} (hul : ∀ n, u n < t) (hut : Tendsto u atTop (𝓝 t)) :
    connectedComponentIn (interior (⋂ n, Srv γ (u n))) 0 = Srv γ t := by
  have h1 : Srv γ t ⊆ interior (⋂ n, Srv γ (u n)) :=
    interior_maximal (subset_iInter fun n => srv_mono γ (hul n).le) (srv_open h t)
  refine Subset.antisymm ?_ ((srv_conn h ht).isPreconnected.subset_connectedComponentIn (srv_zero h ht) h1)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (h1 (srv_zero h ht)))
    ((connectedComponentIn_subset _ _).trans ?_)
  rintro _ hz ⟨s, hs, rfl⟩
  rcases (mem_Iic.1 hs).eq_or_lt with rfl | hs
  · obtain ⟨n, hn⟩ := (((h.cont.tendsto s).comp hut).eventually (isOpen_interior.mem_nhds hz)).exists
    exact srv_off γ le_rfl (mem_iInter.1 (interior_subset hn) n)
  · obtain ⟨n, hn⟩ := (hut.eventually (lt_mem_nhds hs)).exists
    exact srv_off γ hn.le (mem_iInter.1 (interior_subset hz) n)

/-- **Decreasing times**: the domains increase to the domain of the limit. -/
theorem srv_right (h : Inc γ b) (ht : t < b) {u : ℕ → ℝ} (hul : ∀ n, t < u n) (hut : Tendsto u atTop (𝓝 t)) :
    ⋃ n, Srv γ (u n) = Srv γ t := by
  refine Subset.antisymm (iUnion_subset fun n => srv_mono γ (hul n).le) fun z hz => ?_
  obtain ⟨P, hP⟩ := ((srv_open h t).isConnected_iff_isPathConnected.1 (srv_conn h ht)).joinedIn 0 (srv_zero h ht) z hz
  have h1 : IsOpen (γ ⁻¹' (range P)ᶜ) := (isCompact_range P.continuous).isClosed.isOpen_compl.preimage h.cont
  have hPS : range P ⊆ Srv γ t := by rintro _ ⟨x, rfl⟩; exact hP x
  have h2 : γ ⁻¹' (range P)ᶜ ∈ 𝓝 t := h1.mem_nhds fun h3 => srv_off γ le_rfl (hPS h3)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨n, hn⟩ := (hut.eventually (gt_mem_nhds (show t < t + δ by linarith))).exists
  refine mem_iUnion.2 ⟨n, (isPreconnected_range P.continuous).subset_connectedComponentIn ⟨0, P.source⟩ ?_ ⟨1, P.target⟩⟩
  rintro _ hw ⟨s, hs, rfl⟩
  rcases le_total s t with h4 | h4
  · exact srv_off γ h4 (hPS hw)
  · refine h3 (mem_ball_iff_norm.2 ?_) hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [mem_Iic.1 hs]

end IGBlueprint.Lib.N34_5Fin
