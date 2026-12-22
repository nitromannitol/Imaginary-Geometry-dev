import IGBlueprint.Lib.N45_1FinFlow
import IGBlueprint.Lib.N45_1FinDom
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N34_1
import IGBlueprint.Lib.ArcSeparated

/-! # Node 45.1: the separator of an open end

If the regions are unbounded, each chart has exactly one access to infinity: the complement of the region without the point at infinity
is connected. The flow takes this access to the access of the earlier chart, and it never meets the driver. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

/-- Locally bounded variation from the backward arcs (node 34.1). -/
theorem lbv_of_arcs {w v : ℝ → ℝ} (hs : separatorODE univ w v) {T : Set ℝ} (hT : Dense T)
    (hl : ∀ u, ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ N ∈ 𝓝 u, ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → backwardArc w v s t e) : LocallyBoundedVariationOn v univ :=
  Lib.n34_1_of_flow univ w v ordConnected_univ hs T (subset_univ _) (fun x _ => hT x) (fun u _ => hl u)
    fun s t hst hw e h => Lib.backwardArc_flow w v s t hst hw e h

/-- **One access to infinity.** -/
theorem one_access {d : InwardLift} (hd : d.valid) (hc : d.clock) (ho : d.openEnd) (s : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ accesses (d.f s) pole = {pt ζ} := by
  have h := chart hc s
  have hsub : (accesses (d.f s) pole).Subsingleton := by
    have hF : IsClosed (spast d (d.phys s)) := (spast_compact hd _).isClosed
    have hcon : IsConnected (spast d (d.phys s) \ {pole}) := by
      have : spast d (d.phys s) \ {pole} = pt '' (d.X '' Iic (d.phys s)) := by
        rw [spast, insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self]
        rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty _ hz
      rw [this]
      exact ((isConnected_Iic.image _ hd.1.continuousOn).image _ OnePoint.continuous_coe.continuousOn)
    have hle := SectorSeparation.accesses_le hF (dom_comp hd _) h.ext pole
      (by rw [N20_2.componentsOf_eq_singleton hcon]; exact finite_singleton _)
    rw [N20_2.componentsOf_eq_singleton hcon, encard_singleton] at hle
    exact Set.encard_le_one_iff_subsingleton.1 hle
  obtain ⟨ζ, hζ, h1⟩ : ∃ ζ ∈ closure D, d.f s (pt ζ) = pole := by
    have hK : IsCompact ((fun z => d.f s (pt z)) '' closure D) := by
      refine IsCompact.image_of_continuousOn ?_ h.cont_pt
      rw [N74_1Full.closure_D]; exact isCompact_closedBall _ _
    have h2 : onSphere (win (d.regionAt s)) ⊆ (fun z => d.f s (pt z)) '' closure D := fun x hx => by
      obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := h.norm.1.2.2.1.surjOn hx
      exact ⟨z, subset_closure hz, h3⟩
    have h3 : pole ∈ closure (onSphere (win (d.regionAt s))) := by
      by_contra hn
      apply ho s
      have h4 : (closure (onSphere (win (d.regionAt s))))ᶜ ∈ 𝓝 pole := isClosed_closure.isOpen_compl.mem_nhds hn
      have h5 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
        rw [SphereRiemann.cobounded_eq_coclosedCompact]
        exact OnePoint.tendsto_coe_infty
      have h6 : (d.regionAt s)ᶜ ∈ Bornology.cobounded ℂ := by
        filter_upwards [h5 h4] with z hz hz'
        exact hz (subset_closure (mem_image_of_mem pt ((points_region hd s).symm ▸ hz')))
      exact Bornology.isCobounded_compl_iff.1 h6
    exact closure_minimal h2 hK.isClosed h3
  have h2 : ‖ζ‖ = 1 := le_antisymm (mem_cl_D.1 hζ) (not_lt.1 fun h2 => h.fin_D (mem_ball_zero_iff.2 h2) h1)
  exact ⟨ζ, h2, hsub.eq_singleton_of_mem ⟨mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h2), h1⟩⟩

/-- **The separator of an open end.** -/
theorem openStep : OpenStep := by
  intro d w hd hw ho
  have hc := hw.1
  have hp := drives_pre hw
  have hft : fullTurn = 2 * π := rfl
  have hex : ∀ s, ∃ v, v ∈ Ioo (w s - 2 * π) (w s) ∧ accesses (d.f s) pole = {cpt v} := fun s => by
    obtain ⟨ζ, h1, h2⟩ := one_access hd hc ho s
    have h3 : ζ ≠ cis (w s - 2 * π) := by
      have h4 : cis (w s - 2 * π) = cis (w s) := by
        have := cis_turn (w s) (-1)
        rwa [show w s + fullTurn * ((-1 : ℤ) : ℝ) = w s - 2 * π by rw [hft]; push_cast; ring] at this
      rintro rfl
      have h5 : pt (cis (w s - 2 * π)) ∈ accesses (d.f s) pole := by rw [h2]; rfl
      have h6 := h5.2
      rw [h4] at h6
      exact OnePoint.coe_ne_infty _ ((hp.tip s).symm.trans h6)
    obtain ⟨v, h4, h5⟩ := exists_window h1 h3
    rw [sub_add_cancel] at h4
    exact ⟨v, h4, by rw [h2, cpt, h5]⟩
  choose v hv hacc using hex
  have huniq : ∀ s, ∀ z ∈ closure D, d.f s (pt z) = pole → z = cis (v s) := fun s z hz h => by
    have h1 : ‖z‖ = 1 := le_antisymm (mem_cl_D.1 hz) (not_lt.1 fun h2 => (chart hc s).fin_D (mem_ball_zero_iff.2 h2) h)
    have h2 : pt z ∈ accesses (d.f s) pole := ⟨mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h1), h⟩
    rw [hacc s] at h2
    exact OnePoint.coe_injective h2
  have hval : ∀ s, d.f s (pt (cis (v s))) = pole := fun s => by
    have h2 : cpt (v s) ∈ accesses (d.f s) pole := by rw [hacc s]; rfl
    exact h2.2
  have hflow : ∀ s (T : ℝ≥0), ∀ u ∈ Icc (0 : ℝ) T, coverStep (drv w s) u.toNNReal T (v (s + T)) = (v (s + u) : ℂ) := by
    intro s T
    have hA := hp.allGen s
    have h1 : ∀ u ∈ Icc (0 : ℝ) T, (coverStep (drv w s) u.toNNReal T (v (s + T))).im = 0 ∧
        cis (coverStep (drv w s) u.toNNReal T (v (s + T))).re = cis (v (s + u)) := fun u hu => by
      have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
      have h2 := coverStep_exp hA (u := u.toNNReal) (v := T) (z := (v (s + T) : ℂ)) (by simp)
      rw [shift_drv, Real.coe_toNNReal _ hu.1, cis_eq] at h2
      have h3 := hp.read (s + u) (T - u.toNNReal) (cis (v (s + T))) (mem_closure_D_cis _)
      rw [NNReal.coe_sub huT, Real.coe_toNNReal _ hu.1, show s + u + ((T : ℝ) - u) = s + T by ring, hval, ← h2] at h3
      have h4 := huniq (s + u) _ (exp_cl (coverStep_im hA (by simp))) h3.symm
      have h5 : (coverStep (drv w s) u.toNNReal T (v (s + T))).im = 0 := by
        have := congrArg norm h4
        rw [Complex.norm_exp, norm_cis, Real.exp_eq_one_iff] at this
        simpa using this
      refine ⟨h5, ?_⟩
      rw [← h4, ← cis_eq]
      congr 2
      exact Complex.ext (by simp) (by simpa using h5.symm)
    have hg : ContinuousOn (fun u : ℝ => w (s + u) - (coverStep (drv w s) u.toNNReal T (v (s + T))).re) (Icc 0 T) :=
      (hp.cont.comp (by fun_prop)).continuousOn.sub (continuousOn_backre hA T _ le_rfl)
    have hT : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.coe_nonneg, le_rfl⟩
    have hgT : w (s + T) - (coverStep (drv w s) (T : ℝ).toNNReal T (v (s + T))).re ∈ Ioo 0 (2 * π) := by
      have h2 : coverStep (drv w s) (T : ℝ).toNNReal T (v (s + T)) = (v (s + T) : ℂ) := by
        rw [Real.toNNReal_coe]
        refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
        obtain ⟨δ, hδ, h3⟩ := coverStep_near hA T hε
        rw [zero_add]; exact h3 T T le_rfl le_rfl (by simpa using hδ) _ (by simp)
      rw [h2, Complex.ofReal_re]
      constructor <;> linarith [(hv (s + T)).1, (hv (s + T)).2]
    have hne : ∀ u ∈ Icc (0 : ℝ) T, ∀ k : ℤ, w (s + u) - (coverStep (drv w s) u.toNNReal T (v (s + T))).re ≠ fullTurn * k := by
      intro u hu k hk
      have h2 := (h1 u hu).2
      have h3 := cis_turn (coverStep (drv w s) u.toNNReal T (v (s + T))).re k
      rw [← hk, add_sub_cancel, h2] at h3
      have h4 := (hp.tip (s + u)).symm.trans (congrArg (fun z => d.f (s + u) (pt z)) h3)
      exact OnePoint.coe_ne_infty _ (h4.trans (hval _))
    have hin : ∀ u ∈ Icc (0 : ℝ) T, w (s + u) - (coverStep (drv w s) u.toNNReal T (v (s + T))).re ∈ Ioo 0 (2 * π) := by
      intro u hu
      have hsub : Icc u T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hu.1 le_rfl
      constructor
      · by_contra hn
        obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hu.2 (hg.mono hsub) ⟨not_lt.1 hn, hgT.1.le⟩
        exact hne x (hsub hx) 0 (by simpa using hx')
      · by_contra hn
        obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hu.2 (hg.mono hsub) ⟨hgT.2.le, not_lt.1 hn⟩
        exact hne x (hsub hx) 1 (by simpa [hft] using hx')
    intro u hu
    have h3 : (coverStep (drv w s) u.toNNReal T (v (s + T))).re = v (s + u) :=
      window_inj (a := w (s + u) - 2 * π) ⟨by linarith [(hin u hu).2], by linarith [(hin u hu).1]⟩
        ⟨(hv (s + u)).1, by linarith [(hv (s + u)).2]⟩ (h1 u hu).2
    exact Complex.ext (by simpa using h3) (by simpa using (h1 u hu).1)
  have hder : ∀ r, HasDerivAt v (-Real.cot ((w r - v r) / 2)) r := fun r =>
    flow_deriv (hp.allGen (r - 1)) (T := 2) (hflow (r - 1) 2) (fun u _ => ⟨by linarith [(hv (r - 1 + u)).2],
      by linarith [(hv (r - 1 + u)).1]⟩) ⟨by linarith, by push_cast; linarith⟩
  have hode : separatorODE univ w v := ⟨hp.cont.continuousOn, fun r _ => (hder r).continuousAt.continuousWithinAt,
    fun r _ => ⟨⟨by linarith [(hv r).2], by rw [hft]; linarith [(hv r).1]⟩, fun _ => (hder r).hasDerivWithinAt⟩⟩
  refine ⟨v, hode, lbv_of_arcs hode dense_univ fun u e he => ?_, Or.inl ⟨ho, fun s => ⟨hacc s, ?_⟩⟩⟩
  · exfalso
    cases e
    · have h1 : w u - v u = 0 := he
      linarith [(hv u).2]
    · have h1 : w u - v u = 2 * π := he
      linarith [(hv u).1]
  · rw [hft]; constructor <;> linarith [(hv s).1, (hv s).2]

end IGBlueprint.Lib.N45_1Fin
