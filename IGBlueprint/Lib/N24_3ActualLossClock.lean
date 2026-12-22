import IGBlueprint.Lib.N24_3ActualBankLimit
import IGBlueprint.Lib.N24_3SwallowedLimit
import IGBlueprint.Lib.N24_4Loss

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- The nonzero physical point is in the exterior at every earlier
time than its loss, and at no later time. Only geometric history
through the known compact cutoff is required. -/
theorem actual_loss_interval {e : PlaneRay} {T : ℝ}
    (he : e.geometricTo T) {w : ℂ} (hw : w≠0) (hout : w∉e.exterior T) :
    e.loss w≤T ∧ (∀ s< e.loss w,w∈e.exterior s) ∧ (∀ s>e.loss w,w∉e.exterior s) := by
  have hne : {s : ℝ|w∈e.exterior s}.Nonempty := N22_1.starts_exterior_of_tendsto he.1 hw
  have hb := N24_4.before_loss hout
  refine ⟨csSup_le hne (fun u hu=>le_of_not_gt fun h=>hout (unboundedComp_anti (trace_mono e h.le) hu)),?_,?_⟩
  · intro s hs
    obtain ⟨u,hu,hsu⟩ := exists_lt_of_lt_csSup hne hs
    exact unboundedComp_anti (trace_mono e hsu.le) hu
  · intro s hs hm
    exact hs.not_ge (le_csSup hb hm)

/-- The normalized kernel convergence of actual compact prefixes
ensures that a surviving point at an interior time survives a
whole right neighborhood, until the prescribed cutoff. -/
theorem exterior_survives_right {e : PlaneRay} {T t : ℝ}
    (he : e.geometricTo T) (ht : t<T) {w : ℂ} (hw : w≠0)
    (hmem : w∈e.exterior t) : ∃ u>t,u≤T ∧ w∈e.exterior u := by
  let u (n : ℕ) := t+(T-t)/((n:ℝ)+1)
  have hu (n : ℕ) : t< u n := by
    have hn : 0<(n:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
    have := div_pos (sub_pos.2 ht) hn
    dsimp only [u]
    linarith
  have huT (n : ℕ) : u n≤T := by
    dsimp [u]
    have h := div_le_self (sub_nonneg.2 ht.le) (show 1≤(n:ℝ)+1 by have := Nat.cast_nonneg (α:=ℝ) n; linarith)
    linarith
  have hlim : Tendsto u atTop (𝓝 t) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (T-t)).comp (tendsto_add_atTop_nat 1)
    simpa [u,Nat.cast_add,Nat.cast_one,add_zero] using tendsto_const_nhds.add h
  have hConv := trace_HConv_of_continuous_cut he.2.2.1 ht.le huT hlim
  have hW : w⁻¹∈recipDom (e.trace t) := by
    unfold recipDom
    change invert (pt w⁻¹)∈unboundedComp (e.trace t)
    rw [invert_pt_of_ne (inv_ne_zero hw),inv_inv]
    exact hmem
  obtain ⟨V,hV,hsub⟩ := eventually_nhds_subset_recipDom ((he.2.2.2 t ht.le).2.1).1
    (zero_mem_trace e t) (compact_trace_of_continuous_prefix he.1 he.2.2.1 ht.le) hConv hW
  obtain ⟨n,hn⟩ := hsub.exists
  have h := hn (mem_of_mem_nhds hV)
  change invert (pt w⁻¹)∈unboundedComp (e.trace (u n)) at h
  rw [invert_pt_of_ne (inv_ne_zero hw),inv_inv] at h
  exact ⟨u n,hu n,huT n,h⟩

/-- At a genuine loss time the point is absent from the exterior. -/
theorem absent_at_actual_loss {e : PlaneRay} {T : ℝ} (he : e.geometricTo T)
    {w : ℂ} (hw : w≠0) (hout : w∉e.exterior T) : w∉e.exterior (e.loss w) := by
  obtain ⟨hL,-,hafter⟩ := actual_loss_interval he hw hout
  rcases hL.eq_or_lt with h|h
  · rwa [h]
  · intro hmem
    obtain ⟨u,hu,huT,hmem'⟩ := exterior_survives_right he h hw hmem
    exact hafter u hu hmem'

/-- A homeomorphic physical chart and its strict capacity clock
carry the true exterior-membership time set and hence the loss
capacity, both restricted only by a known disconnection cutoff. -/
theorem actual_loss_clock {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {w : ℂ} (hw : w≠0) (hout : w∉e.exterior T) :
    y.loss (W w)=σ (e.loss w) ∧ W w∉y.exterior (σ T) := by
  have hWw : W w≠0 := fun h=>hw (W.injective (h.trans hW0.symm))
  have hmem (s : ℝ) (hs : s≤T) : W w∈y.exterior (σ s)↔w∈e.exterior s := by
    have h := unboundedComp_chart_image (K:=e.trace s) (W:=W) (f:=W) (fun _ _=>rfl)
    rw [htrace s hs] at h
    change W.onePointCongr (pt w)∈unboundedComp (y.trace (σ s))↔pt w∈unboundedComp (e.trace s)
    rw [←h]
    exact W.onePointCongr.injective.mem_set_image
  have hyout := mt (hmem T le_rfl).1 hout
  obtain ⟨hL,hbefore,hafter⟩ := actual_loss_interval he hw hout
  obtain ⟨hL',hbefore',hafter'⟩ := actual_loss_interval hy hWw hyout
  have hEq : y.loss (W w)=σ (e.loss w) := by
    apply le_antisymm
    · by_contra hn
      let v := (y.loss (W w)+σ (e.loss w))/2
      have hv : σ (e.loss w)< v := by dsimp [v];linarith
      have hv' : v< y.loss (W w) := by dsimp [v];linarith
      have hvT : σ.symm v≤T := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone (hv'.le.trans hL')
      have hw' := (hmem (σ.symm v) hvT).1 (by rw [σ.apply_symm_apply];exact hbefore' _ hv')
      exact hafter _ (by rw [←σ.symm_apply_apply (e.loss w)];exact σ.symm.strictMono hv) hw'
    · by_contra hn
      let v := (σ (e.loss w)+y.loss (W w))/2
      have hv : y.loss (W w)< v := by dsimp [v];linarith
      have hv' : v<σ (e.loss w) := by dsimp [v];linarith
      have hs : σ.symm v< e.loss w := by rw [←σ.symm_apply_apply (e.loss w)];exact σ.symm.strictMono hv'
      have hw' := (hmem (σ.symm v) (hs.le.trans hL)).2 (hbefore _ hs)
      rw [σ.apply_symm_apply] at hw'
      exact hafter' _ hv hw'
  exact ⟨hEq,hyout⟩

end IGBlueprint.Lib.N24_3
