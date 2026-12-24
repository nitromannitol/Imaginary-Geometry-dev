import IGBlueprint.Lib.N78_MseLev
import IGBlueprint.Lib.SphereTopology

/-!
# Node 78.1, the Markov step: a logarithm on an attached set

`attached_log`: on an open part `U` of the half-plane with connected complement on the sphere, `w - p` has a holomorphic logarithm for each `p ∉ U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- A continuous logarithm of `w - p` is holomorphic. -/
theorem log_analytic {K : Set ℂ} {p : ℂ} {l : ℂ → ℂ} (hl : ContinuousOn l K) (h : ∀ w ∈ K, Complex.exp (l w) = w - p) {w₀ : ℂ} (hw : K ∈ 𝓝 w₀) :
    AnalyticAt ℂ l w₀ := by
  set c : ℂ := w₀ - p with hc
  have hc0 : c ≠ 0 := by rw [hc, ← h w₀ (mem_of_mem_nhds hw)]; exact Complex.exp_ne_zero _
  set g : ℂ → ℂ := fun w => l w₀ + Complex.log ((w - p) / c) with hg
  have hs : (w₀ - p) / c ∈ Complex.slitPlane := by
    rw [← hc, div_self hc0]; exact Complex.one_mem_slitPlane
  have hga : AnalyticAt ℂ g w₀ := by
    refine analyticAt_const.add (AnalyticAt.clog ?_ hs)
    exact (analyticAt_id.sub analyticAt_const).div_const
  refine hga.congr ?_
  have hlc : ContinuousAt l w₀ := hl.continuousAt hw
  have hd0 : Tendsto (fun w => l w - g w) (𝓝 w₀) (𝓝 0) := by
    have h1 := hlc.tendsto.sub hga.continuousAt.tendsto
    have h2 : g w₀ = l w₀ := by
      show l w₀ + Complex.log ((w₀ - p) / c) = l w₀
      rw [← hc, div_self hc0, Complex.log_one, add_zero]
    rwa [h2, sub_self] at h1
  have hnear : ∀ᶠ w in 𝓝 w₀, ‖l w - g w‖ < 1 := (hd0.norm).eventually_lt_const (u := 1) (by rw [norm_zero]; exact one_pos)
  have hsn : ∀ᶠ w in 𝓝 w₀, (w - p) / c ∈ Complex.slitPlane := by
    have h1 : ContinuousAt (fun w : ℂ => (w - p) / c) w₀ := by fun_prop
    exact h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hnear, hsn, hw] with w h1 h2 h3
  have h4 : Complex.exp (l w - g w) = 1 := by
    show Complex.exp (l w - (l w₀ + Complex.log ((w - p) / c))) = 1
    rw [Complex.exp_sub, h w h3, Complex.exp_add, h w₀ (mem_of_mem_nhds hw), Complex.exp_log (Complex.slitPlane_ne_zero h2), ← hc,
      mul_div_cancel₀ _ hc0, div_self]
    exact fun h5 => Complex.slitPlane_ne_zero h2 (by rw [h5, zero_div])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  have h5 : n = 0 := by
    by_contra hne
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h7 : ‖l w - g w‖ = |(n : ℝ)| * (2 * π) := by
      rw [hn]
      simp [abs_of_pos Real.pi_pos]
    rw [h7] at h1
    nlinarith [Real.pi_gt_three]
  rw [h5, Int.cast_zero, zero_mul] at hn
  exact (sub_eq_zero.1 hn).symm

/-- The components of an attached set are simply connected. -/
theorem comp_simply {U : Set ℂ} (ho : IsOpen U) (ha : Att U) {z : ℂ} (hz : z ∈ U) :
    IsOpen (connectedComponentIn U z) ∧ IsSimplyConnected (connectedComponentIn U z) := by
  have hF : IsClosed ((pt '' U)ᶜ) := (OnePoint.isOpenEmbedding_coe.isOpenMap U ho).isClosed_compl
  have hp : pole ∈ (pt '' U)ᶜ := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have e : connectedComponentIn (((pt '' U)ᶜ)ᶜ) (pt z) = pt '' connectedComponentIn U z := by
    rw [compl_compl]
    refine Subset.antisymm ?_ ?_
    · have hsub : connectedComponentIn (pt '' U) (pt z) ⊆ range pt := (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      have h1 : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' U) (pt z)) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hsub
      have h2 : pt ⁻¹' connectedComponentIn (pt '' U) (pt z) ⊆ connectedComponentIn U z := by
        refine h1.subset_connectedComponentIn (mem_connectedComponentIn ⟨z, hz, rfl⟩) fun w hw => ?_
        obtain ⟨v, hv, e⟩ := connectedComponentIn_subset _ _ hw
        rwa [← OnePoint.coe_injective e]
      rintro s hs
      obtain ⟨w, rfl⟩ := hsub hs
      exact ⟨w, h2 hs, rfl⟩
    · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
  have h := IGBlueprint.Lib.SphereTopology.isSimplyConnected_preimage_pt (U := pt '' connectedComponentIn U z) hF ha hp ⟨pt z, by rw [compl_compl]; exact ⟨z, hz, rfl⟩, e.symm⟩
  have e2 : pt ⁻¹' (pt '' connectedComponentIn U z) = connectedComponentIn U z := preimage_image_eq _ OnePoint.coe_injective
  rw [e2] at h
  exact ⟨h.1, h.2.2⟩

/-- A continuous logarithm on a simply connected open set. -/
theorem log_on {C : Set ℂ} (ho : IsOpen C) (hs : IsSimplyConnected C) {p : ℂ} (hp : p ∉ C) :
    ∃ l : ℂ → ℂ, ContinuousOn l C ∧ ∀ w ∈ C, Complex.exp (l w) = w - p := by
  classical
  have : SimplyConnectedSpace C := hs
  have : LocallyPathConnectedSpace C := ho.locallyPathConnectedSpace
  have h0 : ∀ a : C, (a : ℂ) - p ≠ 0 := fun a h => hp (by rw [← sub_eq_zero.1 h]; exact a.2)
  obtain ⟨a₀⟩ : Nonempty C := inferInstance
  let g : C(C, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨a - p, h0 a⟩, (continuous_subtype_val.sub continuous_const).subtype_mk h0⟩
  have he : (⟨_, (Complex.log (a₀ - p)).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = g a₀ := Subtype.ext (Complex.exp_log (h0 a₀))
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ (Complex.log (a₀ - p)) he
  refine ⟨fun w => if h : w ∈ C then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : C.domRestrict (fun w => if h : w ∈ C then F ⟨w, h⟩ else 0) = F := funext fun a => by simp [domRestrict]
    rw [e]; exact F.continuous
  · show Complex.exp (if h : w ∈ C then F ⟨w, h⟩ else 0) = _
    rw [dite_eq_left hw]
    exact congrArg Subtype.val (congrFun hF ⟨w, hw⟩)

/-- **A logarithm on an attached set.** -/
theorem attached_log {U : Set ℂ} (ho : IsOpen U) (ha : Att U) {p : ℂ} (hp : p ∉ U) :
    ∃ l : ℂ → ℂ, (∀ w ∈ U, AnalyticAt ℂ l w) ∧ ∀ w ∈ U, Complex.exp (l w) = w - p := by
  have h : ∀ C : Set ℂ, ∃ l : ℂ → ℂ, (IsOpen C ∧ IsSimplyConnected C ∧ p ∉ C) → ContinuousOn l C ∧ ∀ w ∈ C, Complex.exp (l w) = w - p := fun C => by
    by_cases hC : IsOpen C ∧ IsSimplyConnected C ∧ p ∉ C
    · obtain ⟨l, h1⟩ := log_on hC.1 hC.2.1 hC.2.2
      exact ⟨l, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose l hl using h
  have good : ∀ z ∈ U, IsOpen (connectedComponentIn U z) ∧ ContinuousOn (l (connectedComponentIn U z)) (connectedComponentIn U z) ∧
      ∀ w ∈ connectedComponentIn U z, Complex.exp (l (connectedComponentIn U z) w) = w - p := fun z hz => by
    obtain ⟨h1, h2⟩ := comp_simply ho ha hz
    exact ⟨h1, hl _ ⟨h1, h2, fun h => hp (connectedComponentIn_subset _ _ h)⟩⟩
  refine ⟨fun w => l (connectedComponentIn U w) w, fun w hw => ?_, fun w hw => (good w hw).2.2 w (mem_connectedComponentIn hw)⟩
  obtain ⟨g1, g2, g3⟩ := good w hw
  have hn : connectedComponentIn U w ∈ 𝓝 w := g1.mem_nhds (mem_connectedComponentIn hw)
  refine (log_analytic g2 g3 hn).congr ?_
  filter_upwards [hn] with v hv
  rw [connectedComponentIn_eq hv]

end IGBlueprint.Lib.N78_Mse
