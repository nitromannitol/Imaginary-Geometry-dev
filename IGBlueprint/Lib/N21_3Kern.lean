import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.KernelTheorem

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexOrder

/-! # Node 21.3: continuity of the exterior chart in the hull

For hulls `K ∋ 0` with normalized exterior maps (`reciprocalDisk K t f`), the reciprocal chart
`recipChart f` maps `𝔻` onto `recipDom K = {w | invert (pt w) ∈ unboundedComp K}`
(`image_recipChart`). If `K k → K₀` in the two-sided Hausdorff sense (`HConv`) with `K₀`
compact, then `recipDom (K k)` converges to `recipDom K₀` in the sense of Carathéodory's kernel
with respect to `0` (`kernelConvergesTo_recipDom`): a compact connected set through `0` in the
limit domain is eventually inside every `recipDom (K k)`, and a boundary point `w` of the limit
domain has `w⁻¹ ∈ K₀`, so a segment from a nearby point of the domain to a nearby point of
`(K k)⁻¹` crosses the boundary of `recipDom (K k)` near `w`. Leo's
`caratheodory_kernel_theorem` then gives locally uniform convergence of the reciprocal charts on
`𝔻` (`tendstoLocallyUniformlyOn_recipChart`). No condition on the complement of the hulls is
needed. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib.SphereTopology

/-- Two-sided Hausdorff convergence of sets. -/
def HConv (K : ℕ → Set ℂ) (K₀ : Set ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop,
    (∀ z ∈ K k, ∃ y ∈ K₀, dist z y < ε) ∧ (∀ y ∈ K₀, ∃ z ∈ K k, dist z y < ε)

/-- The reciprocal domain of a hull. -/
def recipDom (K : Set ℂ) : Set ℂ := (fun w : ℂ => invert (pt w)) ⁻¹' unboundedComp K

theorem continuous_invPt : Continuous fun w : ℂ => invert (pt w) :=
  continuous_invert.comp OnePoint.continuous_coe

theorem unboundedComp_subset (K : Set ℂ) : unboundedComp K ⊆ (pt '' K)ᶜ :=
  connectedComponentIn_subset _ _

theorem pole_mem_unboundedComp (K : Set ℂ) : pole ∈ unboundedComp K :=
  mem_connectedComponentIn fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem zero_mem_recipDom (K : Set ℂ) : (0 : ℂ) ∈ recipDom K := by
  show invert (pt 0) ∈ unboundedComp K
  rw [invert_pt_zero]; exact pole_mem_unboundedComp K

theorem inv_notMem_recipDom {K : Set ℂ} {z : ℂ} (hz : z ∈ K) (hz0 : z ≠ 0) :
    z⁻¹ ∉ recipDom K := fun h => by
  have h' : invert (pt z⁻¹) ∈ unboundedComp K := h
  rw [invert_pt_of_ne (inv_ne_zero hz0), inv_inv] at h'
  exact unboundedComp_subset K h' ⟨z, hz, rfl⟩

theorem invert_pt_value_invert {y : Sph} (hy : y ≠ pt 0) :
    invert (pt (value (invert y))) = y := by
  induction h : invert y using OnePoint.rec with
  | infty =>
    exfalso; apply hy
    rw [← invert_invert y, h]; rfl
  | coe v =>
    show invert (pt (value (pt v))) = y
    rw [show value (pt v) = v from rfl, ← invert_invert y]
    exact congrArg invert h.symm

theorem recipChart_apply (f : SphereMap) (w : ℂ) :
    recipChart f w = value (invert (f (pt w))) := rfl

/-- **The image of the reciprocal chart.** -/
theorem image_recipChart {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) : recipChart f '' ball 0 1 = recipDom K := by
  have hbij := hf.1.1.2.2.1
  have hne : ∀ y ∈ unboundedComp K, y ≠ pt 0 := fun y hy h =>
    unboundedComp_subset K hy ⟨0, h0, h.symm⟩
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hy : f (pt w) ∈ unboundedComp K := hbij.mapsTo ⟨w, hw, rfl⟩
    show invert (pt (recipChart f w)) ∈ unboundedComp K
    rw [recipChart_apply, invert_pt_value_invert (hne _ hy)]
    exact hy
  · intro hv
    obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := hbij.surjOn hv
    refine ⟨w, hw, ?_⟩
    rw [recipChart_apply, hq, invert_invert]
    rfl

theorem isOpen_recipDom {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) :
    IsOpen (recipDom K) :=
  hf.1.1.2.1.1.preimage continuous_invPt

theorem isConnected_recipDom {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) : IsConnected (recipDom K) := by
  rw [← image_recipChart hf h0]
  exact (isConnected_ball one_pos).image _ (differentiableOn_recipChart hf h0).continuousOn

theorem recipDom_ne_univ {K : Set ℂ} {z : ℂ} (hz : z ∈ K) (hz0 : z ≠ 0) : recipDom K ≠ univ :=
  fun h => inv_notMem_recipDom hz hz0 (h ▸ mem_univ _)

/-- A connected set meeting `t` and its complement meets the frontier of `t`. -/
theorem inter_frontier_nonempty_of_isPreconnected {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) {a b : X} (ha : a ∈ s) (hat : a ∈ t) (hb : b ∈ s) (hbt : b ∉ t) :
    (s ∩ frontier t).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : s ⊆ interior t ∪ interior tᶜ := by
    intro x hx
    have hxf : x ∉ frontier t := fun h => (hne ▸ (⟨hx, h⟩ : x ∈ s ∩ frontier t) : x ∈ (∅ : Set X))
    rw [frontier, mem_diff, not_and_or, not_not] at hxf
    rcases hxf with h | h
    · right; rw [interior_compl]; exact h
    · left; exact h
  have ha' : a ∈ interior t := by
    rcases hsub ha with h | h
    · exact h
    · exact absurd hat (interior_subset h)
  have hb' : b ∈ interior tᶜ := by
    rcases hsub hb with h | h
    · exact absurd (interior_subset h) hbt
    · exact h
  obtain ⟨x, -, hx1, hx2⟩ := hs _ _ isOpen_interior isOpen_interior hsub ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  exact interior_subset hx2 (interior_subset hx1)

/-- A boundary point of the reciprocal domain is the reciprocal of a point of the hull. -/
theorem inv_mem_of_mem_frontier {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (hK : IsCompact K) {w : ℂ} (hw : w ∈ frontier (recipDom K)) : w ≠ 0 ∧ w⁻¹ ∈ K := by
  have hopen := isOpen_recipDom hf
  have hwD : w ∉ recipDom K := fun h => (hopen.frontier_eq ▸ hw).2 h
  have hw0 : w ≠ 0 := fun h => hwD (h ▸ zero_mem_recipDom K)
  refine ⟨hw0, ?_⟩
  by_contra hwK
  have hcl : IsClosed (pt '' K) := OnePoint.isClosed_image_coe.2 ⟨hK.isClosed, hK⟩
  have hO : IsOpen ((fun v : ℂ => invert (pt v)) ⁻¹' (pt '' K)ᶜ) :=
    hcl.isOpen_compl.preimage continuous_invPt
  have hwO : w ∈ (fun v : ℂ => invert (pt v)) ⁻¹' (pt '' K)ᶜ := by
    show invert (pt w) ∉ pt '' K
    rw [invert_pt_of_ne hw0]
    rintro ⟨z, hz, hzw⟩
    exact hwK (OnePoint.coe_injective hzw ▸ hz)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO w hwO
  obtain ⟨y, hyD, hyB⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hw) r hr
  have hconn : IsPreconnected ((fun v : ℂ => invert (pt v)) '' ball w r) :=
    (isPreconnected_ball).image _ continuous_invPt.continuousOn
  have hyB' : y ∈ ball w r := by rw [mem_ball, dist_comm]; exact hyB
  have hsub := hconn.subset_connectedComponentIn (mem_image_of_mem _ hyB')
    (image_subset_iff.2 hrO)
  rw [← connectedComponentIn_eq hyD] at hsub
  exact hwD (hsub (mem_image_of_mem _ (mem_ball_self hr)))

/-- Under Hausdorff convergence, a compact connected set through `0` inside the limit reciprocal
domain is eventually inside every reciprocal domain. -/
theorem eventually_subset_recipDom {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK₀ : IsCompact K₀)
    (hne₀ : K₀.Nonempty) (hH : HConv K K₀) {C : Set ℂ} (hC : IsCompact C) (hCc : IsPreconnected C)
    (hC0 : (0 : ℂ) ∈ C) (hCD : C ⊆ recipDom K₀) : ∀ᶠ k in atTop, C ⊆ recipDom (K k) := by
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall 0
  set R' := max R 0 + 2 with hR'
  have hR'pos : 0 < R' := by positivity
  set C' := C ∩ {v : ℂ | R'⁻¹ ≤ ‖v‖} with hC'
  have hC'c : IsCompact C' := hC.inter_right (isClosed_le continuous_const continuous_norm)
  have hC'0 : ∀ v ∈ C', v ≠ 0 := fun v hv h => by
    have := hv.2; simp only [mem_setOf_eq] at this; rw [h, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hR'pos))
  set g : ℂ → ℝ := fun v => infDist v⁻¹ K₀ with hg
  have hgc : ContinuousOn g C' := fun v hv =>
    ((continuous_infDist_pt K₀).continuousAt.comp (continuousAt_inv₀ (hC'0 v hv))).continuousWithinAt
  have hgpos : ∀ v ∈ C', 0 < g v := fun v hv => by
    have hvK : v⁻¹ ∉ K₀ := fun h => by
      have := inv_notMem_recipDom h (inv_ne_zero (hC'0 v hv))
      rw [inv_inv] at this; exact this (hCD hv.1)
    exact (hK₀.isClosed.notMem_iff_infDist_pos hne₀).1 hvK
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ v ∈ C', m ≤ g v := by
    rcases C'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun v hv => by rw [he] at hv; exact hv.elim⟩
    obtain ⟨v₀, hv₀, hmin⟩ := hC'c.exists_isMinOn hne hgc
    exact ⟨g v₀, hgpos v₀ hv₀, fun v hv => hmin hv⟩
  filter_upwards [hH (min m 1) (lt_min hm one_pos)] with k hk
  have hdisj : ∀ v ∈ C, v ≠ 0 → v⁻¹ ∉ K k := by
    intro v hv hv0 hvK
    obtain ⟨y, hy, hdy⟩ := hk.1 _ hvK
    have hyR : ‖y‖ ≤ max R 0 := by
      have := hR hy; rw [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hvnorm : ‖v⁻¹‖ < R' := by
      have h1 : ‖v⁻¹‖ ≤ ‖y‖ + dist v⁻¹ y := by
        have := norm_le_norm_add_norm_sub' v⁻¹ y
        rw [dist_eq_norm]; linarith
      have h2 : dist v⁻¹ y < 1 := hdy.trans_le (min_le_right _ _)
      rw [hR']; linarith
    have hvC' : v ∈ C' := by
      refine ⟨hv, ?_⟩
      show R'⁻¹ ≤ ‖v‖
      rw [norm_inv] at hvnorm
      have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
      exact (inv_le_comm₀ hR'pos hv').2 hvnorm.le
    have h1 : g v ≤ dist v⁻¹ y := infDist_le_dist_of_mem hy
    have h2 : dist v⁻¹ y < m := hdy.trans_le (min_le_left _ _)
    linarith [hmle v hvC']
  have himg : (fun v : ℂ => invert (pt v)) '' C ⊆ (pt '' K k)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, hzv⟩
    simp only at hzv
    by_cases hv0 : v = 0
    · rw [hv0, invert_pt_zero] at hzv; exact OnePoint.coe_ne_infty _ hzv
    · rw [invert_pt_of_ne hv0] at hzv
      exact hdisj v hv hv0 (OnePoint.coe_injective hzv ▸ hz)
  have hsub := (hCc.image _ continuous_invPt.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hC0) himg
  rw [show invert (pt 0) = pole from invert_pt_zero] at hsub
  exact fun v hv => hsub (mem_image_of_mem _ hv)

/-- Every point of the limit reciprocal domain has a neighbourhood eventually inside the
reciprocal domains. -/
theorem eventually_nhds_subset_recipDom {K : ℕ → Set ℂ} {K₀ : Set ℂ} {t₀ : ℝ} {F₀ : SphereMap}
    (hF₀ : reciprocalDisk K₀ t₀ F₀) (h00 : (0 : ℂ) ∈ K₀) (hK₀ : IsCompact K₀)
    (hH : HConv K K₀) {w : ℂ} (hw : w ∈ recipDom K₀) :
    ∃ U ∈ 𝓝 w, ∀ᶠ k in atTop, U ⊆ recipDom (K k) := by
  have hopen := isOpen_recipDom hF₀
  have hpc : IsPathConnected (recipDom K₀) :=
    (hopen.isConnected_iff_isPathConnected).1 (isConnected_recipDom hF₀ h00)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (zero_mem_recipDom K₀) _ hw
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hopen w hw
  have hcb : closedBall w (r / 2) ⊆ recipDom K₀ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrD
  refine ⟨closedBall w (r / 2), closedBall_mem_nhds w (half_pos hr), ?_⟩
  have hC : IsCompact (range γ ∪ closedBall w (r / 2)) :=
    (isCompact_range γ.continuous).union (isCompact_closedBall w _)
  have hCc : IsPreconnected (range γ ∪ closedBall w (r / 2)) :=
    (isPreconnected_range γ.continuous).union w ⟨1, γ.target⟩
      (mem_closedBall_self (half_pos hr).le) (convex_closedBall w _).isPreconnected
  have hC0 : (0 : ℂ) ∈ range γ ∪ closedBall w (r / 2) := Or.inl ⟨0, γ.source⟩
  have hCD : range γ ∪ closedBall w (r / 2) ⊆ recipDom K₀ :=
    union_subset (by rintro _ ⟨u, rfl⟩; exact hγ u) hcb
  filter_upwards [eventually_subset_recipDom hK₀ ⟨0, h00⟩ hH hC hCc hC0 hCD] with k hk
  exact subset_union_right.trans hk

/-- Boundary points of the limit domain are eventually near boundary points of the domains. -/
theorem eventually_exists_frontier {K : ℕ → Set ℂ} {K₀ : Set ℂ} {t₀ : ℝ} {F₀ : SphereMap}
    (hF₀ : reciprocalDisk K₀ t₀ F₀) (h00 : (0 : ℂ) ∈ K₀) (hK₀ : IsCompact K₀)
    (hH : HConv K K₀) {w : ℂ} (hw : w ∈ frontier (recipDom K₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ u ∈ frontier (recipDom (K k)), dist u w < ε := by
  obtain ⟨hw0, hwK⟩ := inv_mem_of_mem_frontier hF₀ hK₀ hw
  obtain ⟨y, hyD, hyw⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hw) (ε / 2)
    (half_pos hε)
  obtain ⟨U, hU, hUev⟩ := eventually_nhds_subset_recipDom hF₀ h00 hK₀ hH hyD
  have hinv : ContinuousAt (fun z : ℂ => z⁻¹) w⁻¹ := continuousAt_inv₀ (inv_ne_zero hw0)
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousAt_iff.1 hinv (ε / 2) (half_pos hε)
  have hδ' : 0 < min δ ‖w⁻¹‖ := lt_min hδ (norm_pos_iff.2 (inv_ne_zero hw0))
  filter_upwards [hUev, hH _ hδ'] with k hkU hk
  obtain ⟨z, hzK, hzw⟩ := hk.2 _ hwK
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [dist_zero_left] at hzw
    exact lt_irrefl _ (hzw.trans_le (min_le_right _ _))
  have hzinv : dist z⁻¹ w < ε / 2 := by
    have := hδw (hzw.trans_le (min_le_left _ _))
    rwa [inv_inv] at this
  have hyk : y ∈ recipDom (K k) := hkU (mem_of_mem_nhds hU)
  have hzk : z⁻¹ ∉ recipDom (K k) := inv_notMem_recipDom hzK hz0
  obtain ⟨u, hus, huf⟩ := inter_frontier_nonempty_of_isPreconnected
    (convex_segment y z⁻¹).isPreconnected (left_mem_segment ℝ y z⁻¹) hyk (right_mem_segment ℝ y z⁻¹) hzk
  have hball : segment ℝ y z⁻¹ ⊆ ball w (ε / 2) :=
    (convex_ball w _).segment_subset (by rw [mem_ball, dist_comm]; exact hyw)
      (by rw [mem_ball]; exact hzinv)
  exact ⟨u, huf, (hball hus).trans (half_lt_self hε)⟩

/-- A sequence of points from nonempty sets that eventually come near `w`. -/
theorem exists_seq_tendsto {F : ℕ → Set ℂ} (hne : ∀ k, (F k).Nonempty) {w : ℂ}
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∃ u ∈ F k, dist u w < ε) :
    ∃ u : ℕ → ℂ, (∀ k, u k ∈ F k) ∧ Tendsto u atTop (𝓝 w) := by
  have hex : ∀ k, ∃ u ∈ F k, dist w u < infDist w (F k) + 1 / ((k : ℝ) + 1) := fun k =>
    (infDist_lt_iff (hne k)).1 (lt_add_of_pos_right _ (by positivity))
  choose u hu hud using hex
  refine ⟨u, hu, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [h (ε / 2) (half_pos hε), eventually_ge_atTop N] with k hk hkN
  obtain ⟨v, hv, hvw⟩ := hk
  have h1 : infDist w (F k) ≤ dist w v := infDist_le_dist_of_mem hv
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkN 1)
  rw [dist_comm] at hvw
  have := hud k
  rw [dist_comm]
  linarith

/-- **Hausdorff convergence of hulls gives kernel convergence of the reciprocal domains.** -/
theorem kernelConvergesTo_recipDom {K : ℕ → Set ℂ} {K₀ : Set ℂ} {t₀ : ℝ} {F₀ : SphereMap}
    (hF₀ : reciprocalDisk K₀ t₀ F₀) (h00 : (0 : ℂ) ∈ K₀) (hK₀ : IsCompact K₀)
    (hnt : ∀ k, ∃ z ∈ K k, z ≠ 0) (hnt₀ : ∃ z ∈ K₀, z ≠ 0) (hH : HConv K K₀) :
    QuantumZipper.CA.Kernel.KernelConvergesTo (fun k => recipDom (K k)) (recipDom K₀) 0 := by
  obtain ⟨z₀, hz₀, hz₀0⟩ := hnt₀
  refine ⟨Or.inr ⟨isOpen_recipDom hF₀, isConnected_recipDom hF₀ h00,
    recipDom_ne_univ hz₀ hz₀0, zero_mem_recipDom K₀,
    fun w hw => eventually_nhds_subset_recipDom hF₀ h00 hK₀ hH hw⟩, fun w hw => ?_⟩
  have hne : ∀ k, (frontier (recipDom (K k))).Nonempty := fun k => by
    obtain ⟨z, hz, hz0⟩ := hnt k
    exact nonempty_frontier_iff.2 ⟨⟨0, zero_mem_recipDom _⟩, recipDom_ne_univ hz hz0⟩
  exact exists_seq_tendsto hne fun ε hε => eventually_exists_frontier hF₀ h00 hK₀ hH hw hε

theorem deriv_recipChart_pos {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) :
    0 < deriv (recipChart f) 0 := by
  rw [show deriv (recipChart f) 0 = _ from hf.2.2]
  exact Complex.zero_lt_real.2 (Real.exp_pos _)

/-- A normalized exterior map forces a point of the hull other than `0` (Liouville). -/
theorem exists_ne_zero_of_reciprocalDisk {K : Set ℂ} {t : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K t f) (h0 : (0 : ℂ) ∈ K) : ∃ z ∈ K, z ≠ 0 := by
  by_contra hall
  push Not at hall
  have hdom : recipDom K = univ := by
    refine eq_univ_of_forall fun w => ?_
    have himg : (fun v : ℂ => invert (pt v)) '' univ ⊆ (pt '' K)ᶜ := by
      rintro _ ⟨v, -, rfl⟩ ⟨z, hz, hzv⟩
      simp only at hzv
      rw [hall z hz] at hzv
      have := congrArg invert hzv
      rw [invert_invert, invert_pt_zero] at this
      exact OnePoint.coe_ne_infty _ this.symm
    have hsub := (isPreconnected_univ.image _ continuous_invPt.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_univ 0)) himg
    rw [show invert (pt 0) = pole from invert_pt_zero] at hsub
    exact hsub (mem_image_of_mem _ (mem_univ w))
  set g := recipChart f
  have hd := differentiableOn_recipChart hf h0
  have hi := injOn_recipChart hf h0
  have himg : g '' ball 0 1 = univ := (image_recipChart hf h0).trans hdom
  set ψ := Function.invFunOn g (ball 0 1)
  have hψ : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hψd : Differentiable ℂ ψ := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hd hi hψ
    rw [himg] at this
    exact fun y => (this y (mem_univ y)).differentiableAt Filter.univ_mem
  have hψb : Bornology.IsBounded (range ψ) := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ g '' ball 0 1 := himg ▸ mem_univ y
    exact Function.invFunOn_mem hy
  have e := hψd.apply_eq_apply_of_bounded hψb (g 0) (g (1 / 2))
  rw [hψ 0 (mem_ball_self one_pos), hψ (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)] at e
  norm_num at e

/-- **Kernel continuity of the exterior chart.** -/
theorem tendstoLocallyUniformlyOn_recipChart {K : ℕ → Set ℂ} {K₀ : Set ℂ} {t : ℕ → ℝ}
    {t₀ : ℝ} {F : ℕ → SphereMap} {F₀ : SphereMap}
    (hF : ∀ k, reciprocalDisk (K k) (t k) (F k)) (hF₀ : reciprocalDisk K₀ t₀ F₀)
    (h0 : ∀ k, (0 : ℂ) ∈ K k) (h00 : (0 : ℂ) ∈ K₀) (hK₀ : IsCompact K₀) (hH : HConv K K₀) :
    TendstoLocallyUniformlyOn (fun k => recipChart (F k)) (recipChart F₀) atTop (ball 0 1) :=
  QuantumZipper.CA.Kernel.caratheodory_kernel_theorem
    (fun k => differentiableOn_recipChart (hF k) (h0 k)) (fun k => injOn_recipChart (hF k) (h0 k))
    (fun k => image_recipChart (hF k) (h0 k)) (fun k => recipChart_zero (hF k))
    (fun k => deriv_recipChart_pos (hF k))
    (differentiableOn_recipChart hF₀ h00) (injOn_recipChart hF₀ h00) (image_recipChart hF₀ h00)
    (recipChart_zero hF₀) (deriv_recipChart_pos hF₀)
    (kernelConvergesTo_recipDom hF₀ h00 hK₀
      (fun k => exists_ne_zero_of_reciprocalDisk (hF k) (h0 k))
      (exists_ne_zero_of_reciprocalDisk hF₀ h00) hH)

end IGBlueprint.Lib.N21_3
