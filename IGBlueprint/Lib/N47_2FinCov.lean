import IGBlueprint.Lib.N47_2FinCovMap
import IGBlueprint.Lib.N47_2FinRnd

/-!
# Node 47.2: `CoverStep`

The closed band is compact, its complement is connected and contains zero and infinity, so the logarithm has a continuous branch on the
band (Eilenberg). A bounded component of the complement of the lifted band would be mapped by the exponential into the band, and the
branch would recover it. So the complement of the lift is connected, and the band goes over.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

/-- A continuous branch of the logarithm on a compact set of the plane. -/
structure Branch (L : ℂ → ℂ) (E : Set ℂ) : Prop where
  cpt : IsCompact E
  cont : ContinuousOn L E
  exp : ∀ z ∈ E, Complex.exp (L z) = z

theorem exists_branch {E : Set ℂ} (hE : IsCompact E) (h0 : pt 0 ∉ planarFill (pt '' E)) : ∃ L, Branch L E := by
  obtain ⟨R, hR⟩ := hE.isBounded.exists_norm_le
  have hR' : ∀ z ∈ E, ‖z‖ ≤ |R| := fun z hz => (hR z hz).trans (le_abs_self R)
  set a : ℂ := ((|R| + 1 : ℝ) : ℂ) with ha
  have hna : ‖a‖ = |R| + 1 := by rw [ha, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := (fill_plane hE hR' (a := a) (by rw [hna]; linarith) 0).1 h0
  have h2 : a ∈ connectedComponentIn Eᶜ 0 := by
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn fun h => by have := hR' a h; rw [hna] at this; linarith
  obtain ⟨M, hM, hMe⟩ := QuantumZipper.CA.Topo.hasLogOn_of_not_separates hE h2
  have hre : ∀ z ∈ E, 0 < (a - z).re := fun z hz => by
    have h3 := (Complex.abs_re_le_norm z).trans (hR' z hz)
    rw [Complex.sub_re, ha, Complex.ofReal_re]
    linarith [le_abs_self z.re]
  refine ⟨fun z => M z + Complex.log (a - z) + π * Complex.I, hE, ?_, fun z hz => ?_⟩
  · refine (hM.add (ContinuousOn.clog (by fun_prop) fun z hz => Or.inl (hre z hz))).add continuousOn_const
  · have h4 : a - z ≠ 0 := fun h => by have := hre z hz; rw [h] at this; simp at this
    have h5 : z - a ≠ 0 := fun h => h4 (by rw [← neg_sub, h, neg_zero])
    have h6 : Complex.exp (M z) = z / (z - a) := by rw [hMe z hz]; simp only [sub_zero]
    rw [Complex.exp_add, Complex.exp_add, h6, Complex.exp_log h4, Complex.exp_pi_mul_I]
    field_simp
    ring

namespace Branch

variable {L : ℂ → ℂ} {E : Set ℂ}

theorem shift (h : Branch L E) {c : ℂ} (hc : Complex.exp c = 1) : Branch (fun z => L z + c) E :=
  ⟨h.cpt, h.cont.add continuousOn_const, fun z hz => by rw [Complex.exp_add, hc, mul_one, h.exp z hz]⟩

theorem inj (h : Branch L E) : InjOn L E := fun z hz w hw e => by rw [← h.exp z hz, e, h.exp w hw]

theorem ne (h : Branch L E) : ∀ z ∈ E, z ≠ 0 := fun z hz e => Complex.exp_ne_zero (L z) (by rw [h.exp z hz, e])

theorem diff (h : Branch L E) {z : ℂ} (hz : E ∈ 𝓝 z) : DifferentiableAt ℂ L z :=
  (HasDerivAt.of_local_left_inverse (h.cont.continuousAt hz) (Complex.hasDerivAt_exp _) (Complex.exp_ne_zero _)
    (by filter_upwards [hz] with w hw using h.exp w hw)).differentiableAt

theorem image_cpt (h : Branch L E) : IsCompact (L '' E) := h.cpt.image_of_continuousOn h.cont

/-- **The complement of the lift is connected.** -/
theorem conn (h : Branch L E) (hc : IsPreconnected (pt '' E)ᶜ) : IsConnected (pt '' (L '' E))ᶜ := by
  have hI := h.image_cpt
  obtain ⟨R, hR⟩ := hI.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ : ∃ a : ℂ, R < ‖a‖ := ⟨((|R| + 1 : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R]⟩
  suffices key : ∀ w ∉ L '' E, w ∈ connectedComponentIn (L '' E)ᶜ a by
    have hp : pole ∈ (pt '' (L '' E))ᶜ := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
    have e : (pt '' (L '' E))ᶜ = connectedComponentIn (pt '' (L '' E))ᶜ pole := by
      refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
      induction x using OnePoint.rec with
      | infty => exact mem_connectedComponentIn hp
      | coe w =>
        have h1 := (fill_plane hI hR ha w).2 (key w fun hw => hx ⟨w, hw, rfl⟩)
        rw [← mem_compl_iff, compl_fill] at h1
        exact h1
    rw [e]
    exact isConnected_connectedComponentIn_iff.2 hp
  intro w hw
  by_contra hn
  set V := connectedComponentIn (L '' E)ᶜ w with hV
  have hwV : w ∈ V := mem_connectedComponentIn hw
  have hVo : IsOpen V := hI.isClosed.isOpen_compl.connectedComponentIn
  have hfar : ∀ v ∈ V, ‖v‖ ≤ R := fun v hv => by
    by_contra h1
    have h2 : v ∈ connectedComponentIn (L '' E)ᶜ a :=
      (QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm R).subset_connectedComponentIn ha
        (fun z hz h => (hR z h).not_gt hz) (not_le.1 h1)
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hv] at hn
    exact hn hwV
  have hVc : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure
    (closure_minimal (fun v hv => mem_closedBall_zero_iff.2 (hfar v hv)) isClosed_closedBall)
  have hfr : ∀ v ∈ closure V, v ∉ V → v ∈ L '' E := fun v hv hv' => by
    by_contra h1
    obtain ⟨y, h2, h3⟩ := _root_.mem_closure_iff.1 hv _ (hI.isClosed.isOpen_compl.connectedComponentIn (x := v)) (mem_connectedComponentIn h1)
    apply hv'
    rw [hV, connectedComponentIn_eq h3, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn h1
  -- the exponential maps the component into the band
  have hsub : ∀ v ∈ V, Complex.exp v ∈ E := by
    by_contra hnn
    push Not at hnn
    obtain ⟨v, hv, hvE⟩ := hnn
    set T : Set Sph := pt '' (Complex.exp '' V) with hT
    have hTo : IsOpen T := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ hVo)
    have hTc : closure T ⊆ pt '' (Complex.exp '' closure V) :=
      closure_minimal (image_mono (image_mono subset_closure))
        ((hVc.image Complex.continuous_exp).image OnePoint.continuous_coe).isClosed
    have h1 : (pt '' E)ᶜ ⊆ T := by
      refine N14_1.subset_of_frontier hc hTo (fun x hx hxf => ?_) ⟨pt (Complex.exp v), ?_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩⟩
      · rw [hTo.frontier_eq] at hxf
        obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hTc hxf.1
        by_cases hqV : q ∈ V
        · exact hxf.2 ⟨_, ⟨q, hqV, rfl⟩, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := hfr q hq hqV
          exact hx ⟨_, hz, by rw [h.exp z hz]⟩
      · rintro ⟨z, hz, e⟩; exact hvE (OnePoint.coe_injective e ▸ hz)
    obtain ⟨_, ⟨q, -, rfl⟩, e⟩ := h1 (show pt 0 ∈ (pt '' E)ᶜ from by
      rintro ⟨z, hz, e⟩; exact h.ne z hz (OnePoint.coe_injective e))
    exact Complex.exp_ne_zero q (OnePoint.coe_injective e)
  have hsub' : ∀ v ∈ closure V, Complex.exp v ∈ E := fun v hv => by
    by_cases h1 : v ∈ V
    · exact hsub v h1
    · obtain ⟨z, hz, rfl⟩ := hfr v hv h1; rw [h.exp z hz]; exact hz
  obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v ∈ closure V, v ∉ V := by
    by_contra h1
    push Not at h1
    have h2 : IsClopen V := ⟨isClosed_of_closure_subset h1, hVo⟩
    rcases isClopen_iff.1 h2 with h3 | h3
    · rw [h3] at hwV; exact hwV
    · exact (hfar a (h3 ▸ mem_univ a)).not_gt ha
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hconst : (w - L (Complex.exp w)) / (2 * π * Complex.I) = (v₀ - L (Complex.exp v₀)) / (2 * π * Complex.I) := by
    have hpre : IsPreconnected (closure V) := isPreconnected_connectedComponentIn.closure
    refine hpre.constant_of_mapsTo (f := fun v => (v - L (Complex.exp v)) / (2 * π * Complex.I))
      Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range ?_ (fun v hv => ?_) (subset_closure hwV) hv₀
    · exact (continuousOn_id.sub (h.cont.comp Complex.continuous_exp.continuousOn hsub')).div_const _
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (v - L (Complex.exp v)) = 1 by
        rw [Complex.exp_sub, h.exp _ (hsub' v hv), div_self (Complex.exp_ne_zero _)])
      exact ⟨n, by simp only [hn, mul_div_cancel_right₀ _ h2pi]⟩
  have hv0 : v₀ - L (Complex.exp v₀) = 0 := by
    obtain ⟨z, hz, rfl⟩ := hfr v₀ hv₀ hv₀'; rw [h.exp z hz, sub_self]
  rw [hv0, zero_div, div_eq_zero_iff, or_iff_left h2pi, sub_eq_zero] at hconst
  exact hw ⟨_, hsub w hwV, hconst.symm⟩

end Branch

open scoped Classical in
/-- The branch as a map of the sphere; zero and infinity go to infinity. -/
def lift (L : ℂ → ℂ) : SphereMap := fun x => if x = pole ∨ x = pt 0 then pole else pt (L (value x))

theorem lift_pt {L : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) : lift L (pt z) = pt (L z) :=
  ite_eq_right (by rintro (h | h); exacts [OnePoint.coe_ne_infty z h, hz (OnePoint.coe_injective h)])

theorem lift_zero (L : ℂ → ℂ) : lift L (pt 0) = pole := ite_eq_left (Or.inr rfl)

/-- **The band in the cover.** -/
theorem coverStep : CoverStep := by
  intro K Z X u hu hZ hstart h0 j
  have hpre := pre_of_ordered hZ.1
  obtain ⟨hord, hfill, hsub, -⟩ := hZ
  have hc : IsClosed Z.closed := hord.2.2.2.2.2.2.2.2.2.2.1
  have hn : IsConnected Z.closedᶜ := hord.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : pole ∉ Z.closed := fun h => pole_cdisc (hsub h)
  set E : Set ℂ := pt ⁻¹' Z.closed with hE
  have hrange : Z.closed ⊆ range pt := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd hx hp
    | coe w => exact mem_range_self w
  have hEc : IsCompact E := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hc.isCompact hrange
  have hEi : pt '' E = Z.closed := image_preimage_eq_of_subset hrange
  have hfF : planarFill Z.closed = Z.closed :=
    fill_eq hc hn.isPreconnected hp Subset.rfl hc.frontier_subset
  obtain ⟨L₀, hL₀⟩ := exists_branch hEc (by rw [hEi, hfF]; exact h0)
  set z₀ := cis (2 * u.arg) with hz₀
  have hz₀E : z₀ ∈ E := by
    show pt z₀ ∈ Z.closed
    rw [← hstart]; exact trace_closed hpre (run_mem X mem0)
  set w₀ : ℂ := ((2 * u.arg + j * fullTurn : ℝ) : ℂ) * Complex.I with hw₀
  have hexpw : Complex.exp w₀ = z₀ := by
    have e : w₀ = ((2 * u.arg : ℝ) : ℂ) * Complex.I + j * (2 * π * Complex.I) := by
      rw [hw₀, fullTurn]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; rfl
  have hL := hL₀.shift (c := w₀ - L₀ z₀) (by
    rw [Complex.exp_sub, hexpw, hL₀.exp z₀ hz₀E, div_self (hL₀.ne z₀ hz₀E)])
  set L : ℂ → ℂ := fun z => L₀ z + (w₀ - L₀ z₀) with hLdef
  set l := lift L with hl
  have hlE : ∀ z ∈ E, l (pt z) = pt (L z) := fun z hz => lift_pt (hL.ne z hz)
  have hval : ∀ x ∈ Z.closed, pt (value x) = x ∧ value x ∈ E := fun x hx => by
    have h1 := pt_value (finite_of hp hx)
    exact ⟨h1, by show pt (value x) ∈ Z.closed; rwa [h1]⟩
  have hlF : ∀ x ∈ Z.closed, l x = pt (L (value x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hval x hx
    conv_lhs => rw [← h1]
    exact hlE _ h2
  have hemb : Emb l Z Z.disks := by
    refine ⟨?_, fun x hx y hy e => ?_, fun C hC h => hp (disk_closed hC (subset_closure h)), fun C hC z hz => ?_⟩
    · refine ContinuousOn.congr (f := fun x => pt (L (value x))) (fun x hx => ?_) hlF
      refine (OnePoint.continuous_coe.continuousAt).comp_continuousWithinAt ?_
      exact (hL.cont _ (hval x hx).2).comp (N8_2Fin.continuousAt_value_WS (finite_of hp hx)).continuousWithinAt
        fun y hy => (hval y hy).2
    · rw [hlF x hx, hlF y hy] at e
      rw [← (hval x hx).1, ← (hval y hy).1, hL.inj (hval x hx).2 (hval y hy).2 (OnePoint.coe_injective e)]
    · have hUo : IsOpen (pt ⁻¹' C.U) := by
        obtain ⟨f, hf, -⟩ := hC.2.2.2
        exact hf.1.1.1.2.1.1.preimage OnePoint.continuous_coe
      have hEn : E ∈ 𝓝 z := mem_of_superset (hUo.mem_nhds hz) fun w hw => disk_closed hC (subset_closure hw)
      refine ⟨by rw [hlE z (mem_of_mem_nhds hEn)]; exact OnePoint.coe_ne_infty _, ?_⟩
      refine (hL.diff hEn).congr_of_eventuallyEq ?_
      filter_upwards [hEn] with w hw
      show value (l (pt w)) = L w
      rw [hlE w hw]; rfl
  have hpm := pre_map hpre hemb
  have hcm := closed_map hpre hemb
  have himg : l '' Z.closed = pt '' (L '' E) := by
    rw [← hEi, image_image, image_image]
    exact image_congr hlE
  have hYc : IsClosed (Z.projected l).closed := by
    rw [hcm, himg]; exact (hL.image_cpt.image OnePoint.continuous_coe).isClosed
  have hYn : IsConnected (Z.projected l).closedᶜ := by
    rw [hcm, himg]; exact hL.conn (by rw [hEi]; exact hn.isPreconnected)
  have hYp : pole ∉ (Z.projected l).closed := by
    rw [hcm, himg]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  refine ⟨l, ?_, lift_zero L, hemb.cont, hemb.inj, fun z hz => ?_, ordered_of hpm hYc hYn, hcm, fun _ =>
    (fill_of hpm hYc hYn hYp).symm, disks_eq hpm⟩
  · rw [hstart, hlE z₀ hz₀E]
    congr 1
    show L₀ z₀ + (w₀ - L₀ z₀) = w₀
    ring
  · obtain ⟨h1, h2⟩ := hval z hz.1
    rw [hlF z hz.1]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    show pt (Complex.exp (L (value z))) = z
    rw [hL.exp _ h2, h1]

end IGBlueprint.Lib.N47_2Fin
