import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N33_2_GreenChart
import IGBlueprint.Lib.N21_2Anchor
import LQGMetric.Complex.JordanMap

/-! The capacity charts of a good frame, and the field identity in them
(Node 27.1, piece 12f). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale
open InteractingSLE.Chart (pushTest pullField pushTest_apply_of_mem pushTest_apply_of_notMem)
open N4_6FieldCompose

namespace Items
namespace Transfer

/-! ### Uniformizing charts -/

theorem scDomain_of_disk {U : Window} (ψ : ℂ → ℂ) (hb : BijOn ψ D (points U))
    (hd : DifferentiableOn ℂ ψ D) : scDomain U := by
  have hD : IsOpen D := isOpen_ball
  have hDc : IsConnected D := ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have hpt : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hUc : IsConnected (points U) := hb.image_eq ▸ hDc.image ψ hd.continuousOn
  refine ⟨atInfinity ψ, ⟨hpt.isOpenMap _ hD, hDc.image _ hpt.continuous.continuousOn⟩,
    ⟨hpt.isOpenMap _ U.isOpen, hUc.image _ hpt.continuous.continuousOn⟩, ⟨?_, ?_, ?_⟩,
    ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨ψ z, hb.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have h' : ψ z = ψ w := OnePoint.coe_injective h
    rw [hb.injOn hz hw h']
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine OnePoint.continuousAt_coe.2 ?_
    exact (OnePoint.continuous_coe.continuousAt).comp
      (hd.continuousOn.continuousAt (hD.mem_nhds hz))
  · intro z hz _
    have hz' : z ∈ D := by
      obtain ⟨w, hw, h⟩ := hz
      rwa [OnePoint.coe_injective h] at hw
    change DifferentiableAt ℂ ψ z
    exact hd.differentiableAt (hD.mem_nhds hz')

theorem exists_disk_param {W : Set ℂ} (hWo : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : ℂ) ∈ W)
    (hne : W ≠ univ) : ∃ ψ : ℂ → ℂ, BijOn ψ D W ∧ DifferentiableOn ℂ ψ D := by
  have hs : QuantumZipper.CA.RMT.HasHoloSqrt W := by
    refine QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hWo hc.isPreconnected
      fun a ha hbd => ?_
    have ha0 : a ≠ 0 := fun h => ha (h ▸ h0)
    set γ : Set ℂ := (fun t : ℝ => a + t • a) '' Ici 0 with hγ
    have haγ : a ∈ γ := ⟨0, mem_Ici.2 le_rfl, by simp⟩
    have hγc : IsPreconnected γ := isPreconnected_Ici.image _ (by fun_prop)
    have hγW : γ ⊆ Wᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      have ht0 : (0 : ℝ) ≤ t := ht
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have h2 := hc.smul_mem_of_zero_mem h0 hm
        (t := (1 + t)⁻¹) ⟨(inv_pos.2 h1).le, inv_le_one_of_one_le₀ (by linarith)⟩
      apply ha
      have h3 : (1 + t)⁻¹ • (a + t • a) = a := by
        rw [show a + t • a = (1 + t) • a by rw [add_smul, one_smul], smul_smul,
          inv_mul_cancel₀ h1.ne', one_smul]
      rwa [h3] at h2
    have hsub := hγc.subset_connectedComponentIn haγ hγW
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hbd.subset hsub)
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hCa : ‖a‖ ≤ C := hC a haγ
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hCa
    have h := hC _ ⟨C / ‖a‖, mem_Ici.2 (div_nonneg hC0 hna.le), rfl⟩
    have h4 : ‖a + (C / ‖a‖) • a‖ = ‖a‖ + C := by
      rw [show a + (C / ‖a‖) • a = (1 + C / ‖a‖) • a by rw [add_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ hna.ne']
    change ‖a + (C / ‖a‖) • a‖ ≤ C at h
    linarith
  obtain ⟨ψ, hb, hd, -⟩ :=
    LQGMetric.JordanMap.jm_riemann_normalized hWo hc.isPreconnected h0 hne hs
  exact ⟨ψ, hb, hd⟩

/-! ### Elementary facts -/

theorem isOpen_trialDisk : IsOpen trialDisk := by
  change IsOpen ({w : ℂ | 0 < w.im} ∩ ball (0 : ℂ) 3)
  exact (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

theorem convex_trialDisk : Convex ℝ trialDisk := by
  change Convex ℝ ({w : ℂ | 0 < w.im} ∩ ball (0 : ℂ) 3)
  exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem I_mem_trialDisk : Complex.I ∈ trialDisk := by
  change Complex.I ∈ {w : ℂ | 0 < w.im} ∩ ball (0 : ℂ) 3
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) < Complex.I.im
    simp
  · rw [mem_ball, dist_zero_right, Complex.norm_I]
    norm_num

theorem isCompact_closure_trialDisk : IsCompact (closure trialDisk) :=
  (show Bornology.IsBounded trialDisk from
    (isBounded_ball (x := (0 : ℂ)) (r := 3)).subset inter_subset_right).isCompact_closure

theorem points_around_win {S : Set ℂ} (hS : IsOpen S) (hne : S ≠ univ) (z : ℂ) :
    points (around (win S) z) = {w | w + z ∈ S} := by
  have h1 : points (win S) = S := hS.interior_eq
  have h2 : win S ≠ ⊤ := fun h => hne (by rw [← h1, h]; rfl)
  rw [around, if_neg h2]
  change interior {w | w + z ∈ points (win S)} = _
  rw [h1]
  exact (hS.preimage (continuous_id.add continuous_const)).interior_eq

theorem argOf_pos_mul {x r : ℝ} {z : ℂ} (hr : 0 < r) (h : ArgOf x z) :
    ArgOf x ((r : ℂ) * z) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul,
    mul_assoc, ← h.2]

theorem argOf_inv {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have h1 : cis (-x) = (cis x)⁻¹ := by
    rw [cis, cis, ← Complex.exp_neg]
    push_cast
    ring_nf
  rw [h1, norm_inv, Complex.ofReal_inv, ← mul_inv, ← h.2]

/-! ### The capacity chart of one parametrized cap -/

section Cap

variable {U : Window} {k : ℝ} {e : Side} {z : ℂ} {g : ℂ → ℂ} {a : ℂ → ℝ} {L : ℂ → ℂ → ℝ}

theorem back_apply (hgi : InjOn g (closure trialDisk)) {w : ℂ} (hw : w ∈ trialDisk) :
    back g (g w) = w := by
  have hex : ∃ v, v ∈ closure trialDisk ∧ g v = g w := ⟨w, subset_closure hw, rfl⟩
  have h := Classical.epsilon_spec hex
  exact hgi h.1 (subset_closure hw) h.2

theorem image_ne_univ (hgc : ContinuousOn g (closure trialDisk)) : g '' trialDisk ≠ univ := by
  intro h
  have hK := isCompact_closure_trialDisk.image_of_continuousOn hgc
  have h1 : (univ : Set ℂ) ⊆ g '' closure trialDisk := h ▸ image_mono subset_closure
  exact (NormedSpace.unbounded_univ ℝ ℂ) (hK.isBounded.subset h1)

theorem points_capV (z : ℂ) (g : ℂ → ℂ) (a : ℂ → ℝ) :
    points (capChart z g a).V = {w | w + Complex.I ∈ trialDisk} := by
  refine points_around_win isOpen_trialDisk (fun h => ?_) _
  have h0 : (0 : ℂ) ∈ trialDisk := h ▸ mem_univ _
  have := h0.1
  change (0 : ℝ) < (0 : ℂ).im at this
  simp at this

theorem points_capU (hgc : ContinuousOn g (closure trialDisk))
    (hO : IsOpen (g '' trialDisk)) :
    points (capChart z g a).U = {w | w + z ∈ g '' trialDisk} :=
  points_around_win hO (image_ne_univ hgc) _

theorem capf_apply (hgi : InjOn g (closure trialDisk)) {y v : ℂ} (hv : v ∈ trialDisk)
    (h : g v = y + z) : (capChart z g a).f y = v - Complex.I := by
  change back g (y + z) - Complex.I = v - Complex.I
  rw [← h, back_apply hgi hv]

theorem capf_mapsTo (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hO : IsOpen (g '' trialDisk)) :
    MapsTo (capChart z g a).f (points (capChart z g a).U) (points (capChart z g a).V) := by
  intro y hy
  rw [points_capU hgc hO] at hy
  obtain ⟨v, hv, h⟩ := hy
  rw [points_capV, capf_apply hgi hv h]
  change v - Complex.I + Complex.I ∈ trialDisk
  rwa [sub_add_cancel]

theorem capf_hasDerivAt (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hgd : DifferentiableOn ℂ g trialDisk)
    (hO : IsOpen (g '' trialDisk)) {y : ℂ} (hy : y ∈ points (capChart z g a).U) :
    HasDerivAt (capChart z g a).f (deriv g (back g (y + z)))⁻¹ y := by
  rw [points_capU hgc hO] at hy
  have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_trialDisk hgd
    (hgi.mono subset_closure) (fun w hw => back_apply hgi hw) (show y + z ∈ g '' trialDisk from hy)
  exact (h.comp_add_const y z).sub_const Complex.I

theorem capf_differentiableOn (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hgd : DifferentiableOn ℂ g trialDisk)
    (hO : IsOpen (g '' trialDisk)) :
    DifferentiableOn ℂ (capChart z g a).f (points (capChart z g a).U) := fun _ hy =>
  (capf_hasDerivAt hgc hgi hgd hO hy).differentiableAt.differentiableWithinAt

theorem capf_injOn (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hO : IsOpen (g '' trialDisk)) :
    InjOn (capChart z g a).f (points (capChart z g a).U) := by
  intro y hy y' hy' h
  rw [points_capU hgc hO] at hy hy'
  obtain ⟨v, hv, hgv⟩ := hy
  obtain ⟨v', hv', hgv'⟩ := hy'
  rw [capf_apply hgi hv hgv, capf_apply hgi hv' hgv'] at h
  have h' : v = v' := sub_left_injective h
  rw [h', hgv'] at hgv
  exact (add_right_cancel hgv).symm

theorem capa_comp_continuousOn (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hgd : DifferentiableOn ℂ g trialDisk)
    (hO : IsOpen (g '' trialDisk)) (hLift : Lift trialDisk g a) :
    ContinuousOn (fun y => (capChart z g a).a ((capChart z g a).f y))
      (points (capChart z g a).U) := by
  have h1 : ContinuousOn (capChart z g a).a (points (capChart z g a).V) := by
    rw [points_capV]
    exact hLift.1.comp (by fun_prop : Continuous fun w : ℂ => w + Complex.I).continuousOn
      fun w hw => hw
  exact h1.comp (capf_differentiableOn hgc hgi hgd hO).continuousOn (capf_mapsTo hgc hgi hO)

theorem capOK_of (hgc : ContinuousOn g (closure trialDisk))
    (hgi : InjOn g (closure trialDisk)) (hgm : MapsTo g (closure trialDisk) (points U))
    (hgI : g Complex.I = z) (hgd : DifferentiableOn ℂ g trialDisk)
    (hP : PairLift (closure trialDisk) g L) (hLift : Lift trialDisk g a)
    (hT : ∀ u ∈ trialDisk, Tendsto (L u) (𝓝[≠] u) (𝓝 (a u))) :
    capOK U k e z g a L := by
  have hO : IsOpen (g '' trialDisk) :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_trialDisk hgd (hgi.mono subset_closure)
  have hV := points_capV z g a
  have hU : points (capChart z g a).U = {w | w + z ∈ g '' trialDisk} := points_capU hgc hO
  have hVo : IsOpen {w : ℂ | w + Complex.I ∈ trialDisk} :=
    isOpen_trialDisk.preimage (continuous_id.add continuous_const)
  have hVc : Convex ℝ {w : ℂ | w + Complex.I ∈ trialDisk} :=
    convex_trialDisk.translate_preimage_left Complex.I
  have hV0 : (0 : ℂ) ∈ {w : ℂ | w + Complex.I ∈ trialDisk} := by
    change 0 + Complex.I ∈ trialDisk
    rw [zero_add]
    exact I_mem_trialDisk
  have hVne : {w : ℂ | w + Complex.I ∈ trialDisk} ≠ univ := by
    intro h
    have h' : -Complex.I ∈ {w : ℂ | w + Complex.I ∈ trialDisk} := h ▸ mem_univ _
    change -Complex.I + Complex.I ∈ trialDisk at h'
    rw [neg_add_cancel] at h'
    have := h'.1
    change (0 : ℝ) < (0 : ℂ).im at this
    simp at this
  obtain ⟨ψ, hψb, hψd⟩ := exists_disk_param hVo hVc hV0 hVne
  have hscV : scDomain (capChart z g a).V := scDomain_of_disk ψ (hV ▸ hψb) hψd
  set ψ₂ : ℂ → ℂ := fun ζ => g (ψ ζ + Complex.I) - z with hψ₂
  have hψ₂b : BijOn ψ₂ D {w : ℂ | w + z ∈ g '' trialDisk} := by
    refine ⟨fun ζ hζ => ?_, fun p hp q hq h => ?_, fun y hy => ?_⟩
    · change g (ψ ζ + Complex.I) - z + z ∈ g '' trialDisk
      rw [sub_add_cancel]
      exact ⟨_, hψb.mapsTo hζ, rfl⟩
    · have h1 := hgi (subset_closure (hψb.mapsTo hp)) (subset_closure (hψb.mapsTo hq))
        (sub_left_injective h)
      exact hψb.injOn hp hq (add_right_cancel h1)
    · obtain ⟨v, hv, h⟩ := hy
      have hv' : v - Complex.I ∈ {w : ℂ | w + Complex.I ∈ trialDisk} := by
        change v - Complex.I + Complex.I ∈ trialDisk
        rwa [sub_add_cancel]
      obtain ⟨ζ, hζ, hψζ⟩ := hψb.surjOn hv'
      refine ⟨ζ, hζ, ?_⟩
      change g (ψ ζ + Complex.I) - z = y
      rw [hψζ, sub_add_cancel, h, add_sub_cancel_right]
  have hψ₂d : DifferentiableOn ℂ ψ₂ D :=
    (hgd.comp (hψd.add_const Complex.I) fun ζ hζ => hψb.mapsTo hζ).sub_const z
  have hscU : scDomain (capChart z g a).U := scDomain_of_disk ψ₂ (hU ▸ hψ₂b) hψ₂d
  have hf0 : (capChart z g a).f 0 = 0 := by
    rw [capf_apply hgi I_mem_trialDisk (show g Complex.I = 0 + z by rw [zero_add, hgI]),
      sub_self]
  have hfd := capf_differentiableOn (z := z) (a := a) hgc hgi hgd hO
  have hfm := capf_mapsTo (z := z) (a := a) hgc hgi hO
  have hinvl : LeftInvOn (capChart z g a).g (capChart z g a).f (points (capChart z g a).U) := by
    intro y hy
    rw [hU] at hy
    obtain ⟨v, hv, h⟩ := hy
    rw [capf_apply hgi hv h]
    change g (v - Complex.I + Complex.I) - z = y
    rw [sub_add_cancel, h, add_sub_cancel_right]
  have hinvr : RightInvOn (capChart z g a).g (capChart z g a).f
      (points (capChart z g a).V) := by
    intro w hw
    rw [hV] at hw
    have h : g (w + Complex.I) = (capChart z g a).g w + z := by
      change _ = g (w + Complex.I) - z + z
      rw [sub_add_cancel]
    rw [capf_apply hgi hw h, add_sub_cancel_right]
  have hgmaps : MapsTo (capChart z g a).g (points (capChart z g a).V)
      (points (capChart z g a).U) := by
    intro w hw
    rw [hV] at hw
    rw [hU]
    change g (w + Complex.I) - z + z ∈ g '' trialDisk
    rw [sub_add_cancel]
    exact ⟨_, hw, rfl⟩
  have hbij : BijOn (capChart z g a).f (points (capChart z g a).U)
      (points (capChart z g a).V) :=
    InvOn.bijOn ⟨hinvl, hinvr⟩ hfm hgmaps
  have hderivg : ∀ w, deriv (capChart z g a).g w = deriv g (w + Complex.I) := by
    intro w
    change deriv (fun w => g (w + Complex.I) - z) w = _
    rw [deriv_sub_const, deriv_comp_add_const]
  have hLiftV : Lift (points (capChart z g a).V) (capChart z g a).g (capChart z g a).a := by
    rw [hV]
    refine ⟨?_, fun w hw => ?_⟩
    · exact hLift.1.comp (by fun_prop : Continuous fun w : ℂ => w + Complex.I).continuousOn
        fun w hw => hw
    · rw [hderivg]
      exact hLift.2 _ hw
  have hgood : (capChart z g a).good :=
    ⟨hscU, hscV, hf0, hfd, hbij, ⟨hinvl, hinvr⟩, hLiftV⟩
  have hUconn : IsConnected (points (capChart z g a).U) := by
    rw [hU, ← hψ₂b.image_eq]
    exact IsConnected.image ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩ _
      hψ₂d.continuousOn
  have h0U : (0 : ℂ) ∈ points (capChart z g a).U := by
    rw [hU]
    change 0 + z ∈ g '' trialDisk
    rw [zero_add, ← hgI]
    exact ⟨_, I_mem_trialDisk, rfl⟩
  have hUne : (capChart z g a).U ≠ ⊤ := by
    intro h
    apply image_ne_univ hgc
    refine eq_univ_of_forall fun y => ?_
    have h1 : y - z ∈ points (capChart z g a).U := by
      rw [h]
      exact mem_univ _
    rw [hU] at h1
    change y - z + z ∈ g '' trialDisk at h1
    rwa [sub_add_cancel] at h1
  have hharm : Harmonic (points (capChart z g a).U) (physMean k e (capChart z g a)) := by
    have hlift : Lift (points (capChart z g a).U) (capChart z g a).f
        (fun y => -(capChart z g a).a ((capChart z g a).f y)) := by
      refine ⟨(capa_comp_continuousOn hgc hgi hgd hO hLift).neg, fun y hy => ?_⟩
      rw [(capf_hasDerivAt hgc hgi hgd hO hy).deriv]
      refine argOf_inv ?_
      have hy' : y + z ∈ g '' trialDisk := by
        rw [hU] at hy
        exact hy
      obtain ⟨v, hv, h⟩ := hy'
      rw [capf_apply hgi hv h]
      change ArgOf (a (v - Complex.I + Complex.I)) (deriv g (back g (y + z)))
      rw [sub_add_cancel, ← h, back_apply hgi hv]
      exact hLift.2 v hv
    have h1 := N4_1.harmonicOnNhd_lift (capChart z g a).U.isOpen hfd hlift
    intro y hy
    have h2 := ((h1 y hy).const_smul (c := -chi k)).add
      (InnerProductSpace.harmonicAt_const (x := y) (e.sign * lam k))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 h2
    change -chi k * -(capChart z g a).a ((capChart z g a).f w) + e.sign * lam k =
      e.sign * lam k + chi k * (capChart z g a).a ((capChart z g a).f w)
    ring
  have hprop : properData (capChart z g a).U (physMean k e (capChart z g a)) :=
    ⟨N33_2.GreenChart _ hscU, hUconn, h0U, hUne, hharm⟩
  have hanch : anchored (points (capChart z g a).V) (capChart z g a).g (capChart z g a).a
      (centerL L) := by
    refine ⟨⟨?_, fun v hv w hw hne => ?_⟩, hLiftV, fun w hw => ?_⟩
    · rw [hV]
      refine hP.1.comp (by fun_prop : Continuous fun p : ℂ × ℂ =>
        (p.1 + Complex.I, p.2 + Complex.I)).continuousOn fun p hp => ?_
      exact ⟨subset_closure hp.1, subset_closure hp.2.1,
        fun h => hp.2.2 (add_right_cancel h)⟩
    · rw [hV] at hv hw
      have h := hP.2 _ (subset_closure hv) _ (subset_closure hw)
        (fun h => hne (add_right_cancel h))
      refine ⟨?_, h.2⟩
      have h1 : ((capChart z g a).g w - (capChart z g a).g v) / (w - v) =
          (g (w + Complex.I) - g (v + Complex.I)) / (w + Complex.I - (v + Complex.I)) := by
        change (g (w + Complex.I) - z - (g (v + Complex.I) - z)) / (w - v) = _
        rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
      rw [h1]
      exact h.1
    · rw [hV] at hw
      have h := hT (w + Complex.I) hw
      have hm : Tendsto (fun v : ℂ => v + Complex.I) (𝓝[≠] w) (𝓝[≠] (w + Complex.I)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_id.add continuous_const).tendsto w).mono_left nhdsWithin_le_nhds
        · exact eventually_mem_nhdsWithin.mono fun v hv h => hv (add_right_cancel h)
      exact h.comp hm
  exact ⟨hgc, hgi, hgm, hgI, hO, hP, hgood, hprop, hanch⟩

end Cap

/-! ### Chart transports of fields -/

theorem pullAdd_id_apply {U V : Window} (hVU : V ≤ U) {b : ℂ → ℝ}
    (hb : ContinuousOn b (points V)) (h : Fld U) (φ : Test V) :
    pullAdd V id b h φ = h (asTest U φ) + ∫ w, b w * φ w := by
  obtain ⟨P, hs, hP, -, hj⟩ := pullAdd_rule (U := U) (V := V) (f := id) (b := b)
    differentiableOn_id (injOn_id _) (fun w hw => hVU hw) hb
  rw [hP]
  have he : P φ = asTest U φ := by
    ext y
    rw [N2_3R.asTest_eq hVU]
    have hv : (N2_3R.incl V U φ) y = φ y := by
      simp [N2_3R.incl, TestFunction.monoCLM_apply, hVU]
    rw [hv]
    by_cases hy : y ∈ points V
    · have h1 := hj φ y hy
      simpa using h1
    · have h1 : (P φ : ℂ → ℝ) y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hc => hy (by simpa using hs φ hc)
      rw [h1, image_eq_zero_of_notMem_tsupport fun hc => hy (φ.tsupport_subset hc)]
  rw [he]

theorem pullAdd_restrict {U V : Window} (hVU : V ≤ U) (h : Fld U) :
    pullAdd V id (fun _ => 0) h = restrictField V h := by
  ext φ
  rw [pullAdd_id_apply hVU continuousOn_const, N2_3R.restrictField_apply hVU]
  simp

theorem pullAdd_shift {U : Window} (x : Fld U) (s : ℝ) :
    pullAdd U id (fun _ => s) x = shift x s := by
  ext φ
  rw [pullAdd_id_apply le_rfl continuousOn_const, N21_2.shift_apply_window]
  have h1 : asTest U φ = φ := by
    rw [N2_3R.asTest_eq le_rfl]
    ext y
    simp [N2_3R.incl, TestFunction.monoCLM_apply]
  rw [h1, integral_const_mul]
  rfl

theorem pullAdd_congr {U V : Window} {f f' : ℂ → ℂ} {b b' : ℂ → ℝ}
    (hf : EqOn f f' (points V)) (hb : EqOn b b' (points V)) (h : Fld U) :
    pullAdd V f b h = pullAdd V f' b' h := by
  have key : (PullAdd f b h : Fld V → Prop) = PullAdd f' b' h := by
    funext q
    refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
    have h1 : f '' points V = f' '' points V := image_congr hf
    have h2 : ∀ w ∈ points V, deriv f w = deriv f' w := fun w hw =>
      (hf.eventuallyEq_of_mem (V.isOpen.mem_nhds hw)).deriv_eq
    have h3 : (∫ w, b w * φ w) = ∫ w, b' w * φ w := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ points V
      · simp only [hb hw]
      · simp only [image_eq_zero_of_notMem_tsupport fun hc => hw (φ.tsupport_subset hc),
          mul_zero]
    have h4 : (∀ w ∈ points V, ψ (f w) * ‖deriv f w‖ ^ 2 = φ w) ↔
        ∀ w ∈ points V, ψ (f' w) * ‖deriv f' w‖ ^ 2 = φ w :=
      forall₂_congr fun w hw => by rw [hf hw, h2 w hw]
    rw [h1, h3, h4]
  unfold pullAdd
  rw [key]

theorem pullAdd_affChart (x : ℝ) {y : ℝ} (hy : 0 < y) (h : Fld hWin) :
    pullAdd hWin (affChart x y).2.1 (fun _ => 0) h = pullField (isConformal_affChart x hy) h := by
  set hc := isConformal_affChart x hy with hhc
  have hH : points hWin = QuantumZipper.H := rfl
  have himg : (affChart x y).2.1 '' QuantumZipper.H = QuantumZipper.H := image_affChart hy
  have hd : DifferentiableOn ℂ (affChart x y).2.1 (points hWin) := by
    rw [hH]; exact hc.1
  have hi : InjOn (affChart x y).2.1 (points hWin) := by
    intro p _ q _ hpq
    have h1 : (x : ℂ) + y * p = x + y * q := hpq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hy.ne') (add_left_cancel h1)
  have hm : MapsTo (affChart x y).2.1 (points hWin) (points hWin) := by
    rw [hH]
    exact fun w hw => himg ▸ mem_image_of_mem _ hw
  obtain ⟨P, hs, hP, -, hj⟩ := pullAdd_rule (U := hWin) (V := hWin) (b := fun _ => 0)
    hd hi hm continuousOn_const
  ext φ
  rw [hP]
  have he : P φ = pushTest hc φ := by
    ext q
    have hdq : (q ∈ (affChart x y).dom) ↔ q ∈ QuantumZipper.H := by
      change q ∈ ((affChart x y).dom : Set ℂ) ↔ _
      rw [dom_eq hc himg]
    by_cases hq : q ∈ QuantumZipper.H
    · obtain ⟨w, hw, hwq⟩ : q ∈ (affChart x y).2.1 '' QuantumZipper.H := himg.symm ▸ hq
      have hw' : w ∈ points hWin := hH.symm ▸ hw
      have h1 := hj φ w hw'
      rw [hwq] at h1
      rw [pushTest_apply_of_mem hc φ (hdq.2 hq)]
      have hdf : deriv (affChart x y).2.1 w = (y : ℂ) := by
        change deriv (fun w : ℂ => (x : ℂ) + y * w) w = _
        rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
      have hdi : deriv (affChart x y).1 q = (y : ℂ)⁻¹ := by
        change deriv (fun z : ℂ => (z - x) / y) q = _
        rw [deriv_div_const, deriv_sub_const, deriv_id'', one_div]
      have hinv : (affChart x y).1 q = w := by
        rw [← hwq]
        change ((x : ℂ) + y * w - x) / y = w
        rw [add_sub_cancel_left, mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.2 hy.ne')]
      rw [hdi, hinv, norm_inv, ← h1, hdf, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy]
      field_simp [hy.ne']
    · have h1 : (P φ : ℂ → ℝ) q = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hq ?_
        have h2 := hs φ hmem
        rwa [hH, himg] at h2
      rw [h1, pushTest_apply_of_notMem hc φ (fun h => hq (hdq.1 h))]
  rw [he]
  simp [pullField]
  rfl

/-! ### Piece 12f -/

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

theorem fromFrame (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    {r : Rc} {c : Frame d.b} (hc : d.goodFrame k p r c) :
    ∀ᶠ n in atTop,
      let z := d.z (r.2.2.2 n)
      let C := capChart z (c.cap n) (c.a ∘ c.aff n)
      capOK d.b.U k d.e z (c.cap n) (c.a ∘ c.aff n) (c.mark n) ∧
      ∀ O, insideCompactly O C.U →
        ∀ᵐ x ∂p.R r, moveField O z (d.θ * (Seed.flow k 0 0).σ) x.1 =
          inverseField C k O (moveField (C.image O) Complex.I 0 (c.scaled n x.1)) := by
  obtain ⟨⟨hρ, hFc, hFi, hFd, hFm, hanch, hFP, -, -, -, hcol, hev, -⟩, -⟩ := hc
  filter_upwards [hev] with n hn
  obtain ⟨haff, hcapI⟩ := hn
  intro z C
  set D2 : Set ℂ := halfDisk (2 * c.ρ) with hD2
  have hD2o : IsOpen D2 := by
    change IsOpen ({w : ℂ | 0 < w.im} ∩ ball (0 : ℂ) (2 * c.ρ))
    exact (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hys : 0 < c.ys n := c.pos n
  have hys0 : (c.ys n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hys.ne'
  have haffc : Continuous (c.aff n) := by
    unfold Frame.aff
    fun_prop
  have haffi : Function.Injective (c.aff n) := fun u v h => by
    unfold Frame.aff at h
    exact mul_left_cancel₀ hys0 (add_left_cancel h)
  have haffd : ∀ w, HasDerivAt (c.aff n) (c.ys n : ℂ) w := fun w => by
    have h := ((hasDerivAt_id w).const_mul (c.ys n : ℂ)).const_add (c.xs n : ℂ)
    rw [mul_one] at h
    exact h
  have haffsub : ∀ u v, c.aff n v - c.aff n u = (c.ys n : ℂ) * (v - u) := fun u v => by
    unfold Frame.aff
    ring
  have haffim : ∀ w, (c.aff n w).im = c.ys n * w.im := fun w => by
    unfold Frame.aff
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      zero_mul, add_zero]
  have haffo : MapsTo (c.aff n) trialDisk D2 := by
    intro w hw
    have hw0 : 0 < w.im := hw.1
    refine ⟨show 0 < (c.aff n w).im by rw [haffim]; exact mul_pos hys hw0, ?_⟩
    have hopen : IsOpen (c.aff n '' trialDisk) := by
      have h : IsOpenMap (c.aff n) := by
        have h1 : c.aff n = (Homeomorph.addLeft (c.xs n : ℂ)) ∘
            (Homeomorph.mulLeft₀ (c.ys n : ℂ) hys0) := rfl
        rw [h1]
        exact (Homeomorph.addLeft _).isOpenMap.comp (Homeomorph.mulLeft₀ _ hys0).isOpenMap
      exact h _ isOpen_trialDisk
    have hsub : c.aff n '' trialDisk ⊆ closedBall (0 : ℂ) (2 * c.ρ) := by
      rintro _ ⟨v, hv', rfl⟩
      have h1 := haff (subset_closure hv')
      have h2 : closure D2 ⊆ closedBall (0 : ℂ) (2 * c.ρ) :=
        closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
      exact h2 h1
    have h3 := interior_maximal hsub hopen
    rw [interior_closedBall (0 : ℂ) (by positivity : (2 * c.ρ) ≠ 0)] at h3
    exact h3 ⟨w, hw, rfl⟩
  have hgc : ContinuousOn (c.cap n) (closure trialDisk) :=
    hFc.comp haffc.continuousOn haff
  have hgi : InjOn (c.cap n) (closure trialDisk) :=
    hFi.comp haffi.injOn haff
  have hgm : MapsTo (c.cap n) (closure trialDisk) (points d.b.U) := hFm.comp haff
  have hFat : ∀ w ∈ trialDisk, DifferentiableAt ℂ c.F (c.aff n w) := fun w hw =>
    hFd.differentiableAt (hD2o.mem_nhds (haffo hw))
  have hcapd : ∀ w ∈ trialDisk,
      HasDerivAt (c.cap n) (deriv c.F (c.aff n w) * (c.ys n : ℂ)) w := fun w hw =>
    (hFat w hw).hasDerivAt.comp w (haffd w)
  have hgd : DifferentiableOn ℂ (c.cap n) trialDisk := fun w hw =>
    (hcapd w hw).differentiableAt.differentiableWithinAt
  have hquot : ∀ u v, u ≠ v → (c.cap n v - c.cap n u) / (v - u) =
      (c.ys n : ℂ) * ((c.F (c.aff n v) - c.F (c.aff n u)) / (c.aff n v - c.aff n u)) := by
    intro u v huv
    have h0 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
    rw [haffsub]
    change (c.F (c.aff n v) - c.F (c.aff n u)) / (v - u) = _
    field_simp
  have hgP : PairLift (closure trialDisk) (c.cap n) (c.mark n) := by
    refine ⟨?_, fun u hu v hv' huv => ?_⟩
    · refine hFP.1.comp (by fun_prop : Continuous fun q : ℂ × ℂ =>
        (c.aff n q.1, c.aff n q.2)).continuousOn fun q hq => ?_
      exact ⟨haff hq.1, haff hq.2.1, fun h => hq.2.2 (haffi h)⟩
    · have h := hFP.2 _ (haff hu) _ (haff hv') (fun h => huv (haffi h))
      refine ⟨?_, h.2⟩
      rw [hquot u v huv]
      exact argOf_pos_mul hys h.1
  have hgLift : Lift trialDisk (c.cap n) (c.a ∘ c.aff n) := by
    refine ⟨hanch.2.1.1.comp haffc.continuousOn haffo, fun w hw => ?_⟩
    rw [(hcapd w hw).deriv, mul_comm]
    exact argOf_pos_mul hys (hanch.2.1.2 _ (haffo hw))
  have hgT : ∀ u ∈ trialDisk,
      Tendsto (c.mark n u) (𝓝[≠] u) (𝓝 ((c.a ∘ c.aff n) u)) := by
    intro u hu
    have h := hanch.2.2 _ (haffo hu)
    have hm : Tendsto (c.aff n) (𝓝[≠] u) (𝓝[≠] (c.aff n u)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (haffc.tendsto u).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun v hv' h => hv' (haffi h)
    exact h.comp hm
  have hcap : capOK d.b.U k d.e z (c.cap n) (c.a ∘ c.aff n) (c.mark n) :=
    capOK_of hgc hgi hgm hcapI hgd hgP hgLift hgT
  refine ⟨hcap, fun O hO => ?_⟩
  have hgO : IsOpen (c.cap n '' trialDisk) := hcap.2.2.2.2.1
  have hOU : points O ⊆ points C.U := subset_closure.trans hO.2
  have hfm : MapsTo C.f (points C.U) (points C.V) := capf_mapsTo hgc hgi hgO
  have hfd : DifferentiableOn ℂ C.f (points C.U) := capf_differentiableOn hgc hgi hgd hgO
  have hfi : InjOn C.f (points C.U) := capf_injOn hgc hgi hgO
  have hV : points C.V = {w : ℂ | w + Complex.I ∈ trialDisk} := points_capV _ _ _
  have hfO : IsOpen (C.f '' points O) :=
    SmallGammaGeodesics.CC.isOpen_image_conf O.isOpen (hfd.mono hOU) (hfi.mono hOU)
  have himg : points (C.image O) = C.f '' points O := hfO.interior_eq
  have himV : points (C.image O) ⊆ points C.V := by
    rw [himg]
    exact (hfm.mono_left hOU).image_subset
  have hD2pts : points (win D2) = D2 := hD2o.interior_eq
  have hH : points hWin = QuantumZipper.H := rfl
  filter_upwards [hcol] with x hx
  -- the three maps
  set u : ℂ → ℂ := fun w => c.aff n (w + Complex.I) with hu
  set m : ℂ → ℂ := u ∘ C.f with hm
  have hmD : MapsTo m (points O) D2 := by
    intro y hy
    have h1 := hfm (hOU hy)
    rw [hV] at h1
    exact haffo h1
  have hud : DifferentiableOn ℂ u (points (C.image O)) := fun w _ =>
    ((haffd (w + Complex.I)).comp_add_const w Complex.I).differentiableAt.differentiableWithinAt
  have hui : InjOn u (points (C.image O)) := fun p _ q _ h => add_right_cancel (haffi h)
  have hum : MapsTo u (points (C.image O)) (points hWin) := by
    intro w hw
    have h1 := himV hw
    rw [hV] at h1
    rw [hH]
    change 0 < (c.aff n (w + Complex.I)).im
    rw [haffim]
    exact mul_pos hys h1.1
  have hmd : DifferentiableOn ℂ m (points O) := by
    refine DifferentiableOn.comp hud (hfd.mono hOU) fun y hy => ?_
    rw [himg]
    exact mem_image_of_mem _ hy
  have hmi : InjOn m (points O) := by
    intro p hp' q hq h
    exact hfi (hOU hp') (hOU hq) (add_right_cancel (haffi h))
  have haC : ContinuousOn (fun y => C.a (C.f y)) (points O) :=
    (capa_comp_continuousOn hgc hgi hgd hgO hgLift).mono hOU
  have haD : ContinuousOn c.a D2 := hanch.2.1.1
  -- scaled field, moved to the centre
  have h1 : moveField (C.image O) Complex.I 0 (c.scaled n x.1) =
      pullAdd (C.image O) u (fun _ => 0) (c.col x.1) := by
    have hsc : c.scaled n x.1 = pullAdd hWin (affChart (c.xs n) (c.ys n)).2.1 (fun _ => 0)
        (c.col x.1) := (pullAdd_affChart (c.xs n) (c.pos n) (c.col x.1)).symm
    have haH : (affChart (c.xs n) (c.ys n)).2.1 '' QuantumZipper.H = QuantumZipper.H :=
      image_affChart (c.pos n)
    have hcomp := pullAdd_comp (U := hWin) (V := hWin) (W := C.image O)
      (f := (affChart (c.xs n) (c.ys n)).2.1) (g := fun w => w + Complex.I)
      (a := fun _ => 0) (b := fun _ => 0)
      (by rw [hH]; exact (isConformal_affChart (c.xs n) (c.pos n)).1)
      (fun p _ q _ h => mul_left_cancel₀ hys0 (add_left_cancel
        (show (c.xs n : ℂ) + c.ys n * p = c.xs n + c.ys n * q from h)))
      (by
        rw [hH]
        exact fun w hw => haH ▸ mem_image_of_mem _ hw)
      continuousOn_const
      ((differentiable_id.add_const Complex.I).differentiableOn)
      (fun p _ q _ h => add_right_cancel h)
      (fun w hw => by
        have h2 := himV hw
        rw [hV] at h2
        rw [hH]
        exact h2.1)
      continuousOn_const (c.col x.1)
    rw [hsc, moveField, hcomp]
    refine pullAdd_congr (fun w _ => rfl) (fun w _ => ?_) _
    simp
  have h2 : inverseField C k O (moveField (C.image O) Complex.I 0 (c.scaled n x.1)) =
      pullAdd O m (fun y => chi k * C.a (C.f y)) (c.col x.1) := by
    rw [h1, inverseField, coordField]
    rw [pullAdd_comp (U := hWin) (V := C.image O) (W := O) (f := u) (g := C.f)
      (a := fun _ => 0) (b := fun z => -chi k * -C.a (C.f z)) hud hui hum continuousOn_const
      (hfd.mono hOU) (hfi.mono hOU) (fun y hy => by rw [himg]; exact mem_image_of_mem _ hy)
      (by
        have h := haC.neg.const_smul (-chi k)
        exact h.congr fun _ _ => by simp [smul_eq_mul])]
    refine pullAdd_congr (fun w _ => rfl) (fun w _ => ?_) _
    ring
  -- restriction to the frame domain
  have h3 : pullAdd O m (fun y => chi k * C.a (C.f y)) (c.col x.1) =
      pullAdd O m (fun y => chi k * C.a (C.f y)) (restrictField (win D2) (c.col x.1)) := by
    have hD2H : win D2 ≤ hWin := by
      intro w hw
      have h4 : w ∈ D2 := interior_subset hw
      change w ∈ points hWin
      rw [hH]
      exact h4.1
    rw [← pullAdd_restrict hD2H (c.col x.1)]
    rw [pullAdd_comp (U := hWin) (V := win D2) (W := O) (f := id) (g := m)
      (a := fun _ => 0) (b := fun y => chi k * C.a (C.f y)) differentiableOn_id (injOn_id _)
      (fun w hw => hD2H hw) continuousOn_const hmd hmi
      (fun y hy => by rw [hD2pts]; exact hmD hy) (haC.const_smul (chi k))]
    refine pullAdd_congr (fun w _ => rfl) (fun w _ => ?_) _
    simp
  have h4 : pullAdd O m (fun y => chi k * C.a (C.f y))
        (coordField (win D2) c.F c.a (chi k) (shift x.1 (d.θ * (Seed.flow k 0 0).σ))) =
      pullAdd O (c.F ∘ m) (fun y => -chi k * c.a (m y) + chi k * C.a (C.f y))
        (shift x.1 (d.θ * (Seed.flow k 0 0).σ)) := by
    rw [coordField]
    exact pullAdd_comp (U := d.b.U) (V := win D2) (W := O) (f := c.F) (g := m)
      (a := fun z => -chi k * c.a z) (b := fun y => chi k * C.a (C.f y))
      (by rw [hD2pts]; exact hFd) (by rw [hD2pts]; exact hFi.mono subset_closure)
      (fun w hw => hFm (subset_closure (show w ∈ D2 by rwa [hD2pts] at hw)))
      (by
        rw [hD2pts]
        exact haD.const_smul (-chi k))
      hmd hmi (fun y hy => by rw [hD2pts]; exact hmD hy) (haC.const_smul (chi k)) _
  have hFmz : ∀ y ∈ points O, c.F (m y) = y + z := by
    intro y hy
    have h5 : y + z ∈ c.cap n '' trialDisk := by
      have h6 := hOU hy
      have h7 : points C.U = {w | w + z ∈ c.cap n '' trialDisk} := points_capU hgc hgO
      rw [h7] at h6
      exact h6
    obtain ⟨v, hv', h⟩ := h5
    have h8 : C.f y = v - Complex.I := capf_apply hgi hv' h
    change c.F (c.aff n (C.f y + Complex.I)) = y + z
    rw [h8, sub_add_cancel]
    exact h
  have h6 : pullAdd O (c.F ∘ m) (fun y => -chi k * c.a (m y) + chi k * C.a (C.f y))
        (shift x.1 (d.θ * (Seed.flow k 0 0).σ)) =
      pullAdd O (fun w => w + z) (fun _ => 0) (shift x.1 (d.θ * (Seed.flow k 0 0).σ)) := by
    refine pullAdd_congr (fun y hy => hFmz y hy) (fun y _ => ?_) _
    have h7 : C.a (C.f y) = c.a (m y) := rfl
    simp only [h7]
    ring
  have hzm : MapsTo (fun w => w + z) (points O) (points d.b.U) := by
    intro y hy
    change y + z ∈ points d.b.U
    rw [← hFmz y hy]
    exact hFm (subset_closure (hmD hy))
  have h8 : pullAdd O (fun w => w + z) (fun _ => 0)
        (shift x.1 (d.θ * (Seed.flow k 0 0).σ)) =
      moveField O z (d.θ * (Seed.flow k 0 0).σ) x.1 := by
    rw [← pullAdd_shift]
    rw [pullAdd_comp (U := d.b.U) (V := d.b.U) (W := O) (f := id) (g := fun w => w + z)
      (a := fun _ => d.θ * (Seed.flow k 0 0).σ) (b := fun _ => 0) differentiableOn_id (injOn_id _)
      (fun w hw => hw) continuousOn_const
      ((differentiable_id.add_const z).differentiableOn) (fun p _ q _ h => add_right_cancel h)
      hzm continuousOn_const, moveField]
    refine pullAdd_congr (fun w _ => rfl) (fun w _ => ?_) _
    simp
  rw [h2, h3, hx, h4, h6, h8]

end Transfer
end Items
end IGBlueprint.Lib.N27_1.Q025
