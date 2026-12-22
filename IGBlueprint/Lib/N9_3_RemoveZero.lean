import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripEdges
import IGBlueprint.Lib.Koebe

set_option autoImplicit false

/-! 9.3/55. Remove the zero of the strip ratio at one interior point. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem im_nonneg_of_mem_closure_half {w : ℂ} (hw : pt w ∈ closure half) : 0 ≤ w.im := by
  rcases N7_3.closure_half_cases .left hw with h | h | ⟨z, hz, h⟩ | h | h
  · exact absurd h (OnePoint.coe_ne_infty w)
  · rw [OnePoint.coe_injective h]; simp
  · rw [OnePoint.coe_injective h]
    exact le_of_lt (show 0 < z.im from hz)
  · obtain ⟨x, _, hx⟩ := h
    rw [← OnePoint.coe_injective hx]; simp
  · obtain ⟨x, _, hx⟩ := h
    rw [← OnePoint.coe_injective hx]; simp

theorem continuousOn_value_of_ne {s : Set Sph} (hs : ∀ p ∈ s, p ≠ pole) : ContinuousOn value s := by
  intro p hp
  have hne := hs p hp
  obtain ⟨w, rfl⟩ : ∃ w, p = pt w := ⟨value p, (N17_2Chart.pt_value hne).symm⟩
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt value ((w : ℂ) : OnePoint ℂ)
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem T_value {z : Sph} (hz : z ∈ closure half) :
    HydroBdry.T z ≠ pole ∧ (z ≠ pt Complex.I → value (HydroBdry.T z) ≠ 0) := by
  induction z using OnePoint.rec with
  | infty =>
    change HydroBdry.T pole ≠ pole ∧ (pole ≠ pt Complex.I → value (HydroBdry.T pole) ≠ 0)
    rw [HydroBdry.T_pole]
    exact ⟨OnePoint.coe_ne_infty _, fun _ => one_ne_zero⟩
  | coe w =>
    change HydroBdry.T (pt w) ≠ pole ∧ (pt w ≠ pt Complex.I → value (HydroBdry.T (pt w)) ≠ 0)
    have hw : w + Complex.I ≠ 0 :=
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (im_nonneg_of_mem_closure_half hz)
    rw [HydroBdry.T_pt hw]
    refine ⟨OnePoint.coe_ne_infty _, fun h => ?_⟩
    show QuantumZipper.CA.cayley w ≠ 0
    have : w - Complex.I ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
    exact div_ne_zero this hw

theorem continuousOn_value_T :
    ContinuousOn (fun z => value (HydroBdry.T z)) (closure half) :=
  (continuousOn_value_of_ne (s := HydroBdry.T '' closure half) (by
    rintro _ ⟨z, hz, rfl⟩; exact (T_value hz).1)).comp
    HydroBdry.T.continuous.continuousOn (mapsTo_image _ _)

theorem RemoveZero {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) {b : ℂ}
    (hb : pt b ∉ closure U) :
    ∃ F : Sph → ℂ, ContinuousOn F (closure half) ∧ (∀ z ∈ closure half, F z ≠ 0) ∧
      ∀ z ∈ closure half, z ≠ pt Complex.I →
        F z * value (HydroBdry.T z) = (if f z = pole then (1:ℂ) else
          (value (f z) - localCoord f Complex.I) / (value (f z) - b)) := by
  obtain ⟨himg, _, _, _⟩ := StripEdges hf
  have hinj : InjOn f (closure half) := hf.2
  have hfp : f pole = pole := hf.1.2.2
  have hfin : ∀ w : ℂ, pt w ∈ closure half → f (pt w) ≠ pole := by
    intro w hw h
    exact OnePoint.coe_ne_infty w (hinj hw N1_1.pole_mem_closure_half (h.trans hfp.symm))
  have hIH : Complex.I ∈ QuantumZipper.H := by
    show 0 < Complex.I.im
    simp
  have hIhalf : pt Complex.I ∈ half := ⟨_, hIH, rfl⟩
  have hIcl : pt Complex.I ∈ closure half := subset_closure hIhalf
  set a := localCoord f Complex.I with ha
  have hfa : f (pt Complex.I) = pt a := (N17_2Chart.pt_value (hfin _ hIcl)).symm
  have hmem : ∀ z ∈ closure half, f z ∈ closure U := fun z hz =>
    himg ▸ mem_image_of_mem f hz
  have hab : a - b ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hb (h ▸ hfa ▸ hmem _ hIcl)
  set G : Sph → ℂ := fun z => 1 + (b - a) * value (toPole b (f z)) with hG
  have hGc : ContinuousOn G (closure half) := by
    have h1 : ContinuousOn (fun z => toPole b (f z)) (closure half) :=
      (toPole b).continuous.comp_continuousOn hf.1.1.2
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine (continuousOn_value_of_ne (s := (fun z => toPole b (f z)) '' closure half) ?_).comp h1
      (mapsTo_image _ _)
    rintro _ ⟨z, hz, rfl⟩ h
    have h2 : toPole b (f z) = toPole b (pt b) := h.trans (toPole_self b).symm
    exact hb ((toPole b).injective h2 ▸ hmem z hz)
  have hGv : ∀ z ∈ closure half, G z = (if f z = pole then (1:ℂ) else
      (value (f z) - a) / (value (f z) - b)) := by
    intro z hz
    show 1 + (b - a) * value (toPole b (f z)) = _
    by_cases h : f z = pole
    · rw [if_pos h, h, toPole_pole]
      show 1 + (b - a) * 0 = 1
      ring
    · rw [if_neg h]
      set y := value (f z) with hy
      have e : f z = pt y := (N17_2Chart.pt_value h).symm
      have hyb : y - b ≠ 0 := by
        rw [sub_ne_zero]
        intro hh
        exact hb (hh ▸ e ▸ hmem z hz)
      rw [e, toPole_apply_pt, invert_pt_of_ne hyb]
      show 1 + (b - a) * (y - b)⁻¹ = (y - a) / (y - b)
      field_simp
      ring
  have hGz : ∀ z ∈ closure half, z ≠ pt Complex.I → G z ≠ 0 := by
    intro z hz hne
    rw [hGv z hz]
    split_ifs with h
    · exact one_ne_zero
    · have e : f z = pt (value (f z)) := (N17_2Chart.pt_value h).symm
      refine div_ne_zero (sub_ne_zero.2 fun hh => hne ?_) (sub_ne_zero.2 fun hh => ?_)
      · exact hinj hz hIcl (by rw [e, hh, hfa])
      · exact hb (hh ▸ e ▸ hmem z hz)
  set φ : ℂ → ℂ := localCoord f with hφ
  have hHo : IsOpen (QuantumZipper.H) := isOpen_lt continuous_const Complex.continuous_im
  have hφd : DifferentiableOn ℂ φ QuantumZipper.H := by
    intro w hw
    have h1 : pt w ∈ half := ⟨w, hw, rfl⟩
    exact (hf.1.1.1.2.2.2.2 w h1 (hfin w (subset_closure h1))).differentiableWithinAt
  have hφe : ∀ w ∈ QuantumZipper.H, f (pt w) = pt (φ w) := fun w hw =>
    (N17_2Chart.pt_value (hfin w (subset_closure ⟨w, hw, rfl⟩))).symm
  have hφi : InjOn φ QuantumZipper.H := by
    intro w hw v hv h
    have h1 : pt w ∈ closure half := subset_closure ⟨w, hw, rfl⟩
    have h2 : pt v ∈ closure half := subset_closure ⟨v, hv, rfl⟩
    exact OnePoint.coe_injective (hinj h1 h2 ((hφe w hw).trans ((congrArg pt h).trans (hφe v hv).symm)))
  have hd : deriv φ Complex.I ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hφd hφi hIH
  set c : ℂ := deriv φ Complex.I * (2 * Complex.I) / (a - b) with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero hd (mul_ne_zero two_ne_zero Complex.I_ne_zero)) hab
  set F : Sph → ℂ := fun z => if z = pt Complex.I then c else G z / value (HydroBdry.T z) with hF
  have hFne : ∀ z, z ≠ pt Complex.I → F z = G z / value (HydroBdry.T z) := fun z h => if_neg h
  have hFI : F (pt Complex.I) = c := if_pos rfl
  have hFc : ContinuousOn F (closure half) := by
    intro z hz
    by_cases h : z = pt Complex.I
    · subst h
      refine ContinuousAt.continuousWithinAt ?_
      show ContinuousAt F ((Complex.I : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe, ← continuousWithinAt_compl_self]
      change Tendsto (F ∘ ((↑) : ℂ → OnePoint ℂ)) (𝓝[≠] Complex.I) (𝓝 (F (pt Complex.I)))
      rw [hFI]
      have h1 : Tendsto (slope φ Complex.I) (𝓝[≠] Complex.I) (𝓝 (deriv φ Complex.I)) :=
        ((hφd _ hIH).differentiableAt (hHo.mem_nhds hIH)).hasDerivAt.tendsto_slope
      have h2 : Tendsto (fun w => (w + Complex.I) / (φ w - b)) (𝓝[≠] Complex.I)
          (𝓝 ((Complex.I + Complex.I) / (a - b))) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact ((continuous_id.add continuous_const).tendsto _).div
          ((((hφd _ hIH).differentiableAt (hHo.mem_nhds hIH)).continuousAt.tendsto).sub
            tendsto_const_nhds) hab
      have h3 := h1.mul h2
      have e : deriv φ Complex.I * ((Complex.I + Complex.I) / (a - b)) = c := by
        rw [hc]; ring
      rw [e] at h3
      refine h3.congr' ?_
      have hev : ∀ᶠ w in 𝓝[≠] Complex.I, w ∈ QuantumZipper.H ∧ w ≠ Complex.I :=
        (eventually_nhdsWithin_of_eventually_nhds (hHo.mem_nhds hIH)).and
          self_mem_nhdsWithin
      filter_upwards [hev] with w hw
      have hwI : w - Complex.I ≠ 0 := sub_ne_zero.2 hw.2
      have hwI' : w + Complex.I ≠ 0 :=
        QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < w.im from hw.1))
      have hne : pt w ≠ pt Complex.I := fun hh => hw.2 (OnePoint.coe_injective hh)
      have hwcl : pt w ∈ closure half := subset_closure ⟨w, hw.1, rfl⟩
      have hyb : φ w - b ≠ 0 := by
        rw [sub_ne_zero]
        intro hh
        exact hb (hh ▸ hφe w hw.1 ▸ hmem _ hwcl)
      show slope φ Complex.I w * ((w + Complex.I) / (φ w - b)) = F (pt w)
      rw [hFne _ hne, hGv _ hwcl, if_neg (hfin w hwcl), HydroBdry.T_pt hwI']
      show slope φ Complex.I w * ((w + Complex.I) / (φ w - b))
        = (φ w - a) / (φ w - b) / ((w - Complex.I) / (w + Complex.I))
      rw [slope_def_field, ← ha]
      field_simp
    · have hO : ∀ᶠ y in 𝓝[closure half] z, y ≠ pt Complex.I :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds h)
      have h1 : ContinuousWithinAt (fun y => G y / value (HydroBdry.T y)) (closure half) z :=
        (hGc z hz).div (continuousOn_value_T z hz) ((T_value hz).2 h)
      exact h1.congr_of_eventuallyEq (hO.mono fun y hy => hFne y hy) (hFne z h)
  refine ⟨F, hFc, fun z hz => ?_, fun z hz hne => ?_⟩
  · by_cases h : z = pt Complex.I
    · rw [h, hFI]; exact hc0
    · rw [hFne _ h]
      exact div_ne_zero (hGz z hz h) ((T_value hz).2 h)
  · rw [hFne _ hne, div_mul_cancel₀ _ ((T_value hz).2 hne)]
    exact hGv z hz

end IGBlueprint.Lib.N9_3
