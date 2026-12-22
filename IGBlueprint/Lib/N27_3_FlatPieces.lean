import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3_FullSection
import IGBlueprint.Lib.N27_3_ZeroWindow
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N27_3_LandingAC
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_7

/-!
# Pieces for the flat boundary values of node 27.3

* `odd_zero_limit`: an odd harmonic continuation gives zero boundary values.
* `zero_pull`: the residual field, pulled back by a chart read from the report, lies in any set of
  full free law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem odd_zero_limit {r : ℝ} {g : ℂ → ℝ} (h : oddAcross r g) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨u, hu, heq, hodd⟩ := h
  have htb : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have h0 : u (t : ℂ) = 0 := by
    have h1 := hodd _ htb
    rw [show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t] at h1
    linarith
  have hc : ContinuousAt u (t : ℂ) := (hu _ htb).1.continuousAt
  have h2 : Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)]
    with w hw hwb
  exact heq ⟨hw, hwb⟩

/-- A pullback without correction only sees the restriction of the field. -/
theorem pullAdd_zero_restrict {U V W : Window} {f : ℂ → ℂ} (hm : MapsTo f (points W) (points V))
    (hv : V ≤ U) (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) (h : Fld U) :
    pullAdd W f (fun _ => 0) (restrictField V h) = pullAdd W f (fun _ => 0) h := by
  have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
  have h0' : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points W) := continuousOn_const
  have hcomp := N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := W) (f := id) (g := f)
    (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id (points V))
    (show MapsTo id (points V) (points U) from hv) h0 hd hi hm h0' h
  rw [← N21_2.pullAdd_id_restrict hv h, hcomp]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => zero_add _)

/-- The residual field of the report, restricted to the outside, is free. -/
theorem law_zero_of_shift {U A : Window} (hAU : A ≤ U) (hA : Greenian A) {m : ℂ → ℝ}
    (hm : Harmonic (points A) m) {M : Fld U} (hrep : Represents M (points A) m)
    {μ : Measure (Fld U)} (hl : μ.map (fun y => restrictField A (y + M)) = gffLaw A m) :
    μ.map (restrictField A) = gffLaw A (fun _ => 0) := by
  have hmc : ContinuousOn m (points A) := fun z hz =>
    (hm z hz).1.continuousAt.continuousWithinAt
  have hml : LocallyIntegrableOn m (points A) := hmc.locallyIntegrableOn A.isOpen.measurableSet
  have hM : restrictField A M = regular A m := by
    ext φ
    rw [N4_7.restrictField_apply hAU, N25_2.regular_apply (W := A) hml]
    have hsub : tsupport (asTest U φ) ⊆ points A := by
      have he : ((asTest U φ : Test U) : ℂ → ℝ) = (φ : ℂ → ℝ) :=
        funext fun z => N4_7.asTest_apply hAU φ z
      rw [he]
      exact φ.tsupport_subset
    rw [hrep _ hsub]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [N4_7.asTest_apply hAU φ z]
  have hadd : ∀ y : Fld U, restrictField A (y + M) = restrictField A y + regular A m := by
    intro y
    rw [← hM]
    ext φ
    show restrictField A (y + M) φ = restrictField A y φ + restrictField A M φ
    simp only [N4_7.restrictField_apply hAU]
    rfl
  have hr : Measurable (restrictField (U := U) A) := N25_2.measurable_restrictField hAU
  have h1 : (μ.map (restrictField A)).map (fun T => T + regular A m) = gffLaw A m := by
    rw [Measure.map_map (N25_2.measurable_add_fld _) hr, ← hl]
    congr 1
    funext y
    exact (hadd y).symm
  have h2 : (gffLaw A m).map (fun T => T - regular A m) = gffLaw A (fun _ => 0) := by
    have h3 := (N25_2.gff_iff hml).1 (N25_2.gff_gffLaw hA.2 hml)
    exact N25_2.map_eq_gffLaw_zero hA.2 h3.2.2
  rw [← h2, ← h1, Measure.map_map (N25_2.measurable_sub_fld _) (N25_2.measurable_add_fld _)]
  have : (fun T : Fld A => T - regular A m) ∘ (fun T => T + regular A m) = id := by
    funext T
    exact add_sub_cancel_right T _
  rw [this, Measure.map_id]

/-- The residual field pulled back by a chart read from the report lies in any set of full free
law on the small window. -/
theorem zero_pull {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    [IsProbabilityMeasure P] (z : Fin 2 → ℂ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    {W : Window} (T G : Store d.U → ℂ → ℂ)
    (hT : Measurable fun p : Store d.U × ℂ => T p.1 p.2) (hG : ∀ w, Measurable fun r => G r w)
    (S : Set (Fld W)) (hSm : MeasurableSet S)
    (hS : ∀ᵐ y ∂(gffLaw hWin (fun _ => 0)).map (restrictField W), y ∈ S) :
    ∀ᵐ x ∂P, Greenian (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x))) →
      (∃ m : ℂ → ℝ, Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m ∧
        Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m) →
      ∀ C : Corridor, C.obs = W → C.fits (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x))) →
        EqOn C.f (T (R x)) (points W) → (∀ w ∈ points W, G (R x) (T (R x) w) = w) →
        pullAdd W (T (R x)) (fun _ => 0) (h x - M x) ∈ S := by
  obtain ⟨hRm, -, -, hYm, hcond⟩ := hs
  set D : Store d.U → Set ℂ := fun r => {v | G r v ∈ points W ∧ T r (G r v) = v} with hDdef
  have hD : ∀ v, MeasurableSet {r | v ∈ D r} := fun v =>
    ((hG v) W.isOpen.measurableSet).inter
      (measurableSet_eq_fun (hT.comp (measurable_id.prodMk (hG v))) measurable_const)
  obtain ⟨E, hE, hEeq⟩ := N4_6FieldCode.exists_pullAdd_version (U := d.U) (V := W) (F := T)
    (G := G) (D := D) (b := fun _ _ => 0) hD hG measurable_const
  have hsec := full_section (P := P) (R := R) (D := fun x => h x - M x) hRm.aemeasurable hYm
    (A := E ⁻¹' S) (hE hSm)
  filter_upwards [hsec, hcond] with x hx hcx
  intro hAg ⟨m, hm, hrep⟩ C hCo hCf hfT hGT
  set A := Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)) with hA
  have hAU : A ≤ d.U := N25_1.outside_le d.U z (γ x) (cuts d.U z c (γ x))
  have hlaw := law_zero_of_shift hAU hAg hm hrep (hcx hAU hAg (M x) m hm hrep)
  have hfit := hCf
  subst hCo
  obtain ⟨-, -, -, -, -, -, hsub, -, -, -, hdo, hio, hmo, -, -⟩ := hfit
  have hWo : points C.obs ⊆ points C.outer := hsub
  have hd : DifferentiableOn ℂ (T (R x)) (points C.obs) := (hdo.mono hWo).congr hfT.symm
  have hi : InjOn (T (R x)) (points C.obs) := (hio.mono hWo).congr hfT
  have hmaps : MapsTo (T (R x)) (points C.obs) (points A) := (hmo.mono_left hWo).congr hfT
  have hEx : ∀ y, E (R x, y) = pullAdd C.obs (T (R x)) (fun _ => 0) y := by
    intro y
    refine hEeq (R x) hd hi (hmaps.mono_right hAU) continuousOn_const hGT ?_ y
    ext v
    constructor
    · intro hv
      exact ⟨G (R x) v, hv.1, hv.2⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hGT u hu]; exact hu
      · rw [hGT u hu]
  have hz := zero_window (C := C) (V := A) hCf
  have hCA : pullAdd (U := A) C.obs C.f (fun _ => 0)
      = pullAdd C.obs (T (R x)) (fun _ => 0) := by
    funext y
    exact N4_6FieldRead.pullAdd_congr_on _ (fun v hv => hfT hv) (fun _ _ => rfl)
  have hae : ∀ᵐ y ∂condDistrib (fun x => h x - M x) R P (R x), (R x, y) ∈ E ⁻¹' S := by
    have hpm : Measurable (pullAdd (U := A) C.obs (T (R x)) (fun _ => 0)) := by
      have := measurable_coordField (V := A) (W := C.obs) (f := T (R x)) (a := fun _ => 0)
        hd hi hmaps continuousOn_const 0
      simpa [coordField] using this
    rw [hCA] at hz
    have h1 := hz.ae_le hS
    have h2 : ∀ᵐ y ∂gffLaw A (fun _ => 0), pullAdd C.obs (T (R x)) (fun _ => 0) y ∈ S :=
      ae_of_ae_map hpm.aemeasurable h1
    rw [← hlaw] at h2
    have h3 := ae_of_ae_map (N25_2.measurable_restrictField hAU).aemeasurable h2
    filter_upwards [h3] with y hy
    show E (R x, y) ∈ S
    rw [hEx, ← pullAdd_zero_restrict hmaps hAU hd hi]
    exact hy
  have := hx hae
  rwa [Set.mem_preimage, hEx] at this

end IGBlueprint.Lib.N27_3
