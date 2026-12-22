import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3ArmChart
import IGBlueprint.Lib.N27_3_MeanCode
import IGBlueprint.Lib.N27_3MeanPoint
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N27_3_ReportGeometry
import IGBlueprint.Lib.N27_3_BufferCorridor
import IGBlueprint.Lib.N27_3_InverseCode
import IGBlueprint.Lib.N27_3_LandingAC
import IGBlueprint.Lib.N27_3_LandingCode
import IGBlueprint.Lib.N27_3_MeanRecover
import IGBlueprint.Lib.N25_6Tested
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2Y

/-!
Transfer of the observed field of a panel to the gate law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem ae_zbAdmissible_cuts {d : Background} {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ}
    {h : Ω → Fld d.U} {γ : Ω → Fin 2 → Ray} (hk : flowing k)
    (hF : OrdinaryFamily d k P z θ h γ) (c : CutCode) :
    ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x))) := by
  obtain ⟨hcont, hcons, -⟩ := N25_1.ordinaryFamily_ray_regularity hF N25_1.n22_1_hyp
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  exact N25_1.ae_zbAdmissible_outside (b := d) (p := .flow k 0 0) hp hF.2.1 (θ := θ) (h := h)
    (s := fun x => cuts d.U z c (γ x)) hF.2.2.2.2.1 hcont hcons (j₀ := 0)
    (Eventually.of_forall fun x => by simp [cuts])
    (Eventually.of_forall fun x => ⟨(c 0).2, min_le_right _ _⟩)

theorem coordField_restrict {U V W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hm : MapsTo f (points W) (points V)) (hv : V ≤ U) (hd : DifferentiableOn ℂ f (points W))
    (hi : InjOn f (points W)) (ha : ContinuousOn a (points W)) (σ : ℝ) (h : Fld U) :
    coordField W f a σ (restrictField V h) = coordField W f a σ h := by
  unfold coordField
  have hb : ContinuousOn (fun z => -σ * a z) (points W) := continuousOn_const.mul ha
  have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
  have hcomp := N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := W) (f := id) (g := f)
    (a := fun _ => (0 : ℝ)) (b := fun z => -σ * a z) differentiableOn_id (injOn_id (points V))
    (show MapsTo id (points V) (points U) from hv) h0 hd hi hm hb h
  rw [← N21_2.pullAdd_id_restrict hv h, hcomp]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => zero_add _)

theorem restrictField_restrict {U V W : Window} (hWV : W ≤ V) (hv : V ≤ U) (h : Fld U) :
    restrictField W (restrictField V h) = restrictField W h := by
  rw [← N21_2.pullAdd_id_restrict hv h,
    N21_2.restrictField_pullAdd hWV differentiableOn_id (injOn_id (points V))
      (show MapsTo id (points V) (points U) from hv) continuousOn_const]
  exact N21_2.pullAdd_id_restrict (hWV.trans hv) h

theorem mean_flats (hk : flowing k) (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) :
    ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ m : ℂ → ℝ, Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m →
            Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m →
          ∀ i, ∀ t ∈ Ioo (-(ρ' i)) (ρ' i),
            Tendsto (fun w => m (K.m (R x, w)) - chi k * K.arg (R x, w)
                - (armGate k sw θ j).steps.mean w)
              (𝓝[H] ((spot sw i + t : ℝ) : ℂ)) (𝓝 0) := by
  obtain ⟨F, A, hFm, hAm, hch⟩ := ownArm_chart hk d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha
    S sw pole hpole K j
  have : Countable listedNests := countable_listedNests.to_subtype
  have hcode : ∀ᵐ x ∂P, ∀ (i : Fin 2) (n : ℚ × ℚ) (N : listedNests) (m : ℕ) (r₀ x₀ x1 r1 : ℚ),
      (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
      ∀ ρ' : Fin 2 → ℝ,
        (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
        ∀ mn : ℂ → ℝ, Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) mn →
          Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) mn →
        ∀ t ∈ Ioo (-(ρ' i)) (ρ' i), MeanGood k d z γ c R K F A i (j i) (ρ' i) n N.1 m r₀ x₀ x1 r1 x t →
          Tendsto (fun w => mn (K.m (R x, w)) - chi k * K.arg (R x, w)
              - (armGate k sw θ j).steps.mean w)
            (𝓝[H] ((spot sw i + t : ℝ) : ℂ)) (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun N =>
      ae_all_iff.2 fun m => ae_all_iff.2 fun r₀ => ae_all_iff.2 fun x₀ =>
      ae_all_iff.2 fun x1 => ae_all_iff.2 fun r1 => ?_
    exact mean_code hk d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw pole hpole K j
      F A hFm hAm i n N.1 (valid_of_listed N.2) m r₀ x₀ x1 r1
  have hpt := mean_point hk d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw pole hpole K j
    F A hch
  filter_upwards [hcode, hpt] with x hx hy
  intro hreg hend hR htip hord ρ' hfl mn hmn hrep i t ht
  obtain ⟨n, N, hN, m, r₀, x₀, x1, r1, hg⟩ := hy hreg hend hR htip hord ρ' hfl i t ht
  exact hx i n ⟨N, hN⟩ m r₀ x₀ x1 r1 hreg hend hR htip hord ρ' hfl mn hmn hrep t ht hg

theorem fieldTransfer (hk : flowing k) (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) (W : Window) (hW : W ≤ hWin)
    (hWc : IsConnected (points W)) (hWk : IsCompact (closure (points W))) :
    ∃ J : Store d.U × Fld d.U → Fld W, Measurable J ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          NearSpots W sw ρ' →
          coordField W (fun w => K.m (R x, w)) (fun w => K.arg (R x, w)) (chi k)
              (restrictField V (h x)) = J (R x, h x - M x) ∧
            (condDistrib (fun y => h y - M y) R P (R x)).map (fun Y => J (R x, Y)) ≪
              (armGate k sw θ j).steps.law.map (restrictField W) := by
  have hsub : ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
      (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
      R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) → R x ∈ TipReports z c U' a →
      MapsTo (fun w => K.m (R x, w)) H (points (Schedule.outside d.U z (γ x)
        (cuts d.U z c (γ x)))) := by
    refine Eventually.of_forall fun x hreg hn hR hT => ?_
    have hU'V : U' ≤ V := fun w hw => hUV (subset_closure hw)
    have hgeo := report_geometry (U := d.U) (U' := U') (z := z) (c := c) (y := γ x)
      (M := d.gauge.pin (M x)) (a := a) (ρ := ρ) (hU'V.trans hV) hreg hn (hR ▸ hT)
    rw [← hR] at hgeo
    exact fun w hw => hgeo.1 ((K.chart (R x)).2.1.mapsTo hw)
  have hmean := mean_flats hk d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw
    pole hpole K j
  obtain ⟨N, hN, hNae⟩ := mean_recover_of hk d P z θ h γ hF U' c R M hs a ρ S sw pole K j
    hsub hmean
  have hmf : ∀ w : ℂ, Measurable fun r => K.m (r, w) := fun w =>
    K.measm.comp (measurable_id.prodMk measurable_const)
  obtain ⟨g, hg, hginv⟩ := univalent_inverse (X := Store d.U) (fun r w => K.m (r, w)) hmf
  obtain ⟨J, hJ, hJeq⟩ := landing_code (X := Store d.U) (U := d.U) (W := W)
    (f := fun r w => K.m (r, w)) (g := g) (a := fun r w => K.arg (r, w)) (M := N) k
    K.measm hg K.measa hN
  refine ⟨J, hJ, ?_⟩
  obtain ⟨hRm, hRae, hsplit, hYm, hcond⟩ := hs
  have hharm := hsplit.2.2.2.1
  have hZB := ae_zbAdmissible_cuts hk hF c
  filter_upwards [hNae, hmean, hharm, hcond, hZB] with x hNx hmx hHx hCx hZB
  intro hreg hn hR hT hO ρ' hfl hnear
  set A := Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)) with hA
  have hU'V : U' ≤ V := fun w hw => hUV (subset_closure hw)
  have hgeo := report_geometry (U := d.U) (U' := U') (z := z) (c := c) (y := γ x)
    (M := d.gauge.pin (M x)) (a := a) (ρ := ρ) (hU'V.trans hV) hreg hn (hR ▸ hT)
  rw [← hR, ← hA] at hgeo
  obtain ⟨hdom, htr⟩ := hgeo
  obtain ⟨hKd, hKb, hKl, -, -⟩ := K.chart (R x)
  have hKi : InjOn (fun w => K.m (R x, w)) H := hKb.injOn
  have hGood : GoodReport z c U' a (R x) := hT.1
  have hKU' : MapsTo (fun w => K.m (R x, w)) H (points U') := by
    intro w hw
    have h1 := hKb.mapsTo hw
    unfold reportDomain at h1
    rw [if_pos hGood] at h1
    exact (connectedComponentIn_subset _ _ h1).1
  have hKA : MapsTo (fun w => K.m (R x, w)) H (points A) := fun w hw =>
    hdom (hKb.mapsTo hw)
  have hAU : A ≤ d.U := N25_1.outside_le d.U z (γ x) (cuts d.U z c (γ x))
  have hIH : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hAg : Greenian A := by
    exact ⟨⟨_, hKA hIH⟩, hZB⟩
  have hρ' : ∀ i, 0 < ρ' i := fun i => (hfl i).1.1
  have hne : spot sw 0 ≠ spot sw 1 := by cases sw <;> simp [spot]
  have hbd : ∀ i, ∀ t : ℝ, |t - spot sw i| < ρ' i → ∀ C ⊆ points A, IsCompact C →
      ∀ᶠ w in 𝓝[H] (t : ℂ), K.m (R x, w) ∉ C := by
    intro i t ht C hC hCk
    obtain ⟨-, -, -, -, -, hlim, -⟩ := (hfl i).1
    have ht' : t - spot sw i ∈ Ioo (-(ρ' i)) (ρ' i) := abs_lt.1 ht
    obtain ⟨p, hp, hpt⟩ := hlim _ ht'
    have hshift : Tendsto (fun w => w - (spot sw i : ℂ)) (𝓝[H] (t : ℂ))
        (𝓝[H] ((t - spot sw i : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      · rw [Complex.ofReal_sub]
        exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · show (0 : ℝ) < (w - (spot sw i : ℂ)).im
        have : (0 : ℝ) < w.im := hw
        simpa using this
    have h2 : Tendsto (fun w => K.m (R x, w)) (𝓝[H] (t : ℂ)) (𝓝 (p + z i)) := by
      refine ((hpt.comp hshift).add_const (z i)).congr fun w => ?_
      simp
    have h3 : p + z i ∉ C := fun hc => htr i p hp (hC hc)
    exact h2.eventually (hCk.isClosed.isOpen_compl.mem_nhds h3)
  obtain ⟨C, hCf, hCa, hCfit, hWC, hCc⟩ := buffered_corridor (A := A) hAg hKd hKi hKA hKl
    (x₀ := spot sw) (ρ := ρ') hρ' hne hbd hW hWc hWk hnear
  obtain ⟨mf, hmfh, hmfr⟩ := hHx
  have hbv : (armGate k sw θ j).steps.valid := (armGate_valid k sw θ j).1
  have hmatch : C.matched k ((armGate k sw θ j).steps.word k 0 0) mf := by
    intro t ht
    obtain ⟨i, hi⟩ := hCc t ht
    refine ⟨ρ' i - |t - spot sw i|, by linarith, fun s hs => ?_⟩
    have hs' : s - spot sw i ∈ Ioo (-(ρ' i)) (ρ' i) := by
      refine abs_lt.1 ?_
      have h1 : |s - t| < ρ' i - |t - spot sw i| := by
        rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc |s - spot sw i| ≤ |s - t| + |t - spot sw i| := abs_sub_le _ _ _
        _ < ρ' i := by linarith
    have h4 := hmx hreg hn hR hT hO ρ' hfl mf hmfh hmfr i _ hs'
    have he : (spot sw i + (s - spot sw i) : ℝ) = s := by ring
    rw [he] at h4
    refine h4.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have h5 := N42_1WordField.word_mean hbv hk.1 0 0 hw
    rw [hCf, hCa]
    dsimp only
    rw [h5]
    simp only [Complex.ofReal_zero, add_zero, zero_mul]
  have hcomp := N25_6.corridor_comparison k hk C A _ mf hCfit
    (N5_2.word_ordered _ _ _ _) hmfh hmatch
  have hlaw := hCx hAU hAg (M x) mf hmfh hmfr
  have hac := landing_ac (U := d.U) (V := A) hAU hCfit hk.1 hbv hcomp hlaw
  have hWmaps : MapsTo (fun w => K.m (R x, w)) (points W) (points d.U) := fun w hw =>
    hV (hU'V (hKU' (hW hw)))
  have hWd := hKd.mono (show points W ⊆ H from hW)
  have hWi := hKi.mono (show points W ⊆ H from hW)
  have hWl : Lift (points W) (fun w => K.m (R x, w)) (fun w => K.arg (R x, w)) :=
    ⟨hKl.1.mono hW, fun w hw => hKl.2 w (hW hw)⟩
  have hJx := hJeq (R x) hWd hWi hWmaps hWl (fun w hw => hginv (R x) hKd hKi w (hW hw))
  have hMN : M x = N (R x) := hNx hreg hn hR hT hO ρ' hfl
  constructor
  · rw [hJx, ← hMN, sub_add_cancel]
    exact coordField_restrict (fun w hw => hU'V (hKU' (hW hw))) hV hWd hWi hWl.1 (chi k) (h x)
  · have hCobs : points C.obs ⊆ H := by
      obtain ⟨-, -, houterH, -, -, -, hsub, -⟩ := hCfit
      exact hsub.trans houterH
    have hWobs : W ≤ C.obs := hWC
    set μ := condDistrib (fun y => h y - M y) R P (R x) with hμ
    set G : Fld d.U → Fld C.obs := fun Y => coordField C.obs C.f C.a (chi k) (Y + M x) with hG
    obtain ⟨-, -, -, -, -, -, hsub, -, -, -, hdo, hio, hmo, hlo, -⟩ := hCfit
    have hd' := hdo.mono hsub
    have hi' := hio.mono hsub
    have hm' : MapsTo C.f (points C.obs) (points d.U) := fun w hw => hAU (hmo (hsub hw))
    have ha' : ContinuousOn C.a (points C.obs) := hlo.1.mono hsub
    have hGm : Measurable G :=
      (measurable_coordField hd' hi' hm' ha' (chi k)).comp (N25_2.measurable_add_fld (M x))
    have hfun : (fun Y => J (R x, Y)) = restrictField W ∘ G := by
      funext Y
      rw [hJx Y, ← hMN, Function.comp_apply]
      show coordField W _ _ (chi k) (Y + M x) = restrictField W (pullAdd C.obs C.f _ (Y + M x))
      rw [N21_2.restrictField_pullAdd hWobs hd' hi' hm'
        (show ContinuousOn (fun z => -chi k * C.a z) (points C.obs) from
          continuousOn_const.mul ha'), hCf, hCa]
      rfl
    have hrW : Measurable (restrictField (U := C.obs) W) := N25_2.measurable_restrictField hWobs
    have h1 : μ.map (fun d' => coordField C.obs C.f C.a (chi k) (d' + M x)) = μ.map G := rfl
    have h2 := (h1 ▸ hac).map hrW
    rw [hfun, ← Measure.map_map hrW hGm]
    refine h2.trans ((Measure.absolutelyContinuous_of_le (le_of_eq ?_)))
    have hC0 : Measurable (restrictField (U := hWin) C.obs) :=
      N25_2.measurable_restrictField (fun w hw => hCobs hw)
    rw [Measure.map_map hrW hC0]
    congr 1
    funext h'
    exact restrictField_restrict hWobs (fun w hw => hCobs hw) h'

end IGBlueprint.Lib.N27_3
