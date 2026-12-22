import IGBlueprint.Lib.N27_3_MeanDefs
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N27_3_MeanBoundary
import IGBlueprint.Lib.N27_3_InverseOn
import IGBlueprint.Lib.N27_3_ArmIdentity
import IGBlueprint.Lib.N27_3_FlatDiff
import IGBlueprint.Lib.N27_3_FlatPieces
import IGBlueprint.Lib.N27_3_OwnMember
import IGBlueprint.Lib.N27_3_OwnTests
import IGBlueprint.Lib.N27_3_CollarTest
import IGBlueprint.Lib.N27_3_ZeroWindow
import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_3_ReportGeometry
import IGBlueprint.Lib.N27_1LiftComp
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N25_6GroundedRepresentative

/-! # Node 27.3: the mean limit on one countable choice

For one countable choice of collar inverse, chart and test scales the continuation mean of the
saved past, turned by the panel, differs from the gate mean by a term that vanishes at the flat
points of the choice. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open InteractingSLE

private theorem points_half (r : ℝ) : points (hCap r) = halfDisk r :=
  (isOpen_halfPlane.inter isOpen_ball).interior_eq

/-- The pullback by a real translation is measurable. -/
theorem measurable_pull_shift {U V : Window} (x1 : ℝ)
    (hm : MapsTo (fun w => w + (x1 : ℂ)) (points V) (points U)) :
    Measurable (pullAdd V (fun w => w + (x1 : ℂ)) (fun _ => 0) : Fld U → Fld V) := by
  have hD : ∀ z : ℂ, MeasurableSet
      {_u : Unit | z ∈ (fun w => w + (x1 : ℂ)) '' points V} := by
    intro z
    by_cases hz : z ∈ (fun w => w + (x1 : ℂ)) '' points V <;> simp [hz]
  obtain ⟨E, hE, hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := U) (V := V)
    (F := fun (_ : Unit) w => w + (x1 : ℂ)) (G := fun (_ : Unit) v => v - (x1 : ℂ))
    (b := fun _ _ => 0) hD (fun _ => measurable_const) measurable_const
  have h : (pullAdd V (fun w => w + (x1 : ℂ)) (fun _ => 0) : Fld U → Fld V)
      = fun y => E ((), y) := by
    funext y
    exact (hEe () (differentiable_id.add_const _).differentiableOn
      (add_left_injective _).injOn hm continuousOn_const
      (fun z _ => add_sub_cancel_right z _) rfl y).symm
  rw [h]
  exact hE.comp (measurable_const.prodMk measurable_id)

/-- The corridor from the half disk of radius `2r` with observation the half disk of radius `r`. -/
theorem half_fits {r : ℝ} (hr : 0 < r) {A : Window} (hA : Greenian A) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points (hCap (2 * r)))) (hi : InjOn f (points (hCap (2 * r))))
    (hm : MapsTo f (points (hCap (2 * r))) (points A)) (hl : Lift (points (hCap (2 * r))) f a)
    (he : ∀ t : ℝ, |t| < 3 * r / 2 → ∀ C ⊆ points A, IsCompact C →
      ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ C) :
    (⟨hCap (2 * r), hCap r, -r / 2, r / 2, f, a⟩ : Corridor).fits A := by
  have hreg : ∀ s : ℝ, 0 < s → IsRegion (points (hCap s)) := by
    intro s hs
    rw [points_half]
    refine ⟨isOpen_halfPlane.inter isOpen_ball, ?_⟩
    refine ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) s)).isConnected
      ⟨((s / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((s / 2 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.mul_I_im, Complex.ofReal_re]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have hcl : closure (points (hCap r)) ⊆ closedBall (0 : ℂ) r := by
    rw [points_half]
    exact (closure_mono inter_subset_right).trans closure_ball_subset_closedBall
  have h2 : closedBall (0 : ℂ) r ∩ H ⊆ points (hCap (2 * r)) := by
    rw [points_half]
    refine fun z hz => ⟨hz.2, ?_⟩
    exact closedBall_subset_ball (by linarith) hz.1
  have hsub : points (hCap r) ⊆ points (hCap (2 * r)) := by
    rw [points_half, points_half]
    exact inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hcon : Ioo (-r) r ⊆ {x : ℝ | (x : ℂ) ∈ closure (points (hCap r))} := by
    intro t ht
    show (t : ℂ) ∈ closure (points (hCap r))
    have hlim : Tendsto (fun e : ℝ => (t : ℂ) + (e : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
      have h : Continuous fun e : ℝ => (t : ℂ) + (e : ℂ) * Complex.I := by fun_prop
      have h' := h.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    have hball : ∀ᶠ e : ℝ in 𝓝[>] 0, (t : ℂ) + (e : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
      refine hlim.eventually (isOpen_ball.mem_nhds ?_)
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ht
    filter_upwards [hball, self_mem_nhdsWithin] with e he1 he2
    rw [points_half]
    refine ⟨?_, he1⟩
    show 0 < ((t : ℂ) + (e : ℂ) * Complex.I).im
    simpa using he2
  refine ⟨hA, hreg _ (by linarith), ?_, hreg _ hr, ?_, fun z hz => h2 ⟨hcl hz.1, hz.2⟩, hsub,
    ?_, ?_, ?_, hd, hi, hm, hl, ?_⟩
  · show points (hCap (2 * r)) ⊆ H
    rw [points_half]
    exact inter_subset_left
  · exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure hcl
  · show (-r / 2 : ℝ) ≠ r / 2
    intro h
    linarith
  · exact interior_maximal hcon isOpen_Ioo ⟨by linarith, by linarith⟩
  · exact interior_maximal hcon isOpen_Ioo ⟨by linarith, by linarith⟩
  · intro x hx
    have hxr : |x| ≤ r := by
      have := hcl hx
      rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this
    refine ⟨r / 2, by linarith, ?_, ?_⟩
    · rintro z ⟨hz, hzH⟩
      show z ∈ points (hCap (2 * r))
      rw [points_half]
      refine ⟨hzH, ?_⟩
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := norm_le_norm_sub_add z (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    · intro t ht
      refine he t ?_
      rw [abs_lt]
      obtain ⟨h1, h2⟩ := abs_le.1 hxr
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A left inverse of a collar map has the flat point as its boundary value. -/
theorem collar_inverse_tendsto_flat {q F : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r)
    (hF : ∀ u ∈ H, F (q u) = u) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto F (𝓝[q '' H] (q t)) (𝓝 (t : ℂ)) := by
  have hopen : IsOpen (H ∪ ball (0 : ℂ) r) := isOpen_halfPlane.union isOpen_ball
  have hmemb : ∀ s ∈ Ioo (-r) r, (s : ℂ) ∈ ball (0 : ℂ) r := by
    intro s hs
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hs
  have han : AnalyticAt ℂ q t :=
    hq.diff.analyticAt (hopen.mem_nhds (Or.inr (hmemb t ht)))
  obtain ⟨-, d, hd, hqd⟩ := hq.real t ht
  have hd0 : deriv q t ≠ 0 := by
    rw [hqd]
    exact_mod_cast hd.ne'
  have hev : ∀ᶠ z in 𝓝 (t : ℂ), z ∈ ball (0 : ℂ) r ∧ 0 < (deriv q z).re := by
    refine (isOpen_ball.eventually_mem (hmemb t ht)).and ?_
    have hc : ContinuousAt (fun z => (deriv q z).re) (t : ℂ) :=
      Complex.continuous_re.continuousAt.comp han.deriv.continuousAt
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < (deriv q (t : ℂ)).re
    rw [hqd]
    simpa using hd
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsign : ∀ z ∈ ball (t : ℂ) δ, q z ∈ H → z ∈ H := by
    intro z hz hqz
    by_contra hzH
    have hy : z.im ≤ 0 := not_lt.1 hzH
    have hseg : ∀ s ∈ Icc z.im 0, (z.re : ℂ) + (s : ℂ) * Complex.I ∈ ball (t : ℂ) δ := by
      intro s hs
      rw [mem_ball, dist_eq_norm] at hz ⊢
      refine lt_of_le_of_lt ?_ hz
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      have h1 : s * s ≤ z.im * z.im := by nlinarith [hs.1, hs.2]
      simp [Complex.normSq_apply]
      linarith
    have hder : ∀ s ∈ Icc z.im 0, HasDerivAt
        (fun s : ℝ => (q ((z.re : ℂ) + (s : ℂ) * Complex.I)).im)
        ((deriv q ((z.re : ℂ) + (s : ℂ) * Complex.I)).re) s := by
      intro s hs
      have hmem := (hsub _ (hseg s hs)).1
      have h1 : HasDerivAt (fun s : ℝ => (z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).mul_const Complex.I).const_add (z.re : ℂ)
      have h2 : HasDerivAt q (deriv q ((z.re : ℂ) + (s : ℂ) * Complex.I))
          ((z.re : ℂ) + (s : ℂ) * Complex.I) :=
        (hq.diff.differentiableAt (hopen.mem_nhds (Or.inr hmem))).hasDerivAt
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h2.comp s h1)
      simp only [Function.comp_def, Complex.imCLM_apply, Complex.mul_I_im] at h3
      exact h3
    have hmono : MonotoneOn (fun s : ℝ => (q ((z.re : ℂ) + (s : ℂ) * Complex.I)).im)
        (Icc z.im 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(hder s (interior_subset hs)).deriv]
      exact (hsub _ (hseg s (interior_subset hs))).2.le
    have h := hmono (left_mem_Icc.2 hy) (right_mem_Icc.2 hy) hy
    have hx : (z.re : ℂ) ∈ ball (0 : ℂ) r := by
      have := (hsub _ (hseg 0 (right_mem_Icc.2 hy))).1
      simpa using this
    have hxr : z.re ∈ Ioo (-r) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
      exact hx
    have h0 := (hq.real _ hxr).1
    simp only [Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [h0] at h
    exact absurd (show (0 : ℝ) < (q z).im from hqz) (not_lt.2 h)
  intro s hs
  have himg : q '' (F ⁻¹' univ ∩ (s ∩ ball (t : ℂ) δ)) ∈ 𝓝 (q t) := by
    rw [← han.hasStrictDerivAt.map_nhds_eq hd0]
    refine image_mem_map ?_
    rw [preimage_univ, univ_inter]
    exact inter_mem hs (ball_mem_nhds _ hδ)
  refine mem_map.2 (mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds himg) self_mem_nhdsWithin) ?_)
  rintro v ⟨⟨z, hz, rfl⟩, u, hu, huv⟩
  have hzH : z ∈ H := hsign z hz.2.2 (huv ▸ hq.mapsH hu)
  show F (q z) ∈ s
  rw [hF z hzH]
  exact hz.2.1

/-- The bare continuation mean is harmonic on the half plane. -/
theorem bare_mean_harmonic (k : ℝ) : InnerProductSpace.HarmonicOnNhd (Word.bare.mean k) H := by
  intro z hz
  have e := (InnerProductSpace.harmonicAt_const (x := z) (lam k)).sub
    ((arg_sub_harmonic 0 z hz).const_smul (c := 2 * lam k / π))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 e
  filter_upwards [(show IsOpen H from isOpen_halfPlane).mem_nhds hz] with w hw
  rw [bare_mean_formula k hw]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The domain outside the saved arcs of an ordinary family is admissible almost surely. -/
private theorem ae_zbAdmissible_family_cuts {d : Background} {P : Measure Ω} {z : Fin 2 → ℂ}
    {θ : Fin 2 → ℝ} {h : Ω → Fld d.U} {γ : Ω → Fin 2 → Ray} (hk : flowing k)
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

set_option maxHeartbeats 1000000 in
theorem mean_code (hk : flowing k) (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ)
    (F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ) (A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ)
    (hFm : ∀ i n, Measurable fun q : Store d.U × ℂ => F i n q.1 q.2)
    (hAm : ∀ i n, Measurable fun q : Store d.U × ℂ => A i n q.1 q.2)
    (i : Fin 2) (n : ℚ × ℚ) (N : Nest) (hN : N.valid) (m : ℕ) (r₀ x₀ x1 r1 : ℚ) :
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
          ∀ mn : ℂ → ℝ, Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) mn →
            Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) mn →
          ∀ t ∈ Ioo (-(ρ' i)) (ρ' i), MeanGood k d z γ c R K F A i (j i) (ρ' i) n N m r₀ x₀ x1 r1 x t →
            Tendsto (fun w => mn (K.m (R x, w)) - chi k * K.arg (R x, w)
                - (armGate k sw θ j).steps.mean w)
              (𝓝[H] ((spot sw i + t : ℝ) : ℂ)) (𝓝 0) := by
  set τ : ℂ → ℂ := fun w => w + ((x1 : ℝ) : ℂ) with hτ
  by_cases h0 : 0 < (r1 : ℝ) ∧
      MapsTo τ (points (hCap (2 * (r1 : ℝ)))) (points N.middle.inside)
  swap
  · refine Eventually.of_forall fun x _ _ _ _ _ ρ' _ mn _ _ t _ hG => ?_
    obtain ⟨-, -, -, -, -, -, q, r, -, -, -, -, -, -, h1, h2, -⟩ := hG
    exact (h0 ⟨h1, h2⟩).elim
  obtain ⟨hr1, hMt⟩ := h0
  have hHo : IsOpen H := isOpen_halfPlane
  have hτd : Differentiable ℂ τ := differentiable_id.add_const _
  have hτi : ∀ s : Set ℂ, InjOn τ s := fun s => (add_left_injective _).injOn
  have hτH : MapsTo τ H H := fun w hw => by
    show 0 < (w + ((x1 : ℝ) : ℂ)).im
    simpa using (show 0 < w.im from hw)
  set Q : Window := hCap (r1 : ℝ) with hVdef
  have hVp : points Q = halfDisk (r1 : ℝ) := points_half _
  have hVo : IsOpen (points Q) := hVp ▸ hHo.inter isOpen_ball
  have hVW : points Q ⊆ points (hCap (2 * (r1 : ℝ))) := by
    rw [hVp, points_half]
    exact inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hτV : MapsTo τ (points Q) (points N.middle.inside) := hMt.mono_left hVW
  have hmidH : points N.middle.inside ⊆ H := by
    intro w hw
    obtain ⟨z0, -, hz0⟩ := hN.2.1.2.2.2.2.2.1
    have h1 : pt w ∈ onSphere N.middle.inside := mem_image_of_mem pt hw
    rw [hz0] at h1
    obtain ⟨v, hv, hvw⟩ := (connectedComponentIn_subset _ _ h1).1
    exact (OnePoint.coe_injective hvw) ▸ hv
  have hmidW : N.middle.inside ≤ hWin := hmidH
  have hmidO : points N.middle.inside ⊆ closure (points N.outer.inside) :=
    (N4_1.points_subset_of_onSphere hN.2.2.2.2.2.2.1).trans subset_closure
  set μ : ℂ → ℝ := Word.bare.mean k with hμ
  have hτl : ∀ s : Set ℂ, Lift s τ (fun _ => 0) := fun s => by
    refine ⟨continuousOn_const, fun w _ => ?_⟩
    have h1 : deriv τ w = 1 := by simp [hτ]
    rw [h1]
    exact ⟨one_ne_zero, by simp [cis]⟩
  have hμh : InnerProductSpace.HarmonicOnNhd μ H := bare_mean_harmonic k
  have hμc : ContinuousOn μ H := fun w hw => (hμh w hw).1.continuousAt.continuousWithinAt
  have hμτ : ContinuousOn (fun w => μ (τ w)) (points Q) :=
    hμc.comp hτd.continuous.continuousOn fun w hw => hmidH (hτV hw)
  -- the chart and the drift of the choice, as functions of the store
  set T : Store d.U → ℂ → ℂ := fun ρs w => K.m (ρs, (spot sw i : ℂ) + F i n ρs (τ w)) with hT
  set β : Store d.U → ℂ → ℝ := fun ρs w => θ i * chi k
    - chi k * (K.arg (ρs, (spot sw i : ℂ) + F i n ρs (τ w)) + A i n ρs (τ w)
      + (j i : ℝ) * fullTurn) with hβ
  have hin : Measurable fun p : Store d.U × ℂ =>
      (p.1, (spot sw i : ℂ) + F i n p.1 (τ p.2)) :=
    measurable_fst.prodMk (measurable_const.add
      ((hFm i n).comp (measurable_fst.prodMk (measurable_snd.add_const _))))
  have hTm : Measurable fun p : Store d.U × ℂ => T p.1 p.2 := K.measm.comp hin
  have hβm : Measurable fun p : Store d.U × ℂ => β p.1 p.2 :=
    measurable_const.sub (measurable_const.mul (((K.measa.comp hin).add
      ((hAm i n).comp (measurable_fst.prodMk (measurable_snd.add_const _)))).add
        measurable_const))
  have hVc : Convex ℝ (points Q) := by
    rw [hVp]
    exact (convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) _)
  have hVne : (points Q).Nonempty := by
    rw [hVp]
    refine ⟨(((r1 : ℝ) / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < ((((r1 : ℝ) / 2 : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.mul_I_im, Complex.ofReal_re]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  obtain ⟨G, hGm, hGi⟩ := univalent_inverse_on T
    (fun w => hTm.comp (measurable_id.prodMk measurable_const)) hVo hVc hVne
  set D : Store d.U → Set ℂ := fun ρs => {v | G ρs v ∈ points Q ∧ T ρs (G ρs v) = v} with hDdef
  have hD : ∀ v, MeasurableSet {ρs | v ∈ D ρs} := fun v =>
    ((hGm v) hVo.measurableSet).inter
      (measurableSet_eq_fun (hTm.comp (measurable_id.prodMk (hGm v))) measurable_const)
  obtain ⟨EB, hEBm, hEB⟩ := N4_6FieldCode.exists_pullAdd_version (U := d.U) (V := Q)
    (b := fun _ _ => 0) hD hGm measurable_const
  obtain ⟨EA, hEAm, hEA⟩ := N4_6FieldCode.exists_pullAdd_version (U := d.U) (V := Q)
    (b := β) hD hGm hβm
  have hsaved := hs
  obtain ⟨hRm, -, hsplit, hYm, -⟩ := hsaved
  have hharm := hsplit.2.2.2.1
  have hhm : AEMeasurable h P := hF.2.2.2.1.1
  set Ax : Ω → Fld Q := fun x => EA (R x, hhm.mk h x) - regular Q (fun w => μ (τ w)) with hAx
  set Bx : Ω → Fld Q := fun x => EB (R x, hYm.mk _ x) with hBx
  have hAxm : Measurable Ax := by
    have h1 : Measurable fun x => EA (R x, hhm.mk h x) :=
      hEAm.comp (hRm.prodMk hhm.measurable_mk)
    refine N2_3R.measurable_fld_iff.2 fun φ => ?_
    exact (N2_3R.measurable_fld_iff.1 h1 φ).sub measurable_const
  have hBxm : Measurable Bx := hEBm.comp (hRm.prodMk hYm.measurable_mk)
  set m₀ : Ω → ℂ → ℝ := fun x =>
    if hm : ∃ m : ℂ → ℝ,
        Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m ∧
        Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m
    then hm.choose else 0 with hm₀
  set g : Ω → ℂ → ℝ := fun x w => β (R x) w + m₀ x (T (R x) w) - μ (τ w) with hg
  obtain ⟨S0, hS0m, hS0full, hS0⟩ := collarTest P (r1 : ℝ) hr1 Ax Bx hAxm hBxm g
  -- the own experiment
  set S' : Set (Fld N.middle.inside) := (pullAdd Q τ (fun _ => 0)) ⁻¹' S0 with hS'
  have hpm : Measurable (pullAdd Q τ (fun _ => 0) : Fld N.middle.inside → Fld Q) :=
    measurable_pull_shift _ hτV
  have hS'm : MeasurableSet S' := hpm hS0m
  have hpmW : Measurable (pullAdd Q τ (fun _ => 0) : Fld hWin → Fld Q) :=
    measurable_pull_shift _ fun w hw => hmidH (hτV hw)
  have hWA : Greenian hWin := by
    refine ⟨⟨Complex.I, ?_⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
    show (0 : ℝ) < Complex.I.im
    simp
  have hWp : points hWin ⊆ H := fun w hw => hw
  have hfitτ : (⟨hCap (2 * (r1 : ℝ)), Q, -(r1 : ℝ) / 2, (r1 : ℝ) / 2, τ,
      fun _ => 0⟩ : Corridor).fits hWin := by
    have hsubH : points (hCap (2 * (r1 : ℝ))) ⊆ H := by
      rw [points_half]
      exact inter_subset_left
    refine half_fits hr1 hWA hτd.differentiableOn (hτi _) (fun w hw => hτH (hsubH hw))
      (hτl _) fun t _ C hC hCk => ?_
    have h1 : τ (t : ℂ) ∉ C := by
        intro hc
        have h2 : 0 < (τ (t : ℂ)).im := hWp (hC hc)
        simp [hτ] at h2
    exact ((hτd.continuous.tendsto _).mono_left nhdsWithin_le_nhds).eventually
        (hCk.isClosed.isOpen_compl.mem_nhds h1)
  have hS'full : ∀ᵐ y ∂(gffLaw hWin (fun _ => 0)).map (restrictField N.middle.inside),
      y ∈ S' := by
    have hrm := N2_3R.measurable_restrictField (U := hWin) (V := N.middle.inside) hmidW
    refine (ae_map_iff hrm.aemeasurable hS'm).2 ?_
    have h1 : ∀ᵐ y ∂(gffLaw hWin (fun _ => 0)).map (pullAdd Q τ (fun _ => 0)), y ∈ S0 :=
      (zero_window hfitτ).ae_le hS0full
    refine (ae_of_ae_map hpmW.aemeasurable h1).mono fun y hy => ?_
    show pullAdd Q τ (fun _ => 0) (restrictField N.middle.inside y) ∈ S0
    rw [pullAdd_zero_restrict hτV hmidW hτd.differentiableOn (hτi _) y]
    exact hy
  have hmem := own_mem hk.1 N hN (W := N.middle.inside) le_rfl S' hS'm hS'full
  obtain ⟨G', -, -, hown⟩ := ownTests_weak hk N hN
  have hOwn := hown d P z θ h γ hF i (c i).1 m ⟨((n.1 : ℚ) : ℝ), ((n.2 : ℚ) : ℝ)⟩ (r₀ : ℝ)
    (x₀ : ℝ) {y | restrictField N.middle.inside y.2 - regular N.middle.inside μ ∈ S'} hmem
  -- the zero law of the saved past
  have hzero := zero_pull d P z h γ c R M hs (W := Q) T G hTm hGm S0 hS0m hS0full
  have hZB := ae_zbAdmissible_family_cuts hk hF c
  filter_upwards [hzero, hOwn, hS0, hharm, hZB, hhm.ae_eq_mk, hYm.ae_eq_mk] with x hzx hox hcx
    hHx hZx hhe hYe
  intro hreg hn hR hT' _ ρ' hfl mn hmnh hmnr t ht hMG
  obtain ⟨hsT, hou, houn, hmatch, hmaps, hflank, q, r, hq, hqf, hNq, hFq0, hA, hA0, -, -,
    hrρ, htr', hqt⟩ := hMG
  have hU'V : U' ≤ V := fun w hw => hUV (subset_closure hw)
  set O := Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)) with hOdef
  have hgeo := report_geometry (U := d.U) (U' := U') (z := z) (c := c) (y := γ x)
    (M := d.gauge.pin (M x)) (a := a) (ρ := ρ) (hU'V.trans hV) hreg hn (hR ▸ hT')
  rw [← hR, ← hOdef] at hgeo
  obtain ⟨hdom, htr⟩ := hgeo
  obtain ⟨hKd, hKb, hKl, -, -⟩ := K.chart (R x)
  have hKi : InjOn (fun w => K.m (R x, w)) H := hKb.injOn
  have hKA : MapsTo (fun w => K.m (R x, w)) H (points O) := fun w hw => hdom (hKb.mapsTo hw)
  have hOU : O ≤ d.U := N25_1.outside_le d.U z (γ x) (cuts d.U z c (γ x))
  have hIH : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hOg : Greenian O := ⟨⟨_, hKA hIH⟩, hZx⟩
  have hsH : ∀ u ∈ H, (spot sw i : ℂ) + u ∈ H := fun u hu => by
    show 0 < ((spot sw i : ℂ) + u).im
    simpa using (show 0 < u.im from hu)
  -- the escape at the flat points of the flank
  have hbd : ∀ t : ℝ, |t - spot sw i| < ρ' i → ∀ C ⊆ points O, IsCompact C →
      ∀ᶠ w in 𝓝[H] (t : ℂ), K.m (R x, w) ∉ C := by
    intro t ht1 C hC hCk
    obtain ⟨-, -, -, -, -, hlim, -⟩ := (hfl i).1
    have ht2 : t - spot sw i ∈ Ioo (-(ρ' i)) (ρ' i) := abs_lt.1 ht1
    obtain ⟨p, hp, hpt⟩ := hlim _ ht2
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
  set Fx : ℂ → ℂ := F i n (R x) with hFx
  set Lx : ℂ → ℝ := A i n (R x) with hLx
  have hFq : ∀ v ∈ points N.middle.inside, ∃ u ∈ H, q u = v ∧ Fx v = u := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := hNq (hmidO hv)
    have huH : u ∈ H := by
      rcases hu with hu | ⟨s, hs', rfl⟩
      · exact hu
      · have h1 := (hq.real s hs').1
        have h2 : 0 < v.im := hmidH hv
        rw [← huv, h1] at h2
        exact absurd h2 (lt_irrefl _)
    exact ⟨u, huH, huv, huv ▸ hFq0 u huH⟩
  have hsubq : points N.middle.inside ⊆ q '' H := fun v hv => by
    obtain ⟨u, hu, huv, -⟩ := hFq v hv
    exact ⟨u, hu, huv⟩
  have hFH : MapsTo Fx (points N.middle.inside) H := fun v hv => by
    obtain ⟨u, hu, -, h1⟩ := hFq v hv
    exact h1.symm ▸ hu
  have hFi : InjOn Fx (points N.middle.inside) := by
    intro v hv v' hv' h
    obtain ⟨u, -, huv, h1⟩ := hFq v hv
    obtain ⟨u', -, huv', h2⟩ := hFq v' hv'
    rw [h1, h2] at h
    rw [← huv, ← huv', h]
  have hFd : DifferentiableOn ℂ Fx (points N.middle.inside) := fun v hv =>
    (differentiableAt_of_deriv_ne_zero (hA.2 v (hsubq hv)).1).differentiableWithinAt
  set f2 : ℂ → ℂ := fun w => K.m (R x, (spot sw i : ℂ) + Fx w) with hf2
  set a2 : ℂ → ℝ := fun w => K.arg (R x, (spot sw i : ℂ) + Fx w) + Lx w with ha2
  have hmido : IsOpen (points N.middle.inside) := N.middle.inside.isOpen
  have hg0d : DifferentiableOn ℂ (fun w => (spot sw i : ℂ) + Fx w) (points N.middle.inside) :=
    (differentiableOn_const _).add hFd
  have hg0m : MapsTo (fun w => (spot sw i : ℂ) + Fx w) (points N.middle.inside) H :=
    fun v hv => hsH _ (hFH hv)
  have hf2d : DifferentiableOn ℂ f2 (points N.middle.inside) := hKd.comp hg0d hg0m
  have hf2i : InjOn f2 (points N.middle.inside) := fun v hv v' hv' h =>
    hFi hv hv' (add_left_cancel (hKi (hg0m hv) (hg0m hv') h))
  have hf2m : MapsTo f2 (points N.middle.inside) (points O) := fun v hv => hKA (hg0m hv)
  have hf2l : Lift (points N.middle.inside) f2 a2 :=
    N27_1.LiftComp.lift_comp hmido hHo hKd hg0d hg0m hKl
      ⟨hA.1.mono hsubq, fun w hw => by
        rw [deriv_const_add]
        exact hA.2 w (hsubq hw)⟩
  have hW2o : IsOpen (points (hCap (2 * (r1 : ℝ)))) := (hCap (2 * (r1 : ℝ))).isOpen
  have hTd : DifferentiableOn ℂ (T (R x)) (points (hCap (2 * (r1 : ℝ)))) :=
    hf2d.comp hτd.differentiableOn hMt
  have hTi : InjOn (T (R x)) (points (hCap (2 * (r1 : ℝ)))) := hf2i.comp (hτi _) hMt
  have hTO : MapsTo (T (R x)) (points (hCap (2 * (r1 : ℝ)))) (points O) := hf2m.comp hMt
  have hTl : Lift (points (hCap (2 * (r1 : ℝ)))) (T (R x)) (fun w => a2 (τ w)) := by
    have h : Lift (points (hCap (2 * (r1 : ℝ)))) (T (R x)) (fun w => a2 (τ w) + 0) :=
      N27_1.LiftComp.lift_comp hW2o hmido hf2d hτd.differentiableOn hMt hf2l (hτl _)
    simpa only [add_zero] using h
  have hfit : (⟨hCap (2 * (r1 : ℝ)), Q, -(r1 : ℝ) / 2, (r1 : ℝ) / 2, T (R x),
      fun w => a2 (τ w)⟩ : Corridor).fits O := by
    refine half_fits hr1 hOg hTd hTi hTO hTl fun t ht1 C hC hCk => ?_
    have hin2 : ∀ e : ℂ, e ∈ ball (0 : ℂ) (2 * (r1 : ℝ)) → e ∈ H →
        e ∈ points (hCap (2 * (r1 : ℝ))) := fun e h1 h2 => by
      rw [points_half]
      exact ⟨h2, h1⟩
    have htb : (t : ℂ) ∈ ball (0 : ℂ) (2 * (r1 : ℝ)) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have htin : ∀ᶠ e in 𝓝[H] (t : ℂ), e ∈ points (hCap (2 * (r1 : ℝ))) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb),
        self_mem_nhdsWithin] with e h1 h2
      exact hin2 e h1 h2
    have hx1c : τ (t : ℂ) ∈ closure (points N.middle.inside) := by
      have hlim : Tendsto (fun e : ℝ => (t : ℂ) + (e : ℂ) * Complex.I) (𝓝[>] 0)
          (𝓝 (t : ℂ)) := by
        have h : Continuous fun e : ℝ => (t : ℂ) + (e : ℂ) * Complex.I := by fun_prop
        have h' := h.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ((hτd.continuous.tendsto _).comp hlim) ?_
      filter_upwards [hlim.eventually (isOpen_ball.mem_nhds htb), self_mem_nhdsWithin]
        with e h1 h2
      refine hMt (hin2 _ h1 ?_)
      show 0 < ((t : ℂ) + (e : ℂ) * Complex.I).im
      simpa using h2
    obtain ⟨u, hu, huv⟩ := hNq (closure_minimal hmidO isClosed_closure hx1c)
    have him : (τ (t : ℂ)).im = 0 := by simp [hτ]
    rcases hu with hu | ⟨t0, ht0, rfl⟩
    · have h1 : 0 < (q u).im := hq.mapsH hu
      rw [huv, him] at h1
      exact absurd h1 (lt_irrefl _)
    have h1 : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝[q '' H] (q t0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, htin.mono fun e he => hsubq (hMt he)⟩
      rw [huv]
      exact (hτd.continuous.tendsto _).mono_left nhdsWithin_le_nhds
    have h2 := (collar_inverse_tendsto_flat hq hFq0 ht0).comp h1
    have h3 : Tendsto (fun e => (spot sw i : ℂ) + Fx (τ e)) (𝓝[H] (t : ℂ))
        (𝓝[H] ((spot sw i + t0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, htin.mono fun e he => hsH _ (hFH (hMt he))⟩
      rw [Complex.ofReal_add]
      exact h2.const_add _
    have h4 : |spot sw i + t0 - spot sw i| < ρ' i := by
      rw [add_sub_cancel_left]
      exact lt_of_lt_of_le (abs_lt.2 ht0) hrρ
    exact h3.eventually (hbd _ h4 C hC hCk)
  have hTQd := hTd.mono hVW
  have hTQi := hTi.mono hVW
  have hTQO : MapsTo (T (R x)) (points Q) (points O) := hTO.mono_left hVW
  have hTQU : MapsTo (T (R x)) (points Q) (points d.U) := fun w hw => hOU (hTQO hw)
  have hGQ : ∀ w ∈ points Q, G (R x) (T (R x) w) = w := fun w hw => hGi (R x) hTQd hTQi w hw
  have hDx : D (R x) = T (R x) '' points Q := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hGQ w hw).symm ▸ hw, by rw [hGQ w hw]⟩
  have hβc : ContinuousOn (β (R x)) (points Q) :=
    continuousOn_const.sub (continuousOn_const.mul ((hTl.1.mono hVW).add continuousOn_const))
  -- the field of the saved past
  have hBmem : Bx x ∈ S0 := by
    have h1 := hzx hOg ⟨mn, hmnh, hmnr⟩ _ rfl hfit (fun _ _ => rfl) hGQ
    have hYe' : h x - M x = hYm.mk _ x := hYe
    have h2 : Bx x = pullAdd Q (T (R x)) (fun _ => 0) (h x - M x) := by
      show EB (R x, hYm.mk _ x) = _
      rw [← hYe']
      exact hEB (R x) hTQd hTQi hTQU continuousOn_const hGQ hDx (h x - M x)
    exact h2.symm ▸ h1
  have hBeq : Bx x = pullAdd Q (T (R x)) (fun _ => 0) (h x - M x) := by
    have hYe' : h x - M x = hYm.mk _ x := hYe
    show EB (R x, hYm.mk _ x) = _
    rw [← hYe']
    exact hEB (R x) hTQd hTQi hTQU continuousOn_const hGQ hDx (h x - M x)
  have hAeq : Ax x = pullAdd Q (T (R x)) (β (R x)) (h x) - regular Q (fun w => μ (τ w)) := by
    have hhe' : h x = hhm.mk h x := hhe
    show EA (R x, hhm.mk h x) - regular Q (fun w => μ (τ w)) = _
    rw [← hhe', hEA (R x) hTQd hTQi hTQU hβc hGQ hDx (h x)]
  -- the own field
  have hfO : ∀ u ∈ H, (K.m (R x, (spot sw i : ℂ) + u) - z i) + z i ∈ points O := fun u hu => by
    rw [sub_add_cancel]
    exact hKA (hsH u hu)
  set o : Opening := ⟨(γ x i m).lifted (Seed.flow k 0 0).ρ ((c i).1 : ℝ),
    ⟨((n.1 : ℚ) : ℝ), ((n.2 : ℚ) : ℝ)⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ with ho
  have hid := arm_identity hk d (z i) (θ i) (h x) O hOU (γ x i m) ((c i).1 : ℝ)
    (fun u => K.m (R x, (spot sw i : ℂ) + u) - z i)
    (fun u => K.arg (R x, (spot sw i : ℂ) + u)) (j i) (ρ' i) hflank hfO o rfl hou hq hqf hNq
    hFq0 hA hA0
  set b1 : ℂ → ℝ := fun w => θ i * chi k - chi k * (a2 w + (j i : ℝ) * fullTurn) with hb1
  set y2 := (o.fromExit N (Seed.flow k 0 0) ((c i).1 : ℝ)
    (γ x i m, moveField (around d.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) (h x))).2 with hy2
  have hy : y2 = pullAdd N.middle.inside f2 b1 (restrictField O (h x)) := by
    refine hid.trans ?_
    congr 1
    funext w
    exact sub_add_cancel _ _
  have h5 : restrictField N.middle.inside y2 - regular N.middle.inside μ ∈ S' :=
    (hox hsT hou houn hmatch hmaps).2
  have hb1c : ContinuousOn b1 (points N.middle.inside) :=
    continuousOn_const.sub (continuousOn_const.mul (hf2l.1.add continuousOn_const))
  have hcomp : pullAdd Q τ (fun _ => 0) y2 = pullAdd Q (T (R x)) (β (R x)) (h x) := by
    have h1 : pullAdd Q τ (fun _ => 0)
          (pullAdd N.middle.inside f2 b1 (restrictField O (h x)))
        = pullAdd Q (f2 ∘ τ) (fun w => b1 (τ w) + 0) (restrictField O (h x)) :=
      N4_6FieldCompose.pullAdd_comp hf2d hf2i hf2m hb1c hτd.differentiableOn (hτi _) hτV
        continuousOn_const _
    have e : (fun w => b1 (τ w) + 0) = β (R x) := funext fun w => add_zero _
    rw [hy, h1, e]
    exact N27_1.pullAdd_restrict_input hOU hTQd hTQi hTQO hβc (h x)
  have hAmem : Ax x ∈ S0 := by
    have hregμ : LocallyIntegrableOn μ (points N.middle.inside) :=
      (hμc.mono hmidH).locallyIntegrableOn hmido.measurableSet
    have hadd := N27_1.TotalField.pullAdd_add_regular (U := N.middle.inside) (V := Q) (f := τ)
      (b := fun _ => 0) (g := μ) hτd.differentiableOn (hτi _) hτV continuousOn_const hμτ hregμ
      (y2 - regular N.middle.inside μ)
    rw [sub_add_cancel] at hadd
    obtain ⟨Pt, -, hPt⟩ := PlaneTurn.pullAdd_formula (U := N.middle.inside) (V := Q)
      hτd.differentiableOn (hτi _) hτV
    have e1 : pullAdd Q τ (fun _ => 0) (y2 - regular N.middle.inside μ)
        = pullAdd Q τ (fun _ => 0) y2 - regular Q (fun w => μ (τ w)) := by
      ext ψ
      show pullAdd Q τ (fun _ => 0) (y2 - regular N.middle.inside μ) ψ
        = pullAdd Q τ (fun _ => 0) y2 ψ - regular Q (fun w => μ (τ w)) ψ
      have hc : ContinuousOn (fun w => (0 : ℝ) + μ (τ w)) (points Q) :=
        continuousOn_const.add hμτ
      rw [hadd, hPt _ continuousOn_const, hPt _ hc,
        N25_2.regular_apply (hμτ.locallyIntegrableOn hVo.measurableSet)]
      simp
    have h6 : pullAdd Q τ (fun _ => 0) (y2 - regular N.middle.inside μ) ∈ S0 := by
      rw [N21_2.restrictField_self] at h5
      exact h5
    rw [e1, hcomp, ← hAeq] at h6
    exact h6
  -- the harmonic difference
  have hex : ∃ m : ℂ → ℝ, Harmonic (points O) m ∧ Represents (M x) (points O) m :=
    ⟨mn, hmnh, hmnr⟩
  have hm₀x : m₀ x = hex.choose := dif_pos hex
  have hm₀h : Harmonic (points O) (m₀ x) := hm₀x ▸ hex.choose_spec.1
  have hm₀r : Represents (M x) (points O) (m₀ x) := hm₀x ▸ hex.choose_spec.2
  have hgh : Harmonic (halfDisk (r1 : ℝ)) (g x) := by
    rw [← hVp]
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (fun w => a2 (τ w)) w :=
      N4_1.harmonicOnNhd_lift hVo hTQd ⟨hTl.1.mono hVW, fun v hv => hTl.2 v (hVW hv)⟩ w hw
    have h2 : InnerProductSpace.HarmonicAt (β (R x)) w := by
      have e := (InnerProductSpace.harmonicAt_const (x := w) (θ i * chi k)).sub
        ((h1.add (InnerProductSpace.harmonicAt_const ((j i : ℝ) * fullTurn))).const_smul
          (c := chi k))
      refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 e
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rfl
    have h3 : InnerProductSpace.HarmonicAt (fun v => m₀ x (T (R x) v)) w :=
      N4_1.harmonicAt_comp (m := m₀ x) (f := T (R x)) (hm₀h _ (hTQO hw))
        (hTQd.analyticAt (hVo.mem_nhds hw))
    have h4 : InnerProductSpace.HarmonicAt (fun v => μ (τ v)) w :=
      N4_1.harmonicAt_comp (hμh _ (hmidH (hτV hw))) (hτd.analyticAt w)
    exact (h2.add h3).sub h4
  have hrep : ∀ ψ : Test Q, (Ax x - Bx x) ψ = ∫ w, g x w * ψ w := by
    intro ψ
    rw [hAeq, hBeq]
    exact own_difference hOU hTQd hTQi hTQO hβc
      (fun w hw => (hm₀h w hw).1.continuousAt.continuousWithinAt) hμτ hm₀r (h x) ψ
  have hosc := hcx hAmem hBmem hgh hrep
  -- the limit at the flat point
  have hr : 0 < r := by linarith [htr'.1, htr'.2]
  set t' : ℝ := (q (t : ℂ)).re - (x1 : ℝ) with ht'
  have ht'r : t' ∈ Ioo (-(r1 : ℝ)) (r1 : ℝ) :=
    ⟨by rw [ht']; linarith [hqt.1], by rw [ht']; linarith [hqt.2]⟩
  have htball : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact htr'
  have hw' : Tendsto (fun u => q u - ((x1 : ℝ) : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] (t' : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
    · have hc : ContinuousAt q (t : ℂ) :=
        (hq.diff.differentiableAt
          ((hHo.union isOpen_ball).mem_nhds (Or.inr htball))).continuousAt
      have e : q (t : ℂ) - ((x1 : ℝ) : ℂ) = (t' : ℂ) := by
        apply Complex.ext
        · simp only [ht', Complex.sub_re, Complex.ofReal_re]
        · simp only [Complex.sub_im, Complex.ofReal_im, (hq.real t htr').1, sub_zero]
      rw [← e]
      exact (hc.tendsto.sub_const _).mono_left nhdsWithin_le_nhds
    · show 0 < (q u - ((x1 : ℝ) : ℂ)).im
      have : 0 < (q u).im := hq.mapsH hu
      simpa using this
  have h1 := (odd_zero_limit hosc ht'r).comp hw'
  have h2 := lift_inverse_tendsto hr hq hFq0 hA hA0 htr'
  have h3 := bare_mean_collar k hr hq htr'
  have htq : t ∈ Ioo (-(1/4) : ℝ) (1/4) := by
    have h4 : ρ' i ≤ 1/4 := (hfl i).1.2.1
    exact ⟨by linarith [htr'.1], by linarith [htr'.2]⟩
  have h4 := gate_sub_bare k sw θ j i htq
  have hsum := (((h1.add (h2.const_mul (chi k))).add h3).sub h4).sub_const
    (chi k * (θ i - fullTurn * (j i : ℝ)))
  have h0lim : (0 : ℝ) + chi k * 0 + 0 - -((θ i - fullTurn * (j i : ℝ)) * chi k)
      - chi k * (θ i - fullTurn * (j i : ℝ)) = 0 := by ring
  rw [h0lim] at hsum
  have hfinal : Tendsto (fun u => mn (K.m (R x, (spot sw i : ℂ) + u))
      - chi k * K.arg (R x, (spot sw i : ℂ) + u)
      - (armGate k sw θ j).steps.mean ((spot sw i : ℂ) + u)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have e1 : τ (q u - ((x1 : ℝ) : ℂ)) = q u := sub_add_cancel _ _
    have e2 : Fx (q u) = u := hFq0 u hu
    have e3 : m₀ x (K.m (R x, (spot sw i : ℂ) + u)) = mn (K.m (R x, (spot sw i : ℂ) + u)) :=
      N25_6.harmonic_rep_unique hOU hm₀h hmnh hm₀r hmnr (hKA (hsH u hu))
    have e4 : g x (q u - ((x1 : ℝ) : ℂ))
        = θ i * chi k - chi k * (K.arg (R x, (spot sw i : ℂ) + u) + Lx (q u)
            + (j i : ℝ) * fullTurn)
          + mn (K.m (R x, (spot sw i : ℂ) + u)) - μ (q u) := by
      show θ i * chi k - chi k * (K.arg (R x, (spot sw i : ℂ) + Fx (τ (q u - ((x1 : ℝ) : ℂ))))
            + Lx (τ (q u - ((x1 : ℝ) : ℂ))) + (j i : ℝ) * fullTurn)
          + m₀ x (K.m (R x, (spot sw i : ℂ) + Fx (τ (q u - ((x1 : ℝ) : ℂ)))))
          - μ (τ (q u - ((x1 : ℝ) : ℂ))) = _
      rw [e1, e2, e3]
    simp only [Function.comp_apply]
    rw [e4]
    ring
  have hshift : Tendsto (fun w => w - (spot sw i : ℂ)) (𝓝[H] ((spot sw i + t : ℝ) : ℂ))
      (𝓝[H] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    · have e : ((spot sw i + t : ℝ) : ℂ) - (spot sw i : ℂ) = (t : ℂ) := by
        push_cast
        ring
      rw [← e]
      exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · show (0 : ℝ) < (w - (spot sw i : ℂ)).im
      have : (0 : ℝ) < w.im := hw
      simpa using this
  refine (hfinal.comp hshift).congr fun w => ?_
  simp only [Function.comp_apply, add_sub_cancel]

end IGBlueprint.Lib.N27_3
