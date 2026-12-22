import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.N20_0LawUnique
import IGBlueprint.Lib.N20_0RestartCore
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N21_2TurnGeometry
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N42_1KernelMap
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.OneUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

/-! The law of the plane ray with force points is invariant under rotations of the plane. -/

namespace IGBlueprint.Lib.N28_4.PolarPieces

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_5Scale
open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N20_1 IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneUnique
open IGBlueprint.Lib.RMk
open QuantumZipper.RS IGBlueprint.Lib.RadTransfer

/-! ### Angles -/

theorem rot_ne (α : ℝ) : cis α ≠ 0 := by
  unfold cis
  exact Complex.exp_ne_zero _

theorem rot_neg_mul (α : ℝ) : cis (-α) * cis α = 1 := by
  rw [← N24_5Scale.cis_add, neg_add_cancel]
  simp [cis]

theorem rot_mul_neg (α : ℝ) : cis α * cis (-α) = 1 := by
  rw [mul_comm, rot_neg_mul]

theorem rot_of_neg (u : ℝ) : cis (-u) = (cis u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (rot_neg_mul u)

/-! ### Rotations of the sphere -/

def rotHomeo (α : ℝ) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ (cis α) (rot_ne α)).onePointCongr

theorem rotHomeo_pt (α : ℝ) (z : ℂ) : rotHomeo α (pt z) = pt (cis α * z) := rfl

theorem rotHomeo_pole (α : ℝ) : rotHomeo α pole = pole := rfl

theorem value_rot (α : ℝ) (y : Sph) : value (rotHomeo α y) = cis α * value y := by
  induction y using OnePoint.rec with
  | infty => change (0 : ℂ) = cis α * 0; rw [mul_zero]
  | coe z => rfl

theorem rot_rot_neg (α : ℝ) (y : Sph) : rotHomeo (-α) (rotHomeo α y) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (cis (-α) * (cis α * z)) = pt z
    rw [← mul_assoc, rot_neg_mul, one_mul]

theorem rot_maps_disc (α : ℝ) : MapsTo (rotHomeo α) disc disc := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨cis α * z, mem_D_rotate α hz, rfl⟩

theorem rot_bij_disc (α : ℝ) : BijOn (rotHomeo α) disc disc := by
  refine ⟨rot_maps_disc α, (rotHomeo α).injective.injOn, fun y hy => ?_⟩
  refine ⟨rotHomeo (-α) y, rot_maps_disc (-α) hy, ?_⟩
  have h := rot_rot_neg (-α) y
  rwa [neg_neg] at h

theorem rot_maps_closure (α : ℝ) : MapsTo (rotHomeo α) (closure disc) (closure disc) :=
  (rot_maps_disc α).closure (rotHomeo α).continuous

theorem unboundedComp_rotate (α : ℝ) (K : Set ℂ) :
    unboundedComp ((fun z => cis α * z) '' K) = rotHomeo α '' unboundedComp K := by
  have hp : pole ∈ (pt '' K)ᶜ := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  have hi : pt '' ((fun z => cis α * z) '' K) = rotHomeo α '' (pt '' K) := by
    simp only [image_image]
    rfl
  rw [unboundedComp, unboundedComp, (rotHomeo α).image_connectedComponentIn hp,
    (rotHomeo α).image_compl, hi]
  rfl

theorem reciprocalDisk_rotate {K : Set ℂ} {s α : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) :
    reciprocalDisk ((fun z => cis α * z) '' K) s (rotHomeo α ∘ f ∘ rotHomeo α) := by
  set h := rotHomeo α with hh
  obtain ⟨⟨⟨hU, hV, hbij, hc, hhol⟩, hcl⟩, hp, hder⟩ := hf
  unfold reciprocalDisk
  rw [unboundedComp_rotate]
  have hlc : localCoord (h ∘ f ∘ h) = fun w => cis α * localCoord f (cis α * w) :=
    funext fun w => value_rot α _
  refine ⟨⟨⟨hU, ⟨h.isOpenMap _ hV.1, hV.2.image _ h.continuous.continuousOn⟩, ?_, ?_,
    fun z hz hzp => ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (h.injective.injOn.bijOn_image).comp (hbij.comp (rot_bij_disc α))
  · exact h.continuous.comp_continuousOn (hc.comp h.continuous.continuousOn (rot_maps_disc α))
  · have hz' : pt (cis α * z) ∈ disc := rot_maps_disc α hz
    have hfz : f (pt (cis α * z)) ≠ pole := fun h0 => hzp (by
      change h (f (pt (cis α * z))) = pole
      rw [h0]
      rfl)
    rw [hlc]
    exact ((hhol _ hz' hfz).comp z ((differentiableAt_id).const_mul (cis α))).const_mul _
  · exact h.continuous.comp_continuousOn
      (hcl.comp h.continuous.continuousOn (rot_maps_closure α))
  · change h (f (pt (cis α * 0))) = pole
    rw [mul_zero, hp]
    rfl
  · have hlc' : localCoord (invert ∘ h ∘ f ∘ h) =
        fun w => (cis α)⁻¹ * localCoord (invert ∘ f) (cis α * w) := by
      funext w
      show value (invert (h (f (pt (cis α * w))))) = _
      rw [N24_5Ray.value_invert, value_rot, mul_inv]
      congr 1
      exact (N24_5Ray.value_invert _).symm
    rw [hlc', deriv_const_mul_field, deriv_comp_mul_left, mul_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (rot_ne α), one_mul]
    exact hder

/-! ### Generation under a turn of the driver -/

theorem circle_closure (u : ℝ) : cis u ∈ closure D := by
  rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]

theorem rot_maps_closure_D (c : ℝ) : MapsTo (fun z => cis c * z) (closure D) (closure D) :=
  MapsTo.closure (fun _ hz => mem_D_rotate c hz) (continuous_const.mul continuous_id)

theorem turnInv {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (δ : ℝ) :
    EqOn (radialInv (fun s => δ + W s) t)
      (fun v => cis δ * radialInv W t (cis (-δ) * v)) (closure D) := by
  have hD : EqOn (radialInv (fun s => δ + W s) t)
      (fun v => cis δ * radialInv W t (cis (-δ) * v)) D := by
    intro y hy
    have h := radialInv_rotate hW (t := t) (mem_D_rotate (-δ) hy) δ
    rwa [← mul_assoc, rot_mul_neg, one_mul] at h
  intro v hv
  by_cases hvD : v ∈ D
  · exact hD hvD
  have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hv
  unfold radialInv
  simp only [ite_eq_right hvD]
  apply Tendsto.limUnder_eq
  have h1 : ContinuousWithinAt (fun v => cis δ * radialInv W t (cis (-δ) * v)) (closure D) v :=
    (continuousOn_const.mul (hg.1.comp (continuous_const.mul continuous_id).continuousOn
      (rot_maps_closure_D (-δ)))).continuousWithinAt hv
  have h2 := (h1.mono subset_closure).tendsto
  change Tendsto _ _ (𝓝 (cis δ * radialInv W t (cis (-δ) * v)))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h' := hD hy
  dsimp only at h'
  refine h'.symm.trans ?_
  unfold radialInv
  rw [if_pos hy]

theorem turnTip {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (δ : ℝ) :
    radialTip (fun s => δ + W s) t = cis δ * radialTip W t := by
  unfold radialTip
  rw [turnInv hW hg δ (circle_closure _)]
  simp only [N24_5Scale.cis_add]
  rw [← mul_assoc (cis (-δ)), rot_neg_mul, one_mul]

theorem turnGenerated {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : ∀ s : ℝ≥0, s ≤ t → diskGenerated W s) (δ : ℝ) :
    diskGenerated (fun s => δ + W s) t := by
  have h := hg t le_rfl
  have hinv := turnInv hW h δ
  obtain ⟨hc, hd, hb, hi, hder, hU⟩ := h
  have hDm : ∀ c : ℝ, MapsTo (fun z => cis c * z) D D := fun c _ hz => mem_D_rotate c hz
  have hDb : ∀ c : ℝ, BijOn (fun z => cis c * z) D D := by
    intro c
    refine ⟨hDm c, fun a _ b _ hab => mul_left_cancel₀ (rot_ne c) hab, fun y hy => ?_⟩
    exact ⟨cis (-c) * y, hDm (-c) hy, by
      change cis c * (cis (-c) * y) = y
      rw [← mul_assoc, rot_mul_neg, one_mul]⟩
  have hdom := radialDomain_rotate W t δ
  have hmap : ∀ z ∈ radialDomain W t,
      radialMap (fun s => δ + W s) t (cis δ * z) = cis δ * radialMap W t z := by
    intro z hz
    obtain ⟨y, hy⟩ := hz
    rw [radialMap_eq (DiskSol.rotate hy δ), radialMap_eq hy]
  have hgU : ∀ z ∈ radialDomain W t, radialMap W t z ∈ D := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hb.surjOn hz
    rw [hi.1 hy]
    exact hy
  have h0U : (0 : ℂ) ∈ radialDomain W t := by
    have hne : (radialDomain W t).Nonempty :=
      ⟨_, hb.mapsTo (show (0 : ℂ) ∈ D from mem_ball_self one_pos)⟩
    rw [hU] at hne ⊢
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  have hopen : IsOpen (radialDomain W t) :=
    RadGen.isOpen_radialDomain (hW.comp continuous_real_toNNReal).continuousOn
  have hEqD : EqOn (radialInv (fun s => δ + W s) t)
      (fun v => cis δ * radialInv W t (cis (-δ) * v)) D := fun v hv => hinv (subset_closure hv)
  unfold diskGenerated
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ hinv
    exact continuousOn_const.mul (hc.comp (continuous_const.mul continuous_id).continuousOn
      (rot_maps_closure_D (-δ)))
  · refine DifferentiableOn.congr ?_ hEqD
    exact (hd.comp (differentiable_id.const_mul (cis (-δ))).differentiableOn
      (hDm (-δ))).const_mul (cis δ)
  · rw [hdom]
    refine BijOn.congr ?_ hEqD.symm
    have h1 : BijOn (fun z => cis δ * z) (radialDomain W t)
        ((fun z => cis δ * z) '' radialDomain W t) :=
      InjOn.bijOn_image fun a _ b _ hab => mul_left_cancel₀ (rot_ne δ) hab
    exact h1.comp (hb.comp (hDb (-δ)))
  · intro y hy
    have hy' := hDm (-δ) hy
    rw [hEqD hy]
    dsimp only
    rw [hmap _ (hb.mapsTo hy'), hi.1 hy', ← mul_assoc, rot_mul_neg, one_mul]
  · intro z hz
    rw [hdom] at hz
    obtain ⟨z0, hz0, rfl⟩ := hz
    rw [hmap z0 hz0, hEqD (mem_D_rotate δ (hgU z0 hz0))]
    dsimp only
    rw [← mul_assoc (cis (-δ)), rot_neg_mul, one_mul, hi.2 hz0]
  · have he : radialMap (fun s => δ + W s) t =ᶠ[𝓝 0]
        fun y => cis δ * radialMap W t (cis (-δ) * y) := by
      have hm : ∀ᶠ y in 𝓝 (0 : ℂ), cis (-δ) * y ∈ radialDomain W t := by
        have hct : Tendsto (fun y : ℂ => cis (-δ) * y) (𝓝 0) (𝓝 0) := by
          have h : Tendsto (fun y : ℂ => cis (-δ) * y) (𝓝 0) (𝓝 (cis (-δ) * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          rwa [mul_zero] at h
        exact hct.eventually (hopen.mem_nhds h0U)
      filter_upwards [hm] with y hy
      have h1 := hmap _ hy
      rwa [← mul_assoc, rot_mul_neg, one_mul] at h1
    rw [he.deriv_eq, deriv_const_mul_field, deriv_comp_mul_left, mul_zero, smul_eq_mul,
      ← mul_assoc, rot_mul_neg, one_mul]
    exact hder
  · have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
      apply connectedComponentIn_nonempty_iff.1
      rw [← hU]
      exact ⟨0, h0U⟩
    have htip : radialTip (fun s => δ + W s) '' Icc 0 t =
        (fun z => cis δ * z) '' (radialTip W '' Icc 0 t) := by
      rw [image_image]
      exact image_congr fun s hs => turnTip hW (hg s hs.2) δ
    have hcompl : D \ radialTip (fun s => δ + W s) '' Icc 0 t =
        (fun z => cis δ * z) '' (D \ radialTip W '' Icc 0 t) := by
      rw [htip, image_diff (mul_right_injective₀ (rot_ne δ)), (hDb δ).image_eq]
    have himg := (Homeomorph.mulLeft₀ (cis δ) (rot_ne δ)).image_connectedComponentIn h0
    change (fun z => cis δ * z) '' connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 =
      connectedComponentIn ((fun z => cis δ * z) '' (D \ radialTip W '' Icc 0 t))
        (cis δ * 0) at himg
    rw [mul_zero] at himg
    rw [hdom, hcompl, ← himg, ← hU]

/-! ### The turned ray -/

def turn (α : ℝ) (a : PlaneRay) : PlaneRay :=
  ⟨fun s => fracTurn (a.U 0 + α) + (a.U s - a.U 0), a.X, fun s => cis α * a.η s⟩

theorem cis_turnU (α : ℝ) (a : PlaneRay) (s : ℝ) : cis ((turn α a).U s) = cis α * cis (a.U s) := by
  show cis (fracTurn (a.U 0 + α) + (a.U s - a.U 0)) = _
  rw [N24_5Scale.cis_add, cis_fracTurn, ← N24_5Scale.cis_add, ← N24_5Scale.cis_add]
  congr 1
  ring

theorem cis_turn_w (α : ℝ) (a : PlaneRay) (s : ℝ) :
    cis ((turn α a).w s) = cis (-α) * cis (a.w s) := by
  unfold PlaneRay.w
  rw [rot_of_neg (fracTurn _), rot_of_neg (fracTurn _), rot_of_neg α, cis_fracTurn, cis_fracTurn,
    cis_turnU, mul_inv]

theorem cis_turn_delta (α : ℝ) (a : PlaneRay) (s : ℝ) :
    cis ((turn α a).w s - a.w s) = cis (-α) := by
  rw [sub_eq_add_neg, N24_5Scale.cis_add, cis_turn_w, rot_of_neg (a.w s), mul_assoc,
    mul_inv_cancel₀ (rot_ne _), mul_one]

theorem trace_turn (α : ℝ) (a : PlaneRay) (s : ℝ) :
    (turn α a).trace s = (fun z => cis α * z) '' a.trace s := by
  unfold PlaneRay.trace
  rw [image_insert_eq, mul_zero, image_image]
  rfl

theorem inward_turn (α : ℝ) (a : PlaneRay) (s : ℝ) :
    (turn α a).inward s = N21_2.turnRadial ((turn α a).w s - a.w s) (a.inward s) := by
  unfold PlaneRay.inward N21_2.turnRadial N20_1R.Sh
  simp only [Radial.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · funext t
    simp only [turn]
    ring
  · funext i t
    by_cases hi : i = 0
    · simp only [hi, if_true, turn]
      ring
    · simp only [hi, if_false]

theorem continuous_of_generatedU {a : PlaneRay} (hg : a.generated) : Continuous a.U :=
  continuous_iff_continuousAt.2 fun x =>
    (hg (x + 1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one x))

theorem continuous_of_generatedη {a : PlaneRay} (hg : a.generated) : Continuous a.η :=
  continuous_iff_continuousAt.2 fun x =>
    (hg (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one x))

theorem inv_turn {α : ℝ} {a : PlaneRay} (hg : a.generated) (u : ℝ) :
    (turn α a).inv u = rotHomeo α ∘ a.inv u ∘ rotHomeo α := by
  obtain ⟨h1, h2⟩ := N24_5Scale.inv_spec hg u
  unfold PlaneRay.inv
  rw [trace_turn]
  have h0 : (0 : ℂ) ∈ (fun z => cis α * z) '' a.trace u := ⟨0, N24_5Ray.zero_mem_trace a u, mul_zero _⟩
  refine exteriorInverse_eq h0 (reciprocalDisk_rotate h1) ?_
  intro x hx
  have hx' : rotHomeo α x ∉ closure disc := fun hm => hx (by
    have := rot_maps_closure (-α) hm
    rwa [rot_rot_neg] at this)
  have h3 : exteriorInverse (a.trace u) u (rotHomeo α x) = pole := h2 _ hx'
  change rotHomeo α (exteriorInverse (a.trace u) u (rotHomeo α x)) = pole
  rw [h3]
  rfl

theorem turn_generated {α : ℝ} {a : PlaneRay} (hg : a.generated) : (turn α a).generated := by
  intro T
  obtain ⟨h1, h2, h3, h4⟩ := hg T
  have hUc := continuous_of_generatedU hg
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · have := h1.const_mul (cis α)
    rwa [mul_zero] at this
  · exact continuousOn_const.add (h2.sub continuousOn_const)
  · exact continuousOn_const.mul h3
  obtain ⟨hX, hat, htip, hstep⟩ := h4 s hs
  set r := a.inward s with hr
  set δ := (turn α a).w s - a.w s with hδ
  have hcδ : cis δ = cis (-α) := cis_turn_delta α a s
  have hrW : Continuous r.W :=
    continuous_const.sub ((hUc.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const)
  have hin : (turn α a).inward s = N21_2.turnRadial δ r := inward_turn α a s
  have hW' : (N21_2.turnRadial δ r).W = fun u => δ + r.W u := by
    funext u
    exact add_comm _ _
  have hgen : ∀ t : ℝ≥0, s + t ≤ T → ∀ u : ℝ≥0, u ≤ t → diskGenerated r.W u := by
    intro t ht u hu
    have hsu : s + (u : ℝ) ≤ T := by
      have : (u : ℝ) ≤ t := hu
      linarith
    exact (hstep u hsu).1
  have htip' : ∀ t : ℝ≥0, s + t ≤ T →
      (N21_2.turnRadial δ r).tip t = cis (-α) * r.tip t := by
    intro t ht
    unfold Radial.tip
    rw [hW', turnTip hrW (hgen t ht t le_rfl), hcδ]
  refine ⟨hX, ⟨?_, ?_⟩, ?_, fun t ht => ⟨?_, ?_, fun z hz => ?_⟩⟩
  · have h5 := reciprocalDisk_rotate (α := α) hat.1
    rw [inv_turn hg, trace_turn]
    exact h5
  · have h6 : cis α * cis ((turn α a).w s) = cis (a.w s) := by
      rw [cis_turn_w, ← mul_assoc, rot_mul_neg, one_mul]
    rw [inv_turn hg]
    change rotHomeo α (a.inv s (pt (cis α * cis ((turn α a).w s)))) = pt (cis α * a.η s)
    rw [h6, show a.inv s (pt (cis (a.w s))) = pt (a.η s) from hat.2]
    rfl
  · rw [hin]
    exact (continuousOn_const.mul htip).congr fun t ht => htip' t ht
  · rw [hin, hW']
    exact turnGenerated hrW (hgen t ht) δ
  · rw [hin, inv_turn hg, htip' t ht]
    change rotHomeo α (a.inv s (pt (cis α * (cis (-α) * r.tip t)))) = pt (cis α * a.η (s + t))
    rw [← mul_assoc, rot_mul_neg, one_mul, (hstep t ht).2.1]
    rfl
  · rw [hin, inv_turn hg, inv_turn hg]
    have hz' : cis α * z ∈ closure D := rot_maps_closure_D α hz
    have hri : (N21_2.turnRadial δ r).inv t z = cis (-α) * r.inv t (cis α * z) := by
      unfold Radial.inv
      rw [hW', turnInv hrW (hgen t ht t le_rfl) δ hz]
      have hcn : cis (-δ) = cis α := by
        rw [rot_of_neg δ, hcδ, rot_of_neg α, inv_inv]
      dsimp only
      rw [hcδ, hcn]
    rw [hri]
    change rotHomeo α (a.inv (s + t) (pt (cis α * z))) =
      rotHomeo α (a.inv s (pt (cis α * (cis (-α) * r.inv t (cis α * z)))))
    rw [← mul_assoc (cis α), rot_mul_neg, one_mul, (hstep t ht).2.2 _ hz']

/-! ### Measurability and algebra of the turn -/

theorem measurable_fracTurn : Measurable fracTurn :=
  Complex.measurable_arg.comp (by unfold cis; fun_prop : Continuous cis).measurable

theorem measurable_coords : Measurable (fun a : PlaneRay => a.U) ∧
    Measurable (fun a : PlaneRay => a.X) ∧ Measurable (fun a : PlaneRay => a.η) :=
  ⟨measurable_planeTuple.fst, measurable_planeTuple.snd.fst, measurable_planeTuple.snd.snd.fst⟩

theorem measurable_U (s : ℝ) : Measurable (fun a : PlaneRay => a.U s) :=
  (measurable_pi_apply s).comp measurable_coords.1

theorem measurable_X (s : ℝ) : Measurable (fun a : PlaneRay => a.X s) :=
  (measurable_pi_apply s).comp measurable_coords.2.1

theorem measurable_eta (s : ℝ) : Measurable (fun a : PlaneRay => a.η s) :=
  (measurable_pi_apply s).comp measurable_coords.2.2

theorem measurable_dec₁ : Measurable (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) :=
  measurable_planeTuple.snd.snd.snd.fst

theorem measurable_dec₂ : Measurable (fun a : PlaneRay => decide (Continuous a.X)) :=
  measurable_planeTuple.snd.snd.snd.snd

theorem turnU_cont (α : ℝ) (a : PlaneRay) : Continuous (turn α a).U ↔ Continuous a.U := by
  constructor
  · intro h
    have h' : Continuous fun s => (turn α a).U s - (fracTurn (a.U 0 + α) - a.U 0) :=
      h.sub continuous_const
    refine h'.congr fun s => ?_
    simp only [turn]
    ring
  · intro h
    exact continuous_const.add (h.sub continuous_const)

theorem turnη_cont (α : ℝ) (a : PlaneRay) : Continuous (turn α a).η ↔ Continuous a.η := by
  constructor
  · intro h
    have h' : Continuous fun s => cis (-α) * (turn α a).η s := continuous_const.mul h
    refine h'.congr fun s => ?_
    simp only [turn]
    rw [← mul_assoc, rot_neg_mul, one_mul]
  · intro h
    exact continuous_const.mul h

theorem measurable_turn (α : ℝ) : Measurable (turn α) := by
  apply measurable_comap_iff.2
  change Measurable (fun a : PlaneRay => ((turn α a).U, (turn α a).X, (turn α a).η,
    decide (Continuous (turn α a).U ∧ Continuous (turn α a).η), decide (Continuous (turn α a).X)))
  simp only [turnU_cont, turnη_cont]
  refine (Measurable.of_eval fun s => ?_).prodMk (measurable_coords.2.1.prodMk
    ((Measurable.of_eval fun s => (measurable_eta s).const_mul _).prodMk
      (measurable_dec₁.prodMk measurable_dec₂)))
  exact (measurable_fracTurn.comp ((measurable_U 0).add_const α)).add
    ((measurable_U s).sub (measurable_U 0))

theorem viewU_cont (t : ℝ) (a : PlaneRay) : Continuous (a.viewedAt t).U ↔ Continuous a.U := by
  constructor
  · intro h
    have h' : Continuous fun s => (a.viewedAt t).U (s - t) - (fracTurn (a.U t) - a.U t) :=
      (h.comp (continuous_id.sub continuous_const)).sub continuous_const
    refine h'.congr fun s => ?_
    simp only [PlaneRay.viewedAt, sub_add_cancel]
    ring
  · intro h
    exact continuous_const.add ((h.comp (continuous_id.add continuous_const)).sub continuous_const)

theorem viewη_cont (t : ℝ) (a : PlaneRay) : Continuous (a.viewedAt t).η ↔ Continuous a.η := by
  have he : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · intro h
    have h' : Continuous fun s => (Real.exp (-t) : ℂ)⁻¹ * (a.viewedAt t).η (s - t) :=
      continuous_const.mul (h.comp (continuous_id.sub continuous_const))
    refine h'.congr fun s => ?_
    simp only [PlaneRay.viewedAt, sub_add_cancel]
    rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]
  · intro h
    exact continuous_const.mul (h.comp (continuous_id.add continuous_const))

theorem viewX_cont (t : ℝ) (a : PlaneRay) : Continuous (a.viewedAt t).X ↔ Continuous a.X := by
  constructor
  · intro h
    have h' : Continuous fun s => (a.viewedAt t).X (s - t) :=
      h.comp (continuous_id.sub continuous_const)
    refine h'.congr fun s => ?_
    simp only [PlaneRay.viewedAt, sub_add_cancel]
  · intro h
    exact h.comp (continuous_id.add continuous_const)

theorem measurable_view (t : ℝ) : Measurable (fun a : PlaneRay => a.viewedAt t) := by
  apply measurable_comap_iff.2
  change Measurable (fun a : PlaneRay => ((a.viewedAt t).U, (a.viewedAt t).X, (a.viewedAt t).η,
    decide (Continuous (a.viewedAt t).U ∧ Continuous (a.viewedAt t).η),
    decide (Continuous (a.viewedAt t).X)))
  simp only [viewU_cont, viewη_cont, viewX_cont]
  refine (Measurable.of_eval fun s => ?_).prodMk
    ((Measurable.of_eval fun s => measurable_X (s + t)).prodMk
    ((Measurable.of_eval fun s => (measurable_eta (s + t)).const_mul _).prodMk
      (measurable_dec₁.prodMk measurable_dec₂)))
  exact (measurable_fracTurn.comp (measurable_U t)).add
    ((measurable_U (s + t)).sub (measurable_U t))

theorem view_turn (α t : ℝ) (a : PlaneRay) : (turn α a).viewedAt t = turn α (a.viewedAt t) := by
  have h1 : fracTurn ((turn α a).U t) = fracTurn (fracTurn (a.U t) + (a.U (0 + t) - a.U t) + α) := by
    apply fracTurn_congr
    rw [cis_turnU, zero_add, sub_self, add_zero, N24_5Scale.cis_add (fracTurn _), cis_fracTurn,
      mul_comm]
  unfold PlaneRay.viewedAt
  simp only [turn, PlaneRay.mk.injEq, true_and]
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · have h2 : fracTurn (fracTurn (a.U 0 + α) + (a.U t - a.U 0)) =
        fracTurn (fracTurn (a.U t) + (a.U (0 + t) - a.U t) + α) := h1
    rw [h2]
    ring
  · ring

theorem phase_turn (α ρ t : ℝ) (a : PlaneRay) : (turn α a).phase ρ t = cis α * a.phase ρ t := by
  unfold PlaneRay.phase
  rw [N24_5Scale.cis_add, N24_5Scale.cis_add (a.U t), cis_turnU]
  rw [mul_assoc]
  rfl

theorem turn_turn_neg (α : ℝ) {a : PlaneRay} (ha : a.U 0 = fracTurn (a.U 0)) :
    turn (-α) (turn α a) = a := by
  have h1 : fracTurn ((turn α a).U 0 + -α) = a.U 0 := by
    refine (fracTurn_congr ?_).trans ha.symm
    rw [N24_5Scale.cis_add, cis_turnU, mul_comm (cis α), mul_assoc, rot_mul_neg, mul_one]
  have hU : (turn (-α) (turn α a)).U = a.U := by
    funext s
    change fracTurn ((turn α a).U 0 + -α) + ((turn α a).U s - (turn α a).U 0) = a.U s
    rw [h1]
    simp only [turn]
    ring
  have hη : (turn (-α) (turn α a)).η = a.η := by
    funext s
    change cis (-α) * (cis α * a.η s) = a.η s
    rw [← mul_assoc, rot_neg_mul, one_mul]
  calc turn (-α) (turn α a) = ⟨(turn (-α) (turn α a)).U, a.X, (turn (-α) (turn α a)).η⟩ := rfl
    _ = a := by rw [hU, hη]

theorem turn_zero_fixed (α : ℝ) (a : PlaneRay) : (turn α a).U 0 = fracTurn ((turn α a).U 0) := by
  have h : (turn α a).U 0 = fracTurn (a.U 0 + α) := by
    change fracTurn (a.U 0 + α) + (a.U 0 - a.U 0) = _
    rw [sub_self, add_zero]
  rw [h]
  exact fracTurn_congr (cis_fracTurn _).symm

/-! ### The uniform phase is invariant -/

theorem map_cis_arc (a : ℝ) : (volume.restrict (Ico a (a + 2 * π))).map cis =
    (volume.restrict (Ico 0 (2 * π))).map cis := by
  haveI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * π) → ℂ := fun θ => (AddCircle.toCircle θ : ℂ)
  have hg : Measurable g := (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  have hcis : ∀ x : ℝ, g (x : AddCircle (2 * π)) = cis x := by
    intro x
    change ((AddCircle.toCircle (x : AddCircle (2 * π))) : ℂ) = cis x
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
    rfl
  have key : ∀ b : ℝ, (volume.restrict (Ico b (b + 2 * π))).map cis =
      (volume : Measure (AddCircle (2 * π))).map g := by
    intro b
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← (AddCircle.measurePreserving_mk (2 * π) b).map_eq,
      Measure.map_map hg (AddCircle.measurePreserving_mk (2 * π) b).measurable]
    exact congrArg (fun f => Measure.map f _) (funext fun x => (hcis x).symm)
  rw [key a]
  have h0 := key 0
  rw [zero_add] at h0
  rw [h0]

theorem uniformPhase_turn (α : ℝ) : uniformPhase.map (fun z => cis α * z) = uniformPhase := by
  have hc : Measurable cis := (by unfold cis; fun_prop : Continuous cis).measurable
  have hm : Measurable (fun z : ℂ => cis α * z) := measurable_const.mul measurable_id
  have hsh : Measurable (fun x : ℝ => α + x) := measurable_const.add measurable_id
  have key : (volume.restrict (Ico (0 : ℝ) (2 * π))).map (fun x => cis α * cis x) =
      (volume.restrict (Ico (0 : ℝ) (2 * π))).map cis := by
    have he : (fun x => cis α * cis x) = cis ∘ fun x => α + x :=
      funext fun x => (N24_5Scale.cis_add α x).symm
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) α).restrict_preimage
      (measurableSet_Ico (a := α) (b := α + 2 * π))
    have hpre : (fun x => α + x) ⁻¹' Ico α (α + 2 * π) = Ico 0 (2 * π) := by
      ext x
      simp only [mem_preimage, mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre] at hmp
    rw [he, ← Measure.map_map hc hsh, hmp.map_eq, map_cis_arc]
  unfold uniformPhase fullTurn
  rw [Measure.map_map hm hc]
  unfold normalize
  rw [Measure.map_smul, Measure.map_smul]
  · exact congrArg _ key
  all_goals first | exact hc.aemeasurable | exact (hm.comp hc).aemeasurable

/-! ### The restart property -/

def rotW (α w : ℝ) : ℝ := -fracTurn (α - w)

def rotRec (α ρ : ℝ) (z : PlaneRecord) : PlaneRecord :=
  (z.1, fun s => (cis α * (z.2.1 s).1, (z.2.1 s).2.1, cis α * (z.2.1 s).2.2),
    CircleWord.reciprocal (rotW α z.2.2.w) (headV z.2.2 + (rotW α z.2.2.w - z.2.2.w)) ρ)

theorem rotW_w (α : ℝ) (a : PlaneRay) (t : ℝ) : rotW α (a.w t) = (turn α a).w t := by
  unfold rotW PlaneRay.w
  congr 1
  apply fracTurn_congr
  rw [sub_neg_eq_add, N24_5Scale.cis_add, cis_fracTurn, cis_turnU]

theorem headV_reciprocal (w v ρ : ℝ) : headV (CircleWord.reciprocal w v ρ) = v := rfl

theorem record_turn (α ρ t : ℝ) (a : PlaneRay) :
    (turn α a).record ρ t = rotRec α ρ (a.record ρ t) := by
  unfold PlaneRay.record rotRec
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext s
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    exact cis_turnU α a (min s t)
  · change CircleWord.reciprocal ((turn α a).w t) ((turn α a).w t - a.X t) ρ =
      CircleWord.reciprocal (rotW α (a.w t)) (a.w t - a.X t + (rotW α (a.w t) - a.w t)) ρ
    rw [rotW_w]
    congr 1
    ring

theorem measurable_rotW (α : ℝ) : Measurable (rotW α) :=
  (measurable_fracTurn.comp (measurable_const.sub measurable_id)).neg

theorem measurable_marks_w : Measurable (fun z : PlaneRecord => z.2.2.w) :=
  measurable_planeMarks.fst

theorem measurable_marks_v : Measurable (fun z : PlaneRecord => headV z.2.2) := by
  have h : Measurable (fun z : PlaneRecord => (planeMarks z).2 + z.2.2.w - 2 * π) :=
    (measurable_planeMarks.snd.add measurable_marks_w).sub_const (2 * π)
  convert h using 1
  funext z
  change headV z.2.2 = headV z.2.2 + 2 * π - z.2.2.w + z.2.2.w - 2 * π
  ring

theorem measurable_rotRec (α ρ : ℝ) : Measurable (rotRec α ρ) := by
  have hp : Measurable (fun z : PlaneRecord => z.2.1) := measurable_snd.fst
  refine measurable_fst.prodMk (Measurable.prodMk (Measurable.of_eval fun s => ?_) ?_)
  · have hs : Measurable (fun z : PlaneRecord => z.2.1 s) := (measurable_pi_apply s).comp hp
    exact (hs.fst.const_mul _).prodMk (hs.snd.fst.prodMk (hs.snd.snd.const_mul _))
  · have hw := (measurable_rotW α).comp measurable_marks_w
    exact (N20_0.measurable_reciprocalWord ρ).comp
      (hw.prodMk (measurable_marks_v.add (hw.sub measurable_marks_w)))

theorem legal_rotRec {α ρ : ℝ} {z : PlaneRecord} (hz : z ∈ legalPlaneRecord ρ) :
    rotRec α ρ z ∈ legalPlaneRecord ρ := by
  refine ⟨⟨rfl, ⟨(headV z.2.2 + (rotW α z.2.2.w - z.2.2.w), ρ, 1), rfl, rfl⟩⟩, ?_⟩
  have h := hz.2
  change headV z.2.2 + 2 * π - z.2.2.w ∈ Icc 0 (2 * π) at h
  change headV z.2.2 + (rotW α z.2.2.w - z.2.2.w) + 2 * π - rotW α z.2.2.w ∈ Icc 0 (2 * π)
  convert h using 1
  ring

theorem turn_restart (p : Seed) (hp : p.good) (α t : ℝ) :
    PlaneRestart p.q p.ρ p.μ (p.rayLaw.map (turn α)) (fun _ => t) := by
  have hP := IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp
  obtain ⟨hprob, hae, hcl⟩ := hP
  have hrs := (hcl t).2.2
  set P := p.rayLaw with hPdef
  haveI : IsProbabilityMeasure P := hprob
  let F (a : PlaneRay) := a.record p.ρ t
  let G (a : PlaneRay) := a.inward t
  let K (z : PlaneRecord) := radial p.q (-p.μ) z.2.2
  have h0 : Given P F G K := hrs
  obtain ⟨Ω, mΩ, Q, hQ, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  let H : Ω → CPath := toCPath B hBc
  have hHm : Measurable H := measurable_toCPath hBm hBc
  have hH₀ : ∀ᵐ b ∂Q.map H, b.1 0 = 0 :=
    (ae_map_iff hHm.aemeasurable
      (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2 (ae_of_all _ hB0)
  have hBH := isBrownianReal_canonBM hB.toIsPreBrownianReal hBm hBc
  set W := Q.map H with hWdef
  haveI : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).2 hQ
  have hW : IsBrownianReal canonBM0 W := by
    refine ⟨hBH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with b hb
    simp [canonBM, canonBM0, hb]
  have hΨ := measurable_planeSolver (μ := p.μ) hp.1 hp.2
  let K1 (z : PlaneRecord) := W.map (fun b => planeSolver p.q p.ρ p.μ (z, b))
  have hsec (z : PlaneRecord) : Measurable (fun b => planeSolver p.q p.ρ p.μ (z, b)) :=
    hΨ.comp measurable_prodMk_left
  have hK1m : Measurable K1 := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have heq : (fun z => K1 z A) =
        fun z => W (Prod.mk z ⁻¹' (planeSolver p.q p.ρ p.μ ⁻¹' A)) := by
      funext z
      exact Measure.map_apply (hsec z) hA
    rw [heq]
    exact measurable_measure_prodMk_left (hΨ hA)
  have hK1 : ∀ z ∈ legalPlaneRecord p.ρ, K1 z = K z := fun z hz =>
    planeSolver_kernel_eq hp.2 hW hz
  have hcont : ∀ᵐ a ∂P, a ∈ planeCont := hae.mono fun a ha =>
    ⟨⟨continuous_of_generatedU ha.1, continuous_of_generatedη ha.1⟩, ha.2.1⟩
  have hlegal : ∀ᵐ a ∂P, F a ∈ legalPlaneRecord p.ρ := hae.mono fun a ha =>
    record_legalPlaneRecord ha.1 _ _
  have h1 : Given P F G K1 := by
    refine given_kernel_congr h0 ?_
    have hl : ∀ᵐ z ∂P.map F, z ∈ legalPlaneRecord p.ρ :=
      (ae_map_iff h0.1 (measurableSet_legalPlaneRecord _)).2 hlegal
    exact hl.mono fun z hz => (hK1 z hz).symm
  let δ (z : PlaneRecord) := rotW α z.2.2.w - z.2.2.w
  have hδ : Measurable δ := ((measurable_rotW α).comp measurable_marks_w).sub measurable_marks_w
  let T (x : PlaneRecord × Radial) := N21_2.turnRadial (δ x.1) x.2
  have hT : Measurable T :=
    N21_2.measurable_turnRadial_eval.comp ((hδ.comp measurable_fst).prodMk measurable_snd)
  have h2 : Given P F (fun a => T (F a, G a)) (fun z => K1 (rotRec α p.ρ z)) := by
    refine N42_1KernelMap.given_map_parameter h1 hT ?_
    have hl : ∀ᵐ z ∂P.map F, z ∈ legalPlaneRecord p.ρ :=
      (ae_map_iff h0.1 (measurableSet_legalPlaneRecord _)).2 hlegal
    refine hl.mono fun z hz => ?_
    have hwv : z.2.2.w - headV z.2.2 ∈ Icc 0 (2 * π) := by
      have h := hz.2
      change headV z.2.2 + 2 * π - z.2.2.w ∈ Icc 0 (2 * π) at h
      constructor <;> linarith [h.1, h.2]
    change (K1 z).map (N21_2.turnRadial (δ z)) = K1 (rotRec α p.ρ z)
    rw [hK1 z hz, hK1 _ (legal_rotRec hz)]
    change (radial p.q (-p.μ) z.2.2).map (N21_2.turnRadial (δ z)) =
      radial p.q (-p.μ) (CircleWord.reciprocal (rotW α z.2.2.w) (headV z.2.2 + δ z) p.ρ)
    conv_lhs => rw [eq_reciprocal_of_mem hz.1]
    rw [N21_2.radial_reciprocal_shift p hp hwv (δ z)]
    congr 2
    change z.2.2.w + (rotW α z.2.2.w - z.2.2.w) = rotW α z.2.2.w
    ring
  have h3 : Given P (rotRec α p.ρ ∘ F) (fun a => T (F a, G a)) K1 := by
    refine ⟨(measurable_rotRec α p.ρ).comp_aemeasurable h2.1, h2.2.1, hK1m.aemeasurable,
      ae_of_all _ fun z => (Measure.isProbabilityMeasure_map_iff (hsec z).aemeasurable).2
        inferInstance, fun A B' hA hB' => ?_⟩
    exact h2.2.2.2.2 (rotRec α p.ρ ⁻¹' A) B' (measurable_rotRec α p.ρ hA) hB'
  have eF : F ∘ turn α = rotRec α p.ρ ∘ F := funext fun a => record_turn α p.ρ t a
  have eG : G ∘ turn α = fun a => T (F a, G a) := by
    funext a
    change (turn α a).inward t = N21_2.turnRadial (rotW α (a.w t) - a.w t) (a.inward t)
    rw [rotW_w]
    exact inward_turn α a t
  have h4 : Given P (F ∘ turn α) (G ∘ turn α) K1 := by
    rw [eF, eG]
    exact h3
  have hcont' : ∀ᵐ b ∂P.map (turn α), b ∈ planeCont := by
    refine (ae_map_iff (measurable_turn α).aemeasurable measurableSet_planeCont).2
      (hcont.mono fun a ha => ?_)
    exact ⟨⟨(turnU_cont α a).2 ha.1.1, (turnη_cont α a).2 ha.1.2⟩, ha.2⟩
  have hF' : AEMeasurable F (P.map (turn α)) :=
    aemeasurable_plane_record hcont' aemeasurable_const p.ρ
  have hG' : AEMeasurable G (P.map (turn α)) :=
    aemeasurable_plane_inward hcont' (s := fun _ => t) aemeasurable_const
  have h5 : Given (P.map (turn α)) F G K1 :=
    given_map_of_comp (measurable_turn α) hF' hG' hK1m h4
  refine given_kernel_congr h5 (K' := K) ?_
  have hmap : (P.map (turn α)).map F = P.map (F ∘ turn α) :=
    AEMeasurable.map_map_of_aemeasurable hF' (measurable_turn α).aemeasurable
  rw [hmap]
  have hl : ∀ᵐ z ∂P.map (F ∘ turn α), z ∈ legalPlaneRecord p.ρ := by
    refine (ae_map_iff h4.1 (measurableSet_legalPlaneRecord _)).2 (hlegal.mono fun a ha => ?_)
    rw [eF]
    exact legal_rotRec ha
  exact hl.mono fun z hz => hK1 z hz

/-! ### The law of the turned ray -/

theorem turn_planeLaw (p : Seed) (hp : p.good) (α : ℝ) :
    PlaneLaw p.q p.ρ p.μ (p.rayLaw.map (turn α)) := by
  have hrs := fun t => turn_restart p hp α t
  have hP := IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp
  obtain ⟨hprob, hae, hcl⟩ := hP
  set P := p.rayLaw with hPdef
  haveI : IsProbabilityMeasure P := hprob
  have hR := measurable_turn α
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 hprob, ?_, fun t => ⟨?_, ?_, hrs t⟩⟩
  · let good (a : PlaneRay) := a.generated ∧ Continuous a.X ∧ a.U 0 = fracTurn (a.U 0)
    set N := toMeasurable P {a | ¬good a} with hN
    have hN0 : P N = 0 := by
      rw [hN, measure_toMeasurable]
      exact ae_iff.1 hae
    let Gd : Set PlaneRay := {b | b.U 0 = fracTurn (b.U 0)}
    have hGd : MeasurableSet Gd :=
      measurableSet_eq_fun (measurable_U 0) (measurable_fracTurn.comp (measurable_U 0))
    have hset : MeasurableSet (Gd ∩ (turn (-α) ⁻¹' N)ᶜ) :=
      hGd.inter (measurable_turn (-α) (measurableSet_toMeasurable _ _)).compl
    have hmem : ∀ᵐ b ∂P.map (turn α), b ∈ Gd ∩ (turn (-α) ⁻¹' N)ᶜ := by
      refine (ae_map_iff hR.aemeasurable hset).2 ?_
      have hnN : ∀ᵐ a ∂P, a ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      filter_upwards [hae, hnN] with a ha han
      refine ⟨turn_zero_fixed α a, ?_⟩
      change turn (-α) (turn α a) ∉ N
      rwa [turn_turn_neg α ha.2.2]
    refine hmem.mono fun b hb => ?_
    have hg : good (turn (-α) b) := by
      by_contra h
      exact hb.2 (subset_toMeasurable P _ h)
    have hbb : turn α (turn (-α) b) = b := by
      have h := turn_turn_neg (-α) hb.1
      rwa [neg_neg] at h
    refine ⟨?_, ?_, hb.1⟩
    · rw [← hbb]
      exact turn_generated hg.1
    · exact hg.2.1
  · have hV := measurable_view t
    rw [Measure.map_map hV hR]
    have he : (fun a : PlaneRay => a.viewedAt t) ∘ turn α =
        turn α ∘ fun a => a.viewedAt t := funext fun a => view_turn α t a
    rw [he, ← Measure.map_map hR hV, (hcl t).1]
  · obtain ⟨-, hlaw⟩ := (hcl t).2.1
    let f (a : PlaneRay) := (a.phase p.ρ t, a.X t)
    have hc : Measurable cis := (by unfold cis; fun_prop : Continuous cis).measurable
    have hf : Measurable f := by
      refine (hc.comp ?_).prodMk (measurable_X t)
      exact (measurable_U t).add (((measurable_X t).const_mul _).div_const _)
    have hm : Measurable (fun z : ℂ => cis α * z) := measurable_const.mul measurable_id
    refine ⟨hf.aemeasurable, ?_⟩
    change (P.map (turn α)).map f = _
    have he : f ∘ turn α = Prod.map (fun z => cis α * z) id ∘ f := by
      funext a
      exact Prod.ext (phase_turn α p.ρ t a) rfl
    have hlaw' : P.map f = uniformPhase.prod (gapLaw p.q p.ρ p.μ) := hlaw
    rw [Measure.map_map hf hR, he, ← Measure.map_map (hm.prodMap measurable_id) hf, hlaw']
    haveI : SFinite uniformPhase := by
      unfold uniformPhase normalize
      infer_instance
    haveI : SFinite (gapLaw p.q p.ρ p.μ) := by
      unfold gapLaw normalize weight
      infer_instance
    rw [← Measure.map_prod_map _ _ hm measurable_id, uniformPhase_turn, Measure.map_id]

/-- Rotations preserve the ray law, and turn the trace. -/
theorem rotation (p : Seed) (hp : p.good) (α : ℝ) :
    ∃ R : PlaneRay → PlaneRay, Measurable R ∧ p.rayLaw.map R = p.rayLaw ∧
      ∀ᵐ e ∂p.rayLaw, range (R e).η = (fun z : ℂ => cis α * z) '' range e.η := by
  refine ⟨turn α, measurable_turn α, ?_, ae_of_all _ fun e => ?_⟩
  · exact planeLaw_unique hp.1 hp.2 (turn_planeLaw p hp α)
      (IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp)
  · exact range_comp (fun z : ℂ => cis α * z) e.η

end IGBlueprint.Lib.N28_4.PolarPieces
