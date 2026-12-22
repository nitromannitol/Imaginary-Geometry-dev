import IGBlueprint.Lib.N27_5TravelRead
import IGBlueprint.Lib.N27_5TravelChart
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N24_3Proper

/-!
# Reading a test at a fixed seed under any field law absolutely continuous to the disk field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

/-- A statement holding for every value of a second variable, outside a measurable bad set,
passes from one law to an absolutely continuous law. -/
theorem ae_forall_of_ac {X Y Ω Ω' : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {N : Set (X × Y)} (hN : MeasurableSet N) {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → X}
    (hg : AEMeasurable g P) {Q : Measure Ω'} {H : Ω' → X} (hH : AEMeasurable H Q)
    (hac : Q.map H ≪ P.map g) (h : ∀ᵐ ω ∂P, ∀ y, (g ω, y) ∉ N) :
    ∀ᵐ ω ∂Q, ∀ y, (H ω, y) ∉ N := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  have hE : AnalyticSet (Prod.fst '' N) := hN.analyticSet.image_of_continuous continuous_fst
  have h1 : (P.map g) (Prod.fst '' N) = 0 := by
    rw [Measure.map_apply₀ hg (InteractingSLE.analyticSet_nullMeasurableSet hE (P.map g))]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    obtain ⟨p, hp, hpω⟩ := hω
    intro hall
    refine hall p.2 ?_
    have : (g ω, p.2) = p := Prod.ext hpω.symm rfl
    rw [this]
    exact hp
  have h2 : Q (H ⁻¹' (Prod.fst '' N)) = 0 :=
    le_antisymm ((Measure.le_map_apply hH _).trans (hac h1).le) zero_le
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h2)
  obtain ⟨y, hy⟩ := not_forall.1 hω
  exact ⟨(H ω, y), not_not.1 hy, rfl⟩

theorem simple_nontrivial {J : Curve} (h : J.Simple) : J.Nontrivial := by
  have h0 : (0 : ℝ) ∈ unitInterval := unitInterval.zero_mem
  have h1 : (1 : ℝ) ∈ unitInterval := unitInterval.one_mem
  exact ⟨J.run 0, ⟨0, h0, rfl⟩, J.run 1, ⟨1, h1, rfl⟩, fun he => zero_ne_one (h h0 h1 he)⟩

/-- Restricting and then translating a field is translating it. -/
theorem moveField_of_restrict {U V D : Window} (hVU : V ≤ U) (z : ℂ)
    (hm : MapsTo (fun w : ℂ => w + z) (points D) (points V)) (f : Fld U) :
    moveField D z 0 (restrictField V f) = moveField D z 0 f := by
  unfold moveField
  rw [← pullAdd_id_restrict hVU, N4_6FieldCompose.pullAdd_comp (f := id) (a := fun _ => (0 : ℝ))
    (g := fun w : ℂ => w + z) (b := fun _ => (0 : ℝ))
    differentiableOn_id (injOn_id _) hVU continuousOn_const
    (differentiableOn_id.add (differentiableOn_const z))
    (fun _ _ _ _ h => add_right_cancel h) hm continuousOn_const]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => ?_) (fun w _ => ?_)
  · rfl
  · simp

theorem restrictDist_of_restrict {U V A : Window} (hAV : A ≤ V) (hVU : V ≤ U) (f : Fld U) :
    restrictDist A (restrictField V f) = restrictDist A f := by
  rw [restrictField_eq hVU]
  ext φ
  rw [restrictDist_apply, restrictDist_apply, restrictDist_apply]
  congr 1
  apply DFunLike.ext
  intro x
  rw [coe_testIncl hVU, coe_testIncl hAV, coe_testIncl (hAV.trans hVU)]

/-- The law of the written field of a chart is the zero-seed field law of the image data. -/
theorem write_law {c : InteriorChart} (hc : c.good) {k : ℝ} (hk : flowing k) {m : ℂ → ℝ}
    (hm : properData c.U m) :
    (gffLaw c.U m).map (c.write k) = gffLaw c.V (c.imageMean k m) := by
  have hp : (Seed.flow k 0 0).good := PlaneTurn.flow_good hk
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 c.U.isOpen 0 hm.2.2.1
  set B : Window := win (ball 0 (ε / 2)) with hBdef
  have hBp : points B = ball 0 (ε / 2) := by
    show interior (ball (0 : ℂ) (ε / 2)) = _
    exact isOpen_ball.interior_eq
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcl : closure (points B) ⊆ points c.U := by
    rw [hBp]
    exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hεU)
  have hB : exitWindow B c.U := by
    refine ⟨by rw [hBp]; exact mem_ball_self hε2, ?_, ?_, hcl⟩
    · rw [hBp]; exact (convex_ball _ _).isConnected (nonempty_ball.2 hε2)
    · rw [hBp]; exact isBounded_ball.isCompact_closure
  have hmV := N24_3.image_properData hc hm k
  have hBi := N24_3.image_exitWindow hc hB
  have hml : LocallyIntegrableOn m (points c.U) :=
    (N25_2.continuousOn_of_harmonic hm.2.2.2.2).locallyIntegrableOn c.U.isOpen.measurableSet
  have hmlV : LocallyIntegrableOn (c.imageMean k m) (points c.V) :=
    (N25_2.continuousOn_of_harmonic hmV.2.2.2.2).locallyIntegrableOn c.V.isOpen.measurableSet
  have hJf := N27_1.exitJoint_field h22 hp hm hB hml
  have hLf := N27_1.exitJoint_field h22 hp hmV hBi hmlV
  obtain ⟨P, hPm, hae, -, -⟩ := (((IGBlueprint.n24_3 c k m hk hc hm) B hB).1)
  have hfst : P.map Prod.fst = exitJoint (Seed.flow k 0 0) m B c.U := hPm.1
  have hsnd : P.map Prod.snd =
      exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V := hPm.2
  obtain ⟨i, hi, hw, -⟩ := write_left_inverse hc k
  rw [← hJf, ← hLf, ← hfst, ← hsnd, Measure.map_map measurable_snd measurable_fst,
    Measure.map_map hw (measurable_snd.comp measurable_fst),
    Measure.map_map measurable_snd measurable_snd]
  exact Measure.map_congr (hae.mono fun z hz => hz.1.symm)

theorem measurable_restrict_window {U V : Window} (hVU : V ≤ U) :
    Measurable (restrictField (U := U) V) := by
  have e : restrictField (U := U) V = restrictDist V := funext fun T => restrictField_eq hVU T
  rw [e]
  exact measurable_restrictDist V

theorem pullAdd_restrict_left {U V E : Window} (hVU : V ≤ U) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points E)) (hfi : InjOn f (points E))
    (hfm : MapsTo f (points E) (points V)) (ha : ContinuousOn a (points E)) (h : Fld U) :
    pullAdd E f a (restrictField V h) = pullAdd E f a h := by
  rw [← pullAdd_id_restrict hVU, N4_6FieldCompose.pullAdd_comp (f := id) (a := fun _ => (0 : ℝ))
    differentiableOn_id (injOn_id _) hVU continuousOn_const hf hfi hfm ha]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => ?_) (fun w _ => ?_)
  · rfl
  · simp

theorem disk_compact_closure {V : Window} (hV : Disk V) : IsCompact (closure (points V)) := by
  obtain ⟨c, r, -, hb⟩ := hV
  rw [hb]
  exact isBounded_ball.isCompact_closure

/-- A conformal image of a disk is simply connected. -/
theorem scDomain_of_conformal {V T : Window} (hV : Disk V) {F : ℂ → ℂ}
    (hF : BijOn F (points V) (points T)) (hd : DifferentiableOn ℂ F (points V)) : scDomain T := by
  obtain ⟨c, r, hr, hb⟩ := hV
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : MapsTo (fun w : ℂ => w * (r : ℂ) + c) (ball (0 : ℂ) 1) (points V) := by
    intro w hw
    have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [hb, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith
  have hψ : BijOn (fun w : ℂ => w * (r : ℂ) + c) (ball (0 : ℂ) 1) (points V) := by
    refine ⟨hm, fun x _ y _ h => mul_right_cancel₀ hr' (add_right_cancel h), fun w hw => ?_⟩
    refine ⟨(w - c) / r, ?_, ?_⟩
    · rw [hb, mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_lt_one hr]
      exact hw
    · show (w - c) / r * r + c = w
      rw [div_mul_cancel₀ _ hr', sub_add_cancel]
  exact N27_1.Q025.Items.Transfer.scDomain_of_disk _ (hF.comp hψ)
    (hd.comp ((differentiableOn_id.mul_const _).add_const _) hm)

/-- The pulled field at a fixed seed of the source disk has a law absolutely continuous to the
zero boundary field of a buffer disk. -/
theorem source_ac {k : ℝ} (hk : flowing k) {A U E W B : Window} (hA : Disk A) (hU : Disk U)
    (hW : Disk W) (hAU : insideCompactly A U) (hUB : insideCompactly U B) (hEW : E ≤ W)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hf : DifferentiableOn ℂ f (points B)) (hfi : InjOn f (points B))
    (hfm : MapsTo f (points B) (points E)) (hl : Lift (points B) f α) {z : ℂ}
    (hz : z ∈ points A) :
    (gffLaw W fun _ => 0).map (fun h =>
        moveField (around A z) z 0 (coordField A f α (chi k) (restrictField E h))) ≪
      (gffLaw (around U z) fun _ => 0).map (restrictField (around A z)) := by
  have hzU : z ∈ points U := hAU.2 (subset_closure hz)
  have hUBs : points U ⊆ points B := fun w hw => hUB.2 (subset_closure hw)
  have hAUs : points A ⊆ points U := fun w hw => hAU.2 (subset_closure hw)
  have hzB : z ∈ points B := hUBs hzU
  have hVU' : around A z ≤ around U z := fun w hw =>
    points_around_iff.2 (hAUs (points_around_iff.1 hw))
  have hU'B : ∀ w ∈ points (around U z), w + z ∈ points B := fun w hw =>
    hUBs (points_around_iff.1 hw)
  set F : ℂ → ℂ := fun w => f (w + z) - f z with hFdef
  set a : ℂ → ℝ := fun w => α (w + z) with hadef
  have hshift : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around U z)) :=
    differentiableOn_id.add (differentiableOn_const z)
  have hFd : DifferentiableOn ℂ F (points (around U z)) :=
    (hf.comp hshift hU'B).sub_const _
  have hFi : InjOn F (points (around U z)) := fun x hx y hy h => by
    have h' : f (x + z) = f (y + z) := sub_left_injective h
    exact add_right_cancel (hfi (hU'B x hx) (hU'B y hy) h')
  have hac' : ContinuousOn a (points (around U z)) :=
    hl.1.comp hshift.continuousOn hU'B
  have hderiv : ∀ w, deriv F w = deriv f (w + z) := fun w => by
    rw [hFdef, deriv_sub_const, deriv_comp_add_const f z w]
  have hFo : IsOpen (F '' points (around U z)) := by
    have h1 : IsConformalBijection F (points (around U z)) (F '' points (around U z)) :=
      ⟨hFd, hFi.bijOn_image⟩
    exact (QuantumZipper.CA.univalentOPH (around U z).isOpen h1.1 h1.2.injOn).open_target
  set T : Window := win (F '' points (around U z)) with hTdef
  have hTp : points T = F '' points (around U z) := by
    show interior _ = _
    exact hFo.interior_eq
  have hFb : BijOn F (points (around U z)) (points T) := hTp ▸ hFi.bijOn_image
  have hFcb : IsConformalBijection F (points (around U z)) (points T) := ⟨hFd, hFb⟩
  set g : ℂ → ℂ := Function.invFunOn F (points (around U z)) with hgdef
  have hgcb : IsConformalBijection g (points T) (points (around U z)) :=
    InteractingSLE.isConformalBijection_invFunOn (around U z).isOpen hFcb
  have hinv : InvOn F g (points T) (points (around U z)) :=
    ⟨fun w hw => by
      obtain ⟨x, hx, rfl⟩ := hFb.surjOn hw
      rw [hgdef, hFi.leftInvOn_invFunOn hx],
     fun x hx => hFi.leftInvOn_invFunOn hx⟩
  have hU' := disk_around hU z
  have hA' := disk_around hA z
  have h0U : (0 : ℂ) ∈ points (around U z) := points_around_iff.2 (by rwa [zero_add])
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hg0 : g 0 = 0 := by
    have := hinv.2 h0U
    rwa [hF0] at this
  have hK : closure (points (around A z)) ⊆ points (around U z) := by
    have h1 : closure (points (around A z)) ⊆ (fun w => w + z) ⁻¹' closure (points A) :=
      closure_minimal (fun w hw => subset_closure (points_around_iff.1 hw))
        (isClosed_closure.preimage (continuous_id.add continuous_const))
    exact fun w hw => points_around_iff.2 (hAU.2 (h1 hw))
  have hKc : IsCompact (closure (points (around A z))) :=
    disk_compact_closure hA'
  have hTbdd : Bornology.IsBounded (points T) := by
    have hKU : closure (points (around U z)) ⊆ (fun w => w + z) ⁻¹' closure (points U) :=
      closure_minimal (fun w hw => subset_closure (points_around_iff.1 hw))
        (isClosed_closure.preimage (continuous_id.add continuous_const))
    have hcont : ContinuousOn F (closure (points (around U z))) :=
      ((hf.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun w hw => hUB.2 (hKU hw))).sub continuousOn_const)
    rw [hTp]
    exact (((disk_compact_closure hU').image_of_continuousOn hcont).isBounded).subset
      (image_mono subset_closure)
  have hTne : (points T).Nonempty := ⟨F 0, hFb.mapsTo h0U⟩
  have hTconn : IsConnected (points T) := by
    rw [← hFb.image_eq]
    exact (disk_facts hU').2.2.image _ hFd.continuousOn
  have hTtop : T ≠ ⊤ := by
    intro h
    have h1 : points T = univ := by rw [h]; rfl
    rw [h1] at hTbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hTbdd
  have hTad : ZBAdmissible T := zbAdmissible_of_isBounded hTbdd
  set c : InteriorChart := ⟨T, around U z, g, F, a⟩ with hcdef
  have hscT : scDomain T := scDomain_of_conformal hU' hFb hFd
  have hscU : scDomain (around U z) :=
    scDomain_of_conformal hU' (bijOn_id _) differentiableOn_id
  have hc : c.good := by
    refine ⟨hscT, hscU, hg0, hgcb.1, hgcb.2, hinv, hac', fun w hw => ?_⟩
    have h1 := hl.2 (w + z) (hU'B w hw)
    rw [← hderiv w] at h1
    exact h1
  have hm0 : properData T (fun _ => 0) :=
    ⟨⟨hTne, hTad⟩, hTconn, hF0 ▸ hFb.mapsTo h0U, hTtop,
      fun x _ => InnerProductSpace.harmonicAt_const 0⟩
  have hmU := N24_3.image_properData hc hm0 k
  have hwl := write_law hc hk hm0
  set ms : ℂ → ℝ := c.imageMean k (fun _ => 0) with hms
  -- the windows
  have hAB : points A ⊆ points B := hAUs.trans hUBs
  set Vt : Window := win (F '' points (around A z)) with hVtdef
  have hVtp : points Vt = F '' points (around A z) := by
    show interior _ = _
    exact (QuantumZipper.CA.univalentOPH (around A z).isOpen (hFd.mono hVU')
      (hFi.mono hVU')).open_target.interior_eq
  have hFAm : MapsTo F (points (around A z)) (points Vt) := by
    rw [hVtp]; exact mapsTo_image _ _
  have hVtT : Vt ≤ T := fun w hw => by
    have hw' : w ∈ F '' points (around A z) := hVtp ▸ hw
    show w ∈ points T
    rw [hTp]
    exact image_mono hVU' hw'
  have hVtcl : closure (points Vt) ⊆ F '' closure (points (around A z)) := by
    have hcomp : IsCompact (F '' closure (points (around A z))) :=
      hKc.image_of_continuousOn (hFd.continuousOn.mono hK)
    rw [hVtp]
    exact closure_minimal (image_mono subset_closure) hcomp.isClosed
  have hVtc : IsCompact (closure (points Vt)) :=
    (hKc.image_of_continuousOn (hFd.continuousOn.mono hK)).of_isClosed_subset isClosed_closure hVtcl
  have hVtT' : closure (points Vt) ⊆ points T := hVtcl.trans (by
    rw [hTp]; exact image_mono hK)
  -- the big disk
  set fz : ℂ := f z with hfz
  have hW' := disk_around hW fz
  have hTW : T ≤ around W fz := fun w hw => by
    have hw' : w ∈ F '' points (around U z) := hTp ▸ hw
    obtain ⟨x, hx, rfl⟩ := hw'
    refine points_around_iff.2 (hEW ?_)
    rw [hFdef, sub_add_cancel]
    exact hfm (hU'B x hx)
  have hEQ := N25_2.proper_equiv_ref (U := around W fz) (W := T) (V := Vt)
    (disk_facts hW').2.1 (m := fun _ => 0) (fun x _ => InnerProductSpace.harmonicAt_const 0)
    hTW hVtc hVtT' hTne
  -- the maps
  have hFAd : DifferentiableOn ℂ F (points (around A z)) := hFd.mono hVU'
  have hFAi : InjOn F (points (around A z)) := hFi.mono hVU'
  have haA : ContinuousOn a (points (around A z)) := hac'.mono hVU'
  have hχa : ContinuousOn (fun w => -chi k * a w) (points (around A z)) :=
    continuousOn_const.mul haA
  set FA : Fld Vt → Fld (around A z) := coordField (around A z) F a (chi k) with hFA
  have hFAme : Measurable FA := N27_1.CorridorPlace.measurable_coordField (chi k) hFAd hFAi hFAm haA
  have hR : Measurable (restrictField (U := around W fz) Vt) :=
    measurable_restrict_window (hVtT.trans hTW)
  have hmW : MapsTo (fun w : ℂ => w + fz) (points (around W fz)) (points W) := fun w hw =>
    points_around_iff.1 hw
  have hmove : Measurable (moveField (U := W) (around W fz) fz 0) :=
    N25_1.measurable_moveField fz 0 hmW
  have hcomp : (fun h : Fld W =>
        moveField (around A z) z 0 (coordField A f α (chi k) (restrictField E h)))
      = FA ∘ restrictField (U := around W fz) Vt ∘ moveField (around W fz) fz 0 := by
    funext h
    have hsz : MapsTo (fun w : ℂ => w + z) (points (around A z)) (points A) := fun w hw =>
      points_around_iff.1 hw
    have hshiftA : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around A z)) :=
      differentiableOn_id.add (differentiableOn_const z)
    have hfA : DifferentiableOn ℂ f (points A) := hf.mono hAB
    have hfAm : MapsTo f (points A) (points E) := fun w hw => hfm (hAB hw)
    have hfAa : ContinuousOn (fun w => -chi k * α w) (points A) :=
      continuousOn_const.mul (hl.1.mono hAB)
    have hshiftW : DifferentiableOn ℂ (fun w : ℂ => w + fz) (points (around W fz)) :=
      differentiableOn_id.add (differentiableOn_const fz)
    have hVtW : MapsTo F (points (around A z)) (points (around W fz)) :=
      fun w hw => hVtT.trans hTW (hFAm hw)
    have L : moveField (around A z) z 0 (coordField A f α (chi k) (restrictField E h))
        = pullAdd (around A z) (f ∘ fun w => w + z) (fun w => -chi k * α (w + z) + 0) h := by
      unfold moveField coordField
      rw [N4_6FieldCompose.pullAdd_comp hfA (hfi.mono hAB) hfAm hfAa hshiftA
        (fun _ _ _ _ h => add_right_cancel h) hsz continuousOn_const]
      exact pullAdd_restrict_left hEW
        (hfA.comp hshiftA hsz) ((hfi.mono hAB).comp
          (fun _ _ _ _ h => add_right_cancel h) hsz) (hfAm.comp hsz)
        ((hfAa.comp hshiftA.continuousOn hsz).add continuousOn_const) h
    have R' : FA (restrictField Vt (moveField (around W fz) fz 0 h))
        = pullAdd (around A z) ((fun w => w + fz) ∘ F) (fun w => 0 + -chi k * a w) h := by
      show pullAdd (around A z) F (fun w => -chi k * a w)
        (restrictField Vt (moveField (around W fz) fz 0 h)) = _
      rw [pullAdd_restrict_left (hVtT.trans hTW) hFAd hFAi hFAm hχa]
      unfold moveField
      rw [N4_6FieldCompose.pullAdd_comp hshiftW (fun _ _ _ _ h => add_right_cancel h) hmW
        continuousOn_const hFAd hFAi hVtW hχa]
    rw [L, Function.comp_apply, Function.comp_apply, R']
    refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => ?_) (fun w _ => ?_)
    · show f (w + z) = (f (w + z) - f z) + fz
      rw [hfz, sub_add_cancel]
    · show -chi k * α (w + z) + 0 = 0 + -chi k * α (w + z)
      ring
  have hcomp2 : FA ∘ restrictField (U := T) Vt
      = restrictField (U := around U z) (around A z) ∘ c.write k := by
    funext x
    have hFU : MapsTo F (points (around U z)) (points T) := hFb.mapsTo
    have haU : ContinuousOn (fun w => -chi k * a w) (points (around U z)) :=
      continuousOn_const.mul hac'
    have L : FA (restrictField Vt x) = pullAdd (around A z) F (fun w => -chi k * a w) x :=
      pullAdd_restrict_left hVtT hFAd hFAi hFAm hχa x
    have R' : restrictField (around A z) (c.write k x)
        = pullAdd (around A z) (F ∘ id) (fun w => -chi k * a (id w) + 0) x := by
      show restrictField (around A z) (pullAdd (around U z) F (fun w => -chi k * a w) x) = _
      rw [← pullAdd_id_restrict hVU', N4_6FieldCompose.pullAdd_comp hFd hFi hFU haU
        differentiableOn_id (injOn_id _) hVU' continuousOn_const]
    rw [Function.comp_apply, Function.comp_apply, L, R']
    refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => rfl) (fun w _ => ?_)
    show -chi k * a w = -chi k * a w + 0
    rw [add_zero]
  have hwm : Measurable (c.write k) := (write_left_inverse hc k).choose_spec.2.1
  have hAm : Measurable (restrictField (U := around U z) (around A z)) :=
    measurable_restrict_window hVU'
  have hTm : Measurable (restrictField (U := T) Vt) := measurable_restrict_window hVtT
  have hEQ2 := N25_2.proper_equiv_ref (U := around U z) (W := around U z) (V := around A z)
    (disk_facts hU').2.1 (m := ms) hmU.2.2.2.2 le_rfl hKc hK ⟨0, h0U⟩
  rw [hcomp, ← Measure.map_map hFAme (hR.comp hmove), ← Measure.map_map hR hmove,
    gffLaw_moveField hW fz]
  refine (hEQ.1.map hFAme).trans ?_
  rw [Measure.map_map hFAme hTm, hcomp2, ← Measure.map_map hAm hwm, hwl]
  exact hEQ2.1

/-- The countable family of local kernels reads the test at a fixed seed, under every field law
absolutely continuous to the zero boundary field of a disk around the test disk. -/
theorem read_ac {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) (Bf Of A : ℕ → Window)
    (hBO : ∀ n, 0 ∈ points (Bf n) ∧ IsConnected (points (Bf n)) ∧ insideCompactly (Bf n) (Of n) ∧
      Bornology.IsBounded (points (Of n)))
    (hcov : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ n, K ⊆ points (Bf n) ∧ closure (points (Of n)) ⊆ G)
    (hAO : ∀ n, A n ≤ Of n)
    (κ : ∀ n, Kernel (Fld (A n)) PlaneRay) (hκ : ∀ n, IsMarkovKernel (κ n))
    (hκc : ∀ n a, ∀ᵐ e ∂κ n a, e ∈ planeCont)
    (hgiv : ∀ n (U : Window) (m : ℂ → ℝ), properData U m → Of n ≤ U →
      Given (exitJoint (Seed.flow k 0 0) m (Bf n) U) Prod.snd Prod.fst
        (fun f => κ n (restrictDist (A n) f)))
    {U D : Window} (hU : Disk U) (hD : Disk D) (hDU : insideCompactly D U)
    {z : ℂ} (hz : z ∈ points D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fld (around D z)}
    (hX : AEMeasurable X P)
    (hac : P.map X ≪ (gffLaw (around U z) fun _ => 0).map (restrictField (around D z))) :
    ∀ᵐ ω ∂P, ∀ J : Curve, J.Simple → J.Nontrivial →
      (R D (moveField D (-z) 0 (X ω)) z J ↔
        ∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
          0 < κ n (restrictDist (A n) (X ω))
            {e | Runs D ((pathAt (Bf n) e).map (translate z)) J}) := by
  let V : Window := around D z
  let W : Window := around U z
  have hmk : ∀ n, IsMarkovKernel (κ n) := hκ
  have hVW : V ≤ W := fun w hw =>
    points_around_iff.2 (hDU.2 (subset_closure (points_around_iff.1 hw)))
  have hmv : MapsTo (fun w : ℂ => w + -z) (points D) (points V) := fun w hw =>
    points_around_iff.2 (by rw [neg_add_cancel_right]; exact hw)
  have hmg : Measurable (moveField (U := V) D (-z) 0) := N25_1.measurable_moveField (-z) 0 hmv
  have hAV : ∀ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) → A n ≤ V :=
    fun n hn w hw => points_around_iff.2 (hn w (subset_closure (hAO n hw)))
  have hp : (Seed.flow k 0 0).good := PlaneTurn.flow_good hk
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  obtain ⟨_, hW, _, _⟩ := flow_data hk hU hDU hz 0
  have e0 : (fun _ : ℂ => (0 : ℝ) * chi k) = fun _ => 0 := by
    funext; rw [zero_mul]
  rw [e0] at hW
  have h0 := site_reading hk hr Bf Of A hBO hcov κ hκ hκc hgiv hU hD hDU hz 0
  rw [e0, N27_1.maximal_field h22 hp hW locallyIntegrableOn_zero] at h0
  haveI : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
    N25_2.isProbabilityMeasure_gffLaw hW.1.2 locallyIntegrableOn_zero
  have hres : Measurable (restrictField (U := W) V) := by
    have e : restrictField (U := W) V = restrictDist V := funext fun T => restrictField_eq hVW T
    rw [e]
    exact measurable_restrictDist V
  -- the measurable bad set
  set T : ℕ → Set ((Fld V × Curve) × PlaneRay) := fun n =>
    {q | q.1.2.Simple ∧ Runs D ((pathAt (Bf n) q.2).map (translate z)) q.1.2} with hTdef
  have hT : ∀ n, MeasurableSet (T n) := fun n =>
    (measurableSet_runs D).preimage (((measurable_pathAt (Bf n)).comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
  set mass : ℕ → Fld V × Curve → ℝ≥0∞ := fun n p =>
    κ n (restrictDist (A n) p.1) (Prod.mk p ⁻¹' T n) with hmass
  have hm : ∀ n, Measurable (mass n) := fun n => by
    have h1 := Kernel.measurable_kernel_prodMk_left
      (κ := (κ n).comap (fun p : Fld V × Curve => restrictDist (A n) p.1)
        ((measurable_restrictDist (A n)).comp measurable_fst)) (hT n)
    exact h1
  set Rs : Set (Fld V × Curve) := {p | R D (moveField D (-z) 0 p.1) z p.2} with hRs
  set Ps : Set (Fld V × Curve) :=
    ⋃ n, {p | (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧ 0 < mass n p} with hPs
  set N : Set (Fld V × Curve) := {p | p.2.Simple} ∩ (Rs \ Ps ∪ Ps \ Rs) with hNdef
  have hRm : MeasurableSet Rs :=
    (hr.1 D hD).preimage ((hmg.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  have hPm : MeasurableSet Ps := MeasurableSet.iUnion fun n =>
    (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm n))
  have hN : MeasurableSet N :=
    (N4_5I.measurableSet_simple.preimage measurable_snd).inter
      ((hRm.diff hPm).union (hPm.diff hRm))
  -- membership in the family part
  have hfam : ∀ (x : Fld V) (J : Curve), J.Simple → ((x, J) ∈ Ps ↔
      ∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
        0 < κ n (restrictDist (A n) x)
          {e | Runs D ((pathAt (Bf n) e).map (translate z)) J}) := by
    intro x J hJ
    have e : ∀ n, Prod.mk (x, J) ⁻¹' T n
        = {e | Runs D ((pathAt (Bf n) e).map (translate z)) J} := fun n => by
      ext e
      exact ⟨fun h => h.2, fun h => ⟨hJ, h⟩⟩
    rw [hPs, mem_iUnion]
    refine exists_congr fun n => ?_
    show (_ ∧ 0 < mass n (x, J)) ↔ _
    simp only [hmass, e n]
  have h1 : ∀ᵐ f ∂gffLaw W (fun _ => 0), ∀ J, (restrictField V f, J) ∉ N := by
    filter_upwards [h0] with f hf J hJN
    obtain ⟨hJ, hne⟩ := hJN
    have hiff := hf J hJ (simple_nontrivial hJ)
    have e1 : moveField D (-z) 0 (restrictField V f) = moveField D (-z) 0 f :=
      moveField_of_restrict hVW (-z) hmv f
    have e2 : ((restrictField V f, J) ∈ Rs) ↔ R D (moveField D (-z) 0 f) z J := by
      show R D (moveField D (-z) 0 (restrictField V f)) z J ↔ _
      rw [e1]
    have e3 : ((restrictField V f, J) ∈ Ps) ↔
        ∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
          0 < κ n (restrictDist (A n) f)
            {e | Runs D ((pathAt (Bf n) e).map (translate z)) J} := by
      rw [hfam _ J hJ]
      refine exists_congr fun n => and_congr_right fun hn => ?_
      rw [restrictDist_of_restrict (hAV n hn) hVW]
    have hsame : (restrictField V f, J) ∈ Rs ↔ (restrictField V f, J) ∈ Ps :=
      e2.trans (hiff.trans e3.symm)
    rcases hne with h | h
    · exact h.2 (hsame.1 h.1)
    · exact h.2 (hsame.2 h.1)
  have h2 := ae_forall_of_ac hN hres.aemeasurable hX hac h1
  filter_upwards [h2] with ω hω J hJ _
  have hsame : (X ω, J) ∈ Rs ↔ (X ω, J) ∈ Ps := by
    constructor
    · intro h
      by_contra hc
      exact hω J ⟨hJ, Or.inl ⟨h, hc⟩⟩
    · intro h
      by_contra hc
      exact hω J ⟨hJ, Or.inr ⟨h, hc⟩⟩
  exact hsame.trans (hfam _ J hJ)

end IGBlueprint.Lib.N27_5
