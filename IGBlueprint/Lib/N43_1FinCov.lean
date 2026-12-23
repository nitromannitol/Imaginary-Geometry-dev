import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N24_3Fin
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 43.1: codes under conformal charts

`Conf D V F G A`: a conformal map between simply connected windows, with an argument of its derivative.
`code_cov`: for almost every field of `D` the image of a code is the code of the image windows, read
from the field moved by the chart (node 24.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N24_3Fin (SC Ch Ctx Setup meanI fldI push imgM path_img imgM_eq push_meas
  exists_setup img_exit img_data flat_flow law_img OneExit joint_spec)
open IGBlueprint.Lib.N28_2Fin (around_maps moveField_apply measurable_moveField)

/-- A conformal map with its inverse and an argument of the derivative. -/
structure Conf (D V : Window) (F G : ℂ → ℂ) (A : ℂ → ℝ) : Prop where
  sc1 : SC (points D)
  sc2 : SC (points V)
  fd : DifferentiableOn ℂ F (points D)
  bij : BijOn F (points D) (points V)
  inv : InvOn G F (points D) (points V)
  acont : ContinuousOn A (points D)
  arg : ∀ z ∈ points D, ArgOf (A z) (deriv F z)

namespace Conf

variable {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

theorem gd (C : Conf D V F G A) : DifferentiableOn ℂ G (points V) := by
  rw [← C.bij.image_eq]
  exact SmallGammaGeodesics.CC.differentiableOn_leftInv D.isOpen C.fd C.bij.injOn fun w hw =>
    C.inv.1 hw

theorem gmaps (C : Conf D V F G A) : MapsTo G (points V) (points D) := fun v hv => by
  obtain ⟨z, hz, rfl⟩ := C.bij.surjOn hv
  rw [C.inv.1 hz]; exact hz

theorem homeo (C : Conf D V F G A) : Homeo (points D) (points V) F G :=
  ⟨D.isOpen, V.isOpen, C.fd.continuousOn, C.gd.continuousOn, C.bij.mapsTo, C.gmaps,
    fun _ hz => C.inv.1 hz, fun _ hz => C.inv.2 hz⟩

theorem deriv_mul (C : Conf D V F G A) {v : ℂ} (hv : v ∈ points V) :
    deriv F (G v) * deriv G v = 1 := by
  have h1 : HasDerivAt G (deriv G v) v :=
    ((C.gd v hv).differentiableAt (V.isOpen.mem_nhds hv)).hasDerivAt
  have hg := C.gmaps hv
  have h2 : HasDerivAt F (deriv F (G v)) (G v) :=
    ((C.fd _ hg).differentiableAt (D.isOpen.mem_nhds hg)).hasDerivAt
  have h3 := h2.comp v h1
  have h4 : HasDerivAt (F ∘ G) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hv) fun w hw => C.inv.2 hw)
  exact h3.unique h4

theorem garg (C : Conf D V F G A) {v : ℂ} (hv : v ∈ points V) : ArgOf (-A (G v)) (deriv G v) := by
  obtain ⟨h1, h2⟩ := C.arg _ (C.gmaps hv)
  have h3 := C.deriv_mul hv
  have h4 : deriv G v = (deriv F (G v))⁻¹ := eq_inv_of_mul_eq_one_right h3
  refine ⟨by rw [h4]; exact inv_ne_zero h1, ?_⟩
  rw [h4, norm_inv]
  conv_lhs => rw [h2]
  have h5 : cis (-A (G v)) = (cis (A (G v)))⁻¹ := by simp [cis, Complex.exp_neg]
  rw [mul_inv, Complex.ofReal_inv, h5]

end Conf

theorem sc_around {W : Window} (h : SC (points W)) (z : ℂ) : SC (points (around W z)) := by
  obtain ⟨φ, hd, hb⟩ := h
  refine ⟨fun w => φ w - z, hd.sub_const z, fun w hw => mem_around.2 ?_, fun w hw w' hw' h =>
    hb.injOn hw hw' (sub_left_injective h), fun y hy => ?_⟩
  · rw [sub_add_cancel]; exact hb.mapsTo hw
  · obtain ⟨w, hw, h⟩ := hb.surjOn (mem_around.1 hy)
    exact ⟨w, hw, by show φ w - z = y; rw [h, add_sub_cancel_right]⟩

/-- The chart with both seeds at the origin. -/
theorem ch_at {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf D V F G A) {z : ℂ}
    (hz : z ∈ points D) : Ch (points (around D z)) (points (around V (F z)))
      (fun w => F (w + z) - F z) (fun w => G (w + F z) - z) (fun w => -A (G (w + F z))) := by
  refine ⟨sc_around C.sc1 z, sc_around C.sc2 _, zero_around hz, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show F (0 + z) - F z = 0; rw [zero_add, sub_self]
  · exact (C.fd.comp (differentiable_id.add_const z).differentiableOn fun w hw =>
      mem_around.1 hw).sub_const _
  · intro w hw
    refine mem_around.2 ?_
    show F (w + z) - F z + F z ∈ _
    rw [sub_add_cancel]; exact C.bij.mapsTo (mem_around.1 hw)
  · intro w hw w' hw' h
    exact add_right_cancel (C.bij.injOn (mem_around.1 hw) (mem_around.1 hw') (sub_left_injective h))
  · intro y hy
    obtain ⟨w, hw, h⟩ := C.bij.surjOn (mem_around.1 hy)
    refine ⟨w - z, mem_around.2 (by rwa [sub_add_cancel]), ?_⟩
    show F (w - z + z) - F z = y
    rw [sub_add_cancel, h, add_sub_cancel_right]
  · intro w hw
    show G (F (w + z) - F z + F z) - z = w
    rw [sub_add_cancel, C.inv.1 (mem_around.1 hw), add_sub_cancel_right]
  · intro w hw
    show F (G (w + F z) - z + z) - F z = w
    rw [sub_add_cancel, C.inv.2 (mem_around.1 hw), add_sub_cancel_right]
  · exact ((C.acont.comp C.gd.continuousOn C.gmaps).comp
      (continuous_id.add continuous_const).continuousOn fun w hw => mem_around.1 hw).neg
  · intro w hw
    have h1 : deriv (fun w => G (w + F z) - z) w = deriv G (w + F z) := by
      rw [deriv_sub_const]; exact deriv_comp_add_const G (F z) w
    rw [h1]; exact C.garg (mem_around.1 hw)

/-- An almost sure property of the field of a stopped pair is almost sure for the field. -/
theorem ae_snd {U : Window} {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hg : ∀ᵐ x ∂J, x.1 ∈ Good) {p : Fld U → Prop} (h : ∀ᵐ x ∂J, p x.2) :
    ∀ᵐ y ∂J.map Prod.snd, p y := by
  have hT : Measurable fun x : ExitPair U => (rayCode x.1, x.2) :=
    (measurable_rayCode.comp measurable_fst).prodMk measurable_snd
  have hR : Measurable fun s : RayPath × Fld U => ((rayDecode s.1, s.2) : ExitPair U) :=
    (measurable_rayDecode.comp measurable_fst).prodMk measurable_snd
  have h1 : (J.map fun x : ExitPair U => (rayCode x.1, x.2)).map
      (fun s : RayPath × Fld U => ((rayDecode s.1, s.2) : ExitPair U)) = J := by
    rw [Measure.map_map hR hT]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hg] with x hx
    show (rayDecode (rayCode x.1), x.2) = x
    rw [rayDecode_rayCode hx]
  have h2 : ∀ᵐ s ∂J.map fun x : ExitPair U => (rayCode x.1, x.2), p s.2 := by
    rw [← h1] at h
    exact ae_of_ae_map hR.aemeasurable h
  have h3 := N27_3Fin.ae_map_of_ae (f := Prod.snd) measurable_snd h2
  rwa [Measure.map_map measurable_snd hT] at h3

theorem oneExit {p : Seed} (hp : p.good) : OneExit p := fun U m hU V hV =>
  ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1

theorem imW_around {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf D V F G A) {z : ℂ}
    {W : Window} (hW : points W ⊆ points D) :
    win ((fun w => F (w + z) - F z) '' points (around W z)) = around (imW F W) (F z) := by
  have h1 : points (around (imW F W) (F z)) = (fun w => F (w + z) - F z) '' points (around W z) := by
    ext y
    rw [mem_around, C.homeo.points_imW hW]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w - z, mem_around.2 (by rwa [sub_add_cancel]), ?_⟩
      show F (w - z + z) - F z = y
      rw [sub_add_cancel, h, add_sub_cancel_right]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w + z, mem_around.1 hw, (sub_add_cancel _ _).symm⟩
  rw [← h1]
  exact TopologicalSpace.Opens.ext (around (imW F W) (F z)).isOpen.interior_eq

theorem translate_maps (z : ℂ) (S : Set ℂ) :
    MapsTo (translate z) (pt '' S) (pt '' ((fun w => w + z) '' S)) := by
  rintro _ ⟨w, hw, rfl⟩; exact ⟨w + z, ⟨w, hw, rfl⟩, rfl⟩

theorem contOn_atInfinity {f : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hf : ContinuousOn f S) :
    ContinuousOn (atInfinity f) (pt '' S) := by
  rintro _ ⟨w, hw, rfl⟩
  have h1 : ContinuousAt (atInfinity f) (pt w) :=
    (OnePoint.continuousAt_coe (X := ℂ) (f := atInfinity f) (x := w)).2
      (OnePoint.continuous_coe.continuousAt.comp (hf.continuousAt (hS.mem_nhds hw)))
  exact h1.continuousWithinAt

section Cov

variable {k : ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- The field moved by a chart, seen from the seeds. -/
theorem field_at (C : Conf D V F G A) {z : ℂ} (c σ : ℝ) (g : Fld D) :
    fldI (around V (F z)) (fun w => G (w + F z) - z) (fun w => -A (G (w + F z))) σ
        (moveField (around D z) z c g) =
      moveField (around V (F z)) (F z) c (pullAdd V G (fun v => σ * A (G v)) g) := by
  have m1 : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around D z)) :=
    (differentiable_id.add_const z).differentiableOn
  have m2 : DifferentiableOn ℂ (fun w : ℂ => w + F z) (points (around V (F z))) :=
    (differentiable_id.add_const (F z)).differentiableOn
  have i1 : ∀ x : ℂ, Function.Injective fun w : ℂ => w + x := fun x => add_left_injective x
  have p2 : MapsTo (fun w : ℂ => w + F z) (points (around V (F z))) (points V) := fun w hw =>
    mem_around.1 hw
  have p3 : MapsTo (fun w => G (w + F z) - z) (points (around V (F z))) (points (around D z)) :=
    fun w hw => mem_around.2 (by rw [sub_add_cancel]; exact C.gmaps (p2 hw))
  have gi : InjOn G (points V) := fun v hv w hw h => by rw [← C.inv.2 hv, ← C.inv.2 hw, h]
  have hAG : ContinuousOn (fun v => A (G v)) (points V) :=
    C.acont.comp C.gd.continuousOn C.gmaps
  have hAG' : ContinuousOn (fun w => A (G (w + F z))) (points (around V (F z))) :=
    hAG.comp m2.continuousOn p2
  have q1 := N4_6FieldCompose.pullAdd_comp (U := D) (V := around D z) (W := around V (F z))
    (f := fun w => w + z) (g := fun w => G (w + F z) - z) (a := fun _ => c)
    (b := fun w => -σ * -A (G (w + F z))) m1 (i1 z).injOn (fun w hw => mem_around.1 hw)
    continuousOn_const ((C.gd.comp m2 p2).sub_const z)
    (fun v hv w hw h => i1 (F z) (gi (p2 hv) (p2 hw) (sub_left_injective h))) p3
    (continuousOn_const.mul hAG'.neg) g
  have q2 := N4_6FieldCompose.pullAdd_comp (U := D) (V := V) (W := around V (F z))
    (f := G) (g := fun w => w + F z) (a := fun v => σ * A (G v)) (b := fun _ => c) C.gd gi C.gmaps
    (continuousOn_const.mul hAG) m2 (i1 (F z)).injOn p2 continuousOn_const g
  refine q1.trans (Eq.trans ?_ q2.symm)
  refine N14_1.pullAdd_congrOn (fun w _ => ?_) (fun w _ => ?_) g
  · show G (w + F z) - z + z = G (w + F z); rw [sub_add_cancel]
  · show c + -σ * -A (G (w + F z)) = σ * A (G (w + F z)) + c; ring

/-- **Codes are moved by conformal charts.** -/
theorem code_cov (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (C : Conf D V F G A)
    (hD : Greenian D) {m : ℂ → ℝ} (hm : Harmonic (points D) m) (c : ℝ) {z : ℂ}
    {w : Window × Window} (hw : Pair (points D) w) (hz : z ∈ points w.1) :
    ∀ᵐ g ∂gffLaw D m,
      (codeO (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g)).map (atInfinity F) =
        codeO (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2)
          (restrictField (imW F w.2) (pullAdd V G (fun v => chi k * A (G v)) g)) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  have hfl := flat_flow hk.1
  have hDt : D ≠ ⊤ := fun h => C.sc1.ne_univ (by rw [h]; rfl)
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hW2 : points w.1 ⊆ points w.2 := subset_closure.trans hw.ins.2
  have hzD : z ∈ points D := hO2 (hW2 hz)
  have hDc : IsConnected (points D) := ⟨⟨z, hzD⟩, C.sc1.isPreconnected⟩
  have hdat := N30_2Around.properData_around c hD hDt hDc hm hzD
  set m' : ℂ → ℝ := fun u => m (u + z) + c with hm'
  set f₀ : ℂ → ℂ := fun u => F (u + z) - F z with hf₀
  set g₀ : ℂ → ℂ := fun u => G (u + F z) - z with hg₀
  set a₀ : ℂ → ℝ := fun u => -A (G (u + F z)) with ha₀
  have hch : Ch (points (around D z)) (points (around V (F z))) f₀ g₀ a₀ := ch_at C hzD
  have hBe : exitWindow (around w.1 z) (around D z) :=
    exit_around hz hw.c1 ⟨hw.ins.1, hw.ins.2.trans hO2⟩
  have hOe : exitWindow (around w.2 z) (around D z) := exit_around (hW2 hz) hw.c2 ⟨hw.cpt, hw.sub⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, S, h1, h2⟩ := exists_setup hch hBe.2.2.1 hBe.2.2.2
  have X : Ctx (around D z) (around V (F z)) f₀ g₀ a₀ c1 c2 c3 c4 c5 c6 (around w.1 z) := ⟨S, hBe, h1, h2⟩
  have hO1 := oneExit hp
  have hlaw := law_img X hfl hO1 hdat
  set J := exitJoint p m' (around w.1 z) (around D z) with hJ
  have hE : ExitPrescription p m' (around w.1 z) J := (joint_spec hO1 hdat hBe).1
  have := hE.1.1
  have hdat' := img_data hch hdat p.σ
  have hBe' := img_exit hch hBe
  have hOe' := img_exit hch hOe
  have hE' := (joint_spec hO1 hdat' hBe').1
  have hpts : ∀ {W : Window}, points W ⊆ points D → win (f₀ '' points (around W z)) =
      around (imW F W) (F z) := fun hW => imW_around C hW
  have hin' : insideCompactly (win (f₀ '' points (around w.1 z))) (win (f₀ '' points (around w.2 z))) := by
    rw [hpts (hW2.trans hO2), hpts hO2]
    exact inside_around (C.homeo.pair hw).ins
  have g1 := gr_exit hp hF hdat hBe hOe (inside_around hw.ins) hE
  have g2 := gr_exit hp hF hdat' hBe' hOe' hin' hE'
  rw [hlaw] at g2
  have g3 := ae_of_ae_map (push_meas X p.σ).aemeasurable g2
  have hJg : ∀ᵐ x ∂J, x.1 ∈ Good := (ae_adm hE).mono fun x hx => hx.good
  have key : ∀ᵐ x ∂J, ((gr p (around w.1 z) (around w.2 z)
      (reduceField p.r (restrictField (around w.2 z) x.2))).map (translate z)).map (atInfinity F) =
      (gr p (around (imW F w.1) (F z)) (around (imW F w.2) (F z)) (reduceField p.r
        (restrictField (around (imW F w.2) (F z)) (fldI (around V (F z)) g₀ a₀ p.σ x.2)))).map
          (translate (F z)) := by
    filter_upwards [g1, g3, ae_adm hE] with x x1 x2 x3
    rw [hpts (hW2.trans hO2), hpts hO2] at x2
    have e1 : (push X p.σ x).2 = fldI (around V (F z)) g₀ a₀ p.σ x.2 := rfl
    have e2 : (push X p.σ x).1.exitPath (around (imW F w.1) (F z)) =
        (x.1.exitPath (around w.1 z)).map (atInfinity f₀) := by
      show (imgM X x.1).exitPath _ = _
      rw [imgM_eq X x3, ← hpts (hW2.trans hO2)]
      exact path_img X x3
    rw [← e1, x2, e2, x1]
    -- the maps
    set E := x.1.exitPath (around w.1 z) with hEd
    set K : Set ℂ := closure (points (around w.1 z)) with hK
    have hKc : IsCompact K := hBe.2.2.1
    have hKs : K ⊆ points (around D z) := hBe.2.2.2
    have htr : E.trace ⊆ pt '' K := by
      obtain ⟨h3, h4⟩ : ∃ h : Trk x.1.η 0 (x.1.exitTime (around w.1 z)), E = h.crv := by
        refine ⟨⟨x3.continuous_η.continuousOn, x3.tendsto⟩, ?_⟩
        exact N26_1Fin.prefix_eq_raw (x3.geometricTo_le le_rfl)
      rw [h4, Trk.trace_crv]
      refine image_mono (insert_subset (subset_closure hBe.1) ?_)
      have hio : x.1.η '' Iio (x.1.exitTime (around w.1 z)) ⊆ points (around w.1 z) := by
        rintro _ ⟨t, ht, rfl⟩; exact x3.leaves.2 t ht
      rw [← closure_Iio]
      exact (x3.continuous_η.continuousOn.image_closure).trans (closure_mono hio)
    have hKp : IsCompact (pt '' K) := hKc.image OnePoint.continuous_coe
    have hK2 : IsCompact (pt '' ((fun u => u + z) '' K)) :=
      (hKc.image (continuous_id.add continuous_const)).image OnePoint.continuous_coe
    have hK3s : ContinuousOn f₀ K := hch.fd.continuousOn.mono hKs
    have hK3 : IsCompact (pt '' (f₀ '' K)) :=
      (hKc.image_of_continuousOn hK3s).image OnePoint.continuous_coe
    have hsub : (fun u => u + z) '' K ⊆ points D := by
      rintro _ ⟨u, hu, rfl⟩; exact mem_around.1 (hKs hu)
    rw [N17_2Chart.map_map hKp hK2 htr (N5_2.continuous_translate z).continuousOn
        (translate_maps z K) ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hsub)),
      N17_2Chart.map_map hKp hK3 htr ((contOn_atInfinity (around D z).isOpen
        hch.fd.continuousOn).mono (image_mono hKs))
        (by rintro _ ⟨u, hu, rfl⟩; exact ⟨f₀ u, ⟨u, hu, rfl⟩, rfl⟩)
        (N5_2.continuous_translate (F z)).continuousOn]
    congr 1
    funext s
    induction s using OnePoint.rec with
    | infty => rfl
    | coe u =>
      show pt (F (u + z)) = pt (F (u + z) - F z + F z)
      rw [sub_add_cancel]
  have key2 := ae_snd (p := fun y => ((gr p (around w.1 z) (around w.2 z)
      (reduceField p.r (restrictField (around w.2 z) y))).map (translate z)).map (atInfinity F) =
      (gr p (around (imW F w.1) (F z)) (around (imW F w.2) (F z)) (reduceField p.r
        (restrictField (around (imW F w.2) (F z)) (fldI (around V (F z)) g₀ a₀ p.σ y)))).map
          (translate (F z))) hJg key
  rw [show J.map Prod.snd = gffLaw (around D z) m' from ?_] at key2
  · rw [← N28_2Fin.moveField_law hD (N25_2.continuousOn_of_harmonic hm)] at key2
    filter_upwards [ae_of_ae_map (measurable_moveField around_maps).aemeasurable key2] with g hg
    have e3 : (imW F w.2) ≤ V := by
      show points (imW F w.2) ⊆ points V
      rw [C.homeo.points_imW hO2]
      rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hO2 hu)
    unfold codeO
    rw [← restrict_move hO2, ← restrict_move e3, hg]
    congr 4
    exact field_at C c p.σ g
  · exact N22_1Fin.gff_map_eq hdat hE.1

end Cov

end IGBlueprint.Lib.N43_1Fin
