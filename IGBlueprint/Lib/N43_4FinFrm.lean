import IGBlueprint.Lib.N43_3FinRslChr
import IGBlueprint.Lib.N43_3FinMeaI
import IGBlueprint.Lib.N43_3FinJoi
import IGBlueprint.Lib.N43_3FinRstEnd
import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.ExtMillerWuGe
import IGBlueprint.Lib.N14_1LiftAgreement

/-!
# Node 43.4: the slit chart as a coordinate change

For an arc `a.first` with the slit chart `l`: `chart_uni`, `chart_lift`, `field_eq` (the field in the slit is the coordinate change
of the field by `l.chart`, up to the constant of the angle), `stage_eq` (the stage in the slit is the boundary sample of the lowered
steps), `low_law`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst
open IGBlueprint.Lib.N43_3Fin.Joi (ne_q preC)

/-- The branch of the argument of the slit chart. -/
def tau (l : ArmSlit) (v : ℂ) : ℝ := l.arg (localCoord l.invM v) + -2 * ((l.q : ℂ) - v).arg

/-- The angle of the positive colour. -/
def pang : ℝ := Side.θ .left

theorem pang_eq : pang = π / 2 := by
  show -(-1 : ℝ) * π / 2 = _
  ring

/-- The outgoing steps, lowered by the constant of the angle. -/
def low (l : ArmSlit) (a : ArmInput) : Steps := (l.steps a).withHeight (-(pang * chi a.k))

variable {a : ArmInput} {l : ArmSlit}

theorem lift_congr {f g : ℂ → ℂ} {τ : ℂ → ℝ} (h : Lift H f τ) (hfg : EqOn g f H) : Lift H g τ :=
  ⟨h.1, fun z hz => by
    rw [(Filter.eventuallyEq_of_mem (N1_2.isOpen_H.mem_nhds hz) hfg).deriv_eq]
    exact h.2 z hz⟩

theorem lift_invM (l : ArmSlit) : Lift H (localCoord l.invM) fun v => -2 * ((l.q : ℂ) - v).arg := by
  refine lift_congr (f := fun v => l.opening + (l.q - v)⁻¹) ⟨continuousOn_const.mul (q_arg_cont l), fun v hv => ?_⟩ fun v hv => invM_eq l hv
  have h0 : (l.q : ℂ) - v ≠ 0 := ne_q hv
  have h1 : HasDerivAt (fun v : ℂ => (l.opening : ℂ) + (l.q - v)⁻¹) (((l.q : ℂ) - v) * (l.q - v))⁻¹ v := by
    have h2 := (((hasDerivAt_id v).const_sub (l.q : ℂ)).inv h0).const_add (l.opening : ℂ)
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
  rw [h1.deriv]
  have h3 := N25_6Fin.argOf_inv (N25_6Fin.argOf_mul (N25_6Fin.argOf_arg h0) (N25_6Fin.argOf_arg h0))
  convert h3 using 1
  ring

theorem invM_pt (l : ArmSlit) {v : ℂ} (hv : v ∈ H) : l.invM (pt v) = pt (localCoord l.invM v) := by
  have h1 : v ≠ l.q := fun e => ne_q (l := l) hv (by rw [e, sub_self])
  have h2 : l.invM (pt v) = pt (preC l v) := by
    show translate l.opening (exchange (pt (v + -(l.q : ℂ)))) = _
    rw [N6_3.exchange_pt (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h1)]
    show pt (-(v + -(l.q : ℂ))⁻¹ + l.opening) = _
    congr 1
    unfold preC
    rw [← inv_neg, neg_add, neg_neg, neg_add_eq_sub, add_comm]
  show _ = pt (value (l.invM (pt v)))
  rw [h2]; rfl

theorem invM_half (l : ArmSlit) : l.invM '' half = half := by
  show l.invM '' (pt '' H) = pt '' H
  conv_rhs => rw [← image_invM l]
  rw [image_image, image_image]
  exact image_congr fun v hv => invM_pt l hv

theorem f_pt (hl : l.valid a) {v : ℂ} (hv : v ∈ H) : l.f (pt v) = pt (localCoord l.f v) := by
  obtain ⟨x, -, h2⟩ := (hl.1.1.2.2.1.mapsTo (⟨v, hv, rfl⟩ : pt v ∈ half)).1
  show _ = pt (value (l.f (pt v)))
  rw [← h2]; rfl

theorem chart_pt' (hl : l.valid a) {v : ℂ} (hv : v ∈ H) : l.chart (pt v) = pt (cmp l v) := by
  show l.f (l.invM (pt v)) = _
  rw [invM_pt l hv, f_pt hl ((conf_invM l).maps hv)]; rfl

theorem chart_coord (hl : l.valid a) : EqOn (localCoord l.chart) (cmp l) H := fun v hv => by
  show value (l.chart (pt v)) = _
  rw [chart_pt' hl hv]; rfl

theorem chart_half (hl : l.valid a) : l.chart '' half = half \ a.first.trace := by
  show l.f ∘ l.invM '' half = _
  rw [image_comp, invM_half]; exact hl.1.1.2.2.1.image_eq

/-- **The chart is a uniformization** of the complement of the arc. -/
theorem chart_uni (h : Arc a) (hl : l.valid a) : IsUniformization l.chart half (l.chart '' half) := by
  have hc := (conf_cmp h hl).1
  refine ⟨N1_2.isRegion_half, ?_, ⟨fun x hx => mem_image_of_mem _ hx, ?_, fun x hx => hx⟩,
    hl.1.2.comp (cont_invM l).continuousOn fun x hx => maps_invM l (subset_closure hx), fun v hv _ => ?_⟩
  · rw [chart_half hl]; exact hl.1.1.2.1
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
    rw [chart_pt' hl hv, chart_pt' hl hv'] at e
    exact congrArg pt (hc.inj hv hv' (OnePoint.coe_injective e))
  · obtain ⟨u, hu, e⟩ := hv
    obtain rfl : u = v := OnePoint.coe_injective e
    exact (hc.hol.differentiableAt (N1_2.isOpen_H.mem_nhds hu)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (N1_2.isOpen_H.mem_nhds hu) (chart_coord hl))

theorem chart_lift (h : Arc a) (hl : l.valid a) : Lift H (localCoord l.chart) (tau l) :=
  lift_congr (N14_1.lift_comp_on N1_2.isOpen_H N1_2.isOpen_H (conf_f h hl).1.hol (conf_invM l).hol (conf_invM l).maps hl.2.2.2.1 (lift_invM l))
    (chart_coord hl)

/-- **The field in the slit** as a coordinate change. -/
theorem field_eq (h : Arc a) (hl : l.valid a) :
    shift (l.actual a) (-(pang * chi a.k)) = coordField hWin (localCoord l.chart) (tau l) (chi a.k) a.h := by
  have hc := (conf_cmp h hl).1
  have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) hc.hol hc.inj hc.maps (add_cont hl a.k) (g' := fun z => -chi a.k * tau l z)
    0 (pang * chi a.k) (fun v _ => by show _ = add l a.k v - _; unfold add tau; rw [pang_eq]; ring) a.h
  rw [actual_eq h hl]
  show _ = pullAdd hWin (localCoord l.chart) (fun z => -chi a.k * tau l z) a.h
  rw [N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (chart_coord hl) (fun _ _ => rfl), ← zero_sub, ← h1]
  congr 1
  exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

/-- A word depends on the constant of the heights only through the sum with the angle. -/
theorem word_height {b : Steps} (hb : b.valid) (k θ : ℝ) : (b.withHeight (-(θ * chi k))).word k 0 θ = b.word k 0 0 := by
  have hb' := N43_3Fin.valid_height hb (-(θ * chi k))
  have eL : ∀ y, N5_2Fin.limL (b.withHeight (-(θ * chi k))).value y = N5_2Fin.limL b.value y - θ * chi k := fun y =>
    N5_2Fin.limL_eq ((N5_2Fin.eventually_limL hb y).mono fun z hz => by
      show b.value z + -(θ * chi k) = _
      rw [hz.2]; ring)
  have eR : ∀ y, N5_2Fin.limR (b.withHeight (-(θ * chi k))).value y = N5_2Fin.limR b.value y - θ * chi k := fun y =>
    N5_2Fin.limR_eq ((N5_2Fin.eventually_limR hb y).mono fun z hz => by
      show b.value z + -(θ * chi k) = _
      rw [hz.2]; ring)
  have eJ : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (b.withHeight (-(θ * chi k))).value (b.withHeight (-(θ * chi k))).changes =
      InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes := by
    unfold InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
    refine Finset.filter_congr fun y _ => ?_
    have h1 := eL y
    have h2 := eR y
    unfold N5_2Fin.limL at h1
    unfold N5_2Fin.limR at h2
    rw [h1, h2]
    exact not_congr sub_left_inj
  have hc : QuantumZipper.chiC k = chi k := rfl
  have key : ∀ (S S' : Finset ℝ) (_ : S = S') (c c' : ℝ) (_ : c = c') (g g' : ℝ → ℝ) (_ : g = g') (x : ℝ),
      (List.ofFn fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl i - x : Fin (S.card + 1) → ℝ) i,
        (Fin.cons c fun i => g (S.orderEmbOfFin rfl i) : Fin (S.card + 1) → ℝ) i)) =
      List.ofFn fun i : Fin (S'.card + 1) => ((Fin.cons 0 fun i => S'.orderEmbOfFin rfl i - x : Fin (S'.card + 1) → ℝ) i,
        (Fin.cons c' fun i => g' (S'.orderEmbOfFin rfl i) : Fin (S'.card + 1) → ℝ) i) := by
    rintro S _ rfl c _ rfl g _ rfl x; rfl
  have key' : ∀ (S S' : Finset ℝ) (_ : S = S') (c c' : ℝ) (_ : c = c') (g g' : ℝ → ℝ) (_ : g = g') (x : ℝ),
      (List.ofFn fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl (Fin.rev i) - x : Fin (S.card + 1) → ℝ) i,
        (Fin.cons c fun i => g (S.orderEmbOfFin rfl (Fin.rev i)) : Fin (S.card + 1) → ℝ) i)) =
      List.ofFn fun i : Fin (S'.card + 1) => ((Fin.cons 0 fun i => S'.orderEmbOfFin rfl (Fin.rev i) - x : Fin (S'.card + 1) → ℝ) i,
        (Fin.cons c' fun i => g' (S'.orderEmbOfFin rfl (Fin.rev i)) : Fin (S'.card + 1) → ℝ) i) := by
    rintro S _ rfl c _ rfl g _ rfl x; rfl
  have eg : (fun y => (N5_2Fin.limR (b.withHeight (-(θ * chi k))).value y - N5_2Fin.limL (b.withHeight (-(θ * chi k))).value y) / InteractingSLE.sleLambda k) =
      fun y => (N5_2Fin.limR b.value y - N5_2Fin.limL b.value y) / InteractingSLE.sleLambda k := funext fun y => by
    rw [eL, eR]; congr 1; ring
  unfold Steps.word
  congr 1
  · exact key' _ _ (congrArg (Finset.filter (· < (0 : ℝ))) eJ) _ _ (by
      show -(N5_2Fin.limL _ 0 + θ * QuantumZipper.chiC k) / _ - 1 = -(N5_2Fin.limL _ 0 + 0 * QuantumZipper.chiC k) / _ - 1
      rw [eL, hc]; congr 2; ring) _ _ eg 0
  · exact key _ _ (congrArg (Finset.filter ((0 : ℝ) < ·)) eJ) _ _ (by
      show (N5_2Fin.limR _ 0 + θ * QuantumZipper.chiC k) / _ - 1 = (N5_2Fin.limR _ 0 + 0 * QuantumZipper.chiC k) / _ - 1
      rw [eR, hc]; congr 2; ring) _ _ eg 0

theorem low_word (hs : (l.steps a).valid) : (low l a).word a.k 0 pang = l.word a := word_height hs _ _

theorem low_valid (hs : (l.steps a).valid) : (low l a).valid := N43_3Fin.valid_height hs _

/-- **The stage in the slit** is the boundary sample of the lowered steps. -/
theorem stage_eq (hs : (l.steps a).valid) :
    l.stage a = boundarySample a.k pang (low l a) (shift (l.actual a) (-(pang * chi a.k))) := by
  unfold boundarySample ArmSlit.stage
  rw [low_word hs, N25_2Pin.shift_shift, neg_add_cancel]
  congr 3
  exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

/-- The law of the lowered field. -/
theorem low_law (hk : flowing a.k) (hs : (l.steps a).valid) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {g : Ω → HField}
    (hg : HasLawOn Q g ((l.word a).field a.k)) : HasLawOn Q (fun x => shift (g x) (-(pang * chi a.k))) (low l a).law := by
  have hm : ∀ c : ℝ, Measurable fun g : HField => shift g c := fun c => N14_1.measurable_shift_c c
  refine ⟨(hm _).comp_aemeasurable hg.1, ?_⟩
  have h1 := N43_4Fin.low_valid hs
  have h2 := ExtMillerWu.law_shift hk h1 pang
  rw [low_word hs] at h2
  have h3 := AEMeasurable.map_map_of_aemeasurable (hm (-(pang * chi a.k))).aemeasurable hg.1
  refine h3.symm.trans ?_
  rw [hg.2, ← h2, Measure.map_map (hm _) (hm _)]
  have e : (fun g : HField => shift g (-(pang * chi a.k))) ∘ (fun g => shift g (pang * chi a.k)) = id := funext fun g => by
    show shift (shift g _) _ = g
    rw [N25_2Pin.shift_shift, add_neg_cancel]
    exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring
  rw [e, Measure.map_id]

end IGBlueprint.Lib.N43_4Fin
