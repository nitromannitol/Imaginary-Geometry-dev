import IGBlueprint.Lib.N46_1CarriedDefs
import IGBlueprint.Lib.N46_1DiskRep
import IGBlueprint.Lib.N46_1ChartCodes
import IGBlueprint.Lib.N43_1FinPull
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# 46.1, piece T1: the plane codes move with the lens chart

The lens chart is a function of the walls, and the walls are independent of the disk field of the chart. With the
walls held fixed, a line code of the plane field from `e^u` is the image of a line code of the disk field from the
point of the chart over `u` (the codes move with a fixed conformal map), and that one is the first part of the chart
code. The statement is measurable in the walls and the disk field, so it holds for the field itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N43_1Fin

/-! ### The lens chart of the half plane -/

/-- An argument of the derivative of the lens chart. -/
def lensArg (l : Lens) (v : ℂ) : ℝ := (l.liftMap (-v⁻¹)).im + l.argument (-v⁻¹) - 2 * v.arg

private theorem openH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

private theorem ne0H {v : ℂ} (hv : v ∈ H) : v ≠ 0 := by
  intro h
  rw [h] at hv
  exact lt_irrefl (0 : ℝ) (by simpa [H, QuantumZipper.H] using hv)

private theorem negH {v : ℂ} (hv : v ∈ H) : -v⁻¹ ∈ H := by
  change 0 < (-v⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hv (Complex.normSq_pos.2 (ne0H hv))

private theorem neg_neg' (v : ℂ) : -(-v⁻¹)⁻¹ = v := by rw [inv_neg, inv_inv, neg_neg]

private theorem negDiff : DifferentiableOn ℂ (fun v : ℂ => -v⁻¹) H :=
  fun _ hv => ((differentiableAt_inv (ne0H hv)).neg).differentiableWithinAt

private theorem negInj : InjOn (fun v : ℂ => -v⁻¹) H :=
  fun _ _ _ _ h => inv_injective (neg_injective h)

private theorem argContH : ContinuousOn Complex.arg H :=
  fun _ hv => (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hv)))).continuousWithinAt

theorem lensMap_image (l : Lens) : lensMap l '' H = l.project '' H := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, negH hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, negH hw, congrArg l.project (neg_neg' w)⟩

theorem lensMap_diff {l : Lens} (hv : l.valid) : DifferentiableOn ℂ (lensMap l) H :=
  Complex.differentiable_exp.comp_differentiableOn
    ((IGBlueprint.Lib.N34_5FinDsk.lift_conf hv).1.comp negDiff fun _ h => negH h)

theorem project_diff {l : Lens} (hv : l.valid) : DifferentiableOn ℂ l.project H :=
  Complex.differentiable_exp.comp_differentiableOn (IGBlueprint.Lib.N34_5FinDsk.lift_conf hv).1

theorem project_inj {l : Lens} (hinj : InjOn (lensMap l) H) : InjOn l.project H := by
  intro a ha b hb h
  have h1 : lensMap l (-a⁻¹) = lensMap l (-b⁻¹) := by
    unfold lensMap
    rw [neg_neg', neg_neg']
    exact h
  have h2 := hinj (negH ha) (negH hb) h1
  exact inv_injective (neg_injective h2)

theorem planeWindow_points {l : Lens} (hv : l.valid) (hinj : InjOn (lensMap l) H) :
    points (planeWindow l) = lensMap l '' H := by
  rw [lensMap_image]
  show interior (l.project '' H) = _
  exact (SmallGammaGeodesics.CC.isOpen_image_conf openH (project_diff hv) (project_inj hinj)).interior_eq

/-- The lens chart is a conformal map of the half plane onto its image, with the turns of its argument. -/
theorem conf_lens {l : Lens} (hv : l.valid) (hinj : InjOn (lensMap l) H) (n : ℤ) :
    Conf hWin (planeWindow l) (lensMap l) (Function.invFunOn (lensMap l) H)
      (fun v => lensArg l v + n * (2 * π)) := by
  have hV := planeWindow_points hv hinj
  have hbij : BijOn (lensMap l) H (points (planeWindow l)) := hV ▸ hinj.bijOn_image
  obtain ⟨harg, hArgOf⟩ := IGBlueprint.Lib.N34_5FinDsk.arg_lens hv
  obtain ⟨hLd, -⟩ := IGBlueprint.Lib.N34_5FinDsk.lift_conf hv
  have hmaps : MapsTo (fun v : ℂ => -v⁻¹) H H := fun _ h => negH h
  refine ⟨N43_1Fin.half_sc, ?_, lensMap_diff hv, hbij, ⟨hinj.leftInvOn_invFunOn, ?_⟩, ?_, ?_⟩
  · obtain ⟨φ, hφ, hb⟩ := N43_1Fin.half_sc
    exact ⟨lensMap l ∘ φ, (lensMap_diff hv).comp hφ hb.mapsTo, hbij.comp hb⟩
  · intro y hy
    rw [hV] at hy
    exact Function.invFunOn_eq hy
  · have h1 : ContinuousOn (fun v => l.liftMap (-v⁻¹)) H := hLd.continuousOn.comp negDiff.continuousOn hmaps
    have h2 : ContinuousOn (fun v => l.argument (-v⁻¹)) H := harg.comp negDiff.continuousOn hmaps
    exact ((((Complex.continuous_im.comp_continuousOn h1).add h2).sub
      (continuousOn_const.mul argContH)).add continuousOn_const)
  · intro v (hvH : v ∈ H)
    have hv0 := ne0H hvH
    have hw : -v⁻¹ ∈ H := negH hvH
    have hL : HasDerivAt l.liftMap (deriv l.liftMap (-v⁻¹)) (-v⁻¹) :=
      (hLd.differentiableAt (openH.mem_nhds hw)).hasDerivAt
    have hj : HasDerivAt (fun v : ℂ => -v⁻¹) ((v ^ 2)⁻¹) v := by
      have h := (hasDerivAt_inv hv0).neg
      rw [neg_neg] at h
      exact h
    have hcomp : HasDerivAt (fun v : ℂ => l.liftMap (-v⁻¹))
        (deriv l.liftMap (-v⁻¹) * (v ^ 2)⁻¹) v :=
      HasDerivAt.comp (h₂ := l.liftMap) (h := fun v : ℂ => -v⁻¹) v hL hj
    have hF : HasDerivAt (lensMap l)
        (Complex.exp (l.liftMap (-v⁻¹)) * (deriv l.liftMap (-v⁻¹) * (v ^ 2)⁻¹)) v := hcomp.cexp
    obtain ⟨hne, he⟩ := hArgOf _ hw
    rw [hF.deriv]
    set a := l.liftMap (-v⁻¹) with ha
    set d := deriv l.liftMap (-v⁻¹) with hd
    set t := l.argument (-v⁻¹) with ht
    have hne' : Complex.exp a * (d * (v ^ 2)⁻¹) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hne (inv_ne_zero (pow_ne_zero _ hv0)))
    refine ⟨hne', ?_⟩
    have hr : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    have hv' : (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) = v := Complex.norm_mul_exp_arg_mul_I v
    have hE : Complex.exp a = (Real.exp a.re : ℂ) * Complex.exp ((a.im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hcis : cis (lensArg l v + n * (2 * π)) = Complex.exp ((a.im : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp ((v.arg : ℂ) * Complex.I) ^ 2)⁻¹ := by
      have e : (((lensArg l v + n * (2 * π) : ℝ)) : ℂ) * Complex.I =
          ((a.im : ℂ) * Complex.I + (t : ℂ) * Complex.I + -((2 : ℕ) * ((v.arg : ℂ) * Complex.I))) +
            (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        unfold lensArg
        rw [← ha, ← ht]
        push_cast
        ring
      unfold cis
      rw [e, Complex.exp_periodic.int_mul n, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
        Complex.exp_nat_mul]
    have key : Complex.exp a * (d * (v ^ 2)⁻¹) =
        ((Real.exp a.re * ‖d‖ * (‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) * cis (lensArg l v + n * (2 * π)) := by
      rw [hcis, hE]
      conv_lhs => rw [he, ← hv']
      unfold cis
      push_cast
      rw [mul_pow, mul_inv]
      ring
    have hnorm : ‖Complex.exp a * (d * (v ^ 2)⁻¹)‖ = Real.exp a.re * ‖d‖ * (‖v‖ ^ 2)⁻¹ := by
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_exp, mul_assoc]
    rw [hnorm]
    exact key

/-! ### The field of the plane side is the image of the chart field -/

private theorem pull_neg {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) {g : ℂ → ℝ}
    (hg : ContinuousOn g (points V)) (h : Fld U) :
    -(pullAdd V f g (-h)) = pullAdd V f (fun z => -g z) h := by
  obtain ⟨P, -, hP⟩ := IGBlueprint.Lib.N21_2Fin.pullAdd_formula hd hi hm
  refine ContinuousLinearMap.ext fun φ => ?_
  change -(pullAdd V f g (-h) φ) = pullAdd V f (fun z => -g z) h φ
  rw [hP g hg (-h) φ, hP (fun z => -g z) hg.neg h φ]
  change -(-(h (P φ)) + _) = _
  simp only [neg_mul, integral_neg]
  ring

/-- The plane side on a window of the image of the chart is the chart field written in the chart. -/
theorem restrict_planeSide (K : ℝ) (p : Seed) (hq : p.q = dual K) (h : PlaneField)
    (hv : (stripLens p h).valid) (hinj : InjOn (lensMap (stripLens p h)) H) (V2 : Window)
    (hV2 : points V2 ⊆ lensMap (stripLens p h) '' H) :
    pullAdd V2 (Function.invFunOn (lensMap (stripLens p h)) H)
        (fun v => chi (dual K) * lensArg (stripLens p h)
          (Function.invFunOn (lensMap (stripLens p h)) H v)) (-(chartField K p h)) =
      restrictField V2 (planeSide p (stripLens p h) h) := by
  set l := stripLens p h with hl
  set F := lensMap l with hF
  set G := Function.invFunOn F H with hG
  set χ := chi (dual K) with hχ
  have hσ : p.σ = χ := by rw [hχ, ← hq]; rfl
  have C := conf_lens hv hinj 0
  have hV : points (planeWindow l) = F '' H := planeWindow_points hv hinj
  have hVV : V2 ≤ planeWindow l := by
    change points V2 ⊆ points (planeWindow l)
    rw [hV]
    exact hV2
  have hGd : DifferentiableOn ℂ G (points V2) := C.gd.mono hVV
  have hFG : ∀ v ∈ points V2, F (G v) = v := fun v hv' => Function.invFunOn_eq (hV2 hv')
  have hGm : MapsTo G (points V2) H := fun v hv' => Function.invFunOn_mem (hV2 hv')
  have hGi : InjOn G (points V2) := fun a ha b hb e => by rw [← hFG a ha, ← hFG b hb, e]
  obtain ⟨hargc, -⟩ := IGBlueprint.Lib.N34_5FinDsk.arg_lens hv
  obtain ⟨hLd, -⟩ := IGBlueprint.Lib.N34_5FinDsk.lift_conf hv
  have hA : ContinuousOn (lensArg l) H := by
    have := C.acont
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    exact this
  set j : ℂ → ℂ := fun z => -z⁻¹ with hj
  have hjm : MapsTo j H H := fun _ h' => negH h'
  set c1 : ℂ → ℝ := fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re
    - p.σ * l.argument z with hc1
  have hc1c : ContinuousOn c1 H := by
    have h1 := hLd.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul hargc)
  set c : ℂ → ℝ := fun v => c1 (j v) + χ * (2 * v.arg) with hc
  have hcc : ContinuousOn c H :=
    (hc1c.comp negDiff.continuousOn hjm).add (continuousOn_const.mul (continuousOn_const.mul argContH))
  have step1 : -(chartField K p h) = pullAdd hWin F c h := by
    have e0 : chartField K p h = pullAdd hWin j (fun z => χ * (π - 2 * z.arg))
        (-(l.field p 0 h + regular hWin (fun _ => π * χ))) := rfl
    have hb0 : ContinuousOn (fun z : ℂ => χ * (π - 2 * z.arg)) H :=
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul argContH))
    rw [e0, pull_neg (U := hWin) (V := hWin) (f := j) negDiff negInj hjm hb0,
      IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular (U := hWin) (V := hWin) (f := j)
        (b := fun z => -(χ * (π - 2 * z.arg))) (g := fun _ => π * χ) negDiff negInj hjm hb0.neg
        continuousOn_const (locallyIntegrableOn_const _) (l.field p 0 h)]
    have e1 : l.field p 0 h = pullAdd hWin l.project c1 h := rfl
    rw [e1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) (f := l.project)
      (g := j) (a := c1) (b := fun z => -(χ * (π - 2 * z.arg)) + π * χ) (project_diff hv) (project_inj hinj)
      (fun _ _ => trivial) hc1c negDiff negInj hjm (hb0.neg.add continuousOn_const) h]
    refine IGBlueprint.Lib.N29_1.pullAdd_eqOn (fun z _ => rfl) (fun z _ => ?_) h
    show c1 (j z) + (-(χ * (π - 2 * z.arg)) + π * χ) = c1 (j z) + χ * (2 * z.arg)
    ring
  have hgp : ContinuousOn (fun v => -p.A * (sheetLog l v).im - p.b * (sheetLog l v).re)
      (points (planeWindow l)) := by
    have hs : ∀ v ∈ points (planeWindow l), sheetLog l v = l.liftMap (j (G v)) := by
      intro v hv'
      have hv'' : v ∈ F '' H := hV ▸ hv'
      have hGv : G v ∈ H := Function.invFunOn_mem hv''
      have e : l.project (j (G v)) = v := Function.invFunOn_eq hv''
      unfold sheetLog
      congr 1
      conv_lhs => rw [← e]
      exact (project_inj hinj).leftInvOn_invFunOn (hjm hGv)
    have h1 : ContinuousOn (fun v => l.liftMap (j (G v))) (points (planeWindow l)) :=
      (hLd.continuousOn.comp negDiff.continuousOn hjm).comp C.gd.continuousOn C.gmaps
    have h2 : ContinuousOn (sheetLog l) (points (planeWindow l)) := h1.congr hs
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
  set gp : ℂ → ℝ := fun v => -p.A * (sheetLog l v).im - p.b * (sheetLog l v).re with hgpd
  have hbc : ContinuousOn (fun v => χ * lensArg l (G v)) (points V2) :=
    continuousOn_const.mul (hA.comp hGd.continuousOn hGm)
  have hFd : DifferentiableOn ℂ F (points hWin) := lensMap_diff hv
  have hFi : InjOn F (points hWin) := hinj
  have hFm : MapsTo F (points hWin) (points (⊤ : Window)) := fun _ _ => trivial
  have hmid : DifferentiableOn ℂ (F ∘ G) (points V2) := hFd.comp hGd hGm
  rw [step1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := V2) (f := F) (g := G)
    (a := c) (b := fun v => χ * lensArg l (G v)) hFd hFi hFm hcc hGd hGi hGm hbc h]
  have e2 : pullAdd V2 (F ∘ G) (fun z => c (G z) + χ * lensArg l (G z)) h = pullAdd V2 id gp h := by
    refine IGBlueprint.Lib.N29_1.pullAdd_eqOn (fun v hv' => hFG v hv') (fun v hv' => ?_) h
    have hv'' : v ∈ F '' H := hV2 hv'
    have hGv : G v ∈ H := Function.invFunOn_mem hv''
    have e : l.project (j (G v)) = v := Function.invFunOn_eq hv''
    have es : sheetLog l v = l.liftMap (j (G v)) := by
      unfold sheetLog
      congr 1
      conv_lhs => rw [← e]
      exact (project_inj hinj).leftInvOn_invFunOn (hjm hGv)
    show c (G v) + χ * lensArg l (G v) = gp v
    simp only [hc, hc1, hgpd, es, lensArg, hσ, hj]
    ring
  rw [e2]
  have e3 : planeSide p l h = restrictField (planeWindow l) h + regular (planeWindow l) gp := rfl
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hVV (planeSide p l h), e3,
    IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular (U := planeWindow l) (V := V2) (f := id) (b := fun _ => 0)
      (g := gp) differentiableOn_id (injOn_id _) hVV continuousOn_const (hgp.mono hVV)
      (hgp.locallyIntegrableOn (planeWindow l).isOpen.measurableSet) (restrictField (planeWindow l) h),
    IGBlueprint.Lib.N27_1.pullAdd_restrict_input (U := ⊤) (O := planeWindow l) (W := V2) le_top
      (F := id) (c := fun z => 0 + gp (id z)) differentiableOn_id (injOn_id _) hVV
      (by exact (hgp.mono hVV).const_add 0) h]
  refine IGBlueprint.Lib.N29_1.pullAdd_eqOn (fun z _ => rfl) (fun z _ => ?_) h
  show gp z = 0 + gp z
  rw [zero_add]

/-! ### The codes with the chart held fixed -/

/-- The code in a smaller window is a first part of the code in a larger one. -/
theorem ae_code_sub {k : ℝ} (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) {m : ℂ → ℝ}
    (hm : Harmonic (points hWin) m) (θ : ℝ) {z : ℂ} {w w' : Window × Window} (hw : Pair (points hWin) w)
    (hw' : Pair (points hWin) w') (hz : z ∈ points w.1) (hsub : points w.1 ⊆ points w'.1) :
    ∀ᵐ g ∂gffLaw hWin m, (codeO (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w.1 w.2
      (restrictField w.2 g)).trace ⊆ (codeO (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w'.1 w'.2
        (restrictField w'.2 g)).trace := by
  have hzX : z ∈ points hWin := hw.sub (subset_closure (hw.ins.2 (subset_closure hz)))
  obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1
    N43_1Fin.half_greenian.2.2.1 (fun _ => z) (fun _ => hzX) θ hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  rw [← fst_law N43_1Fin.half_greenian.2.1 hO]
  refine N27_3Fin.ae_map_of_ae measurable_fst ?_
  filter_upwards [code_sample (N26_1Fin.flow_good k hk) hF hO.2.1 (hO.2.2.2.2.1 0) (W := w.1) (O := w.2)
      hz hw.c1 hw.c2 hw.ins (hw.inside subset_rfl),
    code_sample (N26_1Fin.flow_good k hk) hF hO.2.1 (hO.2.2.2.2.1 0) (W := w'.1) (O := w'.2)
      (hsub hz) hw'.c1 hw'.c2 hw'.ins (hw'.inside subset_rfl)] with x h1 h2
  exact IGBlueprint.Lib.N2_3.trace_prefix (h1.prefix h2 hsub)

private theorem trace_map_on {T : Curve} {g : Sph → Sph} {L : Set Sph} (hT : T.trace ⊆ L)
    (hg : ContinuousOn g L) : (T.map g).trace = g '' T.trace := by
  have hc : ContinuousOn (g ∘ T.run) unitInterval :=
    hg.comp (N1_2.continuousOn_run T) fun t ht => hT ⟨t, ht, rfl⟩
  show (Curve.ofFun (g ∘ T.run)).trace = _
  rw [N5_2.trace_ofFun hc, image_comp]
  rfl

/-- **With the chart held fixed**: the plane code from `e^u` lies on the image of the chart code. -/
theorem fixed_moves (K : ℝ) (hK : 8 ≤ K) {l : Lens} (hv : l.valid) (hinj : InjOn (lensMap l) H) (u : ℂ)
    (n : ℤ) (s : Side) (W U : Window × Window) (hU : Pair H U ∧ Complex.I ∈ points U.1)
    (hW : Pair (lensMap l '' H) W) (hexp : Complex.exp u ∈ points W.1) (z : ℂ) (hz : z ∈ H)
    (hzu : lensMap l z = Complex.exp u)
    (hC : closure (points W.2) ⊆ (lensMap l ∘ affH z) '' points U.1) :
    ∀ᵐ g0 ∂(criticalPair K).field K,
      (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) W.1 W.2
        (pullAdd W.2 (Function.invFunOn (lensMap l) H)
          (fun v => chi (dual K) * (lensArg l (Function.invFunOn (lensMap l) H v) + n * (2 * π)))
          (-g0))).trace ⊆ atInfinity (lensMap l) '' (chartCode K s z U.1 U.2 g0).trace ∧
      (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) U.1 U.2
        (restrictField U.2 (pullAdd hWin (affH z) (fun _ => 0) (-g0)))).trace ⊆ pt '' closure (points U.2) := by
  set w := criticalPair K
  have hk := (N43_3Fin.dual_flowing hK).1
  have hb := N43_3Fin.steps_valid K w
  have ha : 0 < z.im := hz
  set F := lensMap l with hFd
  set G := Function.invFunOn F H with hGd
  set V := planeWindow l with hVd
  have C := conf_lens hv hinj n
  rw [← hFd, ← hGd, ← hVd] at C
  have hV : points V = F '' H := planeWindow_points hv hinj
  have hWV : Pair (points V) W := hV ▸ hW
  -- the affine map and its inverse
  set f : ℂ → ℂ := affH z with hfdef
  set g : ℂ → ℂ := fun v => ((z.im⁻¹ : ℝ) : ℂ) * v + ((-(z.re * z.im⁻¹) : ℝ) : ℂ) with hgdef
  have hf : ∀ v, f v = (z.im : ℂ) * v + (z.re : ℂ) := fun v => rfl
  have hg : ∀ v, g v = ((z.im⁻¹ : ℝ) : ℂ) * v + ((-(z.re * z.im⁻¹) : ℝ) : ℂ) := fun v => rfl
  have hne : (z.im : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have gf : ∀ v, g (f v) = v := fun v => by rw [hg, hf]; push_cast; field_simp; ring
  have fg : ∀ v, f (g v) = v := fun v => by rw [hg, hf]; push_cast; field_simp; ring
  have Cf : Conf hWin hWin f g (fun _ => 0) := conf_aff ha (inv_pos.2 ha) hf hg gf fg
  have Cg : Conf hWin hWin g f (fun _ => 0) := conf_aff (inv_pos.2 ha) ha hg hf fg gf
  have cf : Continuous (atInfinity f) := atInfinity_cont
    (((continuous_const.mul continuous_id).add continuous_const))
    (((continuous_const.mul continuous_id).add continuous_const)) gf fg
  have cg : Continuous (atInfinity g) := atInfinity_cont
    (((continuous_const.mul continuous_id).add continuous_const))
    (((continuous_const.mul continuous_id).add continuous_const)) fg gf
  have hfI : f Complex.I = z := by rw [hf, add_comm]; exact Complex.re_add_im z
  have hgz : g z = Complex.I := by rw [← hfI, gf]
  -- the windows of the point
  have h21 : points U.1 ⊆ points U.2 := subset_closure.trans hU.1.ins.2
  have h2H : points U.2 ⊆ H := subset_closure.trans hU.1.sub
  have h1H : points U.1 ⊆ H := h21.trans h2H
  have pim : ∀ (X : Window), points X ⊆ H → points (imW f X) = f '' points X := fun X hX =>
    Cf.homeo.points_imW hX
  let e : ℂ ≃ₜ ℂ := Homeomorph.mk ⟨f, g, gf, fg⟩ ((continuous_const.mul continuous_id).add continuous_const)
    ((continuous_const.mul continuous_id).add continuous_const)
  have ecl : ∀ A : Set ℂ, closure (f '' A) = f '' closure A := fun A => (e.image_closure A).symm
  set w' : Window × Window := (imW f U.1, imW f U.2) with hw'
  have hp : Pair (points hWin) w' := by
    have hcl1 : IsCompact (closure (points U.1)) := hU.1.ins.1
    have hcl2 : closure (points U.2) ⊆ H := hU.1.sub
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [w']
    · rw [pim _ h1H]; exact hU.1.c1.image _ e.continuous.continuousOn
    · rw [pim _ h2H]; exact hU.1.c2.image _ e.continuous.continuousOn
    · rw [pim _ h1H, ecl]; exact hcl1.image e.continuous
    · rw [pim _ h1H, pim _ h2H, ecl]; exact image_mono hU.1.ins.2
    · rw [pim _ h2H, ecl]; exact hU.1.cpt.image e.continuous
    · rw [pim _ h2H, ecl]
      rintro _ ⟨v, hv', rfl⟩
      exact Cf.bij.mapsTo (hcl2 hv')
  have hw1 : points w'.1 = f '' points U.1 := pim _ h1H
  have hmem : z ∈ points w'.1 := by rw [hw1]; exact ⟨_, hU.2, hfI⟩
  -- the point and the plane windows pulled back
  have hGz : G (Complex.exp u) = z := by rw [← hzu]; exact hinj.leftInvOn_invFunOn hz
  have hW2V : points W.2 ⊆ points V := subset_closure.trans hWV.sub
  have hW1V : points W.1 ⊆ points V := (subset_closure.trans hWV.ins.2).trans hW2V
  have hpull : points (imW G W.1) ⊆ points w'.1 := by
    rw [C.homeo.symm.points_imW hW1V, hw1]
    rintro _ ⟨v, hv', rfl⟩
    obtain ⟨a, haU, hae⟩ := hC (subset_closure (hWV.ins.2 (subset_closure hv')))
    have haH : f a ∈ H := Cf.bij.mapsTo (h1H haU)
    refine ⟨a, haU, ?_⟩
    rw [← hae]
    exact (hinj.leftInvOn_invFunOn haH).symm
  have hzp : z ∈ points (imW G W.1) := by
    rw [C.homeo.symm.points_imW hW1V]; exact ⟨_, hexp, hGz⟩
  have hF : ∃ F, PlaneVersion (.flow (dual K) 0 0) F := N43_1Fin.version_of N43_2Fin.frozen28_3 hk
  have hm := (N25_6Fin.mean_spec hb).1
  -- the index of the windows: the rational ones and `W`
  set wb : RatIx (points V) ⊕ Unit → Window × Window := Sum.elim (ratW (points V)) (fun _ => W) with hwb
  have hbas : Basis (points V) wb := by
    refine ⟨fun i => ?_, fun A D hA hc hD hAD hDN => ?_⟩
    · rcases i with i | i
      · exact (ratW_basis (points V)).pair i
      · exact hWV
    · obtain ⟨i, h1, h2⟩ := (ratW_basis (points V)).ex A D hA hc hD hAD hDN
      exact ⟨Sum.inl i, h1, h2⟩
  have hi0 : closure (points (wb (Sum.inr ())).2) ⊆ points V := hWV.sub
  have hpair : Pair (points hWin) (imW G W.1, imW G W.2) :=
    (C.pull_basis hbas subset_rfl).pair ⟨Sum.inr (), hi0⟩
  have key : ∀ᵐ h ∂(w.unsigned K).law,
      (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) W.1 W.2
        (pullAdd W.2 G (fun v => chi (dual K) * (lensArg l (G v) + n * (2 * π))) h)).trace ⊆
          atInfinity F '' (chartCode K s z U.1 U.2 (-h)).trace ∧
      (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) U.1 U.2
        (restrictField U.2 (pullAdd hWin f (fun _ => 0) h))).trace ⊆ pt '' closure (points U.2) := by
    have c1 := N43_1Fin.code_loc hk hF Cg N43_1Fin.half_greenian.1 le_rfl hm (s.θ * chi (dual K)) hp hmem
    have c2 := ae_trace hk hF N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1
      N43_1Fin.half_greenian.2.2.1 hm s.θ hp hmem
    have c3 := ae_chart (ι := RatIx (points V) ⊕ Unit) (w := wb) (N := points V) hk hF C
      N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1 N43_1Fin.half_greenian.2.2.1 le_rfl hm s.θ hbas
      subset_rfl (q := fun _ => Complex.exp u) (e := id)
    have c4 := ae_code_sub hk hF hm s.θ hpair hp hzp hpull
    filter_upwards [c1, c2, c3, c4] with h h1 h2 h3 h4
    have hO : points w'.2 ⊆ H := subset_closure.trans hp.sub
    have hcond : restrictField w'.2 h =
        pullAdd w'.2 g (fun _ => -chi (dual K) * 0) (pullAdd hWin f (fun _ => 0) h) := by
      rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := w'.2) (f := f) (g := g) (a := fun _ => 0)
        (b := fun _ => -chi (dual K) * 0) Cf.fd (fun x _ y _ h => by rw [← gf x, ← gf y, h]) Cf.bij.mapsTo
        continuousOn_const (Cg.fd.mono hO) (fun x _ y _ h => by rw [← fg x, ← fg y, h])
        (Cg.bij.mapsTo.mono_left hO) continuousOn_const h, ← N27_3Fin.pullAdd_self hO]
      congr 1
      · funext v; exact (fg v).symm
      · funext v; simp
    have h5 := h1 hWin (pullAdd hWin f (fun _ => 0) h) le_rfl hcond
    have e1 : imW g w'.1 = U.1 := Cg.imW_imW h1H
    have e2 : imW g w'.2 = U.2 := Cg.imW_imW h2H
    rw [hgz, e1, e2] at h5
    -- the chart code is the code from `z`
    have hcode : (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) w'.1 w'.2
        (restrictField w'.2 h)).map (atInfinity g) = codeO (.flow (dual K) 0 0) Complex.I
          (s.θ * chi (dual K)) U.1 U.2 (restrictField U.2 (pullAdd hWin f (fun _ => 0) h)) := h5
    have hchart : chartCode K s z U.1 U.2 (-h) = (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K))
        U.1 U.2 (restrictField U.2 (pullAdd hWin f (fun _ => 0) h))).map (atInfinity f) := by
      unfold chartCode
      rw [neg_neg]
    have htr : (chartCode K s z U.1 U.2 (-h)).trace = (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K))
        w'.1 w'.2 (restrictField w'.2 h)).trace := by
      rw [hchart, ← hcode, IGBlueprint.Lib.N7_1C.trace_map _ cf, IGBlueprint.Lib.N7_1C.trace_map _ cg,
        atInfinity_cancel fg]
    have h2' : (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) w'.1 w'.2 (restrictField w'.2 h)).trace ⊆
        pt '' closure (points w'.1) := h2
    constructor
    swap
    · rw [← hcode, IGBlueprint.Lib.N7_1C.trace_map _ cg]
      refine (image_mono h2').trans ?_
      rintro _ ⟨_, ⟨a, haa, rfl⟩, rfl⟩
      rw [hw1, ecl] at haa
      obtain ⟨b, hbU, rfl⟩ := haa
      exact ⟨b, closure_mono h21 hbU, congrArg pt (gf b).symm⟩
    -- the plane code
    set h2f : Fld V := pullAdd V G (fun v => chi (dual K) * (lensArg l (G v) + n * (2 * π))) h with hh2
    have hAG : ContinuousOn (fun v => chi (dual K) * (lensArg l (G v) + n * (2 * π))) (points V) :=
      continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)
    have hGi : InjOn G (points V) := C.inv.2.injOn
    have hrel : ∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points hWin →
        restrictField O h = pullAdd O F (fun v => -chi (dual K) * (lensArg l v + n * (2 * π))) h2f := by
      intro O _ hOs
      have hOH : points O ⊆ H := subset_closure.trans hOs
      have hOle : O ≤ hWin := hOH
      rw [hh2, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := V) (W := O) (f := G) (g := F)
        (a := fun v => chi (dual K) * (lensArg l (G v) + n * (2 * π)))
        (b := fun v => -chi (dual K) * (lensArg l v + n * (2 * π))) C.gd hGi C.gmaps hAG
        (C.fd.mono hOH) (C.bij.injOn.mono hOH) (C.bij.mapsTo.mono_left hOH)
        (continuousOn_const.mul (C.acont.mono hOH)) h, ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hOle h]
      refine (IGBlueprint.Lib.N29_1.pullAdd_eqOn (fun v hv' => ?_) (fun v hv' => ?_) h).symm
      · exact C.inv.1 (hOH hv')
      · show chi (dual K) * (lensArg l (G (F v)) + n * (2 * π)) + -chi (dual K) * (lensArg l v + n * (2 * π)) = 0
        rw [C.inv.1 (hOH hv')]
        ring
    have hchk := h3 V h2f le_rfl hrel
    have heq := hchk.eq 0 ⟨Sum.inr (), hi0⟩ hexp
    have htr' := hchk.tr 0 ⟨Sum.inr (), hi0⟩ hexp
    have ew : wb (Sum.inr ()) = W := rfl
    simp only [pullW] at heq htr'
    rw [ew] at heq htr'
    rw [hGz] at heq htr'
    have hres : restrictField W.2 h2f =
        pullAdd W.2 G (fun v => chi (dual K) * (lensArg l (G v) + n * (2 * π))) h :=
      IGBlueprint.Lib.N21_2.restrictField_pullAdd (U := hWin) (V := V) (W := W.2) hW2V C.gd hGi C.gmaps hAG h
    rw [hres] at heq
    have hσ : s.θ * (Seed.flow (dual K) 0 0).σ = s.θ * chi (dual K) := rfl
    rw [hσ] at heq htr' h4
    rw [← heq]
    have hcont : ContinuousOn (atInfinity F) (pt '' H) := N43_1Fin.contOn_atInfinity openH C.fd.continuousOn
    rw [trace_map_on (htr'.trans (image_mono hpair.sub)) hcont, htr]
    exact image_mono h4
  rw [← N43_3Fin.field_unsigned] at key
  filter_upwards [ae_of_ae_map IGBlueprint.Lib.N7_1F.measurable_neg_fld.aemeasurable key] with g0 hg0
  simpa only [neg_neg] using hg0

/-! ### The lenses of good walls -/

/-- On a measurable set of good walls the lift of the lens chart has a version measurable in the walls, and so has
its argument. -/
theorem exists_lensData (K : ℝ) (hK : 8 ≤ K) (p : Seed)
    (G : Set Ray) (Λ : ℝ → Ray → ℂ) (hΛ : ∀ t, Measurable (Λ t))
    (hΛG : ∀ a ∈ G, ∀ t, Λ t a = Ray.logPath ⊤ a t)
    (M : Set Walls) (hgoodM : ∀ d ∈ M, (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧
      (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
      points (occupiedStrip p d).dom = sectorInterior p d) :
    ∃ g : M → ℂ → ℂ, (∀ z, Measurable fun d => g d z) ∧
      (∀ d : M, (occupiedStrip p d.1).valid ∧ InjOn (lensMap (occupiedStrip p d.1)) H ∧
        EqOn (occupiedStrip p d.1).liftMap (g d) H) ∧
      ∀ z ∈ H, Measurable fun d : M => (occupiedStrip p d.1).argument z := by
  let D := {d : Walls // d ∈ M}
  have hD : ∀ d : D, (d.1.1 ∈ G ∧ d.1.2 ∈ G) ∧ sectorShape K p d.1 ∧
      (occupiedStrip p d.1).occupied p d.1 ∧ (occupiedStrip p d.1).scaled ∧
      points (occupiedStrip p d.1).dom = sectorInterior p d.1 := fun d => hgoodM d.1 d.2
  let a : D → Passage := fun d => (wallLines p d.1).1
  let c : D → Passage := fun d => (wallLines p d.1).2
  let l : D → Lens := fun d => occupiedStrip p d.1
  have hshapeD : ∀ d : D, sectorShape K p d.1 := fun d => (hD d).2.1
  have hocc : ∀ d : D, (l d).occupied p d.1 := fun d => (hD d).2.2.1
  have hsc : ∀ d : D, (l d).scaled := fun d => (hD d).2.2.2.1
  have hpts : ∀ d : D, points (l d).dom = sectorInterior p d.1 := fun d => (hD d).2.2.2.2
  have hv : ∀ d : D, (l d).valid := fun d => (hocc d).1.1
  have hla : ∀ d : D, (a d).line := fun d => (hshapeD d).1
  have hlc : ∀ d : D, (c d).line := fun d => (hshapeD d).2.1
  have ha : ∀ d : D, N34_3.ProperLine (a d) := fun d =>
    ⟨(hla d).2.1, (hla d).2.2.1, (hla d).2.2.2.1, (hla d).2.2.2.2⟩
  have hc : ∀ d : D, N34_3.ProperLine (c d) := fun d =>
    ⟨(hlc d).2.1, (hlc d).2.2.1, (hlc d).2.2.2.1, (hlc d).2.2.2.2⟩
  have hdeck : ∀ w : ℂ, deck 0 w = w := fun w => by simp [deck]
  have ham : ∀ t, Measurable fun d : D => (a d).pos t := by
    intro t
    have : (fun d : D => (a d).pos t) = fun d : D => Λ t d.1.1 := by
      funext d
      rw [hΛG _ (hD d).1.1]
      exact hdeck _
    rw [this]
    exact (hΛ t).comp (measurable_fst.comp measurable_subtype_coe)
  have hcm : ∀ t, Measurable fun d : D => (c d).pos t := by
    intro t
    have : (fun d : D => (c d).pos t) = fun d : D => Λ t d.1.2 := by
      funext d
      rw [hΛG _ (hD d).1.2]
      exact hdeck _
    rw [this]
    exact (hΛ t).comp (measurable_snd.comp measurable_subtype_coe)
  have hcon : ∀ d : D, IsConnected ((a d).gapRegion (c d)) := fun d =>
    ((hshapeD d).2.2.2.2.2.1 hK).2
  have hinj : ∀ d : D, InjOn Complex.exp ((a d).gapRegion (c d)) := fun d => (hshapeD d).2.2.2.1
  have hdisj : ∀ d : D, Disjoint (range (a d).pos) (range (c d).pos) := fun d =>
    disjoint_iff_inter_eq_empty.2 ((hshapeD d).2.2.2.2.2.1 hK).1
  have hends : ∀ d : D, (l d).entry = pt (-1) ∧ (l d).exit = pt 1 := fun d =>
    N34_3.incident_ends (ha d) (hc d) (hdisj d) (hocc d).1
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_sectorChart a c ha hc ham hcm hcon hinj
    fun d => ⟨l d, hv d, hpts d, (hends d).1, (hends d).2, hsc d⟩
  have hg : ∀ d : D, EqOn (l d).liftMap (g d) H := fun d =>
    hgeq d (l d) (hv d) (hpts d) (hends d).1 (hends d).2 (hsc d)
  have haI : ∀ d : D, (a d).I = univ := fun d => (hla d).1
  have harg : ∀ d : D, (a d).arg = logSecants univ (a d).pos := by
    intro d
    change logSecants (a d).I (a d).pos = _
    rw [haI d]
  have hspec : ∀ d : D, liftedSecants univ (a d).pos (logSecants univ (a d).pos) ∧
      ∀ t : ℝ, ∀ᶠ s in atBot, logSecants univ (a d).pos s t = ((a d).pos t - (a d).pos s).arg :=
    fun d => N29_1.logSecants_spec ⟨(ha d).cont, (ha d).inj, (ha d).bot, (ha d).top⟩
  have hagr : ∀ z ∈ H, Measurable fun d : D => (l d).argument z :=
    measurable_lens_argument a c ha hc hdisj ham haI
      (fun d => by rw [harg d]; exact (hspec d).1)
      (fun d t => by rw [harg d]; exact (hspec d).2 t)
      l (fun d => (hocc d).1) (fun d => (hocc d).2.1) g hgm hg
  refine ⟨g, hgm, fun d => ⟨hv d, ?_, hg d⟩, hagr⟩
  have hmaps : MapsTo (l d).liftMap H (points (l d).dom) := (N34_3.lens_half (hv d)).1.mapsTo
  have hLi : InjOn (l d).liftMap H := (IGBlueprint.Lib.N34_5FinDsk.lift_conf (hv d)).2
  have hexp : InjOn Complex.exp (points (l d).dom) := by
    rw [hpts d]; exact (hshapeD d).2.2.2.1
  intro x hx y hy h
  have h1 : (l d).liftMap (-x⁻¹) = (l d).liftMap (-y⁻¹) :=
    hexp (hmaps (negH hx)) (hmaps (negH hy)) h
  exact negInj hx hy (hLi (negH hx) (negH hy) h1)

/-! ### The walls are independent of the chart field -/

private theorem measure_pair_of_given' {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) (E : Set (X × Y)) (hE : MeasurableSet E) :
    P ((fun ω => (F ω, G ω)) ⁻¹' E) = ∫⁻ x, K x (Prod.mk x ⁻¹' E) ∂P.map F := by
  obtain ⟨hF, hG, hK, hprob, hrect⟩ := h
  have hm := hK.measurable_mk
  let κ : Kernel X Y := ⟨fun x => if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0,
    Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm)
      measurable_const) hm measurable_const⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun x => by
    change (if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0) univ ≤ 1
    split_ifs with hx
    · exact hx
    · simp⟩⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hK.ae_eq_mk, hprob] with x hx hp
    change (if (hK.mk K) x univ ≤ 1 then (hK.mk K) x else 0) = K x
    rw [← hx, if_pos (le_of_eq hp.measure_univ)]
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (F ω, G ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hF.prodMk hG)).2 inferInstance
  have heq : (P.map fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
    refine Measure.ext_prod (fun {A} {B} hA hB => ?_)
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    change P {ω | F ω ∈ A ∧ G ω ∈ B} = _
    rw [hrect A B hA hB]
    have h1 : ∫⁻ x in A, κ x B ∂P.map F = ∫⁻ x in A, (hK.mk K) x B ∂P.map F := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae, hK.ae_eq_mk] with x h1 h2
      rw [h1, h2]
    rw [h1, Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (f := fun x => (hK.mk K) x B)
        ((Measure.measurable_coe hB).comp hm).aemeasurable hF.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF hK.ae_eq_mk] with ω hω
    rw [hω]
  rw [← Measure.map_apply_of_aemeasurable (hF.prodMk hG) hE, heq, Measure.compProd_apply hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

set_option maxHeartbeats 1000000 in
/-- What holds for every good choice of the walls and almost every disk field, on a measurable set, holds for the
walls of the field and its chart field. -/
theorem walls_field (K : ℝ) (hK : 8 ≤ K) (p : Seed) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (highChordKernel K p)) :
    ∃ M : Set Walls, MeasurableSet M ∧
      (∃ g : M → ℂ → ℂ, (∀ z, Measurable fun d => g d z) ∧
        (∀ d : M, (occupiedStrip p d.1).valid ∧ InjOn (lensMap (occupiedStrip p d.1)) H ∧
          EqOn (occupiedStrip p d.1).liftMap (g d) H) ∧
        ∀ z ∈ H, Measurable fun d : M => (occupiedStrip p d.1).argument z) ∧
      ∀ S : Set (Walls × HField), MeasurableSet S →
        (∀ d ∈ M, ∀ᵐ g ∂(criticalPair K).field K, (d, g) ∈ S) →
        ∀ᵐ x ∂wpField p.r, (sectorWalls p (sectorField p x), chartField K p x.rep) ∈ S := by
  obtain ⟨G, Λ, hGm, hΛ, hΛG, -, hmemx⟩ := exists_wallReader K p hK hp
  have hm : AEMeasurable (sectorWalls p ∘ sectorField p) (wpField p.r) := by
    obtain ⟨κ, hgiv, -⟩ := id hc2
    exact hgiv.1
  have hmem := ae_walls_mem p G hGm hm (hmemx.mono fun x hx => hx _ (Or.inr rfl))
  have hlift := ae_lift_sectorField K p hK hp h40
  have hshape := shape_walls K p hK hp hm (hlift.mono fun x ⟨_, _, _, _, h⟩ => h)
  obtain ⟨κ, hgiv, hκ⟩ := hc2
  let P := wpField p.r
  have hPp : IsProbabilityMeasure P := (N21_2.wpField_isWP p hp.2.2.1).1
  let F : WPField p.r → Walls := sectorWalls p ∘ sectorField p
  let Gf : WPField p.r → PlaneField := sectorField p
  have hF : AEMeasurable F P := hgiv.1
  have hGf : AEMeasurable Gf P := hgiv.2.1
  let ν := P.map F
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  let Good : Walls → Prop := fun d =>
    (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧ highChordKernel K p d (κ d) ∧ IsProbabilityMeasure (κ d)
  have hgoodae : ∀ᵐ d ∂ν, Good d := by
    filter_upwards [hmem, hshape, hκ, hgiv.2.2.2.1] with d h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  let N := toMeasurable ν {d | ¬ Good d}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by
    change ν (toMeasurable ν {d | ¬ Good d}) = 0
    rw [measure_toMeasurable]
    exact ae_iff.1 hgoodae
  have hD : ∀ d ∈ Nᶜ, Good d := fun d hd => by
    by_contra h
    exact hd (subset_toMeasurable _ _ h)
  have hgoodM : ∀ d ∈ Nᶜ, (d.1 ∈ G ∧ d.2 ∈ G) ∧ sectorShape K p d ∧
      (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled ∧
      points (occupiedStrip p d).dom = sectorInterior p d := fun d hd => by
    have h := hD d hd
    exact ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1⟩
  refine ⟨Nᶜ, hNm.compl, exists_lensData K hK p G Λ hΛ (fun a ha => (hΛG a ha).2) Nᶜ hgoodM, fun S hS hfix => ?_⟩
  change ∀ᵐ x ∂P, (F x, chartField K p x.rep) ∈ S
  obtain ⟨-, -, -, hGt⟩ := exists_measurable_chartDisk K hK p G Λ hΛ (fun a ha => (hΛG a ha).2) Nᶜ hNm.compl hgoodM
  let D := {d : Walls // d ∈ Nᶜ}
  let Gt : D → PlaneField → HField := fun d h => sectorDisk K p d.1 h
  let F0 := hF.mk F
  let G0 := hGf.mk Gf
  have hF0m : Measurable F0 := hF.measurable_mk
  have hG0m : Measurable G0 := hGf.measurable_mk
  have hae : ∀ᵐ x ∂P, F x = F0 x ∧ Gf x = G0 x ∧ F x ∈ Nᶜ := by
    have h1 : ∀ᵐ d ∂ν, d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [hF.ae_eq_mk, hGf.ae_eq_mk, ae_of_ae_map hF h1] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  obtain ⟨x0, hx0⟩ := hae.exists
  let d0 : D := ⟨F x0, hx0.2.2⟩
  let r : Walls → D := fun d => if h : d ∈ Nᶜ then ⟨d, h⟩ else d0
  have hrm : Measurable r :=
    Measurable.dite (s := Nᶜ) (f := fun d : (Nᶜ : Set Walls) => (⟨d.1, d.2⟩ : D)) (g := fun _ => d0)
      measurable_id measurable_const hNm.compl
  have hr : ∀ d (h : d ∈ Nᶜ), r d = ⟨d, h⟩ := fun d h => dif_pos h
  let gx : WPField p.r → HField := fun x => sectorDisk K p (r (F0 x)).1 (G0 x)
  have hin : Measurable (fun x => (r (F0 x), G0 x)) := (hrm.comp hF0m).prodMk hG0m
  have hgx : Measurable gx :=
    Measurable.comp (g := fun q : (Nᶜ : Set Walls) × PlaneField => sectorDisk K p q.1.1 q.2)
      (f := fun x => (r (F0 x), G0 x)) hGt hin
  have hvals : ∀ x, F x = F0 x → Gf x = G0 x → ∀ h : F x ∈ Nᶜ, gx x = Gt ⟨F x, h⟩ (Gf x) := by
    intro x h1 h2 h
    change sectorDisk K p (r (F0 x)).1 (G0 x) = sectorDisk K p (F x) (Gf x)
    rw [← h1, ← h2, hr _ h]
  let μ := (criticalPair K).field K
  have hmap : ∀ d : D, ∀ C : Set HField, MeasurableSet C → κ d.1 (Gt d ⁻¹' C) = μ C := by
    intro d C hC
    have hk := (hD d.1 d.2).2.2.1.2.2.2.1
    have hGd : AEMeasurable (Gt d) (κ d.1) :=
      (hGt.comp measurable_prodMk_left).aemeasurable
    have hlaw : (κ d.1).map (Gt d) = μ := by
      have h1 : (κ d.1).map (Gt d) = (paired K (criticalPair K)).map Prod.snd := by
        unfold Gt sectorDisk
        rw [← hk.2]
        exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hk.1).symm
      rw [h1]
      exact N37_3.paired_snd (by linarith) (N3_2.ordered_adj _ _)
    rw [← hlaw, Measure.map_apply_of_aemeasurable hGd hC]
  have hμp : IsProbabilityMeasure μ := by
    have h := hmap d0 univ MeasurableSet.univ
    have h1 : IsProbabilityMeasure (κ d0.1) := (hD _ d0.2).2.2.2
    exact ⟨by rw [← h, preimage_univ]; exact h1.measure_univ⟩
  have hjoint : P.map (fun x => (F0 x, gx x)) = ν.prod μ := by
    refine (Measure.prod_eq fun A C hA hC => ?_).symm
    rw [Measure.map_apply (hF0m.prodMk hgx) (hA.prod hC)]
    have hval : MeasurableEmbedding (Subtype.val : D → Walls) :=
      MeasurableEmbedding.subtype_coe hNm.compl
    set E : Set (Walls × PlaneField) :=
      Prod.map (Subtype.val : D → Walls) id '' {q : D × PlaneField | q.1.1 ∈ A ∧ Gt q.1 q.2 ∈ C}
      with hE
    have hEm : MeasurableSet E :=
      (hval.prodMap MeasurableEmbedding.id).measurableSet_image.2
        (((measurable_subtype_coe.comp measurable_fst) hA).inter (hGt hC))
    have h1 : P ((fun x => (F0 x, gx x)) ⁻¹' A ×ˢ C) = P ((fun x => (F x, Gf x)) ⁻¹' E) := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      obtain ⟨h1, h2, h3⟩ := hx
      have e1 := hvals x h1 h2 h3
      refine propext ?_
      change (F0 x ∈ A ∧ gx x ∈ C) ↔ (F x, Gf x) ∈ E
      rw [← h1, e1]
      constructor
      · rintro ⟨hA', hC'⟩
        exact ⟨(⟨F x, h3⟩, Gf x), ⟨hA', hC'⟩, rfl⟩
      · rintro ⟨⟨d, h⟩, ⟨hA', hC'⟩, he⟩
        obtain ⟨he1, he2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
        have ed : d = ⟨F x, h3⟩ := Subtype.ext he1
        subst ed
        have eh : h = Gf x := he2
        subst eh
        exact ⟨hA', hC'⟩
    have hsec : ∀ᵐ d ∂ν, κ d (Prod.mk d ⁻¹' E) = A.indicator (fun _ => μ C) d := by
      have h2 : ∀ᵐ d ∂ν, d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
      filter_upwards [h2] with d hd
      by_cases hdA : d ∈ A
      · have : Prod.mk d ⁻¹' E = Gt ⟨d, hd⟩ ⁻¹' C := by
          ext h
          constructor
          · rintro ⟨⟨d', h'⟩, ⟨-, hC'⟩, he⟩
            obtain ⟨he1, he2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
            have ed : d' = ⟨d, hd⟩ := Subtype.ext he1
            subst ed
            have eh : h' = h := he2
            subst eh
            exact hC'
          · intro hC'
            exact ⟨(⟨d, hd⟩, h), ⟨hdA, hC'⟩, rfl⟩
        rw [this, hmap ⟨d, hd⟩ C hC, indicator_of_mem hdA]
      · have : Prod.mk d ⁻¹' E = ∅ := by
          refine eq_empty_of_forall_notMem fun h => ?_
          rintro ⟨⟨d', h'⟩, ⟨hA', -⟩, he⟩
          obtain ⟨he1, -⟩ := Prod.mk.injEq _ _ _ _ ▸ he
          have e : d'.1 = d := he1
          exact hdA (e ▸ hA')
        rw [this, measure_empty, indicator_of_notMem hdA]
    rw [h1, measure_pair_of_given' P hgiv E hEm, show P.map F = ν from rfl, lintegral_congr_ae hsec,
      lintegral_indicator_const hA, mul_comm]
  have hprod : ∀ᵐ q ∂ν.prod μ, q ∈ S := by
    have h2 : ∀ᵐ d ∂ν, d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
    refine (Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ S) hS).2 ?_
    filter_upwards [h2] with d hd using hfix d hd
  rw [← hjoint] at hprod
  have h3 := ae_of_ae_map (hF0m.prodMk hgx).aemeasurable hprod
  filter_upwards [h3, hae, ae_field_sectorField K p hK hp h40] with x h4 hx hfield
  obtain ⟨h1, h2, h5⟩ := hx
  have e : gx x = chartField K p x.rep := by
    rw [hvals x h1 h2 h5]
    change sectorDisk K p (sectorWalls p (sectorField p x)) (sectorField p x) = _
    unfold sectorDisk chartField stripLens
    rw [hfield]
  rw [← h1, e] at h4
  exact h4

/-! ### The measurable set on which the plane code lies on the image of the chart code -/

private theorem isOpen_halfPlane : IsOpen H := openH

private theorem I_mem_H : Complex.I ∈ H := by
  change 0 < Complex.I.im
  simp

/-- A measurable family of univalent maps of `H` has a measurable inverse point over `u`. -/
private theorem exists_measurable_preimage {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℂ → ℂ)
    (hf : ∀ ω, DifferentiableOn ℂ (f ω) H) (hi : ∀ ω, InjOn (f ω) H)
    (hgm : ∀ z, Measurable fun ω => g ω z) (hg : ∀ ω, EqOn (f ω) (g ω) H) (u : ℂ) :
    ∃ w : Ω → ℂ, Measurable w ∧ (∀ ω, w ω ∈ H) ∧ ∀ ω, ∀ w0 ∈ H, f ω w0 = u → w ω = w0 := by
  classical
  have : Nonempty H := ⟨⟨Complex.I, I_mem_H⟩⟩
  let q : ℕ → H := TopologicalSpace.denseSeq H
  let good : ℕ → Ω → ℕ → Prop := fun n ω j => ‖g ω (q j) - u‖ < 1 / ((n : ℝ) + 1)
  let pr : ℕ → Ω → ℕ → Prop := fun n ω j => good n ω j ∨ ∀ i, ¬ good n ω i
  have hex : ∀ n ω, ∃ j, pr n ω j := by
    intro n ω
    by_cases h : ∃ j, good n ω j
    · exact h.imp fun j hj => Or.inl hj
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hgood : ∀ n j, MeasurableSet {ω | good n ω j} := fun n j =>
    measurableSet_lt ((hgm _).sub_const u).norm measurable_const
  have hk : ∀ n, Measurable fun ω => Nat.find (hex n ω) := by
    intro n
    refine measurable_find (hex n) fun j => ?_
    have : {ω | pr n ω j} = {ω | good n ω j} ∪ ⋂ i, {ω | good n ω i}ᶜ := by
      ext ω
      simp [pr]
    rw [this]
    exact (hgood n j).union (MeasurableSet.iInter fun i => (hgood n i).compl)
  let y : ℕ → Ω → ℂ := fun n ω => (q (Nat.find (hex n ω)) : ℂ)
  have hy : ∀ n, Measurable (y n) := fun n =>
    (measurable_from_nat (f := fun j => (q j : ℂ))).comp (hk n)
  let w : Ω → ℂ := fun ω => limUnder atTop (fun n => y n ω)
  have hw : Measurable w :=
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hy n).stronglyMeasurable).measurable
  refine ⟨fun ω => if w ω ∈ H then w ω else Complex.I,
    Measurable.ite (isOpen_halfPlane.measurableSet.preimage hw) hw measurable_const, ?_, ?_⟩
  · intro ω
    dsimp only
    split_ifs with h
    · exact h
    · exact I_mem_H
  intro ω w0 hw0 hu
  have hlim : Tendsto (fun n => y n ω) atTop (𝓝 w0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr, hrH⟩ := Metric.isOpen_iff.1 isOpen_halfPlane w0 hw0
    have hsub : ball w0 (min r ε) ⊆ H := (ball_subset_ball (min_le_left _ _)).trans hrH
    have hopen : IsOpen (f ω '' ball w0 (min r ε)) := by
      have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
      rcases ((hf ω).analyticOnNhd isOpen_halfPlane).is_constant_or_isOpen hpre with ⟨c, hc⟩ | h
      · have h2 : (2 * Complex.I) ∈ H := by
          change 0 < (2 * Complex.I).im
          simp
        have := hi ω I_mem_H h2 ((hc _ I_mem_H).trans (hc _ h2).symm)
        exact absurd (congrArg Complex.im this) (by norm_num)
      · exact h _ hsub isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen u
      ⟨w0, mem_ball_self (lt_min hr hε), hu⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hex' : ∃ j, good n ω j := by
      have ho : IsOpen {x : H | ‖f ω x - u‖ < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (((hf ω).continuousOn.restrict).sub continuous_const).norm continuous_const
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_mem_open ho
        ⟨⟨w0, hw0⟩, by
          change ‖f ω w0 - u‖ < _
          rw [hu, sub_self, norm_zero]
          exact hpos⟩
      refine ⟨j, ?_⟩
      change ‖g ω (q j) - u‖ < _
      rw [← hg ω (q j).2]
      exact hj
    have hspec : good n ω (Nat.find (hex n ω)) := by
      rcases Nat.find_spec (hex n ω) with h | h
      · exact h
      · obtain ⟨j, hj⟩ := hex'
        exact absurd hj (h j)
    have hyH : y n ω ∈ H := (q (Nat.find (hex n ω))).2
    have hmem : f ω (y n ω) ∈ ball u δ := by
      rw [Metric.mem_ball, dist_eq_norm, hg ω hyH]
      exact (lt_of_lt_of_le hspec hle).trans hN
    obtain ⟨b, hb, hbe⟩ := hball hmem
    have : b = y n ω := hi ω (hsub hb) hyH hbe
    exact this ▸ lt_of_lt_of_le (mem_ball.1 hb) (min_le_right _ _)
  have hwe : w ω = w0 := hlim.limUnder_eq
  dsimp only
  rw [hwe, if_pos hw0]

/-- A measurable family of continuous functions on `H`, read at a measurable point of `H`. -/
private theorem meas_eval {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (f : Ω → ℂ → E) (hf : ∀ ω, ContinuousOn (f ω) H) (hm : ∀ z ∈ H, Measurable fun ω => f ω z)
    (q : Ω → ℂ) (hq : Measurable q) (hqH : ∀ ω, q ω ∈ H) : Measurable fun ω => f ω (q ω) := by
  have h := (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (z : H) (ω : Ω) => f ω z.1) (fun ω => (hf ω).restrict)
    (fun z => (hm z.1 z.2).stronglyMeasurable)).measurable
  exact h.comp ((hq.subtype_mk (h := hqH)).prodMk measurable_id)

private theorem affH_mem {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) : affH z w ∈ H := by
  have h1 : 0 < z.im := hz
  have h2 : 0 < w.im := hw
  show 0 < ((z.im : ℂ) * w + (z.re : ℂ)).im
  simpa using mul_pos h1 h2

set_option maxHeartbeats 1000000 in
/-- For each pair of windows, turn and side there is a measurable set of walls and disk fields, of full measure for
each good choice of the walls, on which the plane code from `e^u` lies on the image of the chart code. -/
theorem moves_set (K : ℝ) (hK : 8 ≤ K) (p : Seed) (u : ℂ) (W U : Window × Window)
    (hU : Pair H U ∧ Complex.I ∈ points U.1) (hW : Pair univ W) (hexp : Complex.exp u ∈ points W.1)
    (n : ℤ) (s : Side) (M : Set Walls) (hM : MeasurableSet M) (gL : M → ℂ → ℂ)
    (hgm : ∀ z, Measurable fun d => gL d z)
    (hg : ∀ d : M, (occupiedStrip p d.1).valid ∧ InjOn (lensMap (occupiedStrip p d.1)) H ∧
      EqOn (occupiedStrip p d.1).liftMap (gL d) H)
    (hagr : ∀ z ∈ H, Measurable fun d : M => (occupiedStrip p d.1).argument z) :
    ∃ S : Set (Walls × HField), MeasurableSet S ∧ (∀ d ∈ M, ∀ᵐ g ∂(criticalPair K).field K, (d, g) ∈ S) ∧
      ∀ d ∈ M, ∀ g, (d, g) ∈ S → ∀ z ∈ H, lensMap (occupiedStrip p d) z = Complex.exp u →
        closure (points W.2) ⊆ (lensMap (occupiedStrip p d) ∘ affH z) '' points U.1 →
        (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) W.1 W.2
          (pullAdd W.2 (Function.invFunOn (lensMap (occupiedStrip p d)) H)
            (fun v => chi (dual K) * (lensArg (occupiedStrip p d)
              (Function.invFunOn (lensMap (occupiedStrip p d)) H v) + n * (2 * π))) (-g))).trace ⊆
          atInfinity (lensMap (occupiedStrip p d)) '' (chartCode K s z U.1 U.2 g).trace ∧
        (chartCode K s z U.1 U.2 g).trace ⊆ pt '' H := by
  classical
  have hk := (N43_3Fin.dual_flowing hK).1
  have hF : ∃ F, PlaneVersion (.flow (dual K) 0 0) F := N43_1Fin.version_of N43_2Fin.frozen28_3 hk
  have hp := N26_1Fin.flow_good (dual K) hk
  let l : M → Lens := fun d => occupiedStrip p d.1
  let F : M → ℂ → ℂ := fun d => lensMap (l d)
  let gF : M → ℂ → ℂ := fun d z => Complex.exp (gL d (-z⁻¹))
  have hFd : ∀ d, DifferentiableOn ℂ (F d) H := fun d => lensMap_diff (hg d).1
  have hEq : ∀ d, EqOn (F d) (gF d) H := fun d z hz =>
    congrArg Complex.exp ((hg d).2.2 (negH hz))
  have hgFm : ∀ z, Measurable fun d => gF d z := fun z => (hgm _).cexp
  choose wp hwm hwH hwu using fun v : ℂ =>
    exists_measurable_preimage F gF hFd (fun d => (hg d).2.1) hgFm hEq v
  let zd : M → ℂ := fun d => wp (Complex.exp u) d
  have hzdm : Measurable zd := hwm _
  have hzd : ∀ d, zd d ∈ H := fun d => hwH _ d
  have haffH : ∀ d, MapsTo (affH (zd d)) H H := fun d w hw => affH_mem (hzd d) hw
  have haffd : ∀ d, Differentiable ℂ (affH (zd d)) := fun d =>
    ((differentiable_const _).mul differentiable_id).add (differentiable_const _)
  have haffi : ∀ d, InjOn (affH (zd d)) H := fun d a _ b _ h => by
    have hne : ((zd d).im : ℂ) ≠ 0 := by
      have : 0 < (zd d).im := hzd d
      exact_mod_cast this.ne'
    exact mul_left_cancel₀ hne (add_right_cancel h)
  have haffm : ∀ {Ω : Type} [MeasurableSpace Ω] (e : Ω → M) (w : Ω → ℂ), Measurable e → Measurable w →
      Measurable fun x => affH (zd (e x)) (w x) := by
    intro Ω _ e w he hw
    exact ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp (hzdm.comp he))).mul hw).add
      (Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hzdm.comp he)))
  have hU1 : points U.1 ⊆ H := (subset_closure.trans hU.1.ins.2).trans (subset_closure.trans hU.1.sub)
  have hU2 : points U.2 ⊆ H := subset_closure.trans hU.1.sub
  let C : M → Prop := fun d => closure (points W.2) ⊆ (F d ∘ affH (zd d)) '' points U.1
  have hCm : MeasurableSet {d | C d} := by
    have h := IGBlueprint.Lib.N29_1.measurableSet_image_subset_chartImage (K := closure (points W.2)) hW.cpt
      (V := U.1) (f := fun _ : M => id) (g := fun d => F d ∘ affH (zd d)) (fun _ => continuousOn_id)
      (fun _ _ => measurable_const) (fun d => (hFd d).comp (haffd d).differentiableOn ((haffH d).mono_left hU1))
      (fun d => ((hg d).2.1.comp (haffi d) (haffH d)).mono hU1) (fun v hv => by
        refine meas_eval F (fun d => (hFd d).continuousOn) (fun z hz => ?_) (fun d => affH (zd d) v)
          (haffm id (fun _ => v) measurable_id measurable_const) (fun d => haffH d (hU1 hv))
        have : (fun d => F d z) = fun d => gF d z := funext fun d => hEq d hz
        rw [this]
        exact hgFm z)
    simpa only [image_id] using h
  let D2 := {d : M // C d}
  let G : D2 → ℂ → ℂ := fun e => Function.invFunOn (F e.1) H
  let gA : D2 → ℂ → ℝ := fun e v => chi (dual K) * (lensArg (l e.1) (G e v) + n * (2 * π))
  have Cf : ∀ e : D2, Conf hWin (planeWindow (l e.1)) (F e.1) (G e)
      (fun v => lensArg (l e.1) v + n * (2 * π)) := fun e => conf_lens (hg e.1).1 (hg e.1).2.1 n
  have hVimg : ∀ e : D2, points W.2 ⊆ F e.1 '' H := by
    intro e v hv
    obtain ⟨a, ha, hav⟩ := e.2 (subset_closure hv)
    exact ⟨_, haffH e.1 (hU1 ha), hav⟩
  have hVle : ∀ e : D2, points W.2 ⊆ points (planeWindow (l e.1)) := fun e => by
    rw [planeWindow_points (hg e.1).1 (hg e.1).2.1]
    exact hVimg e
  have hGw : ∀ e : D2, ∀ v ∈ points W.2, wp v e.1 = G e v := fun e v hv =>
    hwu v e.1 (G e v) (Function.invFunOn_mem (hVimg e hv)) (Function.invFunOn_eq (hVimg e hv))
  have hGm : ∀ v ∈ points W.2, Measurable fun e : D2 => G e v := by
    intro v hv
    have : (fun e : D2 => G e v) = fun e => wp v e.1 := funext fun e => (hGw e v hv).symm
    rw [this]
    exact (hwm v).comp measurable_subtype_coe
  have hgAm : ∀ v ∈ points W.2, Measurable fun e : D2 => gA e v := by
    intro v hv
    have hGH : ∀ e : D2, G e v ∈ H := fun e => Function.invFunOn_mem (hVimg e hv)
    let q : D2 → ℂ := fun e => -(G e v)⁻¹
    have hqm : Measurable q := (hGm v hv).inv.neg
    have hqH : ∀ e, q e ∈ H := fun e => negH (hGH e)
    have h1 : Measurable fun e : D2 => gL e.1 (q e) := by
      refine meas_eval (fun e : D2 => gL e.1) (fun e => ?_) (fun z _ => ?_) q hqm hqH
      · exact (IGBlueprint.Lib.N34_5FinDsk.lift_conf (hg e.1).1).1.continuousOn.congr (hg e.1).2.2.symm
      · exact (hgm z).comp measurable_subtype_coe
    have h2 : Measurable fun e : D2 => (l e.1).argument (q e) := by
      refine meas_eval (fun e : D2 => (l e.1).argument) (fun e => ?_) (fun z hz => ?_) q hqm hqH
      · exact (IGBlueprint.Lib.N34_5FinDsk.arg_lens (hg e.1).1).1
      · exact (hagr z hz).comp measurable_subtype_coe
    have e1 : (fun e : D2 => gA e v) = fun e => chi (dual K) *
        ((gL e.1 (q e)).im + (l e.1).argument (q e) - 2 * (G e v).arg + n * (2 * π)) := by
      funext e
      show chi (dual K) * (((l e.1).liftMap (q e)).im + (l e.1).argument (q e) - 2 * (G e v).arg
        + n * (2 * π)) = _
      rw [(hg e.1).2.2 (hqH e)]
    rw [e1]
    exact ((((Complex.measurable_im.comp h1).add h2).sub
      ((Complex.measurable_arg.comp (hGm v hv)).const_mul 2)).add_const _).const_mul _
  have hpull : Measurable fun x : Fld hWin × D2 => pullAdd W.2 (G x.2) (gA x.2) x.1 :=
    IGBlueprint.Lib.N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := W.2) G gA
      (fun e => (Cf e).gd.mono (hVle e)) (fun e => (Cf e).inv.2.injOn.mono (hVle e))
      (fun e => (Cf e).gmaps.mono_left (hVle e)) hGm
      (fun e => (continuousOn_const.mul
        ((Cf e).acont.comp (Cf e).gd.continuousOn (Cf e).gmaps)).mono (hVle e)) hgAm
  have haffpull : Measurable fun x : Fld hWin × D2 => pullAdd hWin (affH (zd x.2.1)) (fun _ => 0) x.1 :=
    IGBlueprint.Lib.N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
      (fun e : D2 => affH (zd e.1)) (fun _ _ => 0)
      (fun e => (haffd e.1).differentiableOn) (fun e => haffi e.1) (fun e => haffH e.1)
      (fun v _ => haffm (fun e : D2 => e.1) (fun _ => v) measurable_subtype_coe measurable_const)
      (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  let A : D2 × HField → Curve := fun x => codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K))
    W.1 W.2 (pullAdd W.2 (G x.1) (gA x.1) (-x.2))
  let B : D2 × HField → Curve := fun x => codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K))
    U.1 U.2 (restrictField U.2 (pullAdd hWin (affH (zd x.1.1)) (fun _ => 0) (-x.2)))
  have hneg : Measurable fun x : D2 × HField => ((-x.2 : HField), x.1) :=
    (IGBlueprint.Lib.N7_1F.measurable_neg_fld.comp measurable_snd).prodMk measurable_fst
  have hXA : Measurable fun x : D2 × HField => pullAdd W.2 (G x.1) (gA x.1) (-x.2 : HField) :=
    Measurable.comp (g := fun y : Fld hWin × D2 => pullAdd W.2 (G y.2) (gA y.2) y.1)
      (f := fun x : D2 × HField => ((-x.2 : HField), x.1)) hpull hneg
  have hXB : Measurable fun x : D2 × HField =>
      restrictField U.2 (pullAdd hWin (affH (zd x.1.1)) (fun _ => 0) (-x.2 : HField)) :=
    Measurable.comp (g := restrictField (U := hWin) U.2)
      (f := fun x : D2 × HField => pullAdd hWin (affH (zd x.1.1)) (fun _ => 0) (-x.2 : HField))
      (IGBlueprint.Lib.N2_3R.measurable_restrictField (U := hWin) (V := U.2) hU2)
      (Measurable.comp (g := fun y : Fld hWin × D2 => pullAdd hWin (affH (zd y.2.1)) (fun _ => 0) y.1)
        (f := fun x : D2 × HField => ((-x.2 : HField), x.1)) haffpull hneg)
  have hAm : Measurable A :=
    Measurable.comp (g := codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) W.1 W.2)
      (f := fun x : D2 × HField => pullAdd W.2 (G x.1) (gA x.1) (-x.2 : HField))
      (measurable_codeO hp hF hexp hW.ins (s.θ * chi (dual K))) hXA
  have hBm : Measurable B :=
    Measurable.comp (g := codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) U.1 U.2)
      (f := fun x : D2 × HField =>
        restrictField U.2 (pullAdd hWin (affH (zd x.1.1)) (fun _ => 0) (-x.2 : HField)))
      (measurable_codeO hp hF hU.2 hU.1.ins (s.θ * chi (dual K))) hXB
  let K2 : Set Sph := pt '' closure (points U.2)
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hK2 : IsClosed K2 := (hU.1.cpt.image hptc).isClosed
  let Q : D2 × HField → ℂ → ℂ := fun x w =>
    if affH (zd x.1.1) w ∈ H then -(affH (zd x.1.1) w)⁻¹ else Complex.I
  let Ψ : D2 × HField → ℂ → ℂ := fun x w => Complex.exp (gL x.1.1 (Q x w))
  let β : D2 × HField → ℝ → ℂ := fun x t => value ((B x).run t)
  have hΨ : ∀ x, ∀ w ∈ H, Ψ x w = F x.1.1 (affH (zd x.1.1) w) := by
    intro x w hw
    have h1 := haffH x.1.1 hw
    show Complex.exp (gL x.1.1 (Q x w)) = F x.1.1 (affH (zd x.1.1) w)
    have e : Q x w = -(affH (zd x.1.1) w)⁻¹ := if_pos h1
    rw [e]
    exact (hEq x.1.1 h1).symm
  let τ : ℕ → unitInterval := TopologicalSpace.denseSeq unitInterval
  let T : Set (D2 × HField) := {x | (B x).trace ⊆ K2 ∧ ∀ i m : ℕ, (A x).run (τ i) ≠ OnePoint.infty ∧
    ∃ j : ℕ, ‖value ((A x).run (τ i)) - Ψ x (β x (τ j))‖ < 1 / ((m : ℝ) + 1)}
  have hβm : ∀ j : ℕ, Measurable fun x => β x (τ j) := fun j =>
    measurable_value.comp ((IGBlueprint.Lib.N1_1.measurable_run _).comp hBm)
  have hΨm : ∀ j : ℕ, Measurable fun x => Ψ x (β x (τ j)) := by
    intro j
    have h1 : Measurable fun x : D2 × HField => affH (zd x.1.1) (β x (τ j)) :=
      haffm (fun x : D2 × HField => x.1.1) _ (measurable_subtype_coe.comp measurable_fst) (hβm j)
    have hQm : Measurable fun x => Q x (β x (τ j)) :=
      Measurable.ite (isOpen_halfPlane.measurableSet.preimage h1) h1.inv.neg measurable_const
    have hQH : ∀ x, Q x (β x (τ j)) ∈ H := by
      intro x
      show (if _ then _ else _) ∈ H
      split_ifs with h
      · exact negH h
      · exact I_mem_H
    refine (meas_eval (fun x : D2 × HField => gL x.1.1) (fun x => ?_) (fun z _ => ?_) _ hQm hQH).cexp
    · exact (IGBlueprint.Lib.N34_5FinDsk.lift_conf (hg x.1.1).1).1.continuousOn.congr (hg x.1.1).2.2.symm
    · exact (hgm z).comp (measurable_subtype_coe.comp measurable_fst)
  have hTm : MeasurableSet T := by
    refine MeasurableSet.inter ((IGBlueprint.Lib.N42_2.measurableSet_trace_closed hK2).preimage hBm) ?_
    have e : {x : D2 × HField | ∀ i m : ℕ, (A x).run (τ i) ≠ OnePoint.infty ∧
        ∃ j : ℕ, ‖value ((A x).run (τ i)) - Ψ x (β x (τ j))‖ < 1 / ((m : ℝ) + 1)} =
        ⋂ i : ℕ, ⋂ m : ℕ, ({x | (A x).run (τ i) = OnePoint.infty}ᶜ ∩
          ⋃ j : ℕ, {x | ‖value ((A x).run (τ i)) - Ψ x (β x (τ j))‖ < 1 / ((m : ℝ) + 1)}) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, mem_compl_iff, mem_iUnion, ne_eq]
    change MeasurableSet {x : D2 × HField | ∀ i m : ℕ, (A x).run (τ i) ≠ OnePoint.infty ∧
        ∃ j : ℕ, ‖value ((A x).run (τ i)) - Ψ x (β x (τ j))‖ < 1 / ((m : ℝ) + 1)}
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m => ?_
    have hrun : Measurable fun x => (A x).run (τ i) := (IGBlueprint.Lib.N1_1.measurable_run _).comp hAm
    refine ((measurableSet_singleton _).preimage hrun).compl.inter (MeasurableSet.iUnion fun j => ?_)
    exact measurableSet_lt ((measurable_value.comp hrun).sub (hΨm j)).norm measurable_const
  -- the set
  let ι : D2 × HField → Walls × HField := Prod.map (fun e : D2 => e.1.1) id
  have hι : MeasurableEmbedding ι :=
    ((MeasurableEmbedding.subtype_coe hM).comp (MeasurableEmbedding.subtype_coe hCm)).prodMap
      MeasurableEmbedding.id
  have hmem : ∀ e : D2, ∀ g, (e.1.1, g) ∈ (ι '' Tᶜ)ᶜ ↔ (e, g) ∈ T := by
    intro e g
    constructor
    · intro h
      by_contra hn
      exact h ⟨(e, g), hn, rfl⟩
    · rintro h ⟨⟨e', g'⟩, hn, he⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      have ee : e' = e := Subtype.ext (Subtype.ext h1)
      have eg : g' = g := h2
      rw [ee, eg] at hn
      exact hn h
  -- the facts shared by both directions
  have hvc : ∀ w : ℂ, ContinuousAt value (pt w) := fun w =>
    (OnePoint.continuousAt_coe (f := value) (x := w)).2 continuousAt_id
  have hβc : ∀ x, (B x).trace ⊆ K2 → ContinuousOn (β x) unitInterval := by
    intro x hx t ht
    have hr : (B x).run t ∈ K2 := hx ⟨t, ht, rfl⟩
    obtain ⟨w, -, hw⟩ := hr
    have h1 : ContinuousAt value ((B x).run t) := hw ▸ hvc w
    exact h1.comp_continuousWithinAt (IGBlueprint.Lib.N1_2.continuousOn_run (B x) t ht)
  have hβQ : ∀ x, (B x).trace ⊆ K2 → ∀ t ∈ unitInterval,
      pt (β x t) = (B x).run t ∧ β x t ∈ closure (points U.2) := by
    intro x hx t ht
    obtain ⟨w, hw, he⟩ := hx ⟨t, ht, rfl⟩
    have e : β x t = w := by
      show value ((B x).run t) = w
      rw [← he]
      rfl
    rw [e]
    exact ⟨he, hw⟩
  have hchart : ∀ (e : D2) (g : HField), (chartCode K s (zd e.1) U.1 U.2 g).trace =
      atInfinity (affH (zd e.1)) '' (B (e, g)).trace := by
    intro e g
    have ha : 0 < (zd e.1).im := hzd e.1
    have hne : ((zd e.1).im : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have cf : Continuous (atInfinity (affH (zd e.1))) := atInfinity_cont
      (G := fun v => (v - ((zd e.1).re : ℂ)) / ((zd e.1).im : ℂ))
      ((continuous_const.mul continuous_id).add continuous_const)
      ((continuous_id.sub continuous_const).div_const _)
      (fun v => by
        show (((zd e.1).im : ℂ) * v + ((zd e.1).re : ℂ) - ((zd e.1).re : ℂ)) / ((zd e.1).im : ℂ) = v
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hne])
      (fun v => by
        show ((zd e.1).im : ℂ) * ((v - ((zd e.1).re : ℂ)) / ((zd e.1).im : ℂ)) + ((zd e.1).re : ℂ) = v
        rw [mul_div_cancel₀ _ hne, sub_add_cancel])
    exact IGBlueprint.Lib.N7_1C.trace_map _ cf
  have hKH : closure (points U.2) ⊆ H := hU.1.sub
  refine ⟨(ι '' Tᶜ)ᶜ, (hι.measurableSet_image.2 hTm.compl).compl, fun d hd => ?_, fun d hd g hS z hz hzu hCz => ?_⟩
  · by_cases hC : C ⟨d, hd⟩
    swap
    · refine Eventually.of_forall fun g => ?_
      rintro ⟨⟨e, g'⟩, -, he⟩
      have h1 : e.1.1 = d := (Prod.ext_iff.1 he).1
      have e1 : e.1 = ⟨d, hd⟩ := Subtype.ext h1
      exact hC (e1 ▸ e.2)
    let e : D2 := ⟨⟨d, hd⟩, hC⟩
    have hzu : F e.1 (zd e.1) = Complex.exp u := by
      have h1 : Complex.exp u ∈ points W.2 := hW.ins.2 (subset_closure hexp)
      obtain ⟨z0, hz0, h0⟩ := hVimg e h1
      have : wp (Complex.exp u) e.1 = z0 := hwu _ e.1 z0 hz0 h0
      show F e.1 (wp (Complex.exp u) e.1) = _
      rw [this]
      exact h0
    have hWF : Pair (F e.1 '' H) W := ⟨hW.c1, hW.c2, hW.ins, hW.cpt, by
      intro v hv
      obtain ⟨a, ha, hav⟩ := e.2 hv
      exact ⟨_, haffH e.1 (hU1 ha), hav⟩⟩
    filter_upwards [fixed_moves K hK (hg e.1).1 (hg e.1).2.1 u n s W U hU hWF hexp (zd e.1) (hzd e.1) hzu e.2]
      with g ⟨h1, h2⟩
    refine (hmem e g).2 ⟨h2, fun i m => ?_⟩
    have hA : (A (e, g)).run (τ i) ∈ atInfinity (F e.1) '' (chartCode K s (zd e.1) U.1 U.2 g).trace :=
      h1 ⟨_, (τ i).2, rfl⟩
    rw [hchart e g] at hA
    obtain ⟨_, ⟨b, hb, rfl⟩, hbA⟩ := hA
    obtain ⟨t, ht, hrun⟩ := hb
    obtain ⟨hpt, hcl⟩ := hβQ (e, g) h2 t ht
    have hbA' : (A (e, g)).run (τ i) = pt (Ψ (e, g) (β (e, g) t)) := by
      rw [← hbA, ← hrun, ← hpt, hΨ (e, g) _ (hKH hcl)]
      rfl
    refine ⟨by rw [hbA']; exact OnePoint.coe_ne_infty _, ?_⟩
    have hval : value ((A (e, g)).run (τ i)) = Ψ (e, g) (β (e, g) t) := by
      rw [hbA']
      rfl
    have hφ : Continuous fun t : unitInterval => Ψ (e, g) (β (e, g) t) := by
      have h3 : Continuous fun t : unitInterval => F e.1 (affH (zd e.1) (β (e, g) t)) := by
        have h4 : Continuous fun t : unitInterval => affH (zd e.1) (β (e, g) t) :=
          (haffd e.1).continuous.comp (hβc (e, g) h2).restrict
        exact (hFd e.1).continuousOn.comp_continuous h4 fun t => haffH e.1 (hKH (hβQ (e, g) h2 t t.2).2)
      exact h3.congr fun t => (hΨ (e, g) _ (hKH (hβQ (e, g) h2 t t.2).2)).symm
    have ho : IsOpen {t' : unitInterval | ‖value ((A (e, g)).run (τ i)) - Ψ (e, g) (β (e, g) t')‖
        < 1 / ((m : ℝ) + 1)} := isOpen_lt (continuous_const.sub hφ).norm continuous_const
    exact (TopologicalSpace.denseRange_denseSeq unitInterval).exists_mem_open ho
      ⟨⟨t, ht⟩, by
        show ‖_ - Ψ (e, g) (β (e, g) t)‖ < _
        rw [hval, sub_self, norm_zero]
        positivity⟩
  · have hzd' : zd ⟨d, hd⟩ = z := hwu _ ⟨d, hd⟩ z hz hzu
    have hC : C ⟨d, hd⟩ := by
      show closure (points W.2) ⊆ (F ⟨d, hd⟩ ∘ affH (zd ⟨d, hd⟩)) '' points U.1
      rw [hzd']
      exact hCz
    let e : D2 := ⟨⟨d, hd⟩, hC⟩
    obtain ⟨h2, h3⟩ := (hmem e g).1 hS
    rw [← hzd']
    have htr : (chartCode K s (zd e.1) U.1 U.2 g).trace ⊆ pt '' H := by
      rw [hchart e g]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h2 hb
      exact ⟨_, haffH e.1 (hKH hw), rfl⟩
    refine ⟨?_, htr⟩
    change (A (e, g)).trace ⊆ atInfinity (F e.1) '' (chartCode K s (zd e.1) U.1 U.2 g).trace
    set Qs : Set ℂ := pt ⁻¹' (B (e, g)).trace with hQs
    have hBc : IsClosed (B (e, g)).trace := by
      have h : IsCompact ((B (e, g)).run '' unitInterval) :=
        isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run _)
      exact h.isClosed
    have hQsub : Qs ⊆ closure (points U.2) := by
      intro w hw
      obtain ⟨w', hw', h⟩ := h2 hw
      exact (OnePoint.coe_injective h) ▸ hw'
    have hQc : IsCompact Qs := hU.1.cpt.of_isClosed_subset (hBc.preimage hptc) hQsub
    set L : Set ℂ := (F e.1 ∘ affH (zd e.1)) '' Qs with hLs
    have hLc : IsCompact L := hQc.image_of_continuousOn
      ((hFd e.1).continuousOn.comp (haffd e.1).continuous.continuousOn
        fun w hw => haffH e.1 (hKH (hQsub hw)))
    have hLcl : IsClosed (pt '' L) := (hLc.image hptc).isClosed
    have hdense : ∀ i : ℕ, (A (e, g)).run (τ i) ∈ pt '' L := by
      intro i
      have hne := (h3 i 0).1
      obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hne
      have haL : a ∈ closure L := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨j, hj⟩ := (h3 i m).2
        obtain ⟨hpt, hcl⟩ := hβQ (e, g) h2 (τ j) (τ j).2
        refine ⟨Ψ (e, g) (β (e, g) (τ j)), ?_, ?_⟩
        · rw [hΨ (e, g) _ (hKH hcl)]
          refine ⟨_, ?_, rfl⟩
          show pt (β (e, g) (τ j)) ∈ (B (e, g)).trace
          rw [hpt]
          exact ⟨_, (τ j).2, rfl⟩
        · have ea : value ((A (e, g)).run (τ i)) = a := by
            rw [← ha]
            rfl
          rw [dist_eq_norm, ← ea]
          exact hj.trans hm
      rw [hLc.isClosed.closure_eq] at haL
      exact ⟨a, haL, ha⟩
    have hall : ∀ t : unitInterval, (A (e, g)).run t ∈ pt '' L := by
      have hc : IsClosed {t : unitInterval | (A (e, g)).run t ∈ pt '' L} :=
        hLcl.preimage (IGBlueprint.Lib.N1_2.continuousOn_run _).restrict
      have h : range τ ⊆ {t : unitInterval | (A (e, g)).run t ∈ pt '' L} := by
        rintro _ ⟨i, rfl⟩
        exact hdense i
      intro t
      have := closure_minimal h hc
      rw [(TopologicalSpace.denseRange_denseSeq unitInterval).closure_range] at this
      exact this (mem_univ t)
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hy⟩ := hall ⟨t, ht⟩
    refine ⟨atInfinity (affH (zd e.1)) (pt w), ?_, ?_⟩
    · rw [hchart e g]
      exact ⟨_, hw, rfl⟩
    · exact hy

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
/-- **T1. The plane codes move with the lens chart**: the plane code from `e^u` in a window inside the image of the
chart over a window of the half plane lies on the image of the chart code. -/
theorem codes_move (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (W U : ℕ → Window × Window) (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (highChordKernel K p)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → ∀ m j,
      let l := stripLens p x.rep
      let z := chartPoint l u
      Pair (l.project '' H) (W m) → Complex.exp u ∈ points (W m).1 →
      closure (points (W m).2) ⊆ (lensMap l ∘ affH z) '' points (U j).1 → ∀ s : Side,
        (planeCode p l u x.rep s (W m).1 (W m).2).trace ⊆
          atInfinity (lensMap l) '' (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace := by
  classical
  obtain ⟨M, hM, ⟨gL, hgm, hg, hagr⟩, hwalls⟩ := walls_field K hK p hp h40 hc2
  have key : ∀ (m j : ℕ) (n : ℤ) (s : Side), ∀ᵐ x ∂wpField p.r,
      Pair univ (W m) → Complex.exp u ∈ points (W m).1 →
      sectorWalls p (sectorField p x) ∈ M ∧
      ∀ z ∈ H, lensMap (occupiedStrip p (sectorWalls p (sectorField p x))) z = Complex.exp u →
        closure (points (W m).2) ⊆
          (lensMap (occupiedStrip p (sectorWalls p (sectorField p x))) ∘ affH z) '' points (U j).1 →
        (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) (W m).1 (W m).2
          (pullAdd (W m).2 (Function.invFunOn (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) H)
            (fun v => chi (dual K) * (lensArg (occupiedStrip p (sectorWalls p (sectorField p x)))
              (Function.invFunOn (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) H v)
                + n * (2 * π))) (-(chartField K p x.rep)))).trace ⊆
          atInfinity (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) ''
            (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace ∧
        (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace ⊆ pt '' H := by
    intro m j n s
    by_cases h : Pair univ (W m) ∧ Complex.exp u ∈ points (W m).1
    swap
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
    obtain ⟨S, hS, hae, hconv⟩ := moves_set K hK p u (W m) (U j) (hU j) h.1 h.2 n s M hM gL hgm hg hagr
    have h2 := hwalls (S ∩ Prod.fst ⁻¹' M) (hS.inter (measurable_fst hM)) fun d hd =>
      (hae d hd).mono fun g hg' => ⟨hg', hd⟩
    filter_upwards [h2] with x hx _ _
    exact ⟨hx.2, hconv _ hx.2 _ hx.1⟩
  have key' : ∀ᵐ x ∂wpField p.r, ∀ (m j : ℕ) (n : ℤ), Pair univ (W m) → Complex.exp u ∈ points (W m).1 →
      ∀ s : Side, sectorWalls p (sectorField p x) ∈ M ∧
      ∀ z ∈ H, lensMap (occupiedStrip p (sectorWalls p (sectorField p x))) z = Complex.exp u →
        closure (points (W m).2) ⊆
          (lensMap (occupiedStrip p (sectorWalls p (sectorField p x))) ∘ affH z) '' points (U j).1 →
        (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K)) (W m).1 (W m).2
          (pullAdd (W m).2 (Function.invFunOn (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) H)
            (fun v => chi (dual K) * (lensArg (occupiedStrip p (sectorWalls p (sectorField p x)))
              (Function.invFunOn (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) H v)
                + n * (2 * π))) (-(chartField K p x.rep)))).trace ⊆
          atInfinity (lensMap (occupiedStrip p (sectorWalls p (sectorField p x)))) ''
            (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace ∧
        (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace ⊆ pt '' H := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun j => ae_all_iff.2 fun n => ?_
    filter_upwards [key m j n .left, key m j n .right] with x h1 h2 hP hexp s
    cases s
    · exact h1 hP hexp
    · exact h2 hP hexp
  filter_upwards [key', ae_lift_sectorField K p hK hp h40] with x hk hlift _ m j
  intro l z hP hexp hC s
  obtain ⟨mz, hvd, hvx, heq, -⟩ := hlift
  set d := sectorWalls p (sectorField p x) with hd
  set l' := occupiedStrip p d with hl'
  have hvd' : l'.valid := hvd
  have hvl : l.valid := hvx
  have heq' : EqOn l'.liftMap (fun w => deck mz (l.liftMap w)) H := heq
  have hFF : EqOn (lensMap l') (lensMap l) H := by
    intro v hv
    show Complex.exp (l'.liftMap (-v⁻¹)) = Complex.exp (l.liftMap (-v⁻¹))
    rw [heq' (negH hv)]
    have e : deck mz (l.liftMap (-v⁻¹)) = l.liftMap (-v⁻¹) + (mz : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      unfold deck fullTurn
      push_cast
      ring
    show Complex.exp (deck mz (l.liftMap (-v⁻¹))) = _
    rw [e, Complex.exp_periodic.int_mul mz]
  have hPu : Pair univ (W m) := ⟨hP.c1, hP.c2, hP.ins, hP.cpt, subset_univ _⟩
  have hdM : d ∈ M := (hk m j 0 hPu hexp s).1
  have hinj' : InjOn (lensMap l') H := (hg ⟨d, hdM⟩).2.1
  have hinj : InjOn (lensMap l) H := hinj'.congr hFF
  have himg : lensMap l '' H = l.project '' H := lensMap_image l
  have hV2 : points (W m).2 ⊆ lensMap l '' H := by
    rw [himg]
    exact subset_closure.trans hP.sub
  have hzu : Complex.exp u ∈ lensMap l '' H := hV2 (hP.ins.2 (subset_closure hexp))
  have hz : z ∈ H := Function.invFunOn_mem hzu
  have hFz : lensMap l z = Complex.exp u := Function.invFunOn_eq hzu
  -- the two arguments differ by a whole number of turns
  have C0 := conf_lens hvl hinj 0
  have C1 := conf_lens hvd' hinj' 0
  have hturn : ∀ v ∈ H, ∃ n : ℤ, lensArg l v - lensArg l' v = n * (2 * π) := by
    intro v hv
    obtain ⟨hne, h0⟩ := C0.arg v hv
    obtain ⟨-, h1⟩ := C1.arg v hv
    have hder : deriv (lensMap l') v = deriv (lensMap l) v :=
      (hFF.eventuallyEq_of_mem (openH.mem_nhds hv)).deriv_eq
    rw [hder] at h1
    have hn : (‖deriv (lensMap l) v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
    have h2 := mul_left_cancel₀ hn (h0.symm.trans h1)
    simp only [Int.cast_zero, zero_mul, add_zero] at h2
    unfold cis at h2
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn'
    simp at h3
    linarith
  set δ : ℂ → ℝ := fun v => (lensArg l v - lensArg l' v) / (2 * π) with hδ
  have hδc : ContinuousOn δ H := by
    have a0 := C0.acont
    have a1 := C1.acont
    simp only [Int.cast_zero, zero_mul, add_zero] at a0 a1
    exact (ContinuousOn.sub a0 a1).div_const _
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨n, hn⟩ := hturn z hz
  have hconst : ∀ v ∈ H, lensArg l v = lensArg l' v + n * (2 * π) := by
    intro v hv
    have hint : ∀ w ∈ H, δ w ∈ range ((↑) : ℤ → ℝ) := by
      intro w hw
      obtain ⟨k, hk'⟩ := hturn w hw
      exact ⟨k, by simp only [hδ, hk']; rw [mul_div_cancel_right₀ _ hπ]⟩
    have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
    have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have h := hpre.constant_of_mapsTo hdisc hδc hint hv hz
    have hz' : δ z = n := by
      simp only [hδ, hn]
      rw [mul_div_cancel_right₀ _ hπ]
    rw [hz'] at h
    have h' : lensArg l v - lensArg l' v = n * (2 * π) := by
      rw [← h]
      simp only [hδ]
      rw [div_mul_cancel₀ _ hπ]
    linarith
  obtain ⟨-, hrest⟩ := hk m j n hPu hexp s
  have hCz : closure (points (W m).2) ⊆ (lensMap l' ∘ affH z) '' points (U j).1 := by
    have h1H : points (U j).1 ⊆ H :=
      (subset_closure.trans (hU j).1.ins.2).trans (subset_closure.trans (hU j).1.sub)
    have e : (lensMap l' ∘ affH z) '' points (U j).1 = (lensMap l ∘ affH z) '' points (U j).1 :=
      image_congr fun a ha => hFF (affH_mem hz (h1H ha))
    rw [e]
    exact hC
  obtain ⟨h1, h2⟩ := hrest z hz ((hFF hz).trans hFz) hCz
  have himg' : atInfinity (lensMap l') '' (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace =
      atInfinity (lensMap l) '' (chartCode K s z (U j).1 (U j).2 (chartField K p x.rep)).trace := by
    refine image_congr fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := h2 hy
    exact congrArg pt (hFF hw)
  rw [himg'] at h1
  refine Set.Subset.trans (le_of_eq ?_) h1
  have hq : p.q = dual K := hp.2.1
  unfold planeCode
  rw [hq, ← restrict_planeSide K p hq x.rep hvx hinj (W m).2 hV2]
  have hG : ∀ v ∈ points (W m).2,
      Function.invFunOn (lensMap l') H v = Function.invFunOn (lensMap l) H v := by
    intro v hv
    have h0 := hV2 hv
    have h0' : v ∈ lensMap l' '' H := by
      rw [hFF.image_eq]
      exact h0
    have m0 := Function.invFunOn_mem h0
    have m1 := Function.invFunOn_mem h0'
    refine hinj m1 m0 ?_
    rw [← hFF m1, Function.invFunOn_eq h0', Function.invFunOn_eq h0]
  refine congrArg (fun f : Fld (W m).2 => (codeO (.flow (dual K) 0 0) (Complex.exp u) (s.θ * chi (dual K))
    (W m).1 (W m).2 f).trace) ?_
  refine IGBlueprint.Lib.N29_1.pullAdd_eqOn (fun v hv => (hG v hv).symm) (fun v hv => ?_) _
  show chi (dual K) * lensArg l (Function.invFunOn (lensMap l) H v) =
    chi (dual K) * (lensArg l' (Function.invFunOn (lensMap l') H v) + n * (2 * π))
  rw [hG v hv, hconst _ (Function.invFunOn_mem (hV2 hv))]

end IGBlueprint.Lib.N46_1
