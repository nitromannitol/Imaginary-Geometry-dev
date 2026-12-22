import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N29_2AnalyticRead
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 34.5: the marked point of a lens is a measurable function of its chart

`exists_read`: the point `a` of the half plane which the chart of a lens takes to a given point, the turn of the chart at `a` and the
modulus of its derivative are measurable functions of the values of the chart and of the argument at the centre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin (pk unpk unpk_pk spread)

/-! ### Reading at the inverse image of a point -/

section Find
variable {K : Type} [MeasurableSpace K]

theorem exists_dense_H : ∃ d : ℕ → ℂ, (∀ i, d i ∈ H) ∧ H ⊆ closure (range d) := by
  have : Nonempty H := ⟨⟨I, show (0 : ℝ) < I.im by simp⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  refine ⟨fun i => d i, fun i => (d i).2, fun z hz => ?_⟩
  have h1 := hd ⟨z, hz⟩
  rw [show range (fun i => (d i : ℂ)) = Subtype.val '' range d by rw [← range_comp]; rfl]
  exact closure_subtype.1 h1

/-- The first point of the dense sequence whose image is close to `p`. -/
theorem exists_index (d : ℕ → ℂ) (E : K → ℂ → ℂ) (hE : ∀ i, Measurable fun x => E x (d i)) (p : ℂ) :
    ∃ i : ℕ → K → ℕ, (∀ n, Measurable (i n)) ∧ ∀ (n : ℕ) (x : K), (∃ j, ‖E x (d j) - p‖ < 1 / ((n : ℝ) + 1)) → ‖E x (d (i n x)) - p‖ < 1 / ((n : ℝ) + 1) := by
  classical
  let c (n : ℕ) (x : K) (j : ℕ) : Prop := ‖E x (d j) - p‖ < 1 / ((n : ℝ) + 1)
  have hc (n j) : MeasurableSet {x | c n x j} := measurableSet_lt ((hE j).sub_const p).norm measurable_const
  have h1 (n : ℕ) (x : K) : ∃ j, c n x j ∨ ∀ j, ¬c n x j := by
    by_cases h : ∃ j, c n x j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  refine ⟨fun n x => Nat.find (h1 n x), fun n => measurable_find (h1 n) fun j => ?_, fun n x ⟨j, hj⟩ => ?_⟩
  · have : {x | c n x j ∨ ∀ j, ¬c n x j} = {x | c n x j} ∪ ⋂ j, {x | c n x j}ᶜ := by
      ext x; simp only [mem_union, mem_iInter, mem_compl_iff]; rfl
    exact this ▸ (hc n j).union (MeasurableSet.iInter fun j => (hc n j).compl)
  · exact (Nat.find_spec (h1 n x)).resolve_right fun h => h j hj

theorem index_tendsto {d : ℕ → ℂ} (hd : ∀ i, d i ∈ H) (hdd : H ⊆ closure (range d)) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H)
    (hi : InjOn f H) {a : ℂ} (ha : a ∈ H) {i : ℕ → ℕ}
    (h : ∀ n : ℕ, (∃ j, ‖f (d j) - f a‖ < 1 / ((n : ℝ) + 1)) → ‖f (d (i n)) - f a‖ < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => d (i n)) atTop (𝓝 a) := by
  have hHo : IsOpen H := N1_1.isOpen_H
  have hex : ∀ n : ℕ, ∃ j, ‖f (d j) - f a‖ < 1 / ((n : ℝ) + 1) := fun n => by
    have h1 : ∀ᶠ z in 𝓝 a, ‖f z - f a‖ < 1 / ((n : ℝ) + 1) := by
      have := ((hf.differentiableAt (hHo.mem_nhds ha)).continuousAt.sub_const (f a)).norm
      refine this.eventually (gt_mem_nhds ?_)
      rw [sub_self, norm_zero]; positivity
    obtain ⟨_, h2, ⟨j, rfl⟩⟩ := mem_closure_iff_nhds.1 (hdd ha) _ h1
    exact ⟨j, h2⟩
  have hlim : Tendsto (fun n => f (d (i n))) atTop (𝓝 (f a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n (hex n)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho : IsOpen (H ∩ Metric.ball a ε) := hHo.inter Metric.isOpen_ball
  have hio : IsOpen (f '' (H ∩ Metric.ball a ε)) :=
    SmallGammaGeodesics.CC.isOpen_image_conf ho (hf.mono inter_subset_left) (hi.mono inter_subset_left)
  filter_upwards [hlim.eventually (hio.mem_nhds ⟨a, ⟨ha, Metric.mem_ball_self hε⟩, rfl⟩)] with n hn
  obtain ⟨z, hz, he⟩ := hn
  rw [← hi hz.1 (hd _) he]
  exact hz.2

/-- **A quantity which is continuous in the point is read at the inverse image of `p`.** -/
theorem exists_find {X : Type} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X] (E : K → ℂ → ℂ)
    (hE : ∀ ζ ∈ H, Measurable fun x => E x ζ) (R : K → ℂ → X) (hR : ∀ ζ ∈ H, Measurable fun x => R x ζ) (p : ℂ) :
    ∃ Φ : K → X, Measurable Φ ∧ ∀ x a, DifferentiableOn ℂ (E x) H → InjOn (E x) H → ContinuousOn (R x) H → a ∈ H → E x a = p →
      Φ x = R x a := by
  obtain ⟨d, hd, hdd⟩ := exists_dense_H
  obtain ⟨i, him, hi⟩ := exists_index d E (fun j => hE _ (hd j)) p
  have hm (n : ℕ) : Measurable fun x => R x (d (i n x)) :=
    (measurable_from_prod_countable_left (f := fun q : K × ℕ => R q.1 (d q.2)) fun j => hR _ (hd j)).comp
      (measurable_id.prodMk (him n))
  refine ⟨fun x => limUnder atTop fun n => R x (d (i n x)), (StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable,
    fun x a h1 h2 h3 ha hp => ?_⟩
  have h4 := index_tendsto hd hdd h1 h2 ha (i := fun n => i n x) fun n => by rw [hp]; exact hi n x
  exact (((h3.continuousAt (N1_1.isOpen_H.mem_nhds ha)).tendsto).comp h4).limUnder_eq

end Find

/-! ### Reading the chart -/

theorem measurable_unpk : Measurable unpk := by
  have hs : Measurable spread := by
    have h1 : Measurable Real.tan := by
      have e : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [e]; exact Real.measurable_sin.div Real.measurable_cos
    exact h1.comp (measurable_const_mul (Real.pi / 2))
  unfold unpk
  refine (Complex.measurable_ofReal.comp (hs.comp Complex.measurable_re)).add
    ((Complex.measurable_ofReal.comp (hs.comp (Complex.measurable_im.div (measurable_const.sub ?_)))).mul_const _)
  exact continuous_abs.measurable.comp Complex.measurable_re

/-- The codes of the chart of a lens. -/
abbrev Cd := (Sph → Sph) × ℝ

/-- The logarithm of the chart. -/
def Lr (x : Cd) (ζ : ℂ) : ℂ := unpk (value (x.1 (pt ζ)))

theorem meas_Lr (ζ : ℂ) : Measurable fun x : Cd => Lr x ζ :=
  measurable_unpk.comp (N1_1.measurable_value.comp ((measurable_pi_apply _).comp measurable_fst))

/-- The chart in the disk coordinate. -/
def Mr (x : Cd) : ℂ → ℂ := fun y => Lr x (bom I y)

/-- The derivative in the disk coordinate, one at the centre. -/
def dr (x : Cd) (w : ℂ) : ℂ := derivativeRead (Mr x) w / derivativeRead (Mr x) 0

theorem meas_Mr : Measurable Mr := measurable_pi_iff.2 fun y => meas_Lr (bom I y)

theorem meas_der (w : ℂ) : Measurable fun x : Cd => derivativeRead (Mr x) w := (measurable_derivativeRead w).comp meas_Mr

theorem meas_dr (w : ℂ) : Measurable fun x : Cd => dr x w := (meas_der w).div (meas_der 0)

/-- The argument of the derivative of the logarithm of the chart. -/
def Ar (x : Cd) (ζ : ℂ) : ℝ := (normalizedLogRead (dr x) (mob I ζ)).im + x.2 + 2 * (1 - mob I ζ).arg

theorem meas_Ar (ζ : ℂ) : Measurable fun x : Cd => Ar x ζ :=
  ((Complex.measurable_im.comp ((measurable_normalizedLogRead _).comp (measurable_pi_iff.2 meas_dr))).add measurable_snd).add_const _

theorem I_mem : I ∈ H := show (0 : ℝ) < I.im by simp

/-- `x` is the code of the lens `l`. -/
def Codes (x : Cd) (l : Lens) : Prop := (∀ ζ ∈ H, x.1 (pt ζ) = l.chart (pt ζ)) ∧ x.2 = l.argument I

variable {l : Lens} {x : Cd}

theorem Lr_eq (hv : l.valid) (hx : Codes x l) {ζ : ℂ} (hζ : ζ ∈ H) : Lr x ζ = l.liftMap ζ := by
  unfold Lr
  rw [hx.1 ζ hζ, (N29_7Fin.lift_open hv hζ).2]
  exact unpk_pk _

theorem Ar_eq (hv : l.valid) (hx : Codes x l) {ζ : ℂ} (hζ : ζ ∈ H) : Ar x ζ = l.argument ζ := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have hHo : IsOpen H := N1_1.isOpen_H
  have h0D : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  obtain ⟨hL, hLi⟩ := lift_conf hv
  obtain ⟨hac, haa⟩ := arg_lens hv
  have hb := bij_bom I_mem
  have hbD : MapsTo (bom I) D H := hb.2.mapsTo
  have hb0 : bom I 0 = I := by simp [bom]
  let M (w : ℂ) : ℂ := l.liftMap (bom I w)
  have hMd : DifferentiableOn ℂ M D := hL.comp hb.1 hbD
  have hMi : InjOn M D := hLi.comp hb.2.injOn hbD
  have hM' : ∀ w ∈ D, deriv M w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn hDo hMd hMi hw
  have hread : ∀ w ∈ D, derivativeRead (Mr x) w = deriv M w := fun w hw => by
    have h1 : Mr x =ᶠ[𝓝 w] M := by
      filter_upwards [hDo.mem_nhds hw] with y hy using Lr_eq hv hx (hbD hy)
    rw [derivativeRead_eq ((hMd.differentiableAt (hDo.mem_nhds hw)).congr_of_eventuallyEq h1), h1.deriv_eq]
  have hdr : ∀ w ∈ D, dr x w = deriv M w / deriv M 0 := fun w hw => by unfold dr; rw [hread w hw, hread 0 h0D]
  have hfd : DifferentiableOn ℂ (fun w => deriv M w / deriv M 0) D := (hMd.deriv hDo).div_const _
  obtain ⟨g1, g2, g3⟩ := N21_1Pair.logAt_disk_spec (v := 0) hfd (fun w hw => div_ne_zero (hM' w hw) (hM' 0 h0D))
    (by rw [Complex.exp_zero, div_self (hM' 0 h0D)])
  set G := logAt D (fun w => deriv M w / deriv M 0) 0 0
  have hmD : ∀ ζ ∈ H, mob I ζ ∈ D := fun ζ hζ => mem_D.2 (norm_mob I_mem hζ)
  have e1 : normalizedLogRead (dr x) (mob I ζ) = G (mob I ζ) :=
    normalizedLogRead_eq (hmD ζ hζ) g1.continuousOn g2 fun w hw => by rw [g3 w hw, hdr w hw]
  -- the two arguments
  have hchain : ∀ w ∈ D, deriv M w = deriv l.liftMap (bom I w) * ((I - (starRingEnd ℂ) I) / (1 - w) ^ 2) := fun w hw =>
    ((hL.differentiableAt (hHo.mem_nhds (hbD hw))).hasDerivAt.comp w (hasDeriv_bom (mem_D.1 hw))).deriv
  have hre : ∀ w ∈ D, 0 < (1 - w).re := fun w hw => by
    have := (Complex.re_le_norm w).trans_lt (mem_D.1 hw)
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hca : ContinuousOn (fun w : ℂ => (1 - w).arg) D := fun w hw =>
    ((Complex.continuousAt_arg (Or.inl (hre w hw))).comp (f := fun w : ℂ => 1 - w) (by fun_prop)).continuousWithinAt
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (S := D) (convex_ball (0 : ℂ) 1).isPreconnected (x := fun w => (G w).im)
    (y := fun w => l.argument (bom I w) - l.argument I - 2 * (1 - w).arg) (z := fun w => deriv M w / deriv M 0)
    (Complex.continuous_im.comp_continuousOn g1.continuousOn)
    (((hac.comp hb.1.continuousOn hbD).sub continuousOn_const).sub (continuousOn_const.mul hca))
    (fun w hw => by rw [← g3 w hw]; exact argOf_exp _)
    (fun w hw => by
      have h1 := haa _ (hbD hw)
      have h2 := haa _ I_mem
      have hne : 1 - w ≠ 0 := ne_one (mem_D.1 hw)
      have h3 := N27_3Fin.argOf_arg hne
      have h4 := N27_1Fin.argOf_div' (N27_1Fin.argOf_div' h1 h2) (N27_2.arg_mul h3 h3)
      have hI := conj_ne I_mem
      have h5 : deriv M w / deriv M 0 = deriv l.liftMap (bom I w) / deriv l.liftMap I / ((1 - w) * (1 - w)) := by
        rw [hchain w hw, hchain 0 h0D, hb0]
        have := h2.1
        field_simp
        try ring
      rw [h5]
      convert h4 using 1
      ring)
  have hj0 := hj 0 h0D
  simp only [g2, hb0, Complex.zero_im, sub_self, sub_zero, Complex.arg_one, mul_zero, zero_add] at hj0
  have h1 : (G (mob I ζ)).im = _ := hj _ (hmD ζ hζ)
  rw [bom_mob I_mem hζ, ← hj0] at h1
  unfold Ar
  rw [e1, h1, hx.2]
  ring

/-- **The marked point, the turn and the modulus of the derivative.** -/
theorem exists_read (p : ℂ) : ∃ Φ : Cd → ℂ × ℝ × ℝ, Measurable Φ ∧ ∀ (l : Lens) (x : Cd) (a : ℂ), l.valid → Codes x l → a ∈ H →
    InjOn l.project H → l.project a = p → Φ x = (a, (l.liftMap a).im + l.argument a + π / 2, ‖deriv l.project a‖) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_find (K := Cd) (X := ℂ × ℝ × ℝ) (fun x ζ => cexp (Lr x ζ))
    (fun ζ _ => Complex.measurable_exp.comp (meas_Lr ζ))
    (fun x ζ => (ζ, (Lr x ζ).im + Ar x ζ + π / 2, ‖derivativeRead (fun ζ => cexp (Lr x ζ)) ζ‖))
    (fun ζ _ => measurable_const.prodMk ((((Complex.measurable_im.comp (meas_Lr ζ)).add (meas_Ar ζ)).add_const _).prodMk
      ((measurable_derivativeRead ζ).comp (measurable_pi_iff.2 fun ζ => Complex.measurable_exp.comp (meas_Lr ζ))).norm)) p
  refine ⟨Φ, hΦ, fun l x a hv hx ha hi hp => ?_⟩
  have hHo : IsOpen H := N1_1.isOpen_H
  obtain ⟨hL, -⟩ := lift_conf hv
  have hac := (arg_lens hv).1
  have hE : EqOn (fun ζ => cexp (Lr x ζ)) l.project H := fun ζ hζ => congrArg cexp (Lr_eq hv hx hζ)
  have hpd : DifferentiableOn ℂ l.project H := hL.cexp
  have hd : ∀ ζ ∈ H, derivativeRead (fun ζ => cexp (Lr x ζ)) ζ = deriv l.project ζ := fun ζ hζ => by
    have h1 : (fun ζ => cexp (Lr x ζ)) =ᶠ[𝓝 ζ] l.project := hE.eventuallyEq_of_mem (hHo.mem_nhds hζ)
    rw [derivativeRead_eq ((hpd.differentiableAt (hHo.mem_nhds hζ)).congr_of_eventuallyEq h1), h1.deriv_eq]
  have hR : EqOn (fun ζ => ((ζ, (Lr x ζ).im + Ar x ζ + π / 2, ‖derivativeRead (fun ζ => cexp (Lr x ζ)) ζ‖) : ℂ × ℝ × ℝ))
      (fun ζ => (ζ, (l.liftMap ζ).im + l.argument ζ + π / 2, ‖deriv l.project ζ‖)) H := fun ζ hζ => by
    simp only [hd ζ hζ, Lr_eq hv hx hζ, Ar_eq hv hx hζ]
  rw [h x a (hpd.congr hE) (hi.congr hE.symm) (ContinuousOn.congr ?_ hR) ha ((hE ha).trans hp)]
  · exact hR ha
  · exact continuousOn_id.prodMk ((((Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac).add continuousOn_const).prodMk
      (hpd.deriv hHo).continuousOn.norm)

end IGBlueprint.Lib.N34_5FinDsk
