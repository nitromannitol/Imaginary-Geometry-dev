import IGBlueprint.Lib.N79_1ConChartTurn
import IGBlueprint.Lib.N79_1SndRayBase

/-!
# Node 79.1, a contact with line 1: the field of the stage is the field of the older cut

`stage_field`: in a window `C` of the stage of an edge line of `J` the field of the stage is the angular field of `I`, read through the map
`z ↦ Φ (-i (z - y))`. A whole number of turns in the field of `I` is a whole number of turns in the argument of the map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Line2
open IGBlueprint.Lib.N28_4Fin (sd)

/-- The strip coordinate of the point `z` of the stage of a line with the root height `y`. -/
def toStrip (y : ℝ) (z : ℂ) : ℂ := -Complex.I * (z + ((-y : ℝ) : ℂ))

theorem toStrip_inj (y : ℝ) : Function.Injective (toStrip y) := fun z w h => by
  have h1 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h
  exact add_right_cancel h1

theorem toStrip_diff (y : ℝ) : Differentiable ℂ (toStrip y) := by unfold toStrip; fun_prop

theorem toStrip_re (y : ℝ) (z : ℂ) : (toStrip y z).re = z.im := by simp [toStrip]

theorem toStrip_im (y : ℝ) (z : ℂ) : (toStrip y z).im = y - z.re := by simp [toStrip]; ring

theorem toStrip_real (y x : ℝ) : toStrip y (x : ℂ) = ((y - x : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [toStrip_re]; simp
  · rw [toStrip_im]; simp

/-- The angle which the angular field carries at a point of the strip. -/
def bend (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ := -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w

/-- The argument of the derivative of `z ↦ Φ (-i (z - y))`, with `n` turns more. -/
def stageArg (I J : AnnularCut) (Φ : ℂ → ℂ) (y : ℝ) (n : ℤ) (z : ℂ) : ℝ :=
  J.diskTurn (toStrip y z) - I.diskTurn (Φ (toStrip y z)) - π/2 + 2*π*n

theorem stage_field (p : PairParameters) (hp : p.good) {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hle : J.window ≤ I.window)
    {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hlim : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (h : Fld I.window) {c ε y : ℝ} (hε : 2 * ε < min π J.modulus) {g : HField}
    (hg : restrictField (halfDisc c ε) g = J.edgeField p (restrictField J.window h) c ε)
    {C X : Window} (hCH : C ≤ hWin) (hC : ∀ z ∈ points C, z + ((-y : ℝ) : ℂ) ∈ points (halfDisc c ε))
    (hXs : points X ⊆ I.openStrip) (hXi : InjOn (localCoord (I.logPoint ∘ value)) (points X))
    (hCX : ∀ z ∈ points C, Φ (toStrip y z) ∈ points X) (n : ℤ) (φ : ℝ) :
    restrictField C (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => φ) g) =
      coordField C (fun z => Φ (toStrip y z)) (stageArg I J Φ y n) (chi p.q)
        (shift (shift (I.angularField p h X) (n * (sd p.q).r)) φ) := by
  obtain ⟨hd, hi, hlift, hΘ, -⟩ := IGBlueprint.ChartTurn.chart_turn I J hI hJ ho hc hv hlim
  have RI := rayFacts_marked p I hI
  have RJ := rayFacts_marked p J hJ
  have hr : (sd p.q).r = 2 * π * chi p.q := N29_11Fin.sd_r hp.1
  have hhd : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} := by
    have ho : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
    exact ho.interior_eq
  -- the half disc in the strip of `J`
  have hstr : ∀ ζ ∈ points (halfDisc c ε), -Complex.I*ζ ∈ J.openStrip := by
    intro ζ hζ
    rw [hhd] at hζ
    show (-Complex.I*ζ).re ∈ Ioo 0 J.modulus
    have e : (-Complex.I*ζ).re = ζ.im := by simp
    have h1 : ζ.im ≤ ‖ζ + c‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm (ζ + c)); simpa using this
    have h2 := hε.trans_le (min_le_right _ _)
    rw [e]; exact ⟨hζ.1, by linarith [hζ.2, hζ.1]⟩
  have hin1 : InjOn (fun ζ => localCoord (J.logPoint ∘ value) (-Complex.I*ζ)) (points (halfDisc c ε)) := by
    intro x hx y hy he
    have := RJ.inj _ (hstr x hx) _ (hstr y hy) he (by
      rw [hhd] at hx hy
      have e : (-Complex.I*x).im - (-Complex.I*y).im = -(((x + c) - (y + c)).re) := by simp; ring
      rw [e, abs_neg]
      have h1 := Complex.abs_re_le_norm ((x + c) - (y + c))
      have h2 := norm_sub_le (x + c) (y + c)
      have h3 := hε.trans_le (min_le_left _ _)
      unfold fullTurn
      linarith [hx.2, hy.2, Real.pi_pos])
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) this
  have hmul : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := by fun_prop
  have hdf1 : DifferentiableOn ℂ (fun ζ => localCoord (J.logPoint ∘ value) (-Complex.I*ζ)) (points (halfDisc c ε)) :=
    RJ.diff.comp hmul.differentiableOn hstr
  have hmp1 : MapsTo (fun ζ => localCoord (J.logPoint ∘ value) (-Complex.I*ζ)) (points (halfDisc c ε)) (points J.window) :=
    fun ζ hζ => RJ.maps (hstr ζ hζ)
  have hβJ : ContinuousOn (bend p J) J.openStrip := N25_2.continuousOn_of_harmonic (fun x hx => RJ.angle x hx)
  have hβI : ContinuousOn (bend p I) I.openStrip := N25_2.continuousOn_of_harmonic (fun x hx => RI.angle x hx)
  have hb1 : ContinuousOn (fun ζ => bend p J (-Complex.I*ζ) + π*chi p.q/2) (points (halfDisc c ε)) :=
    (hβJ.comp hmul.continuous.continuousOn hstr).add continuousOn_const
  -- the window of the stage
  have hts : ∀ z ∈ points C, toStrip y z ∈ J.openStrip := fun z hz => hstr _ (hC z hz)
  have hadd : DifferentiableOn ℂ (fun z : ℂ => z + ((-y : ℝ) : ℂ)) (points C) := (differentiable_id.add_const _).differentiableOn
  have haddi : InjOn (fun z : ℂ => z + ((-y : ℝ) : ℂ)) (points C) := (add_left_injective _).injOn
  have hhalf : halfDisc c ε ≤ hWin := by
    intro z hz
    have : z ∈ points (halfDisc c ε) := hz
    rw [hhd] at this
    exact this.1
  have hl : restrictField C (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => φ) g) =
      pullAdd C (fun z => localCoord (J.logPoint ∘ value) (toStrip y z)) (fun z => bend p J (toStrip y z) + π*chi p.q/2 + φ) h := by
    have e1 : restrictField C (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => φ) g) =
        pullAdd C (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => φ) g :=
      N21_2.restrictField_pullAdd (V := hWin) (U := hWin) hCH (by fun_prop) (add_left_injective _).injOn
        (fun z hz => by
          have : 0 < z.im := hz
          show 0 < (z + ((-y : ℝ) : ℂ)).im
          simpa using this) continuousOn_const g
    rw [e1]
    rw [← N27_5.pullAdd_restrict_left hhalf hadd haddi hC continuousOn_const, hg]
    unfold AnnularCut.edgeField
    have hmC : MapsTo (fun z => localCoord (J.logPoint ∘ value) (-Complex.I * (z + ((-y : ℝ) : ℂ)))) (points C) (points J.window) :=
      fun z hz => hmp1 (hC z hz)
    refine (N4_6FieldCompose.pullAdd_comp hdf1 hin1 hmp1 hb1 hadd haddi hC continuousOn_const _).trans ?_
    refine (N27_5.pullAdd_restrict_left hle (hdf1.comp hadd hC) (hin1.comp haddi hC) hmC
      ((hb1.comp hadd.continuousOn hC).add continuousOn_const) h).trans ?_
    rfl
  rw [hl, N25_2Pin.shift_shift]
  -- the reading map
  have hF : DifferentiableOn ℂ (fun z => Φ (toStrip y z)) (points C) := hd.comp (toStrip_diff y).differentiableOn hts
  have hFi : InjOn (fun z => Φ (toStrip y z)) (points C) := hi.comp (toStrip_inj y).injOn hts
  have hac : ContinuousOn (stageArg I J Φ y n) (points C) :=
    ((hΘ.1.comp (toStrip_diff y).continuous.continuousOn hts).sub continuousOn_const).add continuousOn_const
  have hac' : ContinuousOn (fun z => -chi p.q * stageArg I J Φ y n z) (points C) := continuousOn_const.mul hac
  set s : ℝ := n * (sd p.q).r + φ with hs
  have hsh := N21_2Fin.pullAdd_shift (g := fun z => -chi p.q * stageArg I J Φ y n z + s)
    (g' := fun z => -chi p.q * stageArg I J Φ y n z) hF hFi hCX (hac'.add continuousOn_const) s s (fun z _ => by ring)
    (I.angularField p h X)
  rw [sub_self, N25_2Pin.shift_zero] at hsh
  show _ = pullAdd C (fun z => Φ (toStrip y z)) (fun z => -chi p.q * stageArg I J Φ y n z) _
  rw [hsh]
  unfold AnnularCut.angularField
  have hbI : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) (points X) := hβI.mono hXs
  refine ((N4_6FieldCompose.pullAdd_comp (RI.diff.mono hXs) hXi (RI.maps.mono_left hXs) hbI hF hFi hCX
    (hac'.add continuousOn_const) h).trans ?_).symm
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z hz => ?_)
  · show value (I.logPoint (Φ (toStrip y z))) = value (J.logPoint (toStrip y z))
    rw [(hv _ (hts z hz)).2]
  · show -γ p*(I.diskLift (Φ (toStrip y z))).im-chi p.q*I.diskTurn (Φ (toStrip y z)) + (-chi p.q * stageArg I J Φ y n z + s) =
      -γ p*(J.diskLift (toStrip y z)).im - chi p.q*J.diskTurn (toStrip y z) + π*chi p.q/2 + φ
    rw [← hlift _ (hts z hz), hs, hr]
    unfold stageArg
    ring

/-- `stageArg` is an argument of the derivative of the chart. -/
theorem stage_lift {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hlim : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) {y : ℝ} {C : Set ℂ} (hC : ∀ z ∈ C, toStrip y z ∈ J.openStrip) (n : ℤ) :
    Lift C (fun z => Φ (toStrip y z)) (stageArg I J Φ y n) := by
  obtain ⟨hd, hi, -, hΘ, -⟩ := IGBlueprint.ChartTurn.chart_turn I J hI hJ ho hc hv hlim
  refine ⟨((hΘ.1.comp (toStrip_diff y).continuous.continuousOn hC).sub continuousOn_const).add continuousOn_const, fun z hz => ?_⟩
  have hopen : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨h1, h2⟩ := hΘ.2 _ (hC z hz)
  have hD : HasDerivAt (toStrip y) (-Complex.I) z := by
    have := ((hasDerivAt_id z).add_const (((-y : ℝ) : ℂ))).const_mul (-Complex.I)
    rw [mul_one] at this
    exact this
  have he : deriv (fun z => Φ (toStrip y z)) z = deriv Φ (toStrip y z) * -Complex.I :=
    ((hd.differentiableAt (hopen.mem_nhds (hC z hz))).hasDerivAt.comp z hD).deriv
  refine ⟨by rw [he]; exact mul_ne_zero h1 (neg_ne_zero.2 Complex.I_ne_zero), ?_⟩
  rw [he, norm_mul, norm_neg, Complex.norm_I, mul_one]
  have hcis : cis (stageArg I J Φ y n z) = cis (J.diskTurn (toStrip y z) - I.diskTurn (Φ (toStrip y z))) * -Complex.I := by
    unfold cis stageArg
    have e : (((J.diskTurn (toStrip y z) - I.diskTurn (Φ (toStrip y z)) - π/2 + 2*π*n : ℝ)) : ℂ) * Complex.I =
        ((J.diskTurn (toStrip y z) - I.diskTurn (Φ (toStrip y z)) : ℝ) : ℂ) * Complex.I + (-(π/2 * Complex.I)) + n * (2*π*Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    congr 1
    rw [show -((π:ℂ)/2 * Complex.I) = -(π:ℂ)/2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
  rw [hcis, ← mul_assoc, ← h2]

end IGBlueprint.Lib.N79_1Dlm
