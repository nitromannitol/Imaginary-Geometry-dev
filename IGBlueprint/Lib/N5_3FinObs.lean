import IGBlueprint.Lib.N5_3FinBase
import IGBlueprint.Lib.N3_2Select
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! The normalized argument of the derivative of a pocket chart is a Borel function of the chart and
the point: it is the limit of the sums of principal arguments along segments. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N3_2

/-! ### The increments of a lift along a segment -/

theorem arg_ratio {x y : ℝ} {u v : ℂ} (hu : ArgOf x u) (hv : ArgOf y v) (h : |y - x| < Real.pi) :
    Complex.arg (v / u) = y - x := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.1
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv.1
  have e : v / u = ((‖v‖ / ‖u‖ : ℝ) : ℂ) * (Complex.cos ((y - x : ℝ) : ℂ) +
      Complex.sin ((y - x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_mul_I]
    conv_lhs => rw [hu.2, hv.2]
    unfold cis
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    push_cast
    congr 2
    ring
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I (div_pos hv0 hu0)
    ⟨by linarith [neg_lt_of_abs_lt h], (lt_of_abs_lt h).le⟩

/-- The points of the regular subdivision of a segment. -/
def seg (w z : ℂ) (n j : ℕ) : ℂ := w + ((j : ℝ) / (n : ℝ) : ℝ) * (z - w)

/-- The sum of principal arguments of the consecutive ratios of `g`. -/
def argSum (g : ℂ → ℂ) (w z : ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, Complex.arg (g (seg w z n (j + 1)) / g (seg w z n j))

theorem argSum_eq {S : Set ℂ} (hS : Convex ℝ S) {g : ℂ → ℂ} {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hg : ∀ z ∈ S, ArgOf (a z) (g z)) {w z : ℂ} (hw : w ∈ S) (hz : z ∈ S) :
    ∀ᶠ n in atTop, argSum g w z n = a z - a w := by
  let γ : ℝ → ℂ := fun t => w + (t : ℂ) * (z - w)
  have hγ : Continuous γ := by fun_prop
  have hm : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ S := fun t ht => by
    have := hS.add_smul_sub_mem hw hz ht
    simpa [γ, Complex.real_smul] using this
  have hu : UniformContinuousOn (a ∘ γ) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ha.comp hγ.continuousOn hm)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu Real.pi Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_gt_atTop N] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  have hsmall : 1 / (n:ℝ) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)) hN
  have hs : ∀ j : ℕ, j ≤ n → (j:ℝ) / n ∈ Icc (0:ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hj)⟩
  have e : ∀ j ∈ Finset.range n, Complex.arg (g (seg w z n (j + 1)) / g (seg w z n j)) =
      a (seg w z n (j + 1)) - a (seg w z n j) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have h1 := hs j hj'.le
    have h2 := hs (j + 1) hj'
    refine arg_ratio (hg _ (hm _ h1)) (hg _ (hm _ h2)) ?_
    refine hδ' _ h2 _ h1 ?_
    rw [Real.dist_eq, ← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hsmall
  rw [argSum, Finset.sum_congr rfl e, Finset.sum_range_sub fun j => a (seg w z n j)]
  have e1 : seg w z n n = z := by
    unfold seg
    rw [div_self hn0.ne']
    simp
  have e0 : seg w z n 0 = w := by simp [seg]
  rw [e1, e0]

/-! ### Reading a chart datum -/

section Read
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The clamp of the plane to the closed half-plane. -/
def clampPt (z : ℂ) : BankDomain :=
  ⟨pt (z.re + (max z.im 0 : ℝ) * Complex.I), N6_1.pt_mem_closure_half' (by simp)⟩

theorem continuous_clampPt : Continuous clampPt := by
  refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
  fun_prop

theorem clampPt_eq {z : ℂ} (hz : 0 ≤ z.im) : (clampPt z).val = pt z := by
  show pt _ = pt z
  rw [max_eq_left hz, Complex.re_add_im]

def coordOf (F : BankMap) (z : ℂ) : ℂ := value (F (clampPt z))

theorem measurable_coordOf : Measurable fun q : BankMap × ℂ => coordOf q.1 q.2 := by
  have hc : Continuous fun q : BankMap × ℂ => q.1 (clampPt q.2) :=
    continuous_fst.eval (continuous_clampPt.comp continuous_snd)
  exact N1_1.measurable_value.comp hc.measurable

theorem coordOf_eq (F : BankMap) {z : ℂ} (hz : 0 ≤ z.im) :
    coordOf F z = localCoord (fillChart F) z := by
  show _ = value (fillChart F (pt z))
  rw [fill_at F (N6_1.pt_mem_closure_half' hz), coordOf]
  congr 2
  exact Subtype.ext (clampPt_eq hz)

def derOf (F : BankMap) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => ((n:ℂ) + 1) * (coordOf F (z + 1 / ((n:ℂ) + 1)) - coordOf F z)

theorem measurable_derOf : Measurable fun q : BankMap × ℂ => derOf q.1 q.2 := by
  refine (StronglyMeasurable.limUnder (f := fun (n : ℕ) (q : BankMap × ℂ) =>
    ((n:ℂ) + 1) * (coordOf q.1 (q.2 + 1 / ((n:ℂ) + 1)) - coordOf q.1 q.2)) fun n => ?_).measurable
  refine Measurable.stronglyMeasurable (measurable_const.mul (Measurable.sub ?_ measurable_coordOf))
  exact measurable_coordOf.comp (measurable_fst.prodMk (measurable_snd.add_const _))

theorem derOf_eq (F : BankMap) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hd : DifferentiableAt ℂ (localCoord (fillChart F)) z) :
    derOf F z = deriv (localCoord (fillChart F)) z := by
  have hz0 : 0 < z.im := hz
  have h := hd.hasDerivAt.tendsto_slope_zero
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  refine Tendsto.limUnder_eq ((h.comp ht).congr fun n => ?_)
  have him : 0 ≤ (z + 1 / ((n:ℂ) + 1)).im := by
    have : (1 / ((n:ℂ) + 1)) = ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz0.le
  show (1 / ((n:ℂ) + 1))⁻¹ • _ = _
  rw [coordOf_eq F him, coordOf_eq F hz0.le, smul_eq_mul, one_div, inv_inv]
  simp only [one_div]

/-- The observed argument. -/
def argObs (σ : Side) (F : BankMap) (z : ℂ) : ℝ :=
  limUnder atTop fun m : ℕ => limUnder atTop fun n : ℕ =>
    argSum (derOf F) ((σ.sign : ℂ) + (1 / ((m:ℝ) + 1) : ℝ) * Complex.I) z n

theorem measurable_argSum {X : Type} [MeasurableSpace X] {g : X → ℂ → ℂ} {z : X → ℂ}
    (hg : Measurable fun q : X × ℂ => g q.1 q.2) (hz : Measurable z) (w : ℂ) (n : ℕ) :
    Measurable fun x => argSum (g x) w (z x) n := by
  have hs (i : ℕ) : Measurable fun x => seg w (z x) n i :=
    measurable_const.add (measurable_const.mul (hz.sub_const w))
  have h (i : ℕ) : Measurable fun x => g x (seg w (z x) n i) := hg.comp (measurable_id.prodMk (hs i))
  unfold argSum
  exact Finset.measurable_sum _ fun j _ => Complex.measurable_arg.comp ((h (j + 1)).div (h j))

theorem measurable_argObs (σ : Side) : Measurable fun q : BankMap × ℂ => argObs σ q.1 q.2 := by
  have hh : Measurable fun q : (BankMap × ℂ) × ℂ => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hd := measurable_derOf.comp hh
  have h (m n : ℕ) : StronglyMeasurable fun q : BankMap × ℂ =>
      argSum (derOf q.1) ((σ.sign : ℂ) + (1 / ((m:ℝ) + 1) : ℝ) * Complex.I) q.2 n :=
    by
    have := measurable_argSum (g := fun q : BankMap × ℂ => derOf q.1) hd measurable_snd
      ((σ.sign : ℂ) + (1 / ((m:ℝ) + 1) : ℝ) * Complex.I) n
    exact this.stronglyMeasurable
  have h' (m : ℕ) := StronglyMeasurable.limUnder (l := atTop) (h m)
  exact (StronglyMeasurable.limUnder (l := atTop) h').measurable

theorem coord_congr {f g : SphereMap} (h : EqOn f g (closure half)) :
    EqOn (localCoord f) (localCoord g) QuantumZipper.H := fun _ hz =>
  congrArg value (h (N6_1.pt_mem_closure_half' (le_of_lt hz)))

/-- **The observed argument is the calibrated argument of the pocket.** -/
theorem argObs_eq {p : Pocket} {c : Curve} (hp : p.ofChord c) {F : BankMap}
    (hF : EqOn (fillChart F) p.chart (closure half)) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    argObs p.side F z = p.arg z := by
  have hcal := hp.2.2.2.2.2.2.2.2.2
  have hf := N4_5J.pocket_facts hp
  have hc := coord_congr hF
  have hder : ∀ w ∈ QuantumZipper.H, derOf F w = deriv (localCoord p.chart) w := fun w hw => by
    have hn : localCoord (fillChart F) =ᶠ[𝓝 w] localCoord p.chart :=
      hc.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw)
    rw [derOf_eq F hw, hn.deriv_eq]
    exact (hf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).congr_of_eventuallyEq hn
  have hlift : ∀ w ∈ QuantumZipper.H, ArgOf (p.arg w) (derOf F w) := fun w hw => by
    rw [hder w hw]
    exact hcal.1.2 w hw
  let w : ℕ → ℂ := fun m => (p.side.sign : ℂ) + (1 / ((m:ℝ) + 1) : ℝ) * Complex.I
  have hw : ∀ m, w m ∈ QuantumZipper.H := fun m => by
    show 0 < (w m).im
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
      Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
    positivity
  have hin (m : ℕ) : (limUnder atTop fun n : ℕ => argSum (derOf F) (w m) z n) =
      p.arg z - p.arg (w m) := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [argSum_eq (show Convex ℝ QuantumZipper.H from convex_halfSpace_im_gt 0) hf.2.2.2.2 hlift (hw m) hz] with n hn
    exact hn.symm
  have hlim : Tendsto w atTop (𝓝[QuantumZipper.H] ((p.side.sign : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hw⟩
    have h0 : Tendsto (fun m : ℕ => ((1 / ((m:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [w] using (tendsto_const_nhds (x := (p.side.sign : ℂ))).add (h0.mul_const Complex.I)
  have hray : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]; norm_num
  have h0 := (hcal.2 _ hray).comp hlim
  refine Tendsto.limUnder_eq ?_
  have h1 := (tendsto_const_nhds (x := p.arg z)).sub h0
  rw [sub_zero] at h1
  exact h1.congr fun m => (hin m).symm

end Read

end IGBlueprint.Lib.N5_3Fin
