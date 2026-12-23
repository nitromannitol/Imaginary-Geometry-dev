import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr31
import IGBlueprint.Lib.N79_1Dkr32
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr35
import IGBlueprint.Lib.N79_1Dkr37

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 37360 to 37720. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefTurn.lean -/
section
set_option autoImplicit false

/- The angles of the grown cut against the angles of the old one (field half of `RestPart`).

`J` is grown from `I` along the radial path `r` up to `t`, `g = radialInv r.W t`, `Φ` reads the strip of `J` in the
strip of `I`, `ζ_K = stubMap K`.  Then `ζ_I ∘ Φ = g ∘ ζ_J`; the arguments of `ζ_I ∘ Φ` and of its derivative differ
from those of `J` by the logarithms of `g(z)/z` and `g'(z)`, the turning of `Φ`, and `m` whole turns. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver
  IGBlueprint.RefRoot IGBlueprint.Root79Transport IGBlueprint.CutRefRot
open IGBlueprint.Lib.RadGen IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N23_1

namespace IGBlueprint.CutRefTurn
open IGBlueprint.CutRefLine IGBlueprint.CutRefEdge

/-! ### arguments -/
lemma cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

lemma argOf_exp (c : ℂ) : ArgOf c.im (Complex.exp c) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]; unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

lemma argOf_inv {b : ℝ} {w : ℂ} (hb : ArgOf b w) : ArgOf (-b) w⁻¹ := by
  refine ⟨inv_ne_zero hb.1, ?_⟩
  have h : (cis b)⁻¹ = cis (-b) := by
    unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf
  rw [norm_inv, Complex.ofReal_inv, ← h, ← mul_inv, ← hb.2]

lemma argOf_div {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) : ArgOf (a - b) (z / w) := by
  have h := argOf_mul (argOf_inv hb) ha
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact h

lemma argOf_neg {a : ℝ} {z : ℂ} (ha : ArgOf a z) : ArgOf (a - π) (-z) := by
  refine ⟨neg_ne_zero.2 ha.1, ?_⟩
  have h : cis (a - π) = -cis a := by
    unfold cis
    rw [show (((a - π : ℝ)) : ℂ) * I = (a : ℂ) * I - (π : ℂ) * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [norm_neg, h, mul_neg, ← ha.2]

lemma arg_eq_of_argOf {a : ℝ} {z : ℂ} (h : ArgOf a z) (ha : a ∈ Ioc (-π) π) : z.arg = a := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h.1
  have e : z = (‖z‖ : ℂ) * (Complex.cos a + Complex.sin a * I) := by
    rw [← Complex.exp_mul_I]; exact h.2
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ha

/-! ### the strip -/
lemma strip_open (m : ℝ) : IsOpen (strip m) := isOpen_Ioo.preimage Complex.continuous_re

lemma strip_conn (m : ℝ) : IsPreconnected (strip m) :=
  ((convex_Ioo (0 : ℝ) m).linear_preimage Complex.reLm).isPreconnected

lemma per_int {m : ℝ} {f : ℂ → ℝ} {c : ℝ} (h : ∀ w ∈ strip m, f (w + (2 * π : ℝ) * I) = f w + c)
    {w : ℂ} (hw : w ∈ strip m) (n : ℤ) : f (w + ((n * (2 * π) : ℝ) : ℂ) * I) = f w + n * c := by
  have h' := shift_int (m := m) (f := fun w => (f w : ℂ)) (c := (c : ℂ))
    (fun v hv => by simp only [h v hv]; push_cast; ring) hw n
  exact_mod_cast h'

/-- a periodic function with one limit on the inner edge has it uniformly -/
lemma uniform_inner {m : ℝ} (hm : 0 < m) {g : ℂ → ℝ} {c : ℝ}
    (hper : ∀ w ∈ strip m, g (w + (2 * π : ℝ) * I) = g w)
    (hlim : ∀ y : ℝ, Tendsto g (𝓝[strip m] ((y : ℂ) * I)) (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 m, ∀ w ∈ strip m, w.re < δ → |g w - c| < ε := by
  set V : Set ℂ := interior {w | w ∈ strip m → |g w - c| < ε} with hV
  set K : Set ℂ := (fun y : ℝ => (y : ℂ) * I) '' Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hKV : K ⊆ V := by
    rintro _ ⟨y, -, rfl⟩
    rw [hV, mem_interior_iff_mem_nhds]
    have h := (hlim y).eventually (ball_mem_nhds c hε)
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with w hw hws
    simpa [Real.dist_eq] using hw hws
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open isOpen_interior hKV
  refine ⟨min δ (m / 2), ⟨lt_min hδ (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩,
    fun w hw hwδ => ?_⟩
  set n := ⌊w.im / (2 * π)⌋ with hn
  set v := w + ((((-n : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * I with hv
  have hvre : v.re = w.re := by simp [hv]
  have hvim : v.im = w.im - n * (2 * π) := by simp [hv]; ring
  have hvs : v ∈ strip m := by
    show v.re ∈ Ioo 0 m
    rw [hvre]; exact hw
  have h2 := Real.two_pi_pos
  have h3 := Int.floor_le (w.im / (2 * π))
  have h4 := Int.lt_floor_add_one (w.im / (2 * π))
  rw [← hn, le_div_iff₀ h2] at h3
  rw [← hn, div_lt_iff₀ h2] at h4
  have hvim' : v.im ∈ Icc 0 (2 * π) := by
    rw [hvim]; exact ⟨by linarith, by linarith⟩
  have hvV : v ∈ V := by
    refine hsub (mem_thickening_iff.2 ⟨(v.im : ℂ) * I, ⟨v.im, hvim', rfl⟩, ?_⟩)
    have e : v - (v.im : ℂ) * I = (v.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_of_nonneg hvs.1.le, hvre]
    exact hwδ.trans_le (min_le_left _ _)
  have h := interior_subset hvV hvs
  have e : g v = g w := by
    have := per_int (m := m) (f := g) (c := 0) (fun u hu => by rw [add_zero]; exact hper u hu) hw (-n)
    rw [mul_zero, add_zero] at this
    exact this
  rwa [e] at h

/-! ### logarithms -/
lemma hasDerivAt_log_of_exp {U : Set ℂ} (hU : IsOpen U) {L f : ℂ → ℂ} {f' w0 : ℂ}
    (hL : ContinuousOn L U) (he : ∀ w ∈ U, Complex.exp (L w) = f w) (hw0 : w0 ∈ U)
    (hf : HasDerivAt f f' w0) : HasDerivAt L (f' / f w0) w0 := by
  have h0 : f w0 ≠ 0 := he w0 hw0 ▸ Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun w => L w0 + Complex.log (f w / f w0)) (f' / f w0) w0 := by
    have h2 : HasDerivAt (fun w => f w / f w0) (f' / f w0) w0 := hf.div_const _
    have h3 := h2.clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)
    rw [div_self h0, div_one] at h3
    exact h3.const_add _
  refine h1.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt L w0 := hL.continuousAt (hU.mem_nhds hw0)
  have h4 : ∀ᶠ w in 𝓝 w0, ‖L w - L w0‖ < π := by
    have h := Metric.continuousAt_iff'.1 hcont π Real.pi_pos
    simpa only [dist_eq_norm] using h
  filter_upwards [h4, hU.mem_nhds hw0] with w hw hwU
  have him : |(L w - L w0).im| < π := (Complex.abs_im_le_norm _).trans_lt hw
  rw [abs_lt] at him
  have e : f w / f w0 = Complex.exp (L w - L w0) := by
    rw [Complex.exp_sub, he w hwU, he w0 hw0]
  rw [e, Complex.log_exp him.1 him.2.le]
  ring

/-! ### a marked cut -/
/-- the logarithm of `stubMap` with the argument `refArg` -/
def logStub (K : AnnularCut) (w : ℂ) : ℂ := (Real.log ‖stubMap K w‖ : ℂ) + (refArg K w : ℂ) * I

structure CutFacts (K : AnnularCut) (α : ℝ → ℝ) : Prop where
  hm : 0 < K.modulus
  diff : DifferentiableOn ℂ (stubMap K) (strip K.modulus)
  ne : ∀ w ∈ strip K.modulus, stubMap K w ≠ 0
  lt : ∀ w ∈ strip K.modulus, ‖stubMap K w‖ < 1
  per : ∀ w ∈ strip K.modulus, stubMap K (w + (2 * π : ℝ) * I) = stubMap K w
  inj : ∀ w ∈ strip K.modulus, ∀ w' ∈ strip K.modulus, stubMap K w = stubMap K w' →
    ∃ j : ℤ, w' = w + ((j * (2 * π) : ℝ) : ℂ) * I
  tip : Tendsto (stubMap K) (𝓝[strip K.modulus] ((K.driver : ℂ) * I)) (𝓝 (cis ((refRay K).w K.time)))
  αdriver : α K.driver = (refRay K).w K.time
  argc : ContinuousOn (refArg K) (strip K.modulus)
  arg : ∀ w ∈ strip K.modulus, ArgOf (refArg K w) (stubMap K w)
  argper : ∀ w ∈ strip K.modulus, refArg K (w + (2 * π : ℝ) * I) = refArg K w - 2 * π
  argedge : ∀ y : ℝ, Tendsto (refArg K) (𝓝[strip K.modulus] ((y : ℂ) * I)) (𝓝 (α y))
  lift : Lift (strip K.modulus) (stubMap K) (refTurn K)
  turnper : ∀ w ∈ strip K.modulus, refTurn K (w + (2 * π : ℝ) * I) = refTurn K w - 2 * π
  turnedge : ∀ y : ℝ, Tendsto (fun w => refTurn K w - refArg K w)
    (𝓝[strip K.modulus] ((y : ℂ) * I)) (𝓝 π)

lemma cutFacts {K : AnnularCut} (hK : K.marked) : ∃ α, CutFacts K α := by
  have ht : IGBlueprint.QLines.TipRead K := hK.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, h9⟩ := IGBlueprint.QLines.ref_strip hK ht
  obtain ⟨α, -, -, -, hαd, -, -, ⟨hac, haa, -, hap, hal⟩, hbL, -, hbp, hbl⟩ := IGBlueprint.QLines.ref_data hK ht
  exact ⟨α, hK.2.2.2.1, h1, h2, h3, h4, h5, h9, hαd, hac, haa, hap, hal, hbL, hbp, hbl⟩
variable {K : AnnularCut} {α : ℝ → ℝ}

lemma deriv_stub_ne (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) : deriv (stubMap K) w ≠ 0 :=
  (F.lift.2 w hw).1

lemma stub_hasDerivAt (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) :
    HasDerivAt (stubMap K) (deriv (stubMap K) w) w :=
  (F.diff.differentiableAt ((strip_open _).mem_nhds hw)).hasDerivAt

lemma stub_deriv_cont (F : CutFacts K α) : ContinuousOn (deriv (stubMap K)) (strip K.modulus) :=
  (F.diff.deriv (strip_open _)).continuousOn

lemma exp_logStub (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) :
    Complex.exp (logStub K w) = stubMap K w := by
  have h := F.arg w hw
  unfold logStub
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h.1)]
  exact h.2.symm

lemma logStub_cont (F : CutFacts K α) : ContinuousOn (logStub K) (strip K.modulus) := by
  refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn ?_)
    ((Complex.continuous_ofReal.comp_continuousOn F.argc).mul continuousOn_const)
  exact F.diff.continuousOn.norm.log fun w hw => (norm_pos_iff.2 (F.ne w hw)).ne'

lemma logStub_hasDerivAt (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) :
    HasDerivAt (logStub K) (deriv (stubMap K) w / stubMap K w) w :=
  hasDerivAt_log_of_exp (strip_open _) (logStub_cont F) (fun _ h => exp_logStub F h) hw
    (stub_hasDerivAt F hw)

lemma logStub_re (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) : (logStub K w).re < 0 := by
  have e : (logStub K w).re = Real.log ‖stubMap K w‖ := by simp [logStub]
  rw [e]
  exact Real.log_neg (norm_pos_iff.2 (F.ne w hw)) (F.lt w hw)

lemma shift_mem {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (c : ℝ) : w + (c : ℂ) * I ∈ strip m := by
  show (w + (c : ℂ) * I).re ∈ Ioo 0 m
  have e : (w + (c : ℂ) * I).re = w.re := by simp
  rw [e]; exact hw

lemma logStub_inj (F : CutFacts K α) : InjOn (logStub K) (strip K.modulus) := by
  intro a ha b hb h
  have hs : stubMap K a = stubMap K b := by rw [← exp_logStub F ha, ← exp_logStub F hb, h]
  obtain ⟨j, hj⟩ := F.inj a ha b hb hs
  have h1 : refArg K b = refArg K a + j * (-(2 * π)) := by
    rw [hj]
    exact per_int (m := K.modulus) (f := refArg K) (c := -(2 * π))
      (fun v hv => by rw [F.argper v hv]; ring) ha j
  have h2 : refArg K a = refArg K b := by
    have := congrArg Complex.im h
    simpa [logStub] using this
  have h3 : (j : ℝ) * (2 * π) = 0 := by rw [mul_neg] at h1; linarith
  rw [hj, h3, Complex.ofReal_zero, zero_mul, add_zero]

lemma logStub_per (F : CutFacts K α) {w : ℂ} (hw : w ∈ strip K.modulus) :
    logStub K (w + (2 * π : ℝ) * I) = logStub K w - (2 * π : ℝ) * I := by
  unfold logStub
  rw [F.per w hw, F.argper w hw]; push_cast; ring

/-! ### the disk map -/
lemma exp_logs_const {S : Set ℂ} (hS : IsPreconnected S) {a b : ℂ → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (he : ∀ z ∈ S, Complex.exp (a z) = Complex.exp (b z)) {z0 z : ℂ} (hz0 : z0 ∈ S)
    (hz : z ∈ S) (h0 : a z0 = b z0) : a z = b z := by
  have hn : ∀ x ∈ S, ∃ n : ℤ, a x = b x + n * (2 * π * I) := fun x hx =>
    Complex.exp_eq_exp_iff_exists_int.1 (he x hx)
  have hre : (a z).re = (b z).re := by
    obtain ⟨n, hn⟩ := hn z hz
    rw [hn]; simp
  have him : (a z).im - (b z).im = (a z0).im - (b z0).im := by
    refine const_of_turns hS (f := fun x => (a x).im - (b x).im)
      ((Complex.continuous_im.comp_continuousOn ha).sub (Complex.continuous_im.comp_continuousOn hb))
      (x₀ := 0) (fun x hx => ?_) hz hz0
    obtain ⟨n, hn⟩ := hn x hx
    refine ⟨n, ?_⟩
    rw [hn]; simp
  rw [h0, sub_self, sub_eq_zero] at him
  exact Complex.ext hre him

/-! ### the grown cut -/
/-- the data of one step of growth -/
structure TurnGrown (I J : AnnularCut) (r : Radial) (t : ℝ≥0) (A : Curve) (m : ℤ) : Prop where
  hI : I.marked
  hJ : J.marked
  W : Continuous r.W
  r0 : r.W 0 = (refRay I).w I.time
  gen : (gluedRayJ I r).generated
  stub : I.stub = (gluedRayJ I r).prefixTo I.time
  arc : RadialArc I r t A
  outer : J.outer = I.outer
  join : J.stub = I.stub.join (A.map (I.logPoint ∘ value))
  grown : I.grownAlong A J
  word : (refRay J).w J.time = r.W t + turn m
variable {I J : AnnularCut} {r : Radial} {t : ℝ≥0} {A : Curve} {m : ℤ}

/-- the disk map of the step, `ζ_I = g ∘ ζ_J` through the physical point -/
lemma disk_read (G : TurnGrown I J r t A m) :
    diskGenerated r.W t ∧ (∀ u : ℝ≥0, diskGenerated r.W u) ∧
      ∀ w ∈ J.openStrip, ∀ v ∈ I.openStrip, I.logPoint v = J.logPoint w →
        stubMap J w ∈ D ∧ stubMap I v = radialInv r.W t (stubMap J w) := by
  have hTI : IGBlueprint.QLines.TipRead I := G.hI.2.2.2.2.2.2.2.1
  have hTJ : IGBlueprint.QLines.TipRead J := G.hJ.2.2.2.2.2.2.2.1
  obtain ⟨hgI, hsI, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec hTI
  obtain ⟨hgJ, hsJ, -⟩ : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hTJ
  have hin : ((gluedRayJ I r).inward I.time).W = r.W := inward_glued I r G.r0
  set e := gluedRayJ I r with he
  have htime : J.time = I.time + t := (word_driver I J G.hI G.hJ r G.W G.r0 G.gen G.stub t A G.arc G.join).1
  have hJe : J.stub = e.prefixTo J.time := by
    rw [htime, G.join]; exact stub_join_arc I G.hI G.gen hgI G.stub hsI rfl r G.W hin t A G.arc
  have htrI : (refRay I).trace I.time = e.trace I.time := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hgI I.time),
      ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (G.gen I.time), ← hsI, ← G.stub]
  have htrJ : (refRay J).trace J.time = e.trace J.time := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hgJ J.time),
      ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (G.gen J.time), ← hsJ, ← hJe]
  have hinvI : (refRay I).inv I.time = e.inv I.time := by unfold PlaneRay.inv; rw [htrI]
  have hinvJ : (refRay J).inv J.time = e.inv J.time := by unfold PlaneRay.inv; rw [htrJ]
  have hstep : ∀ u : ℝ≥0, e.step I.time u := fun u =>
    ((G.gen (I.time + u)).2.2.2 I.time (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl
  have hgen : ∀ u : ℝ≥0, diskGenerated r.W u := fun u => hin ▸ (hstep u).1
  refine ⟨hgen t, hgen, fun w hw v hv hvw => ?_⟩
  have hdomJ := logPoint_domainJ J G.hJ hgJ hsJ w hw
  have hrdJ : reciprocalDisk ((refRay J).trace J.time) J.time ((refRay J).inv J.time) :=
    ((hgJ J.time).2.2.2 J.time le_rfl).2.1.1
  have hxJ : ∃ q ∈ disc, (refRay J).inv J.time q = J.logPoint w := hrdJ.1.1.2.2.1.surjOn hdomJ
  have hjJ : (refRay J).j J.time (J.logPoint w) ∈ disc ∧
      (refRay J).inv J.time ((refRay J).j J.time (J.logPoint w)) = J.logPoint w := Classical.epsilon_spec hxJ
  obtain ⟨z, hz, hzx⟩ := hjJ.1
  have hstub : stubMap J w = z := by
    unfold stubMap; rw [← hzx]; rfl
  have hζD : stubMap J w ∈ D := by rw [hstub]; exact hz
  refine ⟨hζD, ?_⟩
  have hgD : radialInv r.W t (stubMap J w) ∈ D := IGBlueprint.Lib.RadSew.radialInv_mem_D G.W hζD
  have h1 : (refRay I).inv I.time (pt (radialInv r.W t (stubMap J w))) = J.logPoint w := by
    have h2 := (hstep t).2.2 (stubMap J w) (subset_closure hζD)
    have h3 : (e.inward I.time).inv t (stubMap J w) = radialInv r.W t (stubMap J w) := by
      change radialInv (e.inward I.time).W t (stubMap J w) = _
      rw [hin]
    rw [h3, ← hinvI, ← htime, ← hinvJ] at h2
    rw [← h2, hstub, hzx]
    exact hjJ.2
  have hdomI := logPoint_domainJ I G.hI hgI hsI v hv
  have hrdI : reciprocalDisk ((refRay I).trace I.time) I.time ((refRay I).inv I.time) :=
    ((hgI I.time).2.2.2 I.time le_rfl).2.1.1
  have hxI : ∃ q ∈ disc, (refRay I).inv I.time q = I.logPoint v := hrdI.1.1.2.2.1.surjOn hdomI
  have hjI : (refRay I).j I.time (I.logPoint v) ∈ disc ∧
      (refRay I).inv I.time ((refRay I).j I.time (I.logPoint v)) = I.logPoint v := Classical.epsilon_spec hxI
  have h4 : (refRay I).j I.time (I.logPoint v) = pt (radialInv r.W t (stubMap J w)) :=
    hrdI.1.1.2.2.1.injOn hjI.1 ⟨_, hgD, rfl⟩ (by rw [hjI.2, h1, hvw])
  change value ((refRay I).j I.time (I.logPoint v)) = _
  rw [h4]; rfl

/-- the argument of the old cut at the image of the end of the arc is the lifted tip -/
lemma end_limit (G : TurnGrown I J r t A m) {α : ℝ → ℝ} (F : CutFacts I α) :
    ∃ P : ℂ, value A.finish = P ∧ (∀ᶠ _ : ℂ in ⊤, True) ∧
      Tendsto (refArg I) (𝓝[I.openStrip] P) (𝓝 (radialCoverTip r.W t).re) := by
  obtain ⟨-, hgen, -⟩ := disk_read G
  obtain ⟨ht0, Pt, hPc, -, hPu, hPint, hcov, hA⟩ := G.arc
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hmul : ∀ s ∈ Icc (0 : ℝ) 1, s.toNNReal * t ∈ Icc 0 t := fun s hs =>
    ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩
  have hFc : ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * t))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      (hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmul)
  have hfin : value A.finish = Pt t := by
    rw [hA, ofFun_finish hFc, Real.toNNReal_one, one_mul]; rfl
  refine ⟨Pt t, hfin, Eventually.of_forall fun _ => trivial, ?_⟩
  set S : Set ℝ≥0 := {u | u ∈ Icc 0 t ∧ 0 < (Pt u).re} with hS
  have htS : t ∈ closure S := by
    by_contra hc
    rw [Metric.mem_closure_iff] at hc
    push Not at hc
    obtain ⟨ε, hε, hfar⟩ := hc
    have hε2 : ((ε / 2).toNNReal : ℝ) = ε / 2 := Real.coe_toNNReal _ (by linarith)
    have hpos : 0 < (ε / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
    have hlt : t - (ε / 2).toNNReal < t := tsub_lt_self ht0 hpos
    refine tip_leaves_circle hlt G.W (hgen _) (hgen t) fun v hv => ?_
    have hvt : v ∈ Icc 0 t := ⟨bot_le, hv.2⟩
    by_contra hn
    have hp := hPint v hvt.2 (not_le.1 hn)
    refine absurd (hfar v ⟨hvt, hp⟩) (not_le.2 ?_)
    have h1 : (t : ℝ) - ε / 2 < v := by
      have h3 : t < v + (ε / 2).toNNReal := lt_add_of_tsub_lt_right hv.1
      have h4 : (t : ℝ) < v + ε / 2 := by rw [← hε2]; exact_mod_cast h3
      linarith
    have h2 : (v : ℝ) ≤ t := by exact_mod_cast hv.2
    have hdist : dist t v = |(t : ℝ) - v| := rfl
    rw [hdist, abs_of_nonneg (by linarith)]
    linarith
  have hNB : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htS
  have hPstrip : ∀ u ∈ S, Pt u ∈ I.openStrip := fun u hu => ((hPu u hu.1.2).2 hu.2).1
  have hPt : Tendsto Pt (𝓝[S] t) (𝓝[I.openStrip] (Pt t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hPstrip⟩
    have h := hPc t ⟨bot_le, le_rfl⟩
    exact h.mono_left (nhdsWithin_mono _ fun u hu => hu.1)
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] (Pt t)) (𝓝 L') := by
    have hre := (hPu t le_rfl).1
    rcases hre.1.lt_or_eq with h | h
    · have hmem : Pt t ∈ strip I.modulus := ⟨h, hre.2⟩
      exact ⟨_, (F.argc _ hmem)⟩
    · have e : Pt t = (((Pt t).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← h]
      have h' := F.argedge (Pt t).im
      rw [← e] at h'
      exact ⟨α (Pt t).im, h'⟩
  have h1 : Tendsto (fun u => refArg I (Pt u)) (𝓝[S] t) (𝓝 L') := hL'.comp hPt
  have h2 : Tendsto (fun u => refArg I (Pt u)) (𝓝[S] t) (𝓝 (radialCoverTip r.W t).re) := by
    have h3 : Tendsto (fun u => (radialCoverTip r.W u).re) (𝓝[S] t) (𝓝 (radialCoverTip r.W t).re) :=
      ((Complex.continuous_re.comp hcov).tendsto t).mono_left nhdsWithin_le_nhds
    refine h3.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    exact (((hPu u hu.1.2).2 hu.2).2.2).symm
  rwa [tendsto_nhds_unique h1 h2] at hL'

end IGBlueprint.CutRefTurn

end

end
