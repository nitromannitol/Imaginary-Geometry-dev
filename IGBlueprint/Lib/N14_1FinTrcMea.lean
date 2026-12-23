import IGBlueprint.Lib.N14_1FinTrcDefs
import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N14_1FinTrnCov
import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N17_3FinRead
import IGBlueprint.Lib.N3_2Star
import IGBlueprint.Lib.N9_4FinRdr
import IGBlueprint.Lib.N10_9FinDet
import IGBlueprint.Lib.N19_2Ker

/-!
# Node 11.4 for models without returns: the pictures and the tests are measurable

`measurable_reading`, `measurableSet_pass`, `measurableSet_short`; `mem_cen`: the points of the picture of a window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N10_9Fin (aft measurable_aft after_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem continuous_anti : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange

theorem measurable_turn (e : End) : Measurable (turn e) := by
  cases e
  · exact measurable_id
  · exact N12_1Fin.measurable_rev.comp (N61_1.measurable_cmap continuous_anti)

theorem measurable_cen (n : ℕ) (e : End) : Measurable (cen n e) := (measurable_turn e).comp (measurable_moveHeight _)

theorem measurable_unc (n : ℕ) (e : End) : Measurable (unc n e) := (measurable_moveHeight _).comp (measurable_turn e)

theorem measurable_fromV {B : EndBox} (hB : B.valid) : Measurable B.fromV := by
  have e : B.fromV = fun c => aft (c, B.toV c) := funext fun c => after_eq (by
    obtain ⟨T, σ, h, -, -⟩ := N11_3Fin.exists_cut hB c
    exact ⟨σ, ⟨h.σ_mem.1, h.σ_mem.2.trans h.T_mem.2⟩, h.toV.symm⟩)
  rw [e]
  exact measurable_aft.comp (measurable_id.prodMk (N11_3Fin.meas_toV hB))

theorem measurable_cut (n : ℕ) {B : EndBox} (hB : B.valid) (e : End) : Measurable (cut n B e) :=
  (measurable_unc n e).comp ((measurable_fromV hB).comp (measurable_cen n e))

theorem measurable_reading (n : ℕ) {G : End → EndBox} (hG : ∀ e, (G e).valid) : Measurable (reading n G) :=
  (measurable_cut n (hG _) _).comp (measurable_cut n (hG _) _)

/-! ### The box on the ray -/

theorem ray_arg {θ : ℝ} (z : ℂ) : ((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I = ⟨θ / 32 * z.re, θ / 32 * z.im + θ⟩ := by
  apply Complex.ext <;> simp

theorem rayBox_valid {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) : (rayBox θ).valid := by
  have him : ∀ z ∈ EndBox.frame, 0 < θ / 32 * z.im + θ ∧ θ / 32 * z.im + θ < Real.pi := fun z hz => by
    obtain ⟨h2, h3⟩ := abs_le.1 hz.2
    constructor <;> nlinarith [Real.pi_pos]
  refine ⟨?_, fun z hz z' hz' h => ?_, ?_⟩
  · exact (continuous_logPoint.comp (by fun_prop)).continuousOn
  · have h2 : Complex.exp (((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ / 32 : ℝ) : ℂ) * z' + ((θ : ℝ) : ℂ) * Complex.I) := OnePoint.coe_injective h
    rw [ray_arg, ray_arg] at h2
    have h3 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by have := him z hz; linarith [Real.pi_pos]) (him z hz).2.le
      (by have := him z' hz'; linarith [Real.pi_pos]) (him z' hz').2.le h2
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp only at h4 h5
    have h6 : θ / 32 ≠ 0 := by positivity
    exact Complex.ext (mul_left_cancel₀ h6 h4) (mul_left_cancel₀ h6 (by linarith))
  · rintro _ ⟨z, hz, rfl⟩
    refine N17_2Chart.mem_half.2 ?_
    rw [ray_arg, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (him z hz).1 (him z hz).2)

theorem measurable_recR {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) (n : ℕ) : Measurable (recR θ n) :=
  measurable_reading n fun _ => rayBox_valid h0 h1

/-! ### The points of a picture -/

theorem anti_log (ζ : ℂ) : antiExchange (logPoint ζ) = logPoint (-(starRingEnd ℂ) ζ) := by
  unfold logPoint
  rw [N3_2.anti_pt (Complex.exp_ne_zero _), ← Complex.exp_neg, ← Complex.exp_conj, map_neg]

/-- The coordinate in the strip of a point of the picture. -/
def back (n : ℕ) (e : End) (ζ : ℂ) : ℂ := match e with
  | .bottom => ζ - n
  | .top => n - (starRingEnd ℂ) ζ

theorem back_im (n : ℕ) (e : End) (ζ : ℂ) : (back n e ζ).im = ζ.im := by cases e <;> simp [back]

theorem back_re (n : ℕ) (e : End) (ζ : ℂ) : (back n e ζ).re = lev n e - e.sign * ζ.re := by
  cases e <;> simp [back, lev, End.sign]; ring

theorem anti_anti (p : Sph) : antiExchange (antiExchange p) = p := by
  induction p using OnePoint.rec with
  | infty => exact (congrArg antiExchange N3_2.anti_pole).trans N3_2.anti_zero
  | coe z =>
    change antiExchange (antiExchange (pt z)) = pt z
    by_cases h : z = 0
    · subst h; rw [N3_2.anti_zero, N3_2.anti_pole]
    · rw [N3_2.anti_pt h, N3_2.anti_pt (by simpa using h)]; simp

theorem trace_rev' (c : Curve) : c.rev.trace = c.trace := N14_1.trace_rev_eq c

/-- **The points of the picture of a window.** -/
theorem mem_cen {n : ℕ} {e : End} {c : Curve} {ζ : ℂ} : logPoint ζ ∈ (cen n e c).trace ↔ logPoint (back n e ζ) ∈ c.trace := by
  have key : ∀ (h : ℝ) (ζ : ℂ), logPoint ζ ∈ (moveHeight h c).trace ↔ logPoint (ζ + h) ∈ c.trace := fun h ζ => by
    unfold moveHeight
    rw [N7_1C.trace_map c (N10_9Fin.dil_cont h)]
    constructor
    · rintro ⟨p, hp, e1⟩
      have e2 : p = logPoint (ζ + h) := by
        refine N61_1.dilation_injective (Real.exp_pos (-h)).ne' ?_
        rw [e1, N10_9Fin.dil_log]; congr 1; ring
      rwa [← e2]
    · intro hp
      exact ⟨_, hp, by rw [N10_9Fin.dil_log]; congr 1; ring⟩
  cases e
  · show logPoint ζ ∈ (moveHeight _ c).trace ↔ _
    rw [key]
    have : ζ + ((lev n .bottom : ℝ) : ℂ) = back n .bottom ζ := by simp [lev, End.sign, back]; ring
    rw [this]
  · show logPoint ζ ∈ ((moveHeight _ c).map antiExchange).rev.trace ↔ _
    rw [trace_rev', N7_1C.trace_map _ continuous_anti]
    have h1 : logPoint ζ ∈ antiExchange '' (moveHeight (lev n .top) c).trace ↔
        antiExchange (logPoint ζ) ∈ (moveHeight (lev n .top) c).trace :=
      ⟨by rintro ⟨p, hp, e1⟩; rwa [← e1, anti_anti], fun h => ⟨_, h, anti_anti _⟩⟩
    rw [h1, anti_log, key]
    have : -(starRingEnd ℂ) ζ + ((lev n .top : ℝ) : ℂ) = back n .top ζ := by simp [lev, End.sign, back]; ring
    rw [this]

/-! ### The tests are measurable -/

theorem isOpen_nbr (σ : ℝ) (c : Curve) : IsOpen (nbr σ c) := by
  have e : nbr σ c = ⋃ p ∈ c.trace, sBall p σ := by
    ext q; simp only [mem_iUnion, exists_prop]; rfl
  rw [e]
  exact isOpen_biUnion fun p _ => isOpen_lt (N19_2.continuous_sdist_right p) continuous_const

theorem isOpen_log {S : Set ℂ} (hS : IsOpen S) : IsOpen (logPoint '' S) := by
  have e : logPoint '' S = pt '' (Complex.exp '' S) := by rw [image_image]; rfl
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ hS)

theorem isOpen_lext (σ a : ℝ) (Γ : Curve) (G : EndBox) : IsOpen (lext σ a Γ G) := (N14_1.isOpen_low _).union (isOpen_nbr _ _)

theorem isOpen_lextS (σ a : ℝ) (Γ : Curve) (G : EndBox) : IsOpen (lextS σ a Γ G) := (isOpen_lext σ a Γ G).union isOpen_interior

theorem topZone_area (G : EndBox) : topZone G ⊆ G.area := interior_subset.trans (image_mono fun _ hz => hz.1)

theorem tipZone_area (G : EndBox) : tipZone G ⊆ G.area := interior_subset.trans (image_mono fun _ hz => hz.1)

theorem isOpen_lrec (σ a : ℝ) (Γ : Curve) (G : EndBox) : IsOpen (lrec σ a Γ G) :=
  (N14_1.isOpen_high _).union ((isOpen_nbr _ _).union isOpen_interior)

theorem isOpen_rext (a θ : ℝ) : IsOpen (rext a θ) := (N14_1.isOpen_low _).union (isOpen_log
  ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)))

theorem isOpen_rrec (a θ : ℝ) : IsOpen (rrec a θ) := (N14_1.isOpen_high _).union (isOpen_log
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)))

/-- The curves inside an open set. -/
theorem measurableSet_in {U : Set Sph} (hU : IsOpen U) : MeasurableSet {c : Curve | c.trace ⊆ U} := by
  have e : {c : Curve | c.trace ⊆ U} = {c : Curve | Disjoint c.trace Uᶜ} := by
    ext c; exact disjoint_compl_right_iff_subset.symm
  rw [e]
  exact N19_1Rep.meas_miss hU.isClosed_compl

/-- For the curves in the middle of the box the condition `Tame` is closed. -/
theorem measurableSet_tame {G : EndBox} (hG : G.valid) (β α : ℝ) : MeasurableSet
    ({c : Curve | c.trace ⊆ G.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}} ∩ {c | Tame G β α c}) := by
  set M := G.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} with hM
  have op : ∀ V : Set ℂ, IsOpen V → IsOpen (G.F '' (N14_1FinTrcInn.ins ∩ V)) := fun V hV => by
    have hp : ∀ z ∈ EndBox.frame, G.F z ≠ pole := fun z hz h => by
      obtain ⟨w, -, e⟩ := hG.2.2 ⟨z, hz, rfl⟩
      exact OnePoint.coe_ne_infty w (e.trans h)
    have hv : ∀ z ∈ EndBox.frame, pt (value (G.F z)) = G.F z := fun z hz => N17_2Chart.pt_value (hp z hz)
    have hs : N14_1FinTrcInn.ins ∩ V ⊆ EndBox.frame := inter_subset_left.trans N14_1FinTrcInn.ins_sub
    have hc : ContinuousOn (fun z => value (G.F z)) EndBox.frame := fun z hz => by
      have h1 : ContinuousAt value (G.F z) := by
        rw [← hv z hz]
        exact (OnePoint.continuousAt_coe).2 (by
          show ContinuousAt (fun w : ℂ => value (pt w)) _
          exact continuousAt_id)
      exact h1.comp_continuousWithinAt (hG.1 z hz)
    have h1 : IsOpen ((fun z => value (G.F z)) '' (N14_1FinTrcInn.ins ∩ V)) :=
      N14_1FinTrcInn.open_image (N14_1FinTrcInn.ins_open.inter hV) (hc.mono hs) fun z hz w hw h =>
        hG.2.1 (hs hz) (hs hw) (by rw [← hv z (hs hz), ← hv w (hs hw)]; exact congrArg pt h)
    have h2 : G.F '' (N14_1FinTrcInn.ins ∩ V) = pt '' ((fun z => value (G.F z)) '' (N14_1FinTrcInn.ins ∩ V)) := by
      rw [image_image]; exact image_congr fun z hz => (hv z (hs hz)).symm
    rw [h2]
    exact OnePoint.isOpenMap_coe _ h1
  have key : ∀ (V : Set ℂ) (p : Sph), p ∈ M → (p ∈ G.F '' {z ∈ EndBox.frame | z ∈ V} ↔ p ∈ G.F '' (N14_1FinTrcInn.ins ∩ V)) := by
    rintro V _ ⟨z, ⟨hz, h1, h2⟩, rfl⟩
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    constructor
    · rintro ⟨z', ⟨hz', h3⟩, e⟩
      have := hG.2.1 hz' hz e
      subst this
      exact ⟨z', ⟨⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith, by linarith⟩, h3⟩, rfl⟩
    · rintro ⟨z', ⟨hz', h3⟩, e⟩
      exact ⟨z', ⟨N14_1FinTrcInn.ins_sub hz', h3⟩, e⟩
  let O : Set (Sph × Sph × Sph) := {q | q.1 ∈ G.F '' (N14_1FinTrcInn.ins ∩ {z | α < z.re}) ∧ q.2.1 ∈ G.F '' (N14_1FinTrcInn.ins ∩ {z | z.re < β})}
  have hO : IsOpen O := ((op _ (isOpen_lt continuous_const Complex.continuous_re)).preimage continuous_fst).inter
    ((op _ (isOpen_lt Complex.continuous_re continuous_const)).preimage (continuous_fst.comp continuous_snd))
  have fc : IsClosed EndBox.frame := N11_3Fin.frame_compact.isClosed
  have hMc : IsClosed M := ((N11_3Fin.frame_compact.of_isClosed_subset (fc.inter ((isClosed_le (continuous_abs.comp
    Complex.continuous_im) continuous_const).inter (isClosed_Icc.preimage Complex.continuous_re))) fun z hz => hz.1).image_of_continuousOn
      (hG.1.mono fun z hz => hz.1)).isClosed
  have e : ({c : Curve | c.trace ⊆ M} ∩ {c | Tame G β α c}) = {c | c.trace ⊆ M} ∩ {c | N10_9Fin.Occ c.rep O}ᶜ := by
    ext c
    refine and_congr_right fun hc => ?_
    have hc : c.trace ⊆ M := hc
    constructor
    · rintro h ⟨s, u, t, h1, h2, h3, h4⟩
      refine h s u s.2.1 h1 u.2.2 ?_ ?_
      · rw [N17_2Chart.run_coe]; exact (key {z | α < z.re} _ (hc ⟨s, s.2, N17_2Chart.run_coe c s⟩)).2 h3
      · rw [N17_2Chart.run_coe]; exact (key {z | z.re < β} _ (hc ⟨u, u.2, N17_2Chart.run_coe c u⟩)).2 h4
    · intro h s t h0 h1 h2 h3 h4
      have is : s ∈ unitInterval := ⟨h0, h1.trans h2⟩
      have it : t ∈ unitInterval := ⟨h0.trans h1, h2⟩
      refine h ⟨⟨s, is⟩, ⟨t, it⟩, ⟨t, it⟩, h1, le_rfl, ?_, ?_⟩
      · have := (key {z | α < z.re} _ (hc ⟨s, is, rfl⟩)).1 h3
        rwa [N17_2Chart.run_coe c ⟨s, is⟩] at this
      · have := (key {z | z.re < β} _ (hc ⟨t, it, rfl⟩)).1 h4
        rwa [N17_2Chart.run_coe c ⟨t, it⟩] at this
  rw [e]
  exact ((N17_2Chart.isClosed_traceIn hMc).inter (N10_9Fin.Ts.isOpen_occ hO).isClosed_compl).measurableSet

theorem measurableSet_pass {G : EndBox} (hG : G.valid) {U : Set Sph} (hU : IsOpen U) :
    MeasurableSet {X : Curve | Pass G U X} := by
  have cl : ∀ S : Set ℂ, S ⊆ EndBox.frame → IsClosed S → IsClosed (G.F '' S) := fun S h1 h2 =>
    (((N11_3Fin.frame_compact.of_isClosed_subset h2 h1)).image_of_continuousOn (hG.1.mono h1)).isClosed
  have a1 : MeasurableSet {X : Curve | G.exterior (G.toV X)} :=
    (N11_3Fin.meas_exterior hG).preimage (N11_3Fin.meas_toV hG)
  have a2 : MeasurableSet {X : Curve | (G.toV X).trace ⊆ U} := (measurableSet_in hU).preimage (N11_3Fin.meas_toV hG)
  have fc : IsClosed EndBox.frame := N11_3Fin.frame_compact.isClosed
  have a3 : MeasurableSet {X : Curve | (G.crossing X).trace ⊆ G.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}} :=
    (N17_2Chart.isClosed_traceIn (cl _ (fun z hz => hz.1) (fc.inter ((isClosed_le (continuous_abs.comp Complex.continuous_im)
      continuous_const).inter (isClosed_Icc.preimage Complex.continuous_re))))).measurableSet.preimage (N11_3Fin.meas_crossing hG)
  have mF : Measurable G.fromW := N11_3Fin.meas_fromW hG
  have a4 : MeasurableSet {X : Curve | G.center (G.fromW X)} :=
    ((((N11_3Fin.w_closed hG).preimage N4_3Start.continuous_start).measurableSet).inter (N19_1Rep.meas_miss
      (cl {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} (fun z hz => hz.1) (fc.inter ((isClosed_le Complex.continuous_re
        continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)))))).preimage mF
  have a5 : MeasurableSet {X : Curve | Disjoint (G.fromW X).trace G.v} :=
    (N19_1Rep.meas_miss (N11_3Fin.v_closed hG)).preimage mF
  have a6 := (measurableSet_tame hG (1 / 4) (3 / 8)).preimage (N11_3Fin.meas_crossing hG)
  have a7 := (measurableSet_tame hG (7 / 4) (15 / 8)).preimage (N11_3Fin.meas_crossing hG)
  convert a1.inter (a2.inter (a3.inter (a4.inter (a5.inter (a6.inter a7))))) using 1
  ext X
  constructor
  · intro h
    have h : Pass G U X := h
    exact ⟨h.ext, h.out, h.mid, h.inn, h.off, ⟨h.mid, h.tameV⟩, h.mid, h.tameW⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6.2, h7.2⟩

/-- Both tests have this form. -/
theorem measurableSet_test {G : End → EndBox} (hG : ∀ e, (G e).valid) {U V : End → Set Sph} (hU : ∀ e, IsOpen (U e))
    (hV : ∀ e, IsOpen (V e)) (n : ℕ) : MeasurableSet {x : Curve | ∀ e, Pass (G e) (U e) (cen n e x) ∧
      ((G e).fromW (cen n e (reading n G x))).trace ⊆ V e} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun e => ((measurable_cen n e) (measurableSet_pass (hG e) (hU e))).inter
    (((N11_3Fin.meas_fromW (hG e)).comp ((measurable_cen n e).comp (measurable_reading n hG))) (measurableSet_in (hV e)))

theorem measurableSet_short (a σ : ℝ) (γ : End → Curve) {G : End → EndBox} (hG : ∀ e, (G e).valid) (n : ℕ) :
    MeasurableSet (Short a σ γ G n) := measurableSet_test hG (fun _ => isOpen_lextS _ _ _ _) (fun _ => isOpen_lrec _ _ _ _) n

theorem measurableSet_rightT (a : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) (n : ℕ) : MeasurableSet (RightT a θ n) :=
  measurableSet_test (fun _ => rayBox_valid h0 h1) (fun _ => isOpen_rext a θ) (fun _ => isOpen_rrec a θ) n

/-- A filled curve leaves room in both windows. -/
theorem Filled.roomy {a θ : ℝ} {n : ℕ} {z : Curve} (h : Filled a θ n z) : Roomy a θ n z := by
  intro e ζ h1 h2 h3 h4
  refine h.clear (back n e ζ) (by rw [back_im]; exact h1) (by rw [back_im]; exact h2) ?_ (mem_cen.1 h4)
  rw [back_re]
  obtain ⟨h5, h6⟩ := abs_le.1 h3
  cases e
  · simp only [lev, End.sign]; exact le_trans (by linarith) (neg_le_abs _)
  · simp only [lev, End.sign]; exact le_trans (by linarith) (le_abs_self _)

end IGBlueprint.Lib.N14_1FinTrc
