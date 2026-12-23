import IGBlueprint.Lib.N79_1RulCalClk
import IGBlueprint.Lib.N79_1RulCalRay
import IGBlueprint.Lib.N79_1RulBasShf

/-!
# Node 79.1, `CalNear`: the heights along a line of the edge

`runs_turn`: along an edge line the turn of the line is the turn of the path of the stage minus a quarter turn, plus one whole number `m` of turns.
`runs_hold`: at each time in the open strip the angular field has the flow line heights of the line, with this `m`. `runs_zero`: for the line from the
start, `m = 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half E map_facts edge_diff edge_inj in_strip maps_window)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N79_1RulBas (add_diff add_inj)
open IGBlueprint.Lib.N79_1Clo (halfDisc_le)
open IGBlueprint.Lib.N79_1 (points_disc)
open IGBlueprint.Lib.N62_8Fin (Banked Carries fromRoot banked_carry)
open IGBlueprint.Lib.N66_1Fin (reoff)
open IGBlueprint.Lib.N29_1 (ProperLine)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c ε y : ℝ} {h : Fld I.window} {A : Curve} {a b : ℝ} {g : HField} {Y : Stage} {κ : ℝ → ℝ}
  {M : ℝ} {W : ℂ} {m : ℤ} {u : ℝ}

theorem argOf_quarter {t : ℝ} {z : ℂ} (h : ArgOf t z) : ArgOf (t - π / 2) (-Complex.I * z) := by
  have h1 : ArgOf (-(π / 2)) (-Complex.I) := by
    refine ⟨neg_ne_zero.2 Complex.I_ne_zero, ?_⟩
    rw [norm_neg, Complex.norm_I, cis]
    push_cast
    rw [show -((π : ℂ) / 2) * Complex.I = -((π : ℂ) / 2 * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, one_mul]
  have := N29_1.argOf_product h1 h
  rwa [show -(π / 2) + t = t - π / 2 by ring] at this

/-- The path of the stage as a passage. -/
theorem Held.secants {k x θ : ℝ} (hY : Held k x θ g Y) : liftedSecants (Ico 0 1) (value ∘ Y.path.run) (boundaryPassage k 0 Y.path).arg ∧
    ∀ t ∈ Ioo (0:ℝ) 1, (boundaryPassage k 0 Y.path).arg 0 t = (value (Y.path.run t) - value (Y.path.run 0)).arg := by
  have him : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (value (Y.path.run t)).im := fun t ht =>
    N10_8Fin.mem_closed.1 (by rw [N79_1Cross.pt_value (hY.finite t ⟨ht.1.le, ht.2⟩)]; exact hY.upper ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  obtain ⟨h1, h2, -⟩ := N27_4.boundaryPassage_spec (k := k) (θ := 0) hY.finite (hY.simple.mono Ico_subset_Icc_self) (by rw [hY.start]; rfl) him
  exact ⟨h1, h2⟩

/-- **The turn along a line of the edge.** -/
theorem runs_turn (gr : Graph M A W) {k x θ : ℝ} (hY : Held k x θ g Y) (R : Runs A Y c ε y a b κ) (hab : a < b) :
    ∃ m : ℤ, ∀ r w : ℝ, a ≤ r → r < w → w < b →
      (full p s 0 A).arg r w = (boundaryPassage k 0 Y.path).arg (κ r) (κ w) - π / 2 + fullTurn * m := by
  have h1 := (N29_1.logSecants_spec gr.proper).1
  have h2 := hY.secants.1
  set D : Set (ℝ × ℝ) := {e | a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < b} with hD
  have hin : ∀ e ∈ D, e.1 ∈ Ico a b ∧ e.2 ∈ Ico a b := fun e he => ⟨⟨he.1, he.2.1.trans he.2.2⟩, he.1.trans he.2.1.le, he.2.2⟩
  have hc : Convex ℝ D := by
    intro e he f hf α β hα hβ hαβ
    obtain ⟨e1, e2, e3⟩ := he
    obtain ⟨f1, f2, f3⟩ := hf
    show a ≤ α * e.1 + β * f.1 ∧ α * e.1 + β * f.1 < α * e.2 + β * f.2 ∧ α * e.2 + β * f.2 < b
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    refine ⟨by nlinarith, ?_, ?_⟩
    · rcases hα.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left e2 h, mul_le_mul_of_nonneg_left f2.le hβ]
    · rcases hα.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left e3 h, mul_le_mul_of_nonneg_left f3.le hβ]
  have hmap : ∀ e ∈ D, (κ e.1, κ e.2) ∈ secantDomain (Ico 0 1) := fun e he =>
    ⟨R.time _ (hin e he).1, R.time _ (hin e he).2, R.mono (hin e he).1 (hin e he).2 he.2.1⟩
  have hne : D.Nonempty := ⟨((a + (a + b) / 2) / 2, (a + b) / 2), by constructor <;> [skip; constructor] <;> dsimp only <;> linarith⟩
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (f := Function.uncurry (logSecants univ (N79_1Cross.ext A)))
    (g := fun e => (boundaryPassage k 0 Y.path).arg (κ e.1) (κ e.2) - π / 2) (B := fun e => N79_1Cross.ext A e.2 - N79_1Cross.ext A e.1) hc.isPreconnected hne
    (h1.1.mono fun e he => ⟨trivial, trivial, he.2.1⟩)
    ((h2.1.comp (f := fun e : ℝ × ℝ => (κ e.1, κ e.2)) ((R.cont.comp continuousOn_fst fun e he => (hin e he).1).prodMk
      (R.cont.comp continuousOn_snd fun e he => (hin e he).2)) hmap).sub continuousOn_const)
    (fun e he => h1.2 e ⟨trivial, trivial, he.2.1⟩) (fun e he => by
      have h3 := argOf_quarter (h2.2 _ (hmap e he))
      have e1 := R.pos _ (hin e he).1
      have e2 := R.pos _ (hin e he).2
      convert h3 using 1
      rw [e1, e2]; simp only [Function.comp]; ring)
  refine ⟨m, fun r w h3 h4 h5 => ?_⟩
  rw [(gr.line s 0).arg]
  have : logSecants univ (full p s 0 A).pos = logSecants univ (N79_1Cross.ext A) := congrArg _ (funext fun t => full_pos t)
  rw [this]
  exact hm (r, w) ⟨h3, h4, h5⟩

/-- **The heights along a line of the edge.** -/
theorem runs_hold (hp : p.good) (hI : I.marked) (hε : 2 * ε < min π I.modulus) (h0 : 0 < ε) (gr : Graph M A W)
    (he : restrictField (halfDisc c ε) g = I.edgeField p h c ε) (hY : Held p.q (-y) (pathAngle p s) g Y) (R : Runs A Y c ε y a b κ)
    (hm : ∀ r w : ℝ, a ≤ r → r < w → w < b →
      (full p s 0 A).arg r w = (boundaryPassage p.q 0 Y.path).arg (κ r) (κ w) - π / 2 + fullTurn * m)
    (hu : u ∈ Ioo a b) (hs : N79_1Cross.ext A u ∈ I.openStrip) : Hold p I s A h u m := by
  have hop : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hop _ hs
  set r := min ρ 1 with hr
  have hr0 : 0 < r := lt_min hρ one_pos
  set w := N79_1Cross.ext A u with hw
  have hO : ball w r ⊆ I.openStrip := (ball_subset_ball (min_le_left _ _)).trans hball
  have hrπ : 2 * r < π := by linarith [min_le_right ρ 1, Real.pi_gt_three]
  refine ⟨w, r, hO, hrπ, mem_ball_self hr0, ?_⟩
  have hme : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hbig : points (halfDisc c ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [halfDisc_eq] at hz
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  set f : ℂ → ℂ := fun ζ => -Complex.I * (ζ + ((-y : ℝ) : ℂ)) with hf
  have hfd : Differentiable ℂ f := (differentiable_id.add_const _).const_mul _
  have hfi : Function.Injective f := fun ζ ζ' e => by
    have := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e
    exact add_right_cancel this
  set V : Window := ⟨(fun ζ : ℂ => ζ + ((-y : ℝ) : ℂ)) ⁻¹' points (halfDisc c ε) ∩ f ⁻¹' ball w r,
    ((halfDisc c ε).isOpen.preimage (continuous_id.add continuous_const)).inter (isOpen_ball.preimage hfd.continuous)⟩ with hV
  have v1 : MapsTo (fun ζ : ℂ => ζ + ((-y : ℝ) : ℂ)) (points V) (points (halfDisc c ε)) := fun ζ hζ => hζ.1
  have v2 : MapsTo f (points V) (ball w r) := fun ζ hζ => hζ.2
  have v3 : V ≤ hWin := fun ζ hζ => by
    have h1 : 0 < (ζ + ((-y : ℝ) : ℂ)).im := halfDisc_le c ε (v1 hζ)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    exact h1
  have hχ : pathAngle p s * chi p.q = if s then p.d else 0 := by
    have hσ' : chi p.q ≠ 0 := (IGBlueprint.Lib.N28_4Fin.chi_pos' (show flowing p.q from hp.1)).ne'
    unfold AnnularCut.pathAngle
    split_ifs
    · field_simp
    · ring
  have hκ : κ u ∈ Ioo (0:ℝ) 1 := by
    have h1 := R.time u ⟨hu.1.le, hu.2⟩
    exact ⟨(R.time a ⟨le_rfl, hu.1.trans hu.2⟩).1.trans_lt (R.mono ⟨le_rfl, hu.1.trans hu.2⟩ ⟨hu.1.le, hu.2⟩ hu.1), h1.2⟩
  have hre : ∀ t ∈ Ico a b, (N79_1Cross.ext A t).re = (value (Y.path.run (κ t))).im := fun t ht => by
    rw [R.pos t ht]; simp
  have hhalf : Y.path.run (κ u) ∈ half := by
    have h1 : 0 < (value (Y.path.run (κ u))).im := by rw [← hre u ⟨hu.1.le, hu.2⟩]; exact hs.1
    exact ⟨_, h1, N79_1Cross.pt_value (hY.finite _ ⟨hκ.1.le, hκ.2⟩)⟩
  have hcont : Continuous (N79_1Cross.ext A) := gr.proper.cont
  set J : Set ℝ := Ioo a b ∩ N79_1Cross.ext A ⁻¹' ball w r with hJ
  have hJu : J ∈ 𝓝 u := inter_mem (Ioo_mem_nhds hu.1 hu.2) (hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0)))
  have hsub : J ⊆ Ico a b := fun t ht => ⟨ht.1.1.le, ht.1.2⟩
  have hff : ∀ t ∈ J, f (value (Y.path.run (κ t))) = N79_1Cross.ext A t := fun t ht => (R.pos t (hsub ht)).symm
  have C : Carries p.q (pathAngle p s * chi p.q) (points V) f (fun _ _ => -(π / 2))
      (reoff (full p s 0 A) (-(if s then p.d else 0) - m * (fullTurn * chi p.q))) (boundaryPassage p.q 0 Y.path) J κ := by
    refine ⟨fun t _ => trivial, fun t ht => ?_, R.mono.mono hsub, R.cont.mono hsub, fun t ht => ⟨⟨?_, ?_⟩, ?_⟩, fun t ht t' ht' htt => ?_⟩
    · have h1 := R.time t (hsub ht)
      exact ⟨(R.time a ⟨le_rfl, hu.1.trans hu.2⟩).1.trans_lt (R.mono ⟨le_rfl, hu.1.trans hu.2⟩ (hsub ht) ht.1.1), h1.2⟩
    · show value (Y.path.run (κ t)) + ((-y : ℝ) : ℂ) ∈ points (halfDisc c ε)
      rw [halfDisc_eq, mem_half]
      refine ⟨by simpa using (R.near t (hsub ht)).2, ?_⟩
      rw [Complex.add_im, Complex.ofReal_im, add_zero, ← hre t (hsub ht)]
      exact (hO ht.2).1
    · show f (value (Y.path.run (κ t))) ∈ ball w r
      rw [hff t ht]; exact ht.2
    · show f (value (Y.path.run (κ t))) = (full p s 0 A).pos t
      rw [hff t ht, full_pos]
    · show -(if s then p.d else 0) - m * (fullTurn * chi p.q) + pathAngle p s * chi p.q + chi p.q * (full p s 0 A).arg t t' =
        -0 * chi p.q + chi p.q * ((boundaryPassage p.q 0 Y.path).arg (κ t) (κ t') + -(π / 2))
      rw [hm t t' (hsub ht).1 htt (hsub ht').2, hχ]; ring
  have hpair : PairLift (points V) f fun _ _ => -(π / 2) := by
    refine ⟨continuousOn_const, fun z _ z' _ hz => ⟨?_, rfl⟩⟩
    have h1 : (f z' - f z) / (z' - z) = -Complex.I * 1 := by
      rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hz))]; simp only [hf]; ring
    rw [h1]
    have := argOf_quarter (t := 0) (z := 1) ⟨one_ne_zero, by simp [cis]⟩
    rwa [zero_sub] at this
  refine banked_carry (W := hWin) (h' := fromRoot p.q (-y) (pathAngle p s) g) (β := fun _ => -(π / 2)) v3 hfd.differentiableOn hfi.injOn
    (by rw [points_disc]; exact v2) continuousOn_const hpair (fun _ _ => tendsto_const_nhds) ?_ C hJu rfl (hY.banked _ hκ hhalf)
  -- the field in the chart
  have hst : ∀ ζ ∈ points V, -Complex.I * (ζ + ((-y : ℝ) : ℂ)) ∈ I.openStrip := fun ζ hζ => hO (v2 hζ)
  have hco := N79_1RulMet.corr_cont p hI
  have l1 : restrictField V (fromRoot p.q (-y) (pathAngle p s) g) =
      pullAdd V (fun ζ => ζ + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) (I.edgeField p h c ε) := by
    unfold fromRoot
    rw [N21_2.restrictField_pullAdd v3 (add_diff _ _) (add_inj _ _) (N79_1RulBas.add_maps _) continuousOn_const, ← he,
      N27_3.pullAdd_restrict_any v1 (halfDisc_le c ε) (add_diff _ _) (add_inj _ _) continuousOn_const]
  have l2 := N4_6FieldCompose.pullAdd_comp (U := I.window) (V := halfDisc c ε) (W := V) (f := fun ζ => E I (-Complex.I*ζ))
    (a := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
    ((edge_diff hI hme).mono hbig) ((edge_inj hI hε).mono hbig) (fun ζ hζ => maps_window hI (in_strip hme (hbig hζ)))
    ((hco.comp (by fun_prop) fun ζ hζ => in_strip hme (hbig hζ)).add continuousOn_const) (add_diff (-y) _) (add_inj (-y) _) v1
    (b := fun _ => pathAngle p s * chi p.q) continuousOn_const h
  have hOp : points (win (ball w r)) = ball w r := points_disc _ _
  have l3 := N4_6FieldCompose.pullAdd_comp (U := I.window) (V := win (ball w r)) (W := V) (f := E I)
    (a := fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) ((map_facts hI).1.mono (by rw [hOp]; exact hO)) (by rw [hOp]; exact inj_disc hI hrπ hO)
    ((maps_window hI).mono_left (by rw [hOp]; exact hO)) (hco.mono (by rw [hOp]; exact hO)) (g := f) hfd.differentiableOn hfi.injOn
    (by rw [hOp]; exact v2) (b := fun _ => -chi p.q * -(π / 2)) continuousOn_const h
  have hca : ContinuousOn (fun z => (-γ p*(I.diskLift (f z)).im-chi p.q*I.diskTurn (f z)) + -chi p.q * -(π / 2)) (points V) :=
    (hco.comp hfd.continuous.continuousOn hst).add continuousOn_const
  have l4 := N21_2Fin.pullAdd_shift (U := I.window) (V := V) (f := E I ∘ f) ((map_facts hI).1.comp hfd.differentiableOn hst)
    ((inj_disc hI hrπ hO).comp hfi.injOn v2) (fun ζ hζ => maps_window hI (hst ζ hζ)) hca 0 (-(pathAngle p s * chi p.q))
    (g' := fun ζ => -γ p*(I.diskLift (f ζ)).im-chi p.q*I.diskTurn (f ζ)+π*chi p.q/2 + pathAngle p s * chi p.q)
    (fun ζ _ => by dsimp only; ring) h
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at l4
  rw [l1]
  refine l2.trans (l4.trans ?_)
  rw [← l3]; rfl

/-- From the start the turn of the line is at most a quarter turn. -/
theorem start_arg (gr : Graph M A W) {w : ℝ} (hw : 0 < w) : |(full p s 0 A).arg 0 w| ≤ π / 2 := by
  have hL := N29_1.logSecants_spec gr.proper
  have ea : (full p s 0 A).arg = logSecants univ (N79_1Cross.ext A) := rfl
  rw [ea]
  set f := N79_1Cross.ext A with hf
  have hc : Continuous f := gr.proper.cont
  have hre : ∀ v < 0, 0 < (f w - f v).re := fun v hv => by
    rw [Complex.sub_re, gr.re_neg hv]; linarith [gr.re_nonneg hw.le]
  have hcl : ContinuousOn (fun v => logSecants univ f v w) (Iio w) :=
    hL.1.1.comp (f := fun v : ℝ => (v, w)) (by fun_prop) fun v hv => ⟨trivial, trivial, hv⟩
  have hc1 : ContinuousOn (fun v => logSecants univ f v w) (Iio 0) := hcl.mono fun v hv => lt_trans (show v < 0 from hv) hw
  have hc2 : ContinuousOn (fun v => (f w - f v).arg) (Iio 0) := fun v hv =>
    ((Complex.continuousAt_arg (Or.inl (hre v hv))).comp (f := fun v => f w - f v) (by fun_prop)).continuousWithinAt
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun v => f w - f v) isPreconnected_Iio ⟨-1, by norm_num⟩ hc1 hc2
    (fun v hv => hL.1.2 (v, w) ⟨trivial, trivial, lt_trans (show v < 0 from hv) hw⟩)
    (fun v hv => N27_1Fin.argOf_arg fun e => by have := hre v hv; rw [e] at this; simp at this)
  obtain ⟨v, h1, h2⟩ := ((hL.2 w).and (eventually_lt_atBot 0)).exists
  have h3 := hk v h2
  rw [h1] at h3
  have hb : ∀ v ∈ Iio (0:ℝ), |logSecants univ f v w| ≤ π / 2 := fun v hv => by
    rw [hk v hv, show fullTurn * (k : ℝ) = 0 by linarith, add_zero]
    exact Complex.abs_arg_le_pi_div_two_iff.2 (hre v hv).le
  have ht : Tendsto (fun v => |logSecants univ f v w|) (𝓝[<] 0) (𝓝 |logSecants univ f 0 w|) :=
    ((hcl.continuousAt (Iio_mem_nhds hw)).abs.tendsto).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono hb)

/-- **The line from the start has the whole number `0`.** -/
theorem runs_zero (gr : Graph M A (y * Complex.I)) {k x θ : ℝ} (hY : Held k x θ g Y) (R : Runs A Y c ε y 0 b κ) (hb : 0 < b)
    (hm : ∀ r w : ℝ, 0 ≤ r → r < w → w < b →
      (full p s 0 A).arg r w = (boundaryPassage k 0 Y.path).arg (κ r) (κ w) - π / 2 + fullTurn * m) : m = 0 := by
  have h00 : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  have h0 := R.time 0 h00
  have hκ : κ 0 = 0 := by
    have h1 := R.pos 0 h00
    rw [gr.ext_zero] at h1
    have h2 : value (Y.path.run (κ 0)) = 0 := by
      have h3 : (y : ℂ) * Complex.I = -Complex.I * ((-y : ℝ) : ℂ) := by push_cast; ring
      rw [h3] at h1
      have := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
      simpa using this
    refine hY.simple ⟨h0.1, h0.2.le⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [hY.start, ← h2, N79_1Cross.pt_value (hY.finite _ h0)]
  have hb2 : b / 2 ∈ Ico 0 b := ⟨by linarith, by linarith⟩
  have h1 := hm 0 (b / 2) le_rfl (by linarith) hb2.2
  have h2 := R.time _ hb2
  have h3 : 0 < κ (b / 2) := by have := R.mono h00 hb2 (by linarith); rwa [hκ] at this
  rw [hκ, hY.secants.2 _ ⟨h3, h2.2⟩, hY.start] at h1
  have h4 := abs_le.1 (start_arg (p := p) (s := s) gr (w := b / 2) (by linarith))
  set z := value (Y.path.run (κ (b / 2))) - value (pt 0) with hz
  have hz0 : 0 ≤ z.im := by
    have := (R.near _ hb2).1
    rw [hz, N79_1Cross.value_pt, sub_zero]; exact this
  have h5 := Complex.arg_nonneg_iff.2 hz0
  have h6 := Complex.arg_le_pi z
  rw [h1] at h4
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at h4
  have hπ := Real.pi_pos
  have h7 : (m : ℝ) < 1 := by nlinarith [h4.1, h4.2]
  have h8 : (-1 : ℝ) < m := by nlinarith [h4.1, h4.2]
  have h9 : m < 1 := by exact_mod_cast h7
  have h10 : -1 < m := by exact_mod_cast h8
  omega

end IGBlueprint.Lib.N79_1RulCal
