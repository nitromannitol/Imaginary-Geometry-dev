import IGBlueprint.Lib.N79_1RulLauWal
import IGBlueprint.Lib.N79_1RulLauFld
import IGBlueprint.Lib.N79_1RulRsdHgt
import IGBlueprint.Lib.N79_1RulCalEdg

/-!
# `EdgeFieldStep`: the field at a line of the edge

`edgeFieldStep`: almost every field of the cut has the heights of a flow line at each line of the edge, in all charts, also at contacts with the inner edge.
The chart in the strip is turned by a quarter and read in the half-plane (`wall_half`); `field_eq` compares the fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1Pos (corr)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window halfDisc_eq mem_half edge_diff edge_inj in_strip)
open IGBlueprint.Lib.N79_1RulCal (Held argOf_quarter)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N79_1RulBas (add_diff add_inj)
open IGBlueprint.Lib.N79_1Clo (halfDisc_le)
open IGBlueprint.AnnularCut (pathAngle edgeField halfDisc)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c ε y θ : ℝ} {w : Word} {g : HField} {Y : Stage} {A : Curve} {κ : ℝ → ℝ} {h : Fld I.window}

/-- The quarter turn from the strip to the half-plane, from the root. -/
def quart (y : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := Complex.I * f z + (y : ℂ)

theorem argOf_I {t : ℝ} {z : ℂ} (h : ArgOf t z) : ArgOf (t + π / 2) (Complex.I * z) := by
  have h1 : ArgOf (π / 2) Complex.I := ⟨Complex.I_ne_zero, by
    rw [Complex.norm_I, cis]; push_cast; rw [Complex.exp_pi_div_two_mul_I, one_mul]⟩
  have := N29_1.argOf_product h1 h
  rwa [add_comm] at this

/-- **The field at a half disc**, read in the strip and in the half-plane. -/
theorem field_eq (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (he : restrictField (halfDisc c ε) g = I.edgeField p h c ε)
    {f : ℂ → ℂ} {α : ℂ → ℝ} {u : ℝ} (hd : DifferentiableOn ℂ f (halfDisk u)) (hi : InjOn f (halfDisk u)) (hα : ContinuousOn α (halfDisk u))
    (hm : ∀ z ∈ halfDisk u, Complex.I * f z ∈ points (halfDisc c ε)) :
    coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h =
      shift (coordField (hCap u) (quart y f) (fun z => α z + π / 2) (chi p.q) (fromRoot p.q (-y) θ g)) (-(θ * chi p.q)) := by
  have hpt : points (hCap u) = halfDisk u := N27_1Q3.points_hCap _
  rw [← hpt] at hd hi hα hm
  have hme : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hbig : points (halfDisc c ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [halfDisc_eq] at hz
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hco := N79_1RulMet.corr_cont p hI
  have hII : ∀ z : ℂ, -Complex.I * (Complex.I * z) = z := fun z => by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hst : MapsTo f (points (hCap u)) I.openStrip := fun z hz => by
    have := in_strip hme (hbig (hm z hz)); rwa [hII] at this
  have hd' : DifferentiableOn ℂ (fun z => Complex.I * f z) (points (hCap u)) := hd.const_mul _
  have hi' : InjOn (fun z => Complex.I * f z) (points (hCap u)) := fun z hz z' hz' e => hi hz hz' (mul_left_cancel₀ Complex.I_ne_zero e)
  have hq : MapsTo (quart y f) (points (hCap u)) (points hWin) := fun z hz => by
    have h1 : 0 < (Complex.I * f z).im := halfDisc_le c ε (hm z hz)
    show 0 < (Complex.I * f z + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  -- to the root
  have l1 : coordField (hCap u) (quart y f) (fun z => α z + π / 2) (chi p.q) (fromRoot p.q (-y) θ g) =
      pullAdd (hCap u) (fun z => Complex.I * f z) (fun z => θ * chi p.q + -chi p.q * (α z + π / 2)) (I.edgeField p h c ε) := by
    have hb : ContinuousOn (fun z => -chi p.q * (α z + π / 2)) (points (hCap u)) := continuousOn_const.mul (hα.add continuousOn_const)
    have hdq : DifferentiableOn ℂ (quart y f) (points (hCap u)) := hd'.add_const _
    have hiq : InjOn (quart y f) (points (hCap u)) := fun z hz z' hz' e => hi' hz hz' (add_right_cancel e)
    have e1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap u) (f := fun z => z + ((-y : ℝ) : ℂ)) (g := quart y f)
      (a := fun _ => θ * chi p.q) (b := fun z => -chi p.q * (α z + π / 2)) (add_diff _ _) (add_inj _ _) (N79_1RulBas.add_maps _) continuousOn_const
      hdq hiq hq hb g
    refine e1.trans ?_
    have e3 := N27_3.pullAdd_restrict_any (a := fun z => θ * chi p.q + -chi p.q * (α z + π / 2)) (fun z hz => hm z hz) (halfDisc_le c ε) hd' hi'
      (continuousOn_const.add hb) g
    rw [← he, e3]
    congr 1
    funext z
    show Complex.I * f z + (y : ℂ) + ((-y : ℝ) : ℂ) = _
    push_cast; ring
  have l2 := N4_6FieldCompose.pullAdd_comp (U := I.window) (V := halfDisc c ε) (W := hCap u) (f := fun ζ => E I (-Complex.I*ζ))
    (a := fun ζ => -AnnularCut.γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
    ((edge_diff hI hme).mono hbig) ((edge_inj hI hε).mono hbig) (fun ζ hζ => maps_window hI (in_strip hme (hbig hζ)))
    ((hco.comp (by fun_prop) fun ζ hζ => in_strip hme (hbig hζ)).add continuousOn_const) hd' hi' (fun z hz => hm z hz)
    (b := fun z => θ * chi p.q + -chi p.q * (α z + π / 2)) (continuousOn_const.add (continuousOn_const.mul (hα.add continuousOn_const))) h
  have hdE : DifferentiableOn ℂ (fun z => E I (f z)) (points (hCap u)) := (map_facts hI).1.comp hd hst
  have hiE : InjOn (fun z => E I (f z)) (points (hCap u)) := fun z hz z' hz' e => hi' hz hz' (edge_inj hI hε (hbig (hm z hz)) (hbig (hm z' hz')) (by
    simp only [hII]; exact e))
  have l4 := N21_2Fin.pullAdd_shift (U := I.window) (V := hCap u) (f := fun z => E I (f z)) hdE hiE (fun z hz => maps_window hI (hst hz))
    (g := fun z => -1 * (chi p.q * α z - corr p I (f z))) (continuousOn_const.mul ((continuousOn_const.mul hα).sub (hco.comp hd.continuousOn hst)))
    0 (-(θ * chi p.q)) (g' := fun z => -1 * (chi p.q * α z - corr p I (f z)) + θ * chi p.q) (fun z _ => by dsimp only; ring) h
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at l4
  have l5 : coordField (hCap u) (quart y f) (fun z => α z + π / 2) (chi p.q) (fromRoot p.q (-y) θ g) =
      shift (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h) (θ * chi p.q) := by
    rw [l1]
    refine l2.trans (Eq.trans ?_ l4)
    congr 1
    · funext z
      show E I (-Complex.I * (Complex.I * f z)) = E I (f z)
      rw [hII]
    · funext z
      simp only [hII]
      unfold corr
      ring
  rw [l5, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-- The value of the line in the half-plane. -/
theorem Goes.back (G : Goes A Y c ε y κ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : value (Y.path.run (κ t)) = Complex.I * value (A.run t) + (y : ℂ) := by
  rw [G.pos t ht, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]; push_cast; ring

theorem Goes.mid (G : Goes A Y c ε y κ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : κ t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by have := G.mono ⟨le_rfl, one_pos⟩ ⟨ht.1.le, ht.2⟩ ht.1; rwa [G.zero] at this, (G.time t ⟨ht.1.le, ht.2⟩).2⟩

/-- **The field at a line of the edge.** -/
theorem fieldAt_of (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (he : restrictField (halfDisc c ε) g = I.edgeField p h c ε)
    (R : Rich p.q (-y) (pathAngle p s) w g Y) (G : Goes A Y c ε y κ) : FieldAt p I s A h := by
  have hY := R.held
  obtain ⟨a1, a2⟩ := hY.secants
  obtain ⟨τ, T, hτ⟩ := R.rides
  set P := boundaryPassage p.q 0 Y.path with hP
  have hYc : ContinuousOn (fun t => value (Y.path.run t)) (Ico 0 1) := T.posCont
  have hAc : ContinuousOn (fun t => value (A.run t)) (Ico 0 1) :=
    (continuousOn_const.mul ((hYc.comp G.cont G.time).add continuousOn_const)).congr fun t ht => G.pos t ht
  have hYi : InjOn (fun t => value (Y.path.run t)) (Ico 0 1) := fun t ht t' ht' e => by
    refine hY.simple ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ ?_
    rw [← N79_1Cross.pt_value (hY.finite t ht), ← N79_1Cross.pt_value (hY.finite t' ht')]
    exact congrArg pt e
  have hAi : InjOn (fun t => value (A.run t)) (Ico 0 1) := fun t ht t' ht' e =>
    G.mono.injOn ht ht' (hYi (G.time t ht) (G.time t' ht') (by
      show value (Y.path.run (κ t)) = value (Y.path.run (κ t'))
      rw [G.back ht, G.back ht']; exact congrArg (fun z => Complex.I * z + (y : ℂ)) e))
  have hmap : MapsTo (fun q : ℝ × ℝ => (κ q.1, κ q.2)) (secantDomain (Ico 0 1)) (secantDomain (Ico 0 1)) :=
    fun q hq => ⟨G.time _ hq.1, G.time _ hq.2.1, G.mono hq.1 hq.2.1 hq.2.2⟩
  refine ⟨fun t t' => P.arg (κ t) (κ t') - π / 2, ⟨(a1.1.comp ((G.cont.comp continuousOn_fst fun q hq => hq.1).prodMk
    (G.cont.comp continuousOn_snd fun q hq => hq.2.1)) hmap).sub continuousOn_const, fun q hq => ?_⟩, fun t ht => ?_, fun e r f L α hf hT => ?_⟩
  · have h1 := argOf_quarter (a1.2 _ (hmap hq))
    have e1 : value (A.run q.2) - value (A.run q.1) = -Complex.I * (value (Y.path.run (κ q.2)) - value (Y.path.run (κ q.1))) := by
      rw [G.pos _ hq.1, G.pos _ hq.2.1]; ring
    show ArgOf (P.arg (κ q.1) (κ q.2) - π / 2) (value (A.run q.2) - value (A.run q.1))
    rw [e1]; exact h1
  · have h1 := a2 _ (G.mid ht)
    have h2 : value (Y.path.run 0) = 0 := by rw [hY.start]; rfl
    have h3 : 0 ≤ (P.arg 0 (κ t)) := by
      rw [h1, h2, sub_zero]; exact Complex.arg_nonneg_iff.2 (G.near t ⟨ht.1.le, ht.2⟩).1
    have h4 : P.arg 0 (κ t) ≤ π := by rw [h1]; exact Complex.arg_le_pi _
    show |P.arg (κ 0) (κ t) - π / 2| ≤ π / 2
    rw [G.zero, abs_le]; constructor <;> linarith
  -- a chart
  obtain ⟨ρ, c1, c2, c3⟩ := Rsd.rim_clock hf (hAc.mono Ioo_subset_Ico_self) (hAi.mono Ioo_subset_Ico_self)
  have hα := Rsd.turns_lift hf.2.2.2.1 hf.2.2.1 hT
  obtain ⟨hr, hfc, hfi, hfd, hfm, -, -⟩ := id hf
  have hIc : ∀ x ∈ Ioo (-r) r, x ∈ Icc (-r) r := fun x hx => Ioo_subset_Icc_self hx
  have hρ : ∀ x ∈ Ioo (-r) r, ρ x ∈ Ico (0 : ℝ) 1 := fun x hx => Ioo_subset_Ico_self (c3 x (hIc x hx)).1
  have hwall : ∀ x ∈ Ioo (-r) r, quart y f (x : ℝ) = value (Y.path.run (κ (ρ x))) := fun x hx => by
    rw [G.back (hρ x hx), ← (c3 x (hIc x hx)).2]; rfl
  have hqs : ∀ z z' : ℂ, quart y f z' - quart y f z = Complex.I * (f z' - f z) := fun z z' => by unfold quart; ring
  have hqi : InjOn (quart y f) (closure (halfDisk r)) := fun z hz z' hz' e =>
    hfi hz hz' (mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel e))
  have W : Wally Y e r (quart y f) (fun z z' => L z z' + π / 2) (fun z => α z + π / 2) (fun x => κ (ρ x)) := by
    refine ⟨hr, (continuousOn_const.mul hfc).add continuousOn_const, hqi, (hfd.const_mul _).add_const _, ⟨hα.1.add continuousOn_const, fun z hz => ?_⟩,
      ⟨hT.1.1.add continuousOn_const, fun z hz z' hz' hzz => ⟨?_, ?_⟩⟩, fun z hz => (hT.2.1 z hz).add_const _, fun z hz => ?_,
      G.cont.comp (c1.mono hIc) hρ, fun x hx x' hx' hxx => ?_, fun x hx => ⟨G.mid (c3 x (hIc x hx)).1, hwall x hx⟩, fun z hz x hx t ht e1 => ?_⟩
    · have h1 : deriv (quart y f) z = Complex.I * deriv f z := by
        unfold quart
        rw [deriv_add_const, deriv_const_mul _ (hfd.differentiableAt ((half_open r).mem_nhds hz))]
      rw [h1]; exact argOf_I (hα.2 z hz)
    · have h1 := argOf_I (hT.1.2 z hz z' hz' hzz).1
      rw [hqs, mul_div_assoc]; exact h1
    · show L z z' + π / 2 = L z' z + π / 2
      rw [(hT.1.2 z hz z' hz' hzz).2]
    · show 0 < (Complex.I * f z + (y : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      simpa using (hfm hz).1.1
    · have h1 := c2 (hIc x hx) (hIc x' hx') hxx
      cases e
      · have h2 : (1 : ℝ) * ρ x < 1 * ρ x' := h1
        have h3 := G.mono (hρ x hx) (hρ x' hx') (by linarith)
        show (1 : ℝ) * κ (ρ x) < 1 * κ (ρ x')
        linarith
      · have h2 : (-1 : ℝ) * ρ x < -1 * ρ x' := h1
        have h3 := G.mono (hρ x' hx') (hρ x hx) (by linarith)
        show (-1 : ℝ) * κ (ρ x) < -1 * κ (ρ x')
        linarith
    · -- off the line
      have h1 : Icc (0 : ℝ) (ρ x) ⊆ Ico 0 1 := fun t' ht' => ⟨ht'.1, ht'.2.trans_lt (hρ x hx).2⟩
      obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc (hρ x hx).1 (G.cont.mono h1) (show t ∈ Icc (κ 0) (κ (ρ x)) by rw [G.zero]; exact ht)
      rw [G.back (h1 ht')] at e1
      have h2 : f z = value (A.run t') := mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel e1)
      have h3 := hfm hz
      rw [h2] at h3
      exact notMem_off hI ⟨ht'.1, (h1 ht').2.le⟩ h3.1 h3.2
  -- the height
  have hlev : ∀ x ∈ Ioo (-r) r, ∀ x' ∈ Ioo (-r) r, x < x' →
      bankHeight p.q P e (fun z z' => L z z' + π / 2) (fun x => κ (ρ x)) x x' = e.sign * lam p.q := by
    intro x hx x' hx' hxx
    have h1 := c2 (hIc x hx) (hIc x' hx') hxx
    have b1 := c3 x (hIc x hx)
    have b2 := c3 x' (hIc x' hx')
    have hz : (((x : ℝ) : ℂ)) ≠ ((x' : ℝ) : ℂ) := fun h => hxx.ne (Complex.ofReal_injective h)
    have hsym := (hT.1.2 _ (real_mem hr (hIc x hx)) _ (real_mem hr (hIc x' hx')) hz).2
    unfold bankHeight
    cases e
    · have h2 : (1 : ℝ) * ρ x < 1 * ρ x' := h1
      have h8 : ρ x < ρ x' := by linarith
      have h9 := G.mono (hρ x hx) (hρ x' hx') h8
      have h10 : P.arg (κ (ρ x)) (κ (ρ x')) - π / 2 = L ((x : ℝ) : ℂ) ((x' : ℝ) : ℂ) + 0 :=
        hT.2.2 x (hIc x hx) x' (hIc x' hx') _ b1.1 _ b2.1 b1.2 b2.2 h8
      rw [min_eq_left h9.le, max_eq_right h9.le, show P.arg (κ (ρ x)) (κ (ρ x')) = L ((x : ℝ) : ℂ) ((x' : ℝ) : ℂ) + π / 2 by linarith]
      show (-1 : ℝ) * lam p.q + -0 * chi p.q + chi p.q * (_ - _ - 0) = -1 * lam p.q
      ring
    · have h2 : (-1 : ℝ) * ρ x < -1 * ρ x' := h1
      have h8 : ρ x' < ρ x := by linarith
      have h9 := G.mono (hρ x' hx') (hρ x hx) h8
      have h10 : P.arg (κ (ρ x')) (κ (ρ x)) - π / 2 = L ((x' : ℝ) : ℂ) ((x : ℝ) : ℂ) + π :=
        hT.2.2 x' (hIc x' hx') x (hIc x hx) _ b2.1 _ b1.1 b2.2 b1.2 h8
      rw [min_eq_right h9.le, max_eq_left h9.le, show P.arg (κ (ρ x')) (κ (ρ x)) = L ((x : ℝ) : ℂ) ((x' : ℝ) : ℂ) + π + π / 2 by rw [hsym]; linarith]
      show (1 : ℝ) * lam p.q + -0 * chi p.q + chi p.q * (_ - _ - π) = 1 * lam p.q
      ring
  obtain ⟨r₁, hr₁, hbv⟩ := wall_half R W hlev
  -- a smaller half disc in the box
  have z0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨r₂, hr₂, hbox⟩ : ∃ r₂ > 0, ∀ z ∈ halfDisk r, ‖z‖ < r₂ → ‖Complex.I * f z + c‖ < ε := by
    have h1 : ‖Complex.I * f ((0 : ℝ) : ℂ) + c‖ < ε := by
      have h2 := (G.near _ (Ioo_subset_Ico_self (c3 0 z0).1)).2
      rw [G.back (Ioo_subset_Ico_self (c3 0 z0).1), ← (c3 0 z0).2] at h2
      rwa [show Complex.I * f ((0 : ℝ) : ℂ) + (y : ℂ) + ((-y : ℝ) : ℂ) + (c : ℂ) = Complex.I * f ((0 : ℝ) : ℂ) + c by push_cast; ring] at h2
    have h3 : ContinuousWithinAt (fun z => ‖Complex.I * f z + c‖) (closure (halfDisk r)) ((0 : ℝ) : ℂ) :=
      ((continuousWithinAt_const.mul (hfc _ (real_mem hr z0))).add continuousWithinAt_const).norm
    obtain ⟨r₂, hr₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3.eventually (gt_mem_nhds h1))
    exact ⟨r₂, hr₂, fun z hz hzr => h4 ⟨by rw [Complex.ofReal_zero, mem_ball_zero_iff]; exact hzr, subset_closure hz⟩⟩
  refine ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂, (min_le_left _ _).trans hr₁.2⟩, fun u hu => ?_⟩
  have hu1 : u ≤ r₁ := hu.2.le.trans (min_le_left _ _)
  have hu2 : u ≤ r₂ := hu.2.le.trans (min_le_right _ _)
  have hur : halfDisk u ⊆ halfDisk r := N62_8Fin.half_mono (hu1.trans hr₁.2)
  have hsub1 := N62_8Fin.half_mono hr₁.2
  refine Rsd.tr_of_bv hu.1 ?_
  have h7 := bv_shrink (U := hWin) hu1 (W.diff.mono hsub1) ((W.inj.mono subset_closure).mono hsub1) (fun z hz => W.up (hsub1 hz)) (W.lift.1.mono hsub1) hbv
  rw [field_eq (y := y) (θ := pathAngle p s) hI h0 hε he (hfd.mono hur) ((hfi.mono subset_closure).mono hur) (hα.1.mono hur) fun z hz => by
    rw [halfDisc_eq, mem_half]
    refine ⟨by simpa using hbox z (hur hz) ((mem_ball_zero_iff.1 hz.2).trans_le hu2), ?_⟩
    simpa using (hfm (hur hz)).1.1]
  have h8 := IGBlueprint.Lib.N59_2.boundary_value_shift h7 (-(pathAngle p s * chi p.q))
  have hχ : pathAngle p s * chi p.q = if s then p.d else 0 := by
    have hσ' : chi p.q ≠ 0 := (IGBlueprint.Lib.N28_4Fin.chi_pos' (show flowing p.q from hp.1)).ne'
    unfold AnnularCut.pathAngle
    split_ifs
    · field_simp
    · ring
  have h9 : e.sign * lam p.q + -(pathAngle p s * chi p.q) = Rai.level p s e := by
    rw [hχ]
    cases e
    · show (-1 : ℝ) * lam p.q + _ = -lam p.q - _
      ring
    · show (1 : ℝ) * lam p.q + _ = lam p.q - _
      ring
  rwa [h9] at h8

/-- **The heights of the field at the lines of the edge.** -/
theorem edgeFieldStep : EdgeFieldStep := by
  intro p hp _ I hI _ _ second D ⟨h0, hε, hy, hW⟩
  filter_upwards [ae_rich_edge hp hI h0 hε hy hW] with h ⟨g, Y, e1, R, e2, hin⟩
  obtain ⟨κ, G⟩ := exists_goes R.held e2 hin
  exact fieldAt_of hp hI h0 hε e1 R G

end IGBlueprint.Lib.N79_1Rul.Lau
