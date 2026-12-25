import IGBlueprint.Lib.PrintedIV1_8Out
import IGBlueprint.Lib.N30_4FinSMeG
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1TipRead
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N77_4Stubs

/-!
# Two rays with one past and one flow line of the cap

A ray which starts, after the time `s`, as the flow line of the field pulled back to the half disk
at its tip (`outgoingFree`) is determined there by its past. So two such rays with the same past
up to `s` share a first piece after `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4FinSMe

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

theorem ray_clock_turn (V : Window) (g : Ray) (j : ℤ) (s : ℝ) :
    Ray.atClock V (g.addIndex j) s = (Ray.atClock V g s).addIndex j := rfl

/-- The first piece of a ray after `s`, read back from its image in the half disk. -/
theorem portion_of_cap {a : PlaneRay} {s t : ℝ} {o : Opening} (hz : 0 < o.z.im) (hst : s ≤ t)
    (ht : o.time (a.inward s) = (t-s).toNNReal)
    (htip : ContinuousOn (a.inward s).tip {τ : ℝ≥0 | s+τ ≤ t})
    (hpole : ∀ τ ≤ o.time (a.inward s), (a.inward s).tip τ ≠ o.poleImage)
    (hnorm : ∀ τ, ‖(a.inward s).tip τ‖ ≤ 1)
    (hinv : ContinuousOn (a.inv s) (closure disc))
    (hstep : ∀ τ : ℝ≥0, s+τ ≤ t → a.inv s (pt ((a.inward s).tip τ)) = pt (a.η (s+τ))) :
    (o.cut (a.inward s)).map (fun y => a.inv s (pt (o.f (value y)))) = a.portion s t := by
  set τ0 := o.time (a.inward s) with hτ0
  have hτ : (τ0 : ℝ) = t - s := by rw [ht, Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  set q : ℝ → ℝ≥0 := fun u => ((τ0 : ℝ)*u).toNNReal with hq
  have hqle : ∀ u ∈ unitInterval, q u ≤ τ0 := fun u hu =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right τ0.coe_nonneg hu.2)
  have hqt : ∀ u ∈ unitInterval, s + (q u : ℝ) ≤ t := fun u hu => by
    have : (q u : ℝ) ≤ τ0 := by exact_mod_cast hqle u hu
    linarith
  set v : ℝ → ℂ := fun u => (a.inward s).tip (q u) with hv
  have hvp : ∀ u ∈ unitInterval, v u ≠ o.poleImage := fun u hu => hpole _ (hqle u hu)
  set F : ℝ → Sph := fun u => pt (o.inv (v u)) with hF
  have hcut : o.cut (a.inward s) = Curve.ofFun F := rfl
  have hvc : ContinuousOn v unitInterval :=
    htip.comp (by rw [hq]; exact (continuous_real_toNNReal.comp (continuous_const_mul _)).continuousOn)
      hqt
  have hFc : ContinuousOn F unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn fun u hu => ?_
    have h1 : ContinuousAt o.inv (v u) := by
      have : o.inv = fun w => (w*star o.z - o.poleImage*o.z) / (w-o.poleImage) := rfl
      rw [this]
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hvp u hu))
    exact h1.comp_continuousWithinAt (hvc u hu)
  have hfi : ∀ u ∈ unitInterval, o.f (o.inv (v u)) = v u := fun u hu =>
    IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz (hvp u hu)
  have hden : ∀ u ∈ unitInterval, o.inv (v u) ≠ star o.z := by
    intro u hu e
    have h1 := hfi u hu
    rw [e] at h1
    have h2 : o.f (star o.z) = 0 := by unfold Opening.f; rw [sub_self, div_zero]
    rw [h2] at h1
    have h3 : o.inv (v u) = o.z := by
      rw [← h1]; unfold Opening.inv
      rw [zero_mul, zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_left₀]
      unfold Opening.poleImage
      have hz0 : o.z ≠ 0 := fun h => by rw [h] at hz; simp at hz
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) (inv_ne_zero hz0)
    rw [h3] at e
    have := congrArg Complex.im e
    simp at this
    linarith
  set Φ₀ : Sph → Sph := fun y => pt (o.f (value y)) with hΦ₀
  have hΦ₀c : ContinuousOn Φ₀ (F '' unitInterval) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun y : Sph => o.f (value y)) (pt (o.inv (v u))) := by
      refine OnePoint.continuousAt_coe.2 ?_
      show ContinuousAt (fun w => o.f w) (o.inv (v u))
      unfold Opening.f
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hden u hu))
    exact OnePoint.continuous_coe.continuousAt.comp h1
  have hmaps : MapsTo Φ₀ (F '' unitInterval) (closure disc) := by
    rintro _ ⟨u, hu, rfl⟩
    show pt (o.f (o.inv (v u))) ∈ closure disc
    rw [hfi u hu]
    have h1 : v u ∈ closure D := by
      rw [show closure D = Metric.closedBall (0:ℂ) 1 from closure_ball (0:ℂ) one_ne_zero,
        mem_closedBall_zero_iff]
      exact hnorm _
    exact image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hΦc : ContinuousOn (fun y => a.inv s (pt (o.f (value y)))) (F '' unitInterval) :=
    hinv.comp hΦ₀c hmaps
  rw [hcut, IGBlueprint.Lib.N77_4Stubs.map_ofFun hFc hΦc]
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun u hu => ?_
  show a.inv s (pt (o.f (o.inv (v u)))) = pt (a.η (s+(t-s)*u))
  rw [hfi u hu, hstep _ (hqt u hu)]
  have : (q u : ℝ) = (t-s)*u := by
    rw [hq]; dsimp only
    rw [Real.coe_toNNReal _ (mul_nonneg τ0.coe_nonneg hu.1), hτ]
  rw [this]

/-- What `portion_of_cap` asks, for a regular ray read at a live time. -/
theorem cap_facts {p : Seed} {V : Window} {g : Ray} (h : Rg p V g) {s t : ℝ} (hst : s ≤ t)
    (ht : Ray.live V g t) :
    let a := Ray.atClock V g t
    let e := Ray.atClock V g s
    SamePast a e s ∧ ContinuousOn (a.inward s).tip {τ : ℝ≥0 | s+τ ≤ t} ∧
      ContinuousOn (a.inv s) (closure disc) ∧
      ∀ τ : ℝ≥0, s+τ ≤ t → a.inv s (pt ((a.inward s).tip τ)) = pt (a.η (s+τ)) := by
  intro a e
  set k := sInf {n | t ≤ Ray.endTime V g n} with hk
  have ha : a = (g k).absolute t := rfl
  have htk : t ≤ Ray.endTime V g k := Rg.clock_le ht
  have hsa : SamePast (g k) a t := by rw [ha]; exact SamePast.absolute (g k) t
  have h1 : SamePast (g k) a s := clock_past h hst ht (hst.trans htk)
  have h2 : SamePast (g k) e s := clock_past h le_rfl
    (ht.imp fun _ => hst.trans) (hst.trans htk)
  have hg : (g k).geometricTo t := (h.adm k).geometricTo_le htk
  obtain ⟨-, hat, hc, hstep⟩ := hg.2.2.2 s hst
  have hinv : a.inv s = (g k).inv s := (IGBlueprint.Lib.N27_1.TipRead.inv_congr h1.η).symm
  have htip : ∀ τ : ℝ≥0, s+τ ≤ t → (a.inward s).tip τ = ((g k).inward s).tip τ := fun τ hτ =>
    (tip_congr hst hsa hτ).symm
  refine ⟨samePast_trans ⟨h1.U.symm, h1.X.symm, h1.η.symm⟩ h2, hc.congr fun τ hτ => htip τ hτ, ?_, fun τ hτ => ?_⟩
  · rw [hinv]; exact hat.1.1.2
  · rw [hinv, htip τ hτ, (hstep τ hτ).2.1]
    exact congrArg pt (hsa.η (mem_Iic.2 hτ))

/-- **Two rays with one past and one flow line of the cap.** Two runs with the same field, whose
line `i` has the same past up to `s` and starts after `s` as the flow line of the field at the tip,
have a common first piece after `s`. -/
theorem germ_shared {r r' : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s : ℝ}
    (hB : Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hY : Rg d.p (around d.b.U (d.z i)) (r'.γ x i))
    (hf : r'.field x = r.field x) (ho : r'.origin x = r.origin x)
    (hp : ∀ v ≤ s, Ray.atClock (around d.b.U (d.z i)) (r'.γ x i) v
      = Ray.atClock (around d.b.U (d.z i)) (r.γ x i) v)
    (hBs : outgoingFree r x i s) (hYs : outgoingFree r' x i s) :
    ∃ t t' : ℝ, s < t ∧ s < t' ∧ (∀ v ∈ Icc s t, tipFree r' x i v) ∧
      (∀ v ∈ Icc s t', tipFree r x i v) ∧
      (Ray.atClock (around d.b.U (d.z i)) (r'.γ x i) t).portion s t
        = (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t').portion s t' := by
  set V := around d.b.U (d.z i) with hV
  set N := -r.origin x with hN
  have hR : ∀ j : ℕ, 4 ≤ j → 0 < (1/2 : ℝ)^j ∧ 8*(1/2 : ℝ)^j < 1 := fun j hj => by
    refine ⟨by positivity, ?_⟩
    have : (1/2 : ℝ)^j ≤ (1/2)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    norm_num at this ⊢; linarith
  unfold outgoingFree at hBs hYs
  rw [ho, hf] at hYs
  obtain ⟨j, hj, h1, h2⟩ := ((eventually_ge_atTop 4).and (hBs.and hYs)).exists
  obtain ⟨hR0, hR1⟩ := hR j hj
  obtain ⟨hov, -, -, -, t', ht's, hfree', htime', hcut'⟩ := h1
  obtain ⟨-, -, -, -, t, hts, hfree, htime, hcut⟩ := h2
  set g := (r.γ x i).addIndex N with hg
  set g' := (r'.γ x i).addIndex N with hg'
  have he : Ray.atClock V g' s = Ray.atClock V g s := by
    rw [hg, hg', ray_clock_turn, ray_clock_turn, hp s le_rfl]
  rw [he] at htime hcut
  set e := Ray.atClock V g s with hedef
  have hgR : Rg d.p V g := hB.addIndex N
  have hgR' : Rg d.p V g' := hY.addIndex N
  have hl' : Ray.live V g t' := (hfree' t' ⟨ht's.le, le_rfl⟩).1
  have hl : Ray.live V g' t := (hfree t ⟨hts.le, le_rfl⟩).1
  set a := Ray.atClock V g t' with ha
  set a' := Ray.atClock V g' t with ha'
  obtain ⟨sp, c1, c2, c3⟩ := cap_facts hgR ht's.le hl'
  obtain ⟨sp', d1, d2, d3⟩ := cap_facts hgR' hts.le hl
  rw [← ha, ← hedef] at sp
  rw [← ha] at c1 c2 c3
  rw [← ha', he] at sp'
  rw [← ha'] at d1 d2 d3
  have hoa : a.tipChart d.p s ((1/2 : ℝ)^j) = e.tipChart d.p s ((1/2 : ℝ)^j) := tipChart_congr sp _ _
  have hoa' : a'.tipChart d.p s ((1/2 : ℝ)^j) = e.tipChart d.p s ((1/2 : ℝ)^j) := tipChart_congr sp' _ _
  set o := e.tipChart d.p s ((1/2 : ℝ)^j) with hodef
  have hz : 0 < o.z.im := lt_trans (by positivity) hov.2.2.1
  have hra : Rr a s := rr_clock hgR ht's.le hl'
  have hra' : Rr a' s := rr_clock hgR' hts.le hl
  have pa := (exit_tip hra d.p hR0 hR1).2.2.2
  have pa' := (exit_tip hra' d.p hR0 hR1).2.2.2
  rw [hoa] at pa
  rw [hoa'] at pa'
  have A := portion_of_cap (a := a) (s := s) (t := t') (o := o) hz ht's.le htime' c1 pa
    (IGBlueprint.Lib.N27_1.MapBack.tip_norm_le_one hra.valid rfl) c2 c3
  have A' := portion_of_cap (a := a') (s := s) (t := t) (o := o) hz hts.le htime d1 pa'
    (IGBlueprint.Lib.N27_1.MapBack.tip_norm_le_one hra'.valid rfl) d2 d3
  have hi : a'.inv s = a.inv s := IGBlueprint.Lib.N27_1.TipRead.inv_congr
    (sp'.η.trans sp.η.symm)
  have key : a'.portion s t = a.portion s t' := by
    rw [← A, ← A', hi, hcut, hcut']
  refine ⟨t, t', hts, ht's, hfree, hfree', ?_⟩
  have z : ∀ (γ : Ray) (u : ℝ), (Ray.atClock V (γ.addIndex N) u).portion s u
      = (Ray.atClock V γ u).portion s u := fun γ u => by
    rw [ray_clock_turn]; rfl
  rw [← z (r'.γ x i) t, ← z (r.γ x i) t']
  exact key

end IGBlueprint.PrintedIV
