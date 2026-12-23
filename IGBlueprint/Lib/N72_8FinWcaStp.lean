import IGBlueprint.Lib.N72_8FinWcaGlu
import IGBlueprint.Lib.N72_8FinWcaFld
import IGBlueprint.Lib.N72_8FinWcaLaw
import IGBlueprint.Lib.N72_8FinWryPar

/-!
# Node 72.8, `CarryStep`: one ball of the turns

`ball_ae`: for a fixed ball, a fixed sheet `j` and a fixed closed part of the window: almost surely, if the record is good for them, then each wall runs, in the chart `Fp`, along a listed ray
of the frame, of the angle `ang p s j j`. The coupling of `DiskRay` is glued over the pair after the collision; the past is the record; `ChartRay` does the rest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Root hK0 T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (one dfl rcd fut)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : ConeProfile} {e : N72_2Fin.Frame} {z : Rec} {c : ℂ} {r : ℝ} {ω : ℂ → ℝ} {j : ℤ}

/-- The chart, set to `0` off the window; so it is measurable in the record. -/
def Fp (e : N72_2Fin.Frame) (z : Rec) (y : ℂ) : ℂ := -((points e.overlap).piecewise (Gc e) 0 (prj z y))⁻¹

theorem fp_eq (hS : Sht e.overlap ω c r j z) : EqOn (Fp e z) (Fc e z) (ball c r) := fun y hy => by
  unfold Fp Fc; rw [piecewise_eq_of_mem _ _ _ (hS.1 hy)]

theorem meas_fp (he : e.Good p) {y : ℂ} (hy : y ∈ H) : Measurable fun z => Fp e z y :=
  (((he.hol.1.continuousOn.measurable_piecewise continuousOn_const e.overlap.isOpen.measurableSet).comp (meas_prj hy)).inv).neg

/-- The chart `Fp` for a good record. -/
theorem fp_facts (he : e.Good p) (hS : Sht e.overlap ω c r j z) (hr : r < 1/2) (hB : ball c r ⊆ H) :
    DifferentiableOn ℂ (Fp e z) (ball c r) ∧ InjOn (Fp e z) (ball c r) ∧ MapsTo (Fp e z) (ball c r) (points hWin) ∧ Lift (ball c r) (Fp e z) (arc e z) := by
  have h := fp_eq hS
  have hl := fc_lift he hS hB
  refine ⟨(fc_diff he hS hB).congr h, (fc_inj he hS hr hB).congr h.symm, (fc_maps he hS).congr h.symm, hl.1, fun y hy => ?_⟩
  rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) h).deriv_eq]; exact hl.2 y hy

/-- The driver after the collision, from `0`. -/
def drv (p : ConeProfile) (x : DiskPair) : ℝ≥0 → ℝ := fun t => (fut p x).1.W t + -(fut p x).1.W 0

/-- **The walls run in the chart along listed rays of the frame.** -/
def Con (p : ConeProfile) (e : N72_2Fin.Frame) (z : ℕ → ℂ) (s : Side) (c : ℂ) (r : ℝ) (j : ℤ) (x : DiskPair) : Prop :=
  AllGen (drv p x) → Tendsto (Lst.bar (drv p x)).tip atTop (𝓝 0) → ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) (Lst.bar (drv p x)) Y Z q V →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ ball c r, (Z s).run t = pt w → ∃ i, ∃ σ ∈ Lv (dual p.K) (ang p s j j) (dat p e) (z i) (out p e x),
      Germ (fun v => Fp e (rcd p x) (value ((Z s).run v))) (Xr (dual p.K) (ang p s j j) (dat p e) (z i) (out p e x)) t σ

theorem ae_of_cond {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B : Set Ω} (hB : MeasurableSet B) {C : Ω → Prop}
    (h : ∀ᵐ x ∂ProbabilityTheory.cond μ B, C x) : ∀ᵐ x ∂μ, x ∈ B → C x := by
  have h1 := ae_iff.1 h
  rw [cond_apply hB, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  · refine ae_iff.2 (measure_mono_null (fun x hx => ?_) h1)
    exact Classical.not_imp.1 hx

theorem ball_ae (h1 : DiskRay) (h2 : ChartRay) (hp : Fit p) (he : e.Good p) (hω : ContinuousOn ω (points e.overlap)) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z)
    (hread : ∀ h : DiskField, coordField e.overlap (Gc e) e.θ (chi p.K) (e.field h) =
      restrictField e.overlap h + regular e.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖))
    {z : ℕ → ℂ} (hz : denseList hWin z) (s : Side) (hr0 : 0 < r) (hr : r < 1/2) (hcB : closedBall c r ⊆ H) (n : ℕ) (j : ℤ) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → rcd p x ∈ Gd e ω c r n j → Con p e z s c r j x := by
  have := N72_4Fin.prob_marked hp
  have hB : ball c r ⊆ H := ball_subset_closedBall.trans hcB
  obtain ⟨ρ, u, mρ, mu, eρ, hF, hu, hcond⟩ := cut_law hp
  have mB : MeasurableSet (ρ ⁻¹' Fus) := mρ meas_fus
  by_cases h0 : markedLaw p (ρ ⁻¹' Fus) = 0
  · filter_upwards [hF, measure_eq_zero_iff_ae_notMem.1 h0] with x a b hf
    exact absurd (a hf) b
  obtain ⟨hi, hlaw⟩ := hcond h0
  set ν := ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Fus) with hν
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  have ac : ν ≪ markedLaw p := cond_absolutelyContinuous
  obtain ⟨b, hb, P, hP, hP1, hP2, hP3, hP4⟩ := h1 p hp s c r hr0 hr hcB
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  obtain ⟨Q, hQ, Q1, Q2, Q3, Q4, Q5⟩ := exists_glue (Γ := HField) (ν := ν) mρ.aemeasurable (mu.mono_ac ac) hi (P := P) (hP1.trans hlaw.symm)
  -- from the law of the pair to the glued law
  have up : ∀ {C : DiskPair → Prop}, (∀ᵐ x ∂markedLaw p, C x) → ∀ᵐ y ∂Q, C y.1 := fun {C} h => by
    have h' : ∀ᵐ x ∂Q.map Prod.fst, C x := by rw [Q1]; exact ac.ae_le h
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have mo : AEMeasurable (out p e) (markedLaw p) := (N56_9Fin.meas_out _).comp_aemeasurable he.meas
  have mh : AEMeasurable (fun y : DiskPair × HField => out p e y.1) Q := by
    have : AEMeasurable (out p e) (Q.map Prod.fst) := by rw [Q1]; exact mo.mono_ac ac
    exact this.comp_measurable measurable_fst
  have lh : Q.map (fun y : DiskPair × HField => out p e y.1) ≪ (dat p e).law := by
    refine Measure.AbsolutelyContinuous.mk fun S mS hS => ?_
    rw [Measure.map_apply_of_aemeasurable mh mS]
    have a1 : ∀ᵐ x ∂markedLaw p, out p e x ∉ S := out_ae he (measure_eq_zero_iff_ae_notMem.1 hS)
    exact measure_eq_zero_iff_ae_notMem.2 (up a1)
  have hgen : ∀ᵐ x ∂markedLaw p, AllGen x.1.W := N72_3Fin.pairStep p hp _ ((N72_3Fin.ae_all used72 hp).mono fun r h => h.2.gen)
  have hsh : ∀ {y : Rec}, y ∈ Gd e ω c r n j → Sht e.overlap ω c r j y := fun hy => sht_of_gd hω hA hr0 hB hy
  -- the two fields
  have hfld : ∀ᵐ y ∂Q, ρ y.1 ∈ Gd e ω c r n j → restrictField (win (ball c r)) y.2 =
      coordField (win (ball c r)) (Fp e (ρ y.1)) (arc e (ρ y.1)) (chi (dual p.K)) (shift (out p e y.1) ((ang p s j j - 0) * chi (dual p.K))) := by
    filter_upwards [Q2 {y | restrictField (win (ball c r)) y.2 = dfl p 0 y.1.2 s (win (ball c r))} hP3, up hgen, up eρ, up hu] with y a1 a2 a3 a4 hy
    have a1' : restrictField (win (ball c r)) y.2 = dfl p 0 (u y.1).2 s (win (ball c r)) := a1
    have hS := hsh hy
    rw [a3] at hS ⊢
    obtain ⟨b1, b2, b3⟩ := rcd_maps (p := p) (x := y.1) a2.cont
    have e1 : (fut p y.1).1.W 0 = y.1.1.W (T p y.1.1) := by
      show y.1.1.W (_ + 0) = _
      rw [add_zero]; rfl
    have hpt : points (win (ball c r)) = ball c r := Rid.ball_pts _ _
    have e2 := Slr.dfl_turn p (y.1.1.W (T p y.1.1)) (-(y.1.1.W (T p y.1.1))) (Lst.cst p * y.1.1.W (T p y.1.1)) (fut p y.1).2 s (B := win (ball c r)) (by rw [hpt]; exact hB)
      (by rw [hpt]; exact Slr.crc_inj_any _ hr)
    rw [neg_neg, add_neg_cancel, Lst.cst_eq hp, show -(chi (dual p.K) + p.circular.strength p.K) * -(y.1.1.W (T p y.1.1)) -
      (chi (dual p.K) + p.circular.strength p.K) * y.1.1.W (T p y.1.1) = 0 by ring, N21_2Fin.shift_zero] at e2
    rw [a1', a4.2, e1, Lst.cst_eq hp, e2, fld_same hp he hω hA hread hr hB hS s a2 b1 b2 b3]
    unfold coordField
    refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w _ => rfl) _
    rw [hpt] at hw; exact (fp_eq hS hw).symm
  have key := h2 (dual p.K) (N47_2Fin.dual_flowing hp.1.1) 0 (ang p s j j) b (dat p e) hb (N47_2Fin.outerSteps_valid p.K e.word) z z hz hz (DiskPair × HField) Rec Q
    (fun y => ρ y.1) Prod.snd (fun y => out p e y.1) (mρ.comp measurable_fst).aemeasurable measurable_snd.aemeasurable mh Q4 (Q3 ▸ hP2) lh c r hWin (Gd e ω c r n j)
    (Fp e) (arc e) hr0 hB subset_rfl (meas_gd hω hr0 hB n j) (fun w hw => meas_fp he (hB hw)) (fun y hy => fp_facts he (hsh hy) hr hB) hfld
  have fin : ∀ᵐ y ∂Q, ρ y.1 ∈ Gd e ω c r n j → ρ y.1 = rcd p y.1 → Con p e z s c r j y.1 := by
    filter_upwards [key, Q2 {y | AllGen y.1.1.W → Tendsto (Lst.bar y.1.1.W).tip atTop (𝓝 0) → WallsRun p b z y.2 y.1.1.W s (ball c r)} (hP4 z hz), up hu]
      with y a1 a2 a3 hy hr1 g1 g2 Y Z q V hR t ht w hw hZ
    have a2' : AllGen (u y.1).1.W → Tendsto (Lst.bar (u y.1).1.W).tip atTop (𝓝 0) → WallsRun p b z y.2 (u y.1).1.W s (ball c r) := a2
    rw [a3.1] at a2'
    obtain ⟨i, τ, hτ, hG⟩ := a2' g1 g2 Y Z q V hR t ht w hw hZ
    have hpos := hG.pos
    have hin : Xr (dual p.K) 0 b (z i) y.2 τ ∈ ball c r := by
      rw [hpos]
      show value ((Z s).run t) ∈ _
      rw [hZ]; exact hw
    obtain ⟨i', σ, hσ, hG'⟩ := a1 hy i τ hτ hin
    rw [hr1] at hG'
    exact ⟨i', σ, hσ, (N65_4Fin.germ_map hG _).trans hG'⟩
  have fin' := ae_of_cond mB (Q5 (fun x => ρ x ∈ Gd e ω c r n j → ρ x = rcd p x → Con p e z s c r j x) fin)
  filter_upwards [fin', hF, eρ] with x a1 a2 a3 hf hx
  exact a1 (a2 hf) (by rw [a3]; exact hx) a3

end IGBlueprint.Lib.N72_8Fin.Wca
