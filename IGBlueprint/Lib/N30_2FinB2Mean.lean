import IGBlueprint.Lib.N30_2FinB2Sig
import IGBlueprint.Lib.N30_2FinB2Res
import IGBlueprint.Lib.N22_1FinBound

/-!
# Node 30.2, step B2: the mean of the field given one request in the plane

`Smp.mean`: the conditional mean at the stop is a function of the time and of the history, with the
integer of the request times the period added.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin LQGMetric
open IGBlueprint.Lib.N21_3Fin (r_pos)
open IGBlueprint.Lib.N25_1Fin (Full align_idx exists_turn_rep)
open IGBlueprint.Lib.N27_1Q1 (angT meas_angT angT_eq)
open IGBlueprint.Lib.N27_3K8 (pres)

theorem one_apply (a : ℝ) (φ : TestC) : (a • regular ⊤ (fun _ => 1) : PlaneField) φ = a * mass φ := by
  show a • (regular ⊤ (fun _ => 1) : PlaneField) φ = _
  rw [N25_2Pin.regular_const, one_mul, smul_eq_mul]

theorem measurable_dfld : Measurable fun q : PlaneField × PlaneField => q.1 - q.2 := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  exact ((N25_2.measurable_eval φ).comp measurable_fst).sub ((N25_2.measurable_eval φ).comp measurable_snd)

theorem tsupport_sh (z : ℂ) (φ : TestC) : tsupport (sh z φ : ℂ → ℝ) = (· + z) ⁻¹' tsupport (φ : ℂ → ℝ) := by
  have e : (sh z φ : ℂ → ℝ) = fun w => φ (w + z) := funext fun w => sh_apply z φ w
  rw [e]
  exact N30_2Around.tsupport_translate _ _

/-- A mean which is harmonic off `K` is harmonic off the moved set after the move. -/
theorem harm_tb {g : PlaneField} {K : Set ℂ} (z : ℂ) (c : ℝ) (h : HarmonicDist g Kᶜ) :
    HarmonicDist (tb z c g) ((· + z) '' K)ᶜ := by
  obtain ⟨u, hu, hr⟩ := h
  have hmv : ∀ w : ℂ, w ∈ ((· + z) '' K)ᶜ → w - z ∈ Kᶜ := fun w hw hK =>
    hw ⟨w - z, hK, sub_add_cancel w z⟩
  have huv : Harmonic ((· + z) '' K)ᶜ fun w => u (w - z) := fun w hw => by
    have h3 : InnerProductSpace.HarmonicAt (fun w => u (w + -z)) w :=
      N30_2Around.harmonicAt_comp_add_const (by rw [← sub_eq_add_neg]; exact hu _ (hmv w hw))
    simp only [← sub_eq_add_neg] at h3
    exact h3
  refine ⟨fun w => u (w - z) - c, fun w hw => (huv w hw).sub (InnerProductSpace.harmonicAt_const _),
    fun φ hφ => ?_⟩
  have h1 : tsupport (sh z φ : ℂ → ℝ) ⊆ Kᶜ := by
    rw [tsupport_sh]
    intro w hw
    have := hmv _ (hφ hw)
    rwa [add_sub_cancel_right] at this
  have i2 : Integrable fun w => u (w - z) * φ w := N26_1Fin.integrable_mul_test φ fun w hw =>
    (HarmonicAt.analyticAt (huv w (hφ hw))).continuousAt
  have i3 : Integrable fun w => c * φ w :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  have e1 : ∫ w, u w * sh z φ w = ∫ w, u (w - z) * φ w := by
    rw [← integral_sub_right_eq_self (fun w => u w * sh z φ w) z]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [sh_apply, sub_add_cancel]
  rw [tb_apply, hr _ h1, e1, show mass φ = ∫ w, φ w from rfl]
  simp only [sub_mul]
  rw [integral_sub i2 i3, integral_const_mul]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The time of a request is bounded. -/
theorem stp_bdd {W : Window} (hW : exitWindow W ⊤) (o : Option ℝ) :
    ∃ B : ℝ, ∀ e : PlaneRay, Full e → stp o W e ≤ B := by
  obtain ⟨R, hR, hs⟩ := hW.2.2.1.isBounded.subset_closedBall_lt 0 0
  refine ⟨Real.log R, fun e he => (stp_le o W e).trans ?_⟩
  exact exit_le_log (fun T => (he.can.2 T).1) hR hW.1 (subset_closure.trans hs) (he.lv W hW.1 hW.2.2.1)

/-- The mean read from the time and the history. -/
def fr (p : Seed) (z : ℂ) (c : ℝ) (k : ℕ) (gM : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → PlaneField) (q : ℝ × Ray) :
    PlaneField :=
  tb z c (shift (gM ((N20_0.planeContinuous (q.2 k)).record p.ρ q.1))
    ((turn (angT (min 0 q.1, q.2 k)) : ℤ) * p.r))

theorem measurable_fr (p : Seed) (z : ℂ) (c : ℝ) (k : ℕ) {gM : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → PlaneField}
    (hg : Measurable gM) : Measurable (fr p z c k gM) := by
  have h1 : Measurable fun y : ℤ × PlaneField => shift y.2 (y.1 * p.r) :=
    measurable_from_prod_countable_right fun i => N25_2.measurable_add_fld (regular ⊤ fun _ => (i : ℝ) * p.r)
  have hk : Measurable fun q : ℝ × Ray => q.2 k := (measurable_pi_apply k).comp measurable_snd
  have h2 : Measurable fun q : ℝ × Ray => turn (angT (min 0 q.1, q.2 k)) :=
    measurable_turn.comp (meas_angT.comp ((measurable_const.min measurable_fst).prodMk hk))
  have h3 : Measurable fun q : ℝ × Ray => gM ((N20_0.planeContinuous (q.2 k)).record p.ρ q.1) :=
    hg.comp (N20_0.measurable_record_of_cont (N20_0.measurable_planeContinuous.comp hk)
      (fun _ => N20_0.planeContinuous_cont _) measurable_fst _)
  exact (measurable_tb z c).comp (h1.comp (h2.prodMk h3))

namespace Smp

variable {p : Seed} {z : ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {e : Ω → PlaneRay} {I : Ω → ℤ}
  (S : Smp P p z c h γ e I) {W : Window} {k : ℕ}

include S

/-- **The mean given one request.** -/
theorem mean (hW : exitWindow W ⊤) (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    ∃ (M : Ω → PlaneField) (f : ℝ × Ray → PlaneField), Measurable f ∧ AEMeasurable M P ∧
      (∀ᵐ x ∂P, HarmonicDist (M x) ((· + z) '' (e x).trace (stp o W (e x)))ᶜ) ∧
      GreenGiven P (readSigma P fun x => (stp o W (γ x k), Ray.history ⊤ (γ x) (stp o W (γ x k))))
        (fun x => h x - M x) (fun _ => 0) (fun x => ((· + z) '' (e x).trace (stp o W (e x)))ᶜ) ∧
      ∀ᵐ x ∂P, M x = f (stp o W (γ x k), Ray.history ⊤ (γ x) (stp o W (γ x k))) +
        (((γ x 0).index (min (stp o W (γ x k)) (Ray.endTime ⊤ (γ x) 0)) : ℝ) * p.r) • regular ⊤ (fun _ => 1) := by
  have hp := S.good
  have hprob := S.prob
  have hJ := pres hp
  have := hJ.1
  have hr := r_pos hp
  have hτ := stop_stp hp hW o
  obtain ⟨B, hB⟩ := stp_bdd hW o
  have hfull := (N25_1Fin.entLaws_of N27_3K8.h21 hp).full
  have hB' : ∀ᵐ y ∂entrance p, stp o W y.1 ≤ max B 0 := hfull.mono fun y hy => (hB _ hy).trans (le_max_left _ _)
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData hJ hτ
  obtain ⟨M', h'⟩ := relift hp hJ h₁ 0 hB' 0
  obtain ⟨M₀, n₀, h₀⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) 0)
  obtain ⟨M₂, n₂, h₂⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) (max B 0))
  -- the integer
  have hidx : ∀ᵐ y ∂entrance p, ∀ i m : ℤ, (y.1.addIndex i).aligned p (shift y.2.rep (m * p.r)) →
      m + ni p M' y = i + turn (y.1.U (min 0 (stp o W y.1))) := by
    filter_upwards [align_idx hp hJ h₀, idx_const hp hJ h₀ h₂ (ae_of_all _ fun _ => le_max_right _ _),
      idx_const hp hJ h' h₂ hB'] with y y1 y2 y3 i m him
    have h1 := y1 i m him
    have h2 : idx M' (fun x => 0 - turn (x.1.U (min 0 (stp o W x.1)))) y =
        ni p M' y + (0 - turn (y.1.U (min 0 (stp o W y.1)))) := rfl
    rw [y2, ← y3, h2] at h1
    omega
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hne : Nonempty PlaneField := ⟨0⟩
  obtain ⟨gM, hgM, hM⟩ := known_factor (F := hist (p := p) (stp o W)) (M := M') fun B hB =>
    known_read (h'.green.2.1 B hB)
  let Φ : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))
  have hΦ : AEMeasurable Φ P := S.law.1
  have hR : AEMeasurable (fun x => tb z 0 (rsd p M' (Φ x))) P := by
    have h1 := aem_rsd hp h'
    rw [← S.law.2] at h1
    exact (measurable_tb z 0).comp_aemeasurable (h1.comp_aemeasurable hΦ)
  -- the mean in terms of the plane pair
  choose m hm using fun x => exists_turn_rep hr (moveField ⊤ z c (h x))
  have hMx : ∀ x, h x - tb z 0 (rsd p M' (Φ x)) =
      tb z (c - ((m x + ni p M' (Φ x) : ℤ) : ℝ) * p.r) (M' (Φ x)) := fun x => by
    refine N25_2.fld_ext fun φ => ?_
    have h1 := congrArg (fun g : PlaneField => g (sh z φ)) (hm x)
    beta_reduce at h1
    rw [N25_2Pin.shift_apply, seen_apply, mass_sh] at h1
    show h x φ - tb z 0 _ φ = _
    rw [tb_apply, tb_apply, rsd_apply, mass_sh]
    have h2 : h x φ = (Φ x).2.rep (sh z φ) + m x * p.r * mass φ - c * mass φ := by
      rw [← h1]; ring
    rw [h2]
    push_cast
    ring
  refine ⟨fun x => h x - tb z 0 (rsd p M' (Φ x)), fr p z c k gM, measurable_fr p z c k hgM, measurable_dfld.comp_aemeasurable (S.mh.prodMk hR), ?_, ?_, ?_⟩
  · filter_upwards [S.pull h'.rep] with x x1
    rw [hMx]
    exact harm_tb z _ ⟨_, fun w hw => (x1.1.1 w hw).add (InnerProductSpace.harmonicAt_const _), x1.2⟩
  · rw [← S.sig_eq hW hk o]
    have h1 := green_seed hp hJ h' hΦ S.law.2 z
    have h2 : (fun x => h x - (h x - tb z 0 (rsd p M' (Φ x)))) = fun x => tb z 0 (rsd p M' (Φ x)) :=
      funext fun x => sub_sub_cancel _ _
    rw [h2]
    exact h1
  · filter_upwards [S.full, S.seq, S.time_eq hW hk o, S.pull hM, S.pull hidx, S.ali] with x x1 x2 x3 x4 x5 x6
    rw [hm x] at x6
    have h1 := x5 (I x) (m x) x6
    have hle := stp_le_lv x1 hW.1 hk o
    rw [hMx, x3]
    simp only [x2]
    rw [ix_seq x1]
    set T := stp o W (e x)
    have hg : Ray.history ⊤ ((e x).addIndex (I x)).sequence T k ∈ Good := by
      rw [hist_k x1 (I x) hle]
      exact good_absolute (N26_1Fin.good_addIndex x1.st.1 _) _
    have hc : N20_0.planeContinuous (Ray.history ⊤ ((e x).addIndex (I x)).sequence T k) =
        Ray.history ⊤ ((e x).addIndex (I x)).sequence T k := ite_eq_left ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
    have h2 : fr p z c k gM (T, Ray.history ⊤ ((e x).addIndex (I x)).sequence T) =
        tb z c (shift (M' (Φ x)) (((turn ((e x).U (min 0 T)) - turn ((e x).U (min (lv 0 (e x)) T)) : ℤ) : ℝ) * p.r)) := by
      unfold fr
      dsimp only
      rw [hc, angT_eq hg, turn_seq x1 (I x) hle, record_seq x1 (I x) hle, x4]
      rfl
    rw [h2]
    refine N25_2.fld_ext fun φ => ?_
    show _ = tb z c _ φ + ((_ * p.r) • regular ⊤ (fun _ => 1) : PlaneField) φ
    rw [one_apply, tb_apply, tb_apply, N25_2Pin.shift_apply, mass_sh, h1]
    push_cast
    ring

end Smp

end IGBlueprint.Lib.N30_2FinB2
