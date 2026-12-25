import MoT.S10Cc
import MoT.S10Cd

/-!
# S10, comparison, part e: the hypotheses of the two-radius lemma

Coarse coordinate `cU`: the sample at the balayage minus the pin; increment `cD`: the edge average minus the
balayage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle avgReg evalReg IsFrostman)
open QuantumZipper.K3 (bal pBound)
open QuantumZipper.TwoRadius (TRLHyp)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The pin circle. -/
abbrev pn (R : ℝ) : Measure ℂ := foldedCircle ((0 : ℝ) : ℂ) R

theorem near {s t r R : ℝ} (h : 3 / 4 * Real.exp (-s) < r) (hR : |t| + r ≤ R) :
    Near (eta s t) t r (3 / 4 * Real.exp (-s)) R :=
  ⟨eta_adm s t, eta_prob s t, eta_supp s t, by have := Real.exp_pos (-s); linarith, h, hR⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- The coarse coordinate. -/
def cU (G : Ω → HField) (s r R t : ℝ) (ω : Ω) : ℝ :=
  (limUnder atTop fun k : ℕ => ∫ w, avgReg (smp (G ω)) k (w + (t : ℂ)) ∂bet s r 0) - smp (G ω) (pn R)

/-- The increment. -/
def cD (G : Ω → HField) (s r R t : ℝ) (ω : Ω) : ℝ := G ω (edT s t) - smp (G ω) (pn R) - cU G s r R t ω

theorem meas_smp (hm : Measurable G) : Measurable fun ω => smp (G ω) :=
  measurable_pi_iff.2 fun μ => (measurable_smp μ).comp hm

theorem meas_cU (hm : Measurable G) (s r R : ℝ) [SFinite (bet s r 0)] :
    Measurable fun p : ℝ × Ω => cU G s r R p.1 p.2 := by
  refine Measurable.sub (StronglyMeasurable.limUnder fun k => ?_).measurable
    (((measurable_smp _).comp hm).comp measurable_snd)
  have h : Measurable fun q : (ℝ × Ω) × ℂ => avgReg (smp (G q.1.2)) k (q.2 + (q.1.1 : ℂ)) := by
    have h1 : Measurable fun q : (ℝ × Ω) × ℂ => (smp (G q.1.2), q.2 + (q.1.1 : ℂ)) :=
      ((meas_smp hm).comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.add (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)))
    exact (QuantumZipper.measurable_avgReg k).comp h1
  exact h.stronglyMeasurable.integral_prod_right'

theorem meas_ed (hm : Measurable G) (s : ℝ) : Measurable fun p : ℝ × Ω => G p.2 (edT s p.1) := by
  have h1 : Measurable fun p : ℝ × Ω => (((s, p.1) : ℝ × ℝ), G p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk (hm.comp measurable_snd)
  have h := measurable_ed.comp h1
  exact h

theorem meas_cD (hm : Measurable G) (s r R : ℝ) [SFinite (bet s r 0)] :
    Measurable fun p : ℝ × Ω => cD G s r R p.1 p.2 :=
  ((meas_ed hm s).sub (((measurable_smp _).comp hm).comp measurable_snd)).sub (meas_cU hm s r R)

theorem bet_eval (hG : IsFree hWin kerH P G) (hm : Measurable G) {s r R t : ℝ}
    (N : Near (eta s t) t r (3 / 4 * Real.exp (-s)) R) (R' : ℝ) :
    ∀ᵐ ω ∂P, cU G s r R' t ω = df G (bet s r t) (pn R') ω := by
  have := hG.prob
  have := N.prob
  have hp : IsProbabilityMeasure (bet s r t) := N.probB
  have hQ : pBound r (3 / 4 * Real.exp (-s)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF : IsFrostman (bet s r t) 1 ((pBound r (3 / 4 * Real.exp (-s))).toReal * (6 / r)) := by
    intro w ρ hρ
    have h1 := QuantumZipper.Cor15Group.isFrostman_fc (t : ℂ) N.hr w ρ hρ
    have h2 : bet s r t (closedBall w ρ) ≤ pBound r (3 / 4 * Real.exp (-s)) * foldedCircle (t : ℂ) r (closedBall w ρ) := by
      have h := bal_le N.hr N.lt N.supp (closedBall w ρ)
      rw [Measure.smul_apply, smul_eq_mul] at h; exact h
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hQ (measure_ne_top _ _)) h2
    rw [ENNReal.toReal_mul] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
  have hs : bet s r t (closedBall 0 (|t| + r) ∩ Hbar)ᶜ = 0 := QuantumZipper.K3.bal_ballH_compl N.hr le_rfl
  filter_upwards [QuantumZipper.FrostmanReg.ae_evalReg_eq_frostman (smp_free hG hm) hs hF one_pos] with ω hω
  have he : ∀ k : ℕ, ∫ w, avgReg (smp (G ω)) k (w + (t : ℂ)) ∂bet s r 0 =
      ∫ w, avgReg (smp (G ω)) k w ∂bet s r t := by
    intro k
    have hma : Measurable fun w : ℂ => avgReg (smp (G ω)) k w := by
      have h := (QuantumZipper.measurable_avgReg k).comp (measurable_const (a := smp (G ω)) |>.prodMk measurable_id)
      exact h
    rw [bet_shift s r t]
    exact (integral_map (by fun_prop) hma.aestronglyMeasurable).symm
  unfold cU
  simp_rw [he]
  rw [df, ← hω]; rfl

theorem cD_eq (hG : IsFree hWin kerH P G) (hm : Measurable G) {s r R t : ℝ}
    (N : Near (eta s t) t r (3 / 4 * Real.exp (-s)) R) (R' : ℝ) :
    ∀ᵐ ω ∂P, cD G s r R' t ω = df G (eta s t) (bet s r t) ω := by
  filter_upwards [bet_eval hG hm N R', smp_dens hG (edT_nonneg s t)] with ω h1 h2
  rw [cD, h1, ← h2, df, df, eta]; ring

/-- The energy of the balayage. -/
def Eb (s r : ℝ) : ℝ := kernelCov neumannH (bet s r 0) (bet s r 0)

theorem Eb_ge {s r R : ℝ} (hG : IsFree hWin kerH P G) (hm : Measurable G)
    (N : Near (eta s 0) 0 r (3 / 4 * Real.exp (-s)) R) : 0 ≤ Eb s r + 2 * Real.log r := by
  have h := (df_law hG hm N.admB N.admF (by have := N.probB; simp)).1
  rwa [N.kd_diff] at h

theorem Eb_le {s r R : ℝ} (N : Near (eta s 0) 0 r (3 / 4 * Real.exp (-s)) R) :
    Eb s r + 2 * Real.log r ≤ 2 * Real.log 2 * (r ^ 2 / (r - 3 / 4 * Real.exp (-s)) ^ 2 - 1) := by
  have := N.prob
  exact bal_energy_le N.hr N.lt N.supp

/-- **The hypotheses of the two-radius lemma.** -/
theorem trl_hyp (hG : IsFree hWin kerH P G) (hm : Measurable G) {S : Set ℝ} {s r R K W : ℝ}
    (hr : 3 / 4 * Real.exp (-s) < r) (h0 : r ≤ R) (hR : ∀ t ∈ S, |t| + r ≤ R)
    (hK : Eb s r + 2 * Real.log r + 2 * Real.log R ≤ K) (hK0 : 0 ≤ 2 * Real.log (1 / r) + K)
    (hW : 2 * s + K0 - Eb s r ≤ W) (hW0 : 0 ≤ W) :
    TRLHyp P S (2 * r) K W (fun _ => Real.log (1 / r)) (fun _ => (Eb s r + 2 * Real.log R).toNNReal)
      (fun _ => (2 * s + K0 - Eb s r).toNNReal) (cU G s r R) (cD G s r R) := by
  have N0 : Near (eta s 0) 0 r (3 / 4 * Real.exp (-s)) R := near hr (by simpa using h0)
  have hbp : IsProbabilityMeasure (bet s r 0) := N0.probB
  have N : ∀ t ∈ S, Near (eta s t) t r (3 / 4 * Real.exp (-s)) R := fun t ht => near hr (hR t ht)
  have hU : ∀ t ∈ S, cU G s r R t =ᵐ[P] df G (bet s r t) (pn R) := fun t ht => bet_eval hG hm (N t ht) R
  have hD : ∀ t ∈ S, cD G s r R t =ᵐ[P] df G (eta s t) (bet s r t) := fun t ht => cD_eq hG hm (N t ht) R
  have hE : ∀ t, kernelCov neumannH (bet s r t) (bet s r t) = Eb s r := fun t => bet_energy s r t
  have hB : ∀ t, bet s r t (ball (t : ℂ) r) = 0 := fun t => QuantumZipper.K3.bal_ball N0.hr
  have m1 : ∀ t ∈ S, eta s t univ = bet s r t univ := fun t ht => by
    have := (N t ht).probB; have := (N t ht).prob; unfold bet; simp
  have m2 : ∀ t ∈ S, bet s r t univ = pn R univ := fun t ht => by
    have := (N t ht).probB; unfold bet; simp
  refine ⟨meas_cU hm s r R, meas_cD hm s r R, measurable_const, measurable_const, fun t ht => ?_,
    fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t ht => ?_, fun t ht u hu htu => ?_⟩
  · have h := (df_law hG hm (N t ht).admB (N t ht).admP (m2 t ht)).2
    rw [(N t ht).kd_pin (N t ht).admB (N t ht).probB (N t ht).suppB] at h
    have h' := h.congr (hU t ht)
    change HasLaw _ (gaussianReal 0 (kernelCov neumannH (bet s r t) (bet s r t) + 2 * Real.log R).toNNReal) P at h'
    rw [hE t] at h'
    exact h'
  · have h := (df_law hG hm (N t ht).adm (N t ht).admB (m1 t ht)).2
    rw [(N t ht).kd_self, eta_energy] at h
    have h' := h.congr (hD t ht)
    change HasLaw _ (gaussianReal 0 (2 * s + K0 - kernelCov neumannH (bet s r t) (bet s r t)).toNNReal) P at h'
    rw [hE t] at h'
    exact h'
  · show ((Eb s r + 2 * Real.log R).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal']
    refine max_le ?_ hK0
    rw [one_div, Real.log_inv]; linarith
  · show ((2 * s + K0 - Eb s r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal']; exact max_le hW hW0
  · have h := df_indep hG (ι := Unit) (N t ht).adm (N t ht).admB (m1 t ht)
      (c := fun _ => bet s r t) (d := fun _ => pn R) (fun _ => (N t ht).admB) (fun _ => (N t ht).admP)
      (fun _ => m2 t ht) fun _ => (N t ht).kd_out (N t ht).admB (hB t) (N t ht).admP (N t ht).ball_pin
    have h2 : IndepFun (df G (eta s t) (bet s r t)) (df G (bet s r t) (pn R)) P :=
      h.comp measurable_id (measurable_pi_apply ())
    exact h2.congr (hD t ht).symm (hU t ht).symm
  · let c : Fin 3 → Measure ℂ := ![bet s r t, bet s r u, eta s u]
    let d : Fin 3 → Measure ℂ := ![pn R, pn R, bet s r u]
    have hb0 : bet s r u (ball (t : ℂ) r) = 0 := ball_far (N u hu).suppB htu
    have he0 : eta s u (ball (t : ℂ) r) = 0 := ball_far (N u hu).suppM htu
    have h := df_indep hG (ι := Fin 3) (N t ht).adm (N t ht).admB (m1 t ht) (c := c) (d := d)
      (by intro i; fin_cases i; exacts [(N t ht).admB, (N u hu).admB, (N u hu).adm])
      (by intro i; fin_cases i; exacts [(N t ht).admP, (N t ht).admP, (N u hu).admB])
      (by intro i; fin_cases i; exacts [m2 t ht, m2 u hu, m1 u hu])
      (by
        intro i; fin_cases i
        · exact (N t ht).kd_out (N t ht).admB (hB t) (N t ht).admP (N t ht).ball_pin
        · exact (N t ht).kd_out (N u hu).admB hb0 (N t ht).admP (N t ht).ball_pin
        · exact (N t ht).kd_out (N u hu).adm he0 (N u hu).admB hb0)
    have hφ : Measurable (fun v : Fin 3 → ℝ => (v 0, v 1, v 2)) :=
      (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
    have h2 : IndepFun (df G (eta s t) (bet s r t))
        (fun ω => (df G (c 0) (d 0) ω, df G (c 1) (d 1) ω, df G (c 2) (d 2) ω)) P := h.comp measurable_id hφ
    refine h2.congr (hD t ht).symm ?_
    filter_upwards [hU t ht, hU u hu, hD u hu] with ω h1 h2 h3
    show (df G (c 0) (d 0) ω, df G (c 1) (d 1) ω, df G (c 2) (d 2) ω) = _
    rw [h1, h2, h3]; rfl

end MoT.S10
