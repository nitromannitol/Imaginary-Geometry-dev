import IGBlueprint.Lib.N26_4Fin
import IGBlueprint.Lib.GivenOutput

/-!
# Node 26.5: the hidden integer at variance six

The counterflow seed at variance six with `α = -2 χ`, `β = 0` has `ρ = 0`, so the separator of its exit
law is passive by the exit prescription and the bank posterior of node 26.1 holds for it
(`N26_1Fin.main`). `flip_parts`: the clauses of `HiddenIndex` after both signs are changed.
`n26_5`: node 26.5, without hypotheses on other nodes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N26_3Fin
  IGBlueprint.Lib.N26_4Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

/-! ### The seed -/

theorem chi_six : chi (dual 6) = 1 / Real.sqrt 6 := by
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt (dual 6) = 4 / Real.sqrt 6 := by
    rw [show dual 6 = (4 / Real.sqrt 6) ^ 2 by unfold dual; rw [div_pow, hs]; norm_num]
    exact Real.sqrt_sq (by positivity)
  unfold chi QuantumZipper.chiC
  rw [h1]
  field_simp
  rw [hs]; norm_num

theorem rho_zero : (Seed.counter 6 (-2 * chi (dual 6)) 0).ρ = 0 := by
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hpi := Real.pi_pos
  show (2 : ℝ) - 6 - fullTurn * (-2 * chi (dual 6)) / lam 6 = 0
  rw [chi_six]
  unfold lam InteractingSLE.sleLambda fullTurn
  field_simp
  ring

theorem seed_r : (Seed.counter 6 (-2 * chi (dual 6)) 0).r = 2 * lam 6 := by
  show ((Seed.counter 6 (-2 * chi (dual 6)) 0).ρ + 2) * lam 6 = _
  rw [rho_zero, zero_add]

theorem seed_good : (Seed.counter 6 (-2 * chi (dual 6)) 0).good :=
  ⟨by show (0 : ℝ) < 6; norm_num, by rw [rho_zero]; norm_num⟩

/-! ### Change of both signs -/

/-- both signs changed -/
def flip (y : ℤ × ℝ) : ℤ × ℝ := (-y.1, -y.2)

theorem measurable_flip : Measurable flip :=
  ((measurable_of_countable fun i : ℤ => -i).comp measurable_fst).prodMk measurable_snd.neg

theorem discrete_neg (r B c : ℝ) :
    (discreteLaw r B c).map (fun i : ℤ => -i) = discreteLaw r (-B) c := by
  have hm : Measurable fun i : ℤ => -i := measurable_of_countable _
  have hw : ∀ i : ℤ, discreteGaussian r B c (-i) = discreteGaussian r (-B) c i := fun i => by
    unfold discreteGaussian
    congr 1
    push_cast
    ring
  have ht : weight Measure.count (discreteGaussian r B c) univ =
      weight Measure.count (discreteGaussian r (-B) c) univ := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_count, lintegral_count, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun i => by rw [Equiv.neg_apply, hw]
  have hs : ∀ (B : ℝ) (i : ℤ), weight Measure.count (discreteGaussian r B c) {i} =
      ENNReal.ofReal (discreteGaussian r B c i) := fun B i => by
    unfold weight
    rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton,
      Measure.count_singleton, mul_one]
  refine Measure.ext_of_singleton fun i => ?_
  rw [Measure.map_apply hm (measurableSet_singleton i),
    show (fun i : ℤ => -i) ⁻¹' {i} = {-i} by ext j; exact neg_eq_iff_eq_neg]
  unfold discreteLaw normalize
  rw [Measure.smul_apply, Measure.smul_apply, ht, hs, hs, hw]

theorem normalAt_neg {μ : Measure ℝ} {m v : ℝ} (h : NormalAt μ m v) :
    NormalAt (μ.map fun x => -x) (-m) v := by
  have := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 h.1, h.2.1,
    fun t => ?_⟩
  rw [integral_map (f := fun x => cis (t * x)) measurable_neg.aemeasurable
    (cont_cis.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable]
  have h1 := h.2.2 (-t)
  rw [show -t * m = t * -m by ring, neg_sq] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun x => by
    show cis (t * -x) = cis (-t * x)
    rw [mul_neg, neg_mul])

/-- **The clauses after a change of both signs.** -/
theorem flip_parts {ν : Measure (ℤ × ℝ)} {r c v : ℝ} (h0 : ¬ normal (ν.map Prod.snd))
    (h : ∃ B, ν.map Prod.fst = discreteLaw r B c ∧ ∀ i : ℤ, 0 < ν {y | y.1 = i} ∧
      NormalAt ((normalize (ν.restrict {y | y.1 = i})).map Prod.snd) (B + r * c * i) v) :
    ¬ normal ((ν.map flip).map Prod.snd) ∧
      ∃ B, (ν.map flip).map Prod.fst = discreteLaw r B c ∧ ∀ i : ℤ, 0 < (ν.map flip) {y | y.1 = i} ∧
        NormalAt ((normalize ((ν.map flip).restrict {y | y.1 = i})).map Prod.snd)
          (B + r * c * i) v := by
  obtain ⟨B, h1, h2⟩ := h
  have hneg : Measurable fun x : ℝ => -x := measurable_neg
  have hsnd : ∀ μ : Measure (ℤ × ℝ), (μ.map flip).map Prod.snd = (μ.map Prod.snd).map fun x => -x :=
    fun μ => by
      rw [Measure.map_map measurable_snd measurable_flip, Measure.map_map hneg measurable_snd]
      rfl
  refine ⟨fun ⟨m, w, hn⟩ => h0 ⟨-m, w, ?_⟩, -B, ?_, fun i => ?_⟩
  · have h3 := normalAt_neg hn
    rw [hsnd, Measure.map_map hneg hneg] at h3
    rwa [show ((fun x : ℝ => -x) ∘ fun x => -x) = id from funext neg_neg, Measure.map_id] at h3
  · rw [Measure.map_map measurable_fst measurable_flip, ← discrete_neg, ← h1,
      Measure.map_map (measurable_of_countable _) measurable_fst]
    rfl
  · have hset : flip ⁻¹' {y : ℤ × ℝ | y.1 = i} = {y | y.1 = -i} := by
      ext y; exact neg_eq_iff_eq_neg
    obtain ⟨h3, h4⟩ := h2 (-i)
    have h5 : normalize ((ν.map flip).restrict {y | y.1 = i}) =
        (normalize (ν.restrict {y | y.1 = -i})).map flip := by
      unfold normalize
      rw [Measure.restrict_map measurable_flip (meas_label i), hset,
        Measure.map_smul (hf := measurable_flip.aemeasurable),
        Measure.map_apply measurable_flip MeasurableSet.univ, preimage_univ]
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply measurable_flip (meas_label i), hset]; exact h3
    · rw [h5, hsnd]
      have h6 := normalAt_neg h4
      rwa [show -(B + r * c * ((-i : ℤ) : ℝ)) = -B + r * c * i by push_cast; ring] at h6

/-! ### A seed without an extra weight -/

section Half

variable {p : Seed}

theorem spec (hp : p.good) : ExitPrescription p 0 halfWin (halfExit p) :=
  exitJoint_spec ((N22_1Fin.n22_1_of p dWin 0 hp disk_data).1 halfWin half_exit).1.exists

/-- The bank posterior at the exit from the half disk. -/
theorem posterior_half (hp : p.good) (hρ : p.ρ = 0) {g : ℂ → ℝ}
    (hg : plateau (Metric.closedBall 0 (1/2)) dWin g 1) :
    BankPosterior (halfExit p) (fun e => e.exitTime halfWin) p.r 0 g := by
  obtain ⟨ρ, h1, h2, hgρ⟩ := wider hg
  have h22 := (N22_1Fin.n22_1_of p dWin 0 hp disk_data).1
  refine (N26_1Fin.main hp disk_data (fun V hV => (h22 V hV).1) fun V hV => ?_).1 halfWin
    (ballWin 0 ρ) half_exit (ball_exit (by linarith) h2) ⟨half_exit.2.2.1, ?_⟩ _
    (geometricExit_exit half_exit (spec hp)) g hgρ
  · exact (ae_adm (exitJoint_spec (h22 V hV).1.exists)).mono fun x hx => hx.2.2 hρ
  · rw [closure_half, points_ball]
    exact Metric.closedBall_subset_ball h1

/-- **The hidden integer after negation.** -/
theorem hidden_neg (hp : p.good) (hρ : p.ρ = 0) : HiddenIndex p true := by
  refine ⟨exists_plateau (isCompact_closedBall _ _)
    (by rw [points_dWin]; exact Metric.closedBall_subset_ball (by norm_num)), fun g hg => ?_⟩
  have hJ := spec hp
  have hprob := hJ.1.1
  have hstd := stdAe_pair (ae_good hJ)
  obtain ⟨M, hM, K₀, hK₀, hB⟩ := posterior_half hp hρ hg
  have hZ : AEMeasurable halfCurve (halfExit p) := hK₀.1
  have hN : AEMeasurable halfIndex (halfExit p) := measurable_fst.comp_aemeasurable hK₀.2.1
  let f : zsSub (dWin : Set ℂ) := ⟨g, zs_plateau hg⟩
  have hY : AEMeasurable (fun x : ExitPair dWin => x.2 (cmTestOn f)) (halfExit p) :=
    apply_aemeasurable measurable_snd.aemeasurable _
  have htr : ∀ᵐ z ∂(halfExit p).map halfCurve,
      IsClosed z.finiteTrace ∧ z.finiteTrace ⊆ Metric.closedBall 0 (1/2) := by
    refine ae_push hstd hZ
      (q := fun z : Curve => IsClosed z.finiteTrace ∧ z.finiteTrace ⊆ Metric.closedBall 0 (1/2)) ?_
    filter_upwards [ae_adm hJ] with x hx
    show IsClosed (x.1.prefixTo (x.1.exitTime halfWin)).finiteTrace ∧
      (x.1.prefixTo (x.1.exitTime halfWin)).finiteTrace ⊆ Metric.closedBall 0 (1/2)
    rw [finiteTrace_prefix (hx.geometricTo_le le_rfl)]
    exact ⟨(compact_trace (starts_of_adm hx) _).isClosed,
      (hx.trace_subset half_exit.1 le_rfl).trans closure_half.subset⟩
  have main := hidden_of_posterior (S := Curve.finiteTrace) hstd disk_data.1.2 disk_data.1.1
    measurable_snd.aemeasurable hZ hN f (r_pos hp) (htr.mono fun z hz => hz.1) hM hK₀ hB
  have e : (fun x : ExitPair dWin => (((if true = true then (-1 : ℤ) else 1) * halfIndex x,
      ((if true = true then (-1 : ℤ) else 1 : ℤ) : ℝ) * x.2 (asTest dWin (negLap g))) : ℤ × ℝ)) =
      fun x => flip (halfIndex x, x.2 (cmTestOn f)) := by
    funext x
    rw [show asTest dWin (negLap g) = cmTestOn f from asTest_negLap f]
    simp [flip]
  show Conditional _ _ (fun x : ExitPair dWin => (((if true = true then (-1 : ℤ) else 1) *
    halfIndex x, ((if true = true then (-1 : ℤ) else 1 : ℤ) : ℝ) *
      x.2 (asTest dWin (negLap g))) : ℤ × ℝ)) _
  rw [e]
  refine ⟨_, Lib.N29_2.given_comp_output (given_condDistrib hZ (hN.prodMk hY))
    measurable_flip, ?_⟩
  filter_upwards [main, htr] with z h1 h2
  exact ⟨h1.1, (charge_off hg).mono_right h2.2, flip_parts h1.2.1 h1.2.2⟩

end Half

/-- **Node 26.5.** -/
theorem n26_5 :
    let p := Seed.counter 6 (-2*chi (dual 6)) 0
    p.ρ = 0 ∧ p.r = 2*lam 6 ∧ HiddenIndex p true :=
  ⟨rho_zero, seed_r, hidden_neg seed_good rho_zero⟩

end IGBlueprint.Lib.N26_5Fin
