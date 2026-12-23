import IGBlueprint.Lib.N64_7FinUpp
import IGBlueprint.Lib.N49_2FinNst
import IGBlueprint.Lib.N57_2FinPrj

/-!
# Node 64.7: the order of the visits of the rooted filling at `i`

`sorted_of_nested` of 49.2 gives the order of almost every pair of points by the rule `RuleR`. By Fubini there is one point `a` such that for almost
every `b` the order of `a` and `b` is given by the rule, almost surely. An affine map of the half-plane takes `a` to `i`; the filling and the rule are
covariant (`rooted`, `LawStep`, `CovStep`, `ScaleR`). So the order of `i` and `w` is given by the rule for almost every `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin
open IGBlueprint.Lib.N36_2Fin (HA Prior Once Sparse)

variable {K : ℝ} {s : Side} {G : HGraph}

/-- The order of the visits at `v` and `w` is given by the rule. -/
def Ord (K : ℝ) (s : Side) (G : HGraph) (v w : ℂ) (h : HField) : Prop :=
  Prior (G h) w v ↔ RuleR K s (bk 0 v) (bk 0 w) (rootSigned K 0 h)

theorem neg_inv_inv (b : ℂ) : bk 0 (-b⁻¹) = b := by
  unfold bk; rw [Complex.ofReal_zero, sub_zero, inv_neg, neg_neg, inv_inv]

theorem prior_exch {A : Curve} (h : Chordy A) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    Prior (A.map exchange) (bk 0 w) (bk 0 v) ↔ Prior A w v := by
  rw [← rootBack_zero]; exact (mov_back 0).prior h.2.2.2 h.2.2.1 hv hw

/-- The relation of the order and the rule, for one field. -/
def Rq (K : ℝ) (s : Side) (G : HGraph) (p : ℂ × ℂ) (h : HField) : Prop :=
  Prior ((G h).map exchange) p.2 p.1 ↔ (p, rootSigned K 0 h) ∈ Rs K s

theorem prob_root (S : N49_2Fin.Steps) (hK : narrow K) : IsProbabilityMeasure (s.rootLaw K) := by
  have hl := ((S.law K s hK).1 0).1
  have h1 : IsProbabilityMeasure ((s.rootLaw K).map (rootSigned K 0)) := by rw [hl.2]; exact prob_JR
  exact ⟨by rw [← h1.measure_univ, Measure.map_apply_of_aemeasurable hl.1 MeasurableSet.univ, preimage_univ]⟩

theorem meas_rq (S : N49_2Fin.Steps) (hK : narrow K) (hG : Measurable G) : MeasurableSet {z : (ℂ × ℂ) × HField | Rq K s G z.1 z.2} := by
  have hm : Measurable fun h => (G h).map exchange := (N61_1.measurable_cmap cont_exchange).comp hG
  have hg : Measurable (rootSigned K 0) := N57_2Fin.meas_rootSigned K 0
  have a1 : Measurable fun z : (ℂ × ℂ) × HField => ((G z.2).map exchange, z.1) := (hm.comp measurable_snd).prodMk measurable_fst
  have a2 : Measurable fun z : (ℂ × ℂ) × HField => (z.1, rootSigned K 0 z.2) := measurable_fst.prodMk (hg.comp measurable_snd)
  have a3 : MeasurableSet (Rs K s) := (S.rmeas K s hK).2
  exact MeasurableSet.iff (a1 meas_prior) (a2 a3)

theorem rq_ae (S : N49_2Fin.Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) :
    ∀ᵐ h ∂s.rootLaw K, ∀ᵐ p ∂HA.prod HA, Rq K s G p h := by
  have hc : ∀ᵐ g ∂JR K s, ∀ᵐ v ∂HA, N49_1Fin.Cts (RR K s v g) := cts_aeR (s := s) S.toRuleSteps hK
  have hc' := pull0 S hK hc
  filter_upwards [sorted_of_nested S hK hG hN, hc'] with h a b
  have h3 : ∀ᵐ p ∂HA.prod HA, N49_1Fin.Cts (RR K s p.1 (rootSigned K 0 h)) := Measure.quasiMeasurePreserving_fst.ae b
  have h4 : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem N49_1Fin.openH.measurableSet)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem N49_1Fin.openH.measurableSet))
  filter_upwards [a.2, h3, h4] with p a b c
  exact a.trans ⟨fun d => ⟨c.1, c.2, b, d⟩, fun d => d.2.2.2⟩

/-- Almost every pair, almost surely. -/
theorem pairs_ae (S : N49_2Fin.Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) :
    ∀ᵐ p ∂HA.prod HA, ∀ᵐ h ∂s.rootLaw K, Rq K s G p h := by
  have hP : IsProbabilityMeasure (s.rootLaw K) := prob_root S hK
  exact (Measure.ae_ae_comm (meas_rq S hK hG.1)).2 (rq_ae S hK hG hN)

/-- There is one point which is good for almost every other point. -/
theorem one_point (S : N49_2Fin.Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) :
    ∃ v ∈ H, ∀ᵐ b ∂HA, ∀ᵐ h ∂s.rootLaw K, Ord K s G v (-b⁻¹) h ∧ Ord K s G (-b⁻¹) v h := by
  have h1 := pairs_ae S hK hG hN
  have h2 : ∀ᵐ p ∂HA.prod HA, ∀ᵐ h ∂s.rootLaw K, Rq K s G p.swap h :=
    (Measure.measurePreserving_swap (μ := HA) (ν := HA)).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod (h1.and h2)
  have hne : (ae HA).NeBot := by
    rw [ae_neBot]
    intro h0
    have h5 : HA H = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_self] at h5
    exact (N49_1Fin.openH.measure_pos volume ⟨_, I_mem⟩).ne' h5
  obtain ⟨a, ha, haH⟩ := (h3.and (ae_restrict_mem N49_1Fin.openH.measurableSet)).exists
  refine ⟨-a⁻¹, neg_inv_H haH, ?_⟩
  filter_upwards [ha, ae_restrict_mem N49_1Fin.openH.measurableSet] with b hb hbH
  filter_upwards [hb.1, hb.2, chordy_of S hK hG, pull0 S hK (S.fine K s hK a haH), pull0 S hK (S.fine K s hK b hbH)] with h k1 k2 hc fa fb
  have e1 := prior_exch hc (neg_inv_H haH) (neg_inv_H hbH)
  have e2 := prior_exch hc (neg_inv_H hbH) (neg_inv_H haH)
  rw [neg_inv_inv, neg_inv_inv] at e1 e2
  unfold Ord
  rw [neg_inv_inv, neg_inv_inv, ← e1, ← e2]
  exact ⟨k1.trans ⟨fun d => d.2.2.2, fun d => ⟨haH, hbH, fineR_cts fa, d⟩⟩, k2.trans ⟨fun d => d.2.2.2, fun d => ⟨hbH, haH, fineR_cts fb, d⟩⟩⟩

end IGBlueprint.Lib.N64_7Fin
