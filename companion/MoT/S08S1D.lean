import IGBlueprint.Lib.N79_1FedBevCrv
import MoT.S08S1B

/-!
# Piece 8.S1, part D: the relation "`d` is the code of a piece of the plane cut along `c`" is Borel
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real ComplexConjugate

namespace MoT.S08S1

open MoT.S13C0 MoT.S05M2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

instance : BorelSpace Sph := ⟨rfl⟩

instance : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun s t h => by
  cases s <;> cases t <;> simp_all

instance : StandardBorelSpace C(Kh, Sph) := inferInstance
instance : StandardBorelSpace C(unitInterval, ℝ) := inferInstance
instance : StandardBorelSpace Code := inferInstance

theorem meas_off : Measurable off := off_hits (F := fun c : Curve => c.finiteTrace) (fun c => ChartChoice.isClosed_finiteTrace c) fun q r _ => by
  have h := (N4_7Meas.measurableSet_sub (isCompact_closedBall (rpt q) (r : ℝ)) isOpen_empty).compl
  convert h using 1
  ext c
  simp only [mem_ofPred_eq, mem_compl_iff, subset_empty_iff, nonempty_iff_ne_empty]

theorem meas_w : Measurable fun x : Curve × Code => x.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
theorem meas_ω : Measurable fun x : Curve × Code => x.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)

theorem meas_g (y : Kh) : Measurable fun d : Code => d.2.1 y :=
  (continuous_eval_const y).measurable.comp (measurable_fst.comp measurable_snd)

theorem meas_v (s : Side) (t : unitInterval) : Measurable fun d : Code => d.2.2 s t :=
  (continuous_eval_const t).measurable.comp ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))

/-- **The relation is Borel.** -/
theorem meas_codes (e : ℕ → ℂ) (n : ℕ) : MeasurableSet {x : Curve × Code | Codes e n x.1 x.2} := by
  have mo : Measurable fun x : Curve × Code => off x.1 := meas_off.comp measurable_fst
  have h1 : MeasurableSet {x : Curve × Code | Lead e (off x.1) n} := mo (measurableSet_lead e n)
  have h2 : MeasurableSet {x : Curve × Code | Disky (off x.1) (e n)} := (mo.prodMk measurable_const) measurableSet_disky
  have h3 : MeasurableSet {x : Curve × Code | ‖x.2.1.1‖ = 1} := meas_w.norm (measurableSet_singleton _)
  have h4 : MeasurableSet {x : Curve × Code | 0 < x.2.1.1.im} := measurableSet_lt measurable_const (Complex.measurable_im.comp meas_w)
  have h5 : MeasurableSet {x : Curve × Code | ‖x.2.1.2‖ = 1} := meas_ω.norm (measurableSet_singleton _)
  have h6 : ∀ q : ℚ × ℚ, ∀ h : rpt q ∈ H, MeasurableSet {x : Curve × Code |
      x.2.2.1 ⟨pt (rpt q), subset_closure ⟨_, h, rfl⟩⟩ = pt (rmap (off x.1) (e n) (mob x.2.1.1 x.2.1.2 (rpt q)))} := fun q h => by
    have m1 : Measurable fun x : Curve × Code => mob x.2.1.1 x.2.1.2 (rpt q) :=
      meas_ω.mul ((measurable_const.sub meas_w).div (measurable_const.sub (Complex.continuous_conj.measurable.comp meas_w)))
    have hp : Measurable pt := OnePoint.continuous_coe.measurable
    exact measurableSet_eq_fun ((meas_g _).comp measurable_snd)
      (hp.comp (measurable_rmap.comp (mo.prodMk (measurable_const.prodMk m1))))
  have h7 : ∀ s, MeasurableSet {x : Curve × Code | Monotone (x.2.2.2 s)} := fun s => by
    have hc : IsClosed {v : C(unitInterval, ℝ) | Monotone v} := by
      have h : {v : C(unitInterval, ℝ) | Monotone v} = ⋂ a, ⋂ b, ⋂ _ : a ≤ b, {v | v a ≤ v b} := by
        ext v; simp only [mem_ofPred_eq, mem_iInter]; exact Iff.rfl
      rw [h]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_eval_const a) (continuous_eval_const b)
    exact ((measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) :
      Measurable fun x : Curve × Code => x.2.2.2 s) hc.measurableSet
  have mv : ∀ s t, Measurable fun x : Curve × Code => x.2.2.2 s t := fun s t => (meas_v s t).comp measurable_snd
  have h8 : ∀ s, ∀ q r : ℚ, MeasurableSet {x : Curve × Code | x.2.2.2 s (tm q) < x.2.2.2 s (tm r)} := fun s q r =>
    measurableSet_lt (mv _ _) (mv _ _)
  have h9 : ∀ s, MeasurableSet {x : Curve × Code | 0 ≤ x.2.2.2 s 0 ∧ x.2.2.2 s 1 ≤ 1} := fun s =>
    (measurableSet_le measurable_const (mv _ _)).inter (measurableSet_le (mv _ _) measurable_const)
  have h10 : ∀ s, ∀ q : ℚ, MeasurableSet {x : Curve × Code | x.2.2.1 (bp s q) = x.1.run (x.2.2.2 s (tm q))} := fun s q =>
    measurableSet_eq_fun ((meas_g _).comp measurable_snd) (N79_1FedBev.run_meas measurable_fst (mv _ _))
  have e : {x : Curve × Code | Codes e n x.1 x.2} =
      {x | Lead e (off x.1) n} ∩ ({x | Disky (off x.1) (e n)} ∩ ({x | ‖x.2.1.1‖ = 1} ∩ ({x | 0 < x.2.1.1.im} ∩ ({x | ‖x.2.1.2‖ = 1} ∩
      ((⋂ q : ℚ × ℚ, ⋂ h : rpt q ∈ H, {x | x.2.2.1 ⟨pt (rpt q), subset_closure ⟨_, h, rfl⟩⟩ =
          pt (rmap (off x.1) (e n) (mob x.2.1.1 x.2.1.2 (rpt q)))}) ∩
      ((⋂ s, {x | Monotone (x.2.2.2 s)}) ∩ ((⋂ s, ⋂ q : ℚ, ⋂ r : ℚ, ⋂ _ : 0 < q, ⋂ _ : q < r, {x | x.2.2.2 s (tm q) < x.2.2.2 s (tm r)}) ∩
      ((⋂ s, {x | 0 ≤ x.2.2.2 s 0 ∧ x.2.2.2 s 1 ≤ 1}) ∩
        ⋂ s, ⋂ q : ℚ, ⋂ _ : 0 < q, {x | x.2.2.1 (bp s q) = x.1.run (x.2.2.2 s (tm q))})))))))) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩⟩
  rw [e]
  have : Countable Side := Finite.to_countable
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun h => h6 q h).inter
    ((MeasurableSet.iInter h7).inter ((MeasurableSet.iInter fun s => MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => h8 s q r).inter ((MeasurableSet.iInter h9).inter
        (MeasurableSet.iInter fun s => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => h10 s q)))))))))

end MoT.S08S1
