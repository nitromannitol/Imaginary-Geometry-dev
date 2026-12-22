import IGBlueprint.Lib.N25_1FinLocP
import IGBlueprint.Lib.N25_1FinBridge
import IGBlueprint.Lib.N21_3FinChar

/-!
# Node 25.1: reading the absolute lift of a plane ray

Let `Φ` have the entrance law. Up to a stop, the lift of the ray, turned by the aligned integer
and by the integer of a local representative of the field, is read from the record at the stop and
from the values of that representative on tests near the seed (`read_lift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N21_3Fin N21_3 N21_2Fin LQGMetric

variable {p : Seed} {ν : Measure (PlanePair p)}

theorem stop_const [IsProbabilityMeasure ν] (T : ℝ) :
    RecordStop (ν.map Prod.fst) PlaneRay.past fun _ => T := by
  refine ⟨aemeasurable_const, fun t => ?_⟩
  by_cases h : T ≤ t
  · exact ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun _ => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun _ => by simp [h]⟩

theorem stop_min {τ : PlaneRay → ℝ} (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) (s : ℝ) :
    RecordStop (ν.map Prod.fst) PlaneRay.past fun e => min (τ e) s := by
  refine ⟨hτ.1.min aemeasurable_const, fun t => ?_⟩
  by_cases h : s ≤ t
  · have : {e | min (τ e) s ≤ t} = univ := by ext e; simp [h]
    rw [this]
    exact ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun _ => Iff.rfl⟩
  · have : {e | min (τ e) s ≤ t} = {e | τ e ≤ t} := by ext e; simp [h]
    rw [this]; exact hτ.2 t

theorem dco_turn (hp : p.good) : dco p * fullTurn = p.r := by
  have := Real.sqrt_pos.2 hp.1
  unfold dco fullTurn Seed.r lam InteractingSLE.sleLambda
  field_simp

/-- The turned lift from the centre value. -/
theorem lift_center (hp : p.good) {e : PlaneRay} (he : e.admissible) (t : ℝ) (j : ℤ) :
    e.U t + j * fullTurn = (centerValue e p t + j * p.r - (p.b * t + p.C - π * p.σ)) / dco p -
      p.ρ / (p.ρ + 2) * e.X t := by
  have hg := goodRay_of_admissible he
  have h1 := center_phv hp he t
  unfold phv at h1
  rw [rU_eq hg, rX_eq hg] at h1
  have h2 := dco_pos hp
  rw [h1, ← dco_turn hp]
  field_simp
  ring

theorem meas_nIdx {α : Type} [MeasurableSpace α] {r : ℝ} {Z : ℕ → α → ℝ}
    (h : ∀ k, Measurable (Z k)) : Measurable fun x => nIdx r fun k => Z k x :=
  (measurable_nIdx r).comp (measurable_pi_iff.2 h)

theorem meas_lift {α : Type} [MeasurableSpace α] {A S X : α → ℝ} {G : α → ℤ} (r β C d e : ℝ)
    (hA : Measurable A) (hS : Measurable S) (hX : Measurable X) (hG : Measurable G) :
    Measurable fun x => (A x + r * (G x : ℝ) - (β * S x + C)) / d - e * X x := by
  have hz : Measurable fun x => (G x : ℝ) :=
    (measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp hG
  fun_prop

theorem meas_ite {α : Type} [MeasurableSpace α] {f : α → ℝ} (q : Prop) [Decidable q]
    (h : q → Measurable f) : Measurable fun x => if q then f x else 0 := by
  by_cases hq : q
  · simp only [hq, ite_true]; exact h hq
  · simp only [hq, ite_false]; exact measurable_const

variable {Ω : Type} {𝓖 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Φ : Ω → PlanePair p}

/-- **Reading the lift.** -/
theorem read_lift (hp : p.good) (hJ : PlanePrescription p ν) (hΦ : AEMeasurable Φ P)
    (hν : P.map Φ = ν) {M₀ : PlanePair p → PlaneField} {n₀ : PlanePair p → ℤ}
    (h0 : StopData ν (fun _ => 0) M₀ n₀) {τ : PlaneRay → ℝ}
    (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) {Ht : ℕ → Ω → ℝ} {K : ℕ} {mI : Ω → ℤ}
    (hF : MeasurableSpace.comap Φ (Fst ν τ) ≤ Com 𝓖 P)
    (hHm : ∀ k, K ≤ k → Measurable[Com 𝓖 P] (Ht k))
    (hHt : ∀ᵐ x ∂P, ∀ k, K ≤ k → Ht k x = (Φ x).2.rep (nearTest k) + mI x * p.r) :
    Measurable[Com 𝓖 P] fun x =>
      ((Φ x).1.addIndex (idx M₀ n₀ (Φ x) + mI x)).absolute (τ (Φ x).1) := by
  have hprob := hJ.1
  have hr : 0 < p.r := r_pos hp
  have hadm : ∀ᵐ x ∂P, (Φ x).1.admissible := by
    have := hJ.2.2.1; rw [← hν] at this; exact ae_of_ae_map hΦ this
  have hist_m : AEMeasurable (hist (p := p) τ) ν := aem_hist hp hJ hτ
  -- what is read from the record
  have hrec : ∀ {E : Type} [MeasurableSpace E] {f : PlanePair p → E},
      Measurable[Com (Fst ν τ) ν] f → Measurable[Com 𝓖 P] fun x => f (Φ x) := fun hf =>
    (com_comap hΦ hν hf).mono (com_le_com hF) le_rfl
  have hhist : Measurable[Com 𝓖 P] fun x => hist (p := p) τ (Φ x) :=
    hrec (measurable_com_readSigma hist_m)
  have hpast : ∀ u, Measurable[Com 𝓖 P] fun x => (Φ x).1.past (τ (Φ x).1) u := fun u =>
    ((measurable_pi_apply u).comp measurable_snd.fst).comp hhist
  have hτm : Measurable[Com 𝓖 P] fun x => τ (Φ x).1 := measurable_fst.comp hhist
  refine measurable_ray ?_ (fun u => ?_) (fun u => ?_) fun u => ?_
  · filter_upwards [hadm] with x hx
    refine good_absolute (N26_1Fin.good_addIndex ?_ _) _
    have := N21_3Fin.admissible_cont hx
    exact ⟨this.1.1, this.1.2, this.2⟩
  · -- the lift at time `u`
    let σ : PlaneRay → ℝ := fun e => min (τ e) u
    have hσ : RecordStop (ν.map Prod.fst) PlaneRay.past σ := stop_min hτ u
    obtain ⟨M, n, hM⟩ := exists_stopData hJ hσ
    obtain ⟨M', n', hM'⟩ := exists_stopData hJ (stop_const (ν := ν) (max u 0))
    obtain ⟨ψ, hψ⟩ := exists_center p u
    have hle : Fst ν σ ≤ Fst ν τ := fst_mono hJ.2.2.1 hσ hist_m (ae_of_all _ fun x => min_le_left _ _)
    have hMφ : ∀ φ : TestC, Measurable[Com 𝓖 P] fun x => M (Φ x) φ := fun φ =>
      hrec (f := fun y => M y φ) ((measurable_com_of_aesm (mean_aesm hM.green φ)).mono
        (com_mono hle) le_rfl)
    have hc1 : ∀ᵐ y ∂ν, centerValue y.1 p (σ y.1) + idx M₀ n₀ y * p.r =
        M y ψ + p.r * nIdx p.r (fun k => dif Prod.snd M (nearTest k) y) := by
      have a1 := idx_const hp hJ hM hM' (ae_of_all _ fun y => (min_le_right _ _).trans (le_max_left _ _))
      have a2 := idx_const hp hJ h0 hM' (ae_of_all _ fun y => le_max_right _ _)
      filter_upwards [a1, a2, hM.rep, hJ.2.2.1] with y b1 b2 b3 b4
      have b5 := hψ.mean y.1 b4 (σ y.1) (min_le_right _ _) (M y) (n y) b3.2
      rw [b2, ← b1, b5]
      unfold idx
      push_cast; ring
    have hc2 := exists_index (F := hist σ) hr measurable_snd.aemeasurable hM.green (ae_pit hp hJ σ)
    rw [← hν] at hc1 hc2
    let G : Ω → ℤ := fun x => nIdx p.r fun k => if K ≤ k then Ht k x - M (Φ x) (nearTest k) else 0
    have hG : Measurable[Com 𝓖 P] G := @meas_nIdx Ω (Com 𝓖 P) p.r _ fun k =>
      @meas_ite Ω (Com 𝓖 P) _ _ _ fun hk => (hHm k hk).sub (hMφ _)
    have hσm : Measurable[Com 𝓖 P] fun x => σ (Φ x).1 := hτm.min measurable_const
    have hXm : Measurable[Com 𝓖 P] fun x => (Φ x).1.X (σ (Φ x).1) := by
      refine measurable_com_congr (ae_of_all _ fun x => ?_) (measurable_snd.fst.comp (hpast u))
      show _ = (Φ x).1.X (min u (τ (Φ x).1))
      rw [min_comm]
    have hfin := @meas_lift Ω (Com 𝓖 P) _ _ _ _ p.r p.b (p.C - π * p.σ) (dco p)
      (p.ρ / (p.ρ + 2)) (hMφ ψ) hσm hXm hG
    refine measurable_com_congr ?_ hfin
    filter_upwards [hadm, ae_of_ae_map hΦ hc1, ae_of_ae_map hΦ hc2, hHt] with x b1 b2 b3 b4
    show (Φ x).1.U (min (τ (Φ x).1) u) + ((idx M₀ n₀ (Φ x) + mI x : ℤ) : ℝ) * fullTurn = _
    rw [show min (τ (Φ x).1) u = σ (Φ x).1 from rfl, lift_center hp b1]
    have b5 : G x = nIdx p.r (fun k => dif Prod.snd M (nearTest k) (Φ x)) + mI x := by
      refine nIdx_eq hr ?_
      have b6 := b3.add_const (mI x * p.r)
      push_cast
      rw [mul_add, mul_comm p.r (mI x : ℝ)]
      refine b6.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      simp only [hk, ite_true]
      rw [b4 k hk]
      unfold N22_1Fin.dif; ring
    rw [b5]
    push_cast
    rw [add_mul, ← add_assoc, b2]
    ring
  · refine measurable_com_congr (ae_of_all _ fun x => ?_) (measurable_snd.fst.comp (hpast u))
    show (Φ x).1.X (min (τ (Φ x).1) u) = (Φ x).1.X (min u (τ (Φ x).1))
    rw [min_comm]
  · refine measurable_com_congr (ae_of_all _ fun x => ?_) (measurable_snd.snd.comp (hpast u))
    show (Φ x).1.η (min (τ (Φ x).1) u) = (Φ x).1.η (min u (τ (Φ x).1))
    rw [min_comm]

end IGBlueprint.Lib.N25_1Fin
