import MoT.S09B1A
import MoT.S09B1B

/-!
# 9b1, part C: the joint law with the hitting time, the hitting times on the original space, and the coupling
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.Williams (hitLevel)
open scoped NNReal ENNReal

namespace MoT.S09B1

variable {v d : ℝ}

theorem measurable_hitLevel (b : ℝ) : Measurable fun w : HalfPath => hitLevel w b :=
  QuantumZipper.Williams.measurable_hitLevel_gen (f := fun (w : HalfPath) t => w t) (fun w => w.continuous) S04L1.measurable_eval b

theorem radial_law' (hv : 0 < v) (hd : 0 ≤ d) {m b : ℝ} (hmb : m < b) :
    twoSided.map (fun β => (S04B1.hitT v d (b - m) β, shifted v d m b β)) =
      wiener.map (fun w => (hitLevel (S04L1.lin v d m w) b, S04L1.lin v d m w)) := by
  have hF : Measurable fun x : HalfPath => (hitLevel x b, x) := (measurable_hitLevel b).prodMk measurable_id
  have h1 := congrArg (Measure.map fun x : HalfPath => (hitLevel x b, x)) (map_shifted hv hd hmb)
  rw [Measure.map_map hF (measurable_shifted_right v d m b), Measure.map_map hF (S04L1.measurable_lin_right v d m)] at h1
  refine (Measure.map_congr ?_).trans h1
  filter_upwards [ae_goodTwo hv hd] with β h
  exact Prod.ext (h.isLeast m b).csInf_eq.symm rfl

/-! ## The original space -/

theorem ae_hit (hv : 0 < v) (hd : 0 ≤ d) {b : ℝ} (hb : 0 < b) : ∀ᵐ w ∂wiener, ∃ t, S04L1.lin v d 0 w t = b := by
  have hS : MeasurableSet {x : HalfPath | x (hitLevel x b) = b} :=
    (measurable_eval_path.comp (measurable_id.prodMk (measurable_hitLevel b))) (measurableSet_singleton b)
  have h1 : ∀ᵐ x ∂twoSided.map (shifted v d 0 b), x (hitLevel x b) = b := by
    refine (ae_map_iff (measurable_shifted_right v d 0 b).aemeasurable hS).2 ?_
    filter_upwards [ae_goodTwo hv hd] with β h
    have h2 := h.isLeast 0 b
    have h3 : hitLevel (shifted v d 0 b β) b = _ := h2.csInf_eq
    rw [h3]; exact h2.1
  rw [map_shifted hv hd hb] at h1
  exact (ae_of_ae_map (S04L1.measurable_lin_right v d 0).aemeasurable h1).mono fun w hw => ⟨_, hw⟩

theorem ae_tendsto_hitLevel' (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ w ∂wiener, ∀ m : ℝ,
    (∀ b, m ≤ b → IsLeast {t : ℝ≥0 | S04L1.lin v d m w t = b} (hitLevel (S04L1.lin v d m w) b)) ∧
      Tendsto (fun b => hitLevel (S04L1.lin v d m w) b) atTop atTop := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_hit hv hd (b := (n : ℝ) + 1) (by positivity),
    isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw h0 m
  have h1 : ∀ b, m ≤ b → IsLeast {t : ℝ≥0 | S04L1.lin v d m w t = b} (hitLevel (S04L1.lin v d m w) b) := by
    intro b hb
    obtain ⟨n, hn⟩ := exists_nat_ge (b - m)
    obtain ⟨t, ht⟩ := hw n
    have hc := (S04L1.lin v d m w).continuous
    have ht' : 0 + √v * w t + d * t = (n : ℝ) + 1 := ht
    have e0 : S04L1.lin v d m w 0 = m := by
      show m + √v * w 0 + d * ((0 : ℝ≥0) : ℝ) = m
      rw [h0]; simp
    have e1 : b ≤ S04L1.lin v d m w t := by
      show b ≤ m + √v * w t + d * t
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hc.continuousOn ⟨by rw [e0]; exact hb, e1⟩
    exact ⟨(isClosed_eq hc continuous_const).csInf_mem ⟨s, hs⟩ (OrderBot.bddBelow _), fun u hu => csInf_le (OrderBot.bddBelow _) hu⟩
  refine ⟨h1, tendsto_time (S04L1.lin v d m w).continuous tendsto_id ?_⟩
  filter_upwards [eventually_ge_atTop m] with b hb using (h1 b hb).1

/-! ## The coupling -/

/-- A random variable `F` on `(Ω, P)` with the law of the first coordinate under `ρ` can be completed, on an extension, to a pair of law `ρ`. -/
theorem exists_extension {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → X} (hF : Measurable F) (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (h : ρ.map Prod.fst = P.map F) :
    ∃ R : Measure (Ω × Y), R.map Prod.fst = P ∧ R.map (fun q => (F q.1, q.2)) = ρ := by
  refine ⟨P ⊗ₘ (ρ.condKernel.comap F hF), Measure.fst_compProd _ _, ?_⟩
  have hG : Measurable fun q : Ω × Y => (F q.1, q.2) := (hF.comp measurable_fst).prodMk measurable_snd
  ext S hS
  have h1 : ρ S = (ρ.fst ⊗ₘ ρ.condKernel) S := by rw [ρ.disintegrate ρ.condKernel]
  rw [Measure.map_apply hG hS, Measure.compProd_apply (hG hS), h1, Measure.compProd_apply hS, Measure.fst, h,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hF]
  rfl

theorem ae_snd_of_map {Ω E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y] {τ : Measure (Ω × Y)} {f : Ω × Y → E}
    (hf : Measurable f) {μ : Measure E} {ν : Measure Y} [SFinite ν] (h : τ.map (fun q => (f q, q.2)) = μ.prod ν) {p : Y → Prop}
    (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ q ∂τ, p q.2 := by
  have h1 : ∀ᵐ r ∂τ.map (fun q => (f q, q.2)), p r.2 := by
    rw [h]; exact Measure.quasiMeasurePreserving_snd.ae hp
  exact ae_of_ae_map (hf.prodMk measurable_snd).aemeasurable h1

theorem radial_coupling' {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (hv : 0 < v) (hd : 0 ≤ d) {O : Ω → E} (hO : Measurable O) {B : Ω → HalfPath} (hB : Measurable B) (hBl : P.map B = wiener)
    (hOB : IndepFun O B P) {m b : E → ℝ} (hm : Measurable m) (hb : Measurable b) :
    ∃ ρ : Measure (Ω × TwoSided), ρ.map Prod.fst = P ∧ ρ.map (fun q => (O q.1, q.2)) = (P.map O).prod twoSided ∧
      ∀ᵐ q ∂ρ, m (O q.1) < b (O q.1) →
        IsLeast {t : ℝ≥0 | S04L1.lin v d (m (O q.1)) (B q.1) t = b (O q.1)} (hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))) ∧
        IsGreatest {t : ℝ≥0 | firstHit v d q.2 (-(t : ℝ)) = m (O q.1) - b (O q.1)}
          (hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))) ∧
        ∀ x : ℝ, -(hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1)) : ℝ) ≤ x →
          S04L1.lin v d (m (O q.1)) (B q.1) (x + hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))).toNNReal - b (O q.1) =
            firstHit v d q.2 x := by
  classical
  have : PolishSpace HalfPath := LQGMetric.polishSpace_continuousMap _ _
  set μ := P.map O with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hlt : MeasurableSet {e | m e < b e} := measurableSet_lt hm hb
  let A : E → TwoSided × HalfPath → HalfPath := fun e p => if m e < b e then shifted v d (m e) (b e) p.1 else S04L1.lin v d (m e) p.2
  have hA : Measurable (Function.uncurry A) := by
    refine Measurable.ite (measurable_fst hlt) ?_ ?_
    · exact (measurable_shifted_obs v d hm hb).comp (measurable_fst.prodMk measurable_snd.fst)
    · exact (measurable_lin_obs v d hm).comp (measurable_fst.prodMk measurable_snd.snd)
  have hAlaw : ∀ e, (twoSided.prod wiener).map (A e) = wiener.map (S04L1.lin v d (m e)) := by
    intro e
    by_cases he : m e < b e
    · have e1 : A e = shifted v d (m e) (b e) ∘ Prod.fst := by funext p; exact ite_eq_left he
      rw [e1, ← Measure.map_map (measurable_shifted_right v d _ _) measurable_fst, measurePreserving_fst.map_eq, map_shifted hv hd he]
    · have e1 : A e = S04L1.lin v d (m e) ∘ Prod.snd := by funext p; exact ite_eq_right he
      rw [e1, ← Measure.map_map (S04L1.measurable_lin_right v d _) measurable_snd, measurePreserving_snd.map_eq]
  let G : E × (TwoSided × HalfPath) → (E × HalfPath) × TwoSided := fun p => ((p.1, A p.1 p.2), p.2.1)
  have hG : Measurable G := (measurable_fst.prodMk hA).prodMk measurable_snd.fst
  let F : Ω → E × HalfPath := fun ω => (O ω, S04L1.lin v d (m (O ω)) (B ω))
  have hF : Measurable F := hO.prodMk ((measurable_lin_obs v d hm).comp (hO.prodMk hB))
  have hρp : IsProbabilityMeasure ((μ.prod (twoSided.prod wiener)).map G) := inferInstance
  have hfst : ((μ.prod (twoSided.prod wiener)).map G).map Prod.fst = P.map F := by
    have h1 : P.map (fun ω => (O ω, B ω)) = μ.prod wiener := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hO.aemeasurable hB.aemeasurable).1 hOB, hBl]
    have h2 : Measurable fun p : E × HalfPath => (p.1, S04L1.lin v d (m p.1) p.2) := measurable_fst.prodMk (measurable_lin_obs v d hm)
    have h3 : P.map F = (P.map fun ω => (O ω, B ω)).map fun p => (p.1, S04L1.lin v d (m p.1) p.2) :=
      (Measure.map_map h2 (hO.prodMk hB)).symm
    rw [h3, h1, Measure.map_map measurable_fst hG]
    exact map_prod_congr hA (measurable_lin_obs v d hm) (ae_of_all _ hAlaw)
  obtain ⟨τ, hR1, hR2⟩ := exists_extension P hF _ hfst
  have hFR : Measurable fun q : Ω × TwoSided => (F q.1, q.2) := (hF.comp measurable_fst).prodMk measurable_snd
  have hR3 : τ.map (fun q => (O q.1, q.2)) = μ.prod twoSided := by
    have hp : Measurable fun p : (E × HalfPath) × TwoSided => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
    have h1 := congrArg (Measure.map fun p : (E × HalfPath) × TwoSided => (p.1.1, p.2)) hR2
    rw [Measure.map_map hp hFR, Measure.map_map hp hG] at h1
    exact h1.trans ((MeasurePreserving.id μ).prod (measurePreserving_fst (μ := twoSided) (ν := wiener))).map_eq
  refine ⟨τ, hR1, hR3, ?_⟩
  have hset : MeasurableSet {p : (E × HalfPath) × TwoSided | m p.1.1 < b p.1.1 → p.1.2 = shifted v d (m p.1.1) (b p.1.1) p.2} := by
    have h1 : MeasurableSet {p : (E × HalfPath) × TwoSided | p.1.2 = shifted v d (m p.1.1) (b p.1.1) p.2} :=
      measurableSet_eq_fun measurable_fst.snd ((measurable_shifted_obs v d hm hb).comp (measurable_fst.fst.prodMk measurable_snd))
    exact (measurable_fst.fst hlt).imp h1
  have hae : ∀ᵐ q ∂τ, m (O q.1) < b (O q.1) → S04L1.lin v d (m (O q.1)) (B q.1) = shifted v d (m (O q.1)) (b (O q.1)) q.2 := by
    refine ae_of_ae_map (f := fun q : Ω × TwoSided => (F q.1, q.2)) hFR.aemeasurable
      (p := fun p : (E × HalfPath) × TwoSided => m p.1.1 < b p.1.1 → p.1.2 = shifted v d (m p.1.1) (b p.1.1) p.2) ?_
    rw [hR2]
    exact (ae_map_iff hG.aemeasurable hset).2 (ae_of_all _ fun p hp => ite_eq_left hp)
  have hgood := ae_snd_of_map (hO.comp measurable_fst) hR3 (radial_path' hv hd)
  filter_upwards [hae, hgood] with q h1 h2 hlt
  obtain ⟨h3, h4, h5, -, h6⟩ := h2.2.1 _ _ hlt
  rw [h1 hlt, h5]
  refine ⟨h4, h3, fun x hx => ?_⟩
  rw [h6, Real.coe_toNNReal _ (by linarith)]
  simp

end MoT.S09B1
