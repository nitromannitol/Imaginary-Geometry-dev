import MoT.S04B3BD
import MoT.S04B1M
import MoT.S04B2H
import MoT.S04B4A

/-!
# B3b, part E: the excursions of `eq:excursion` in their clock

`ae_exc`: almost every excursion is as in part D; `aemeasurable_excClock`: its reading in the clock is a measurable function of the data;
`ae_hit`: it reaches `r = e^{γl/2}` if and only if the maximum is at least `l`, and then what is seen from the first hit of `r` is `ch v c l`, read in its clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B1 S04B2 S04B4 Anc

variable {γ v c : ℝ}

theorem continuous_exc {q : TwoSided × ℝ} (h1 : condPos v c q.1.2.1 0 = 0) (h2 : condPos v c q.1.2.2 0 = 0) : Continuous (exc v c q) := by
  have h : exc v c q = _ := exc_eq (v := v) (c := c) (b := q.1) (m := q.2) h1 h2
  rw [h]; exact (two _ _).continuous

theorem exc_right (q : TwoSided × ℝ) {x : ℝ} (hx : 0 ≤ x) : exc v c q x = q.2 - condPos v c q.1.2.2 x.toNNReal := by
  rw [exc, hat, ite_eq_left hx]; ring

theorem exc_left {q : TwoSided × ℝ} (h1 : condPos v c q.1.2.1 0 = 0) (h2 : condPos v c q.1.2.2 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    exc v c q x = q.2 - condPos v c q.1.2.1 (-x).toNNReal := by
  rcases hx.lt_or_eq with h | rfl
  · rw [exc, hat, ite_eq_right (not_le.2 h)]; ring
  · rw [exc_right q le_rfl]; simp [h1, h2]

theorem measurePreserving_snd₃ : MeasurePreserving (fun b : TwoSided => b.2.2) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
  (measurePreserving_snd (μ := Measure.pi fun _ : Fin 3 => wiener) (ν := Measure.pi fun _ : Fin 3 => wiener)).comp
    (measurePreserving_snd (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)))

/-- Almost every excursion has a finite clock and goes to `-∞` at both ends. -/
theorem ae_exc (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) : ∀ᵐ q ∂excM v c, Exc γ v (exc v c q) := by
  have hL : ∀ m, 0 < m → LastPassage v c m := fun _ hm => S04L2.last_passage hv hc.le hm
  have hI := ae_integrableOn_exp_condPos hv c hγ
  have hT := ae_tendsto_condPos hL hv
  have h : ∀ᵐ b ∂twoSided, _ := (((ae_twoSided hv hc).and (measurePreserving_fst₃.quasiMeasurePreserving.ae (hI.and hT))).and
    (measurePreserving_snd₃.quasiMeasurePreserving.ae (hI.and hT)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  obtain ⟨⟨⟨-, -, a1, a2⟩, i1, t1⟩, i2, t2⟩ := hq
  have h1 : condPos v c q.1.2.1 0 = 0 := a1
  have h2 : condPos v c q.1.2.2 0 = 0 := a2
  have key : ∀ {R : ℝ≥0 → ℝ}, IntegrableOn (fun t : ℝ => Real.exp (-γ * R t.toNNReal)) (Ici 0) →
      IntegrableOn (fun t : ℝ => γ ^ 2 * v / 4 * Real.exp (γ * (q.2 - R t.toNNReal))) (Ici 0) := fun {R} hR => by
    refine (hR.const_mul (γ ^ 2 * v / 4 * Real.exp (γ * q.2))).congr (Eventually.of_forall fun t => ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have lim : ∀ {R : ℝ≥0 → ℝ}, Tendsto R atTop atTop → Tendsto (fun t : ℝ => Real.exp (γ / 2 * (q.2 - R t.toNNReal))) atTop (𝓝 0) := fun {R} hR => by
    refine Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (half_pos hγ)).2 ?_)
    exact tendsto_atBot_add_const_left _ q.2 (tendsto_neg_atTop_atBot.comp (hR.comp tendsto_real_toNNReal_atTop))
  refine ⟨continuous_exc h1 h2, ?_, ?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ((key i2).congr_fun (fun t ht => ?_) measurableSet_Ici)
    · have h6 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ici 0)).2 (key i1)
      have e : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext x; simp
      rw [e] at h6
      refine h6.congr_fun (fun t ht => ?_) measurableSet_Iic
      simp only [Function.comp, speed, exc_left h1 h2 (show t ≤ 0 from ht)]
    · simp only [speed, exc_right q (show 0 ≤ t from ht)]
  · refine ((lim t1).comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    simp only [Function.comp, uu, exc_left h1 h2 hx]
  · refine (lim t2).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [uu, exc_right q hx]

/-- A path on the line from time zero on. -/
def hf (g : C(ℝ, ℝ)) : HalfPath := ⟨fun t => g t, by fun_prop⟩

theorem measurable_hf : Measurable hf := ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (t : ℝ)

/-- The path after the first hit of `l`. -/
def dn (v c l : ℝ) (q : TwoSided × ℝ) : HalfPath := hf (ch v c l q)

theorem measurable_dn (v c l : ℝ) : Measurable (dn v c l) := measurable_hf.comp (measurable_ch v c l)

/-- The excursion in its clock. -/
def EC (γ v c : ℝ) (q : TwoSided × ℝ) : HalfPath × ℝ≥0 := Sk04.excClock γ v (exc v c q)

theorem ae_hit (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) {l r : ℝ} (hr : Real.exp (γ / 2 * l) = r) :
    ∀ᵐ q ∂excM v c, ((EC γ v c q).1 ∈ Hit r ↔ l ≤ q.2) ∧ (l ≤ q.2 →
      (∀ u, sh1 r (EC γ v c q).1 u = inClock γ v (Ici 0) (ext (dn v c l q)) u) ∧ Continuous (inClock γ v (Ici 0) (ext (dn v c l q)))) := by
  have h1 := (ae_restrict_iff' (measurable_snd measurableSet_Ici)).1 (ae_first_hit hv hc l)
  filter_upwards [ae_exc hγ hv hc, h1] with q hq h2
  have key : l ≤ q.2 → (EC γ v c q).1 ∈ Hit r ∧ (∀ u, sh1 r (EC γ v c q).1 u = inClock γ v (Ici 0) (ext (dn v c l q)) u) ∧
      Continuous (inClock γ v (Ici 0) (ext (dn v c l q))) := fun hl => by
    obtain ⟨-, k1, k2, -⟩ := h2 hl
    have e : sh (firstTime (exc v c q) l) (exc v c q) = ext (dn v c l q) := by
      funext x
      show _ = ch v c l q _
      rw [← k2]
      exact (toR_apply (f := fun x => exc v c q (firstTime (exc v c q) l + x)) (hq.cont.comp (by fun_prop)) _).symm
    have := hq.sh1_eq hγ hv hr k1
    rwa [e] at this
  refine ⟨⟨?_, fun hl => (key hl).1⟩, fun hl => (key hl).2⟩
  rintro ⟨t, ht⟩
  rw [EC, hq.fst_apply hγ hv] at ht
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  obtain ⟨x, hx⟩ : ∃ x, clock γ v univ (exc v c q) x = t := by
    by_contra hc
    rw [inClock, dite_eq_right (by simpa using hc)] at ht; exact hr0.ne ht
  rw [hq.read hγ hv x t hx, uu, ← hr, Real.exp_eq_exp] at ht
  rw [← mul_left_cancel₀ (half_pos hγ).ne' ht, exc]
  linarith [hat_nonpos v c q.1 x]

theorem exists_level (hγ : 0 < γ) {r : ℝ} (hr : 0 < r) : Real.exp (γ / 2 * (2 / γ * Real.log r)) = r := by
  rw [show γ / 2 * (2 / γ * Real.log r) = Real.log r by field_simp, Real.exp_log hr]

theorem measurable_exc (v c : ℝ) : Measurable fun p : (TwoSided × ℝ) × ℝ => exc v c p.1 p.2 := by
  have g2 : Measurable fun p : (TwoSided × ℝ) × ℝ => (p.1.1.2.2, p.2.toNNReal) := by fun_prop
  have g1 : Measurable fun p : (TwoSided × ℝ) × ℝ => (p.1.1.2.1, (-p.2).toNNReal) := by fun_prop
  have h2 : Measurable fun p : (TwoSided × ℝ) × ℝ => -condPos v c p.1.1.2.2 p.2.toNNReal := ((measurable_condPos v c).comp g2).neg
  have h1 : Measurable fun p : (TwoSided × ℝ) × ℝ => -condPos v c p.1.1.2.1 (-p.2).toNNReal := ((measurable_condPos v c).comp g1).neg
  have hs : MeasurableSet {p : (TwoSided × ℝ) × ℝ | 0 ≤ p.2} := measurable_snd measurableSet_Ici
  have h3 : Measurable fun p : (TwoSided × ℝ) × ℝ =>
      if 0 ≤ p.2 then -condPos v c p.1.1.2.2 p.2.toNNReal else -condPos v c p.1.1.2.1 (-p.2).toNNReal := Measurable.ite hs h2 h1
  have h4 : Measurable fun p : (TwoSided × ℝ) × ℝ => p.1.2 := by fun_prop
  exact h4.add h3

/-- **The excursion in its clock is measurable.** -/
theorem aemeasurable_EC (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) : AEMeasurable (EC γ v c) (excM v c) := by
  have hE := ae_exc hγ hv hc
  refine AEMeasurable.prodMk ?_ ?_
  · refine aemeasurable_toC (X := fun s q => inClock γ v univ (exc v c q) s) (fun s => ?_) (hE.mono fun q hq => hq.continuous hγ hv)
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun k q => inClock γ v (Ici 0) (ext (dn v c (2 / γ * Real.log (lv k)) q)) s)
      (fun k => ((measurable_inClock hγ hv s).comp (measurable_dn v c _)).aemeasurable) ?_
    filter_upwards [hE, ae_all_iff.2 fun k => ae_hit hγ hv hc (exists_level hγ (lv_pos k))] with q hq hk
    have hG := hq.good hγ hv
    have h1 : Tendsto (fun k => (Q (lv k) (EC γ v c q).1).1 s) atTop (𝓝 ((EC γ v c q).1 s)) :=
      ((continuous_eval_const s).tendsto _).comp ((continuous_fst.tendsto _).comp hG.tendsto)
    have h2 : (EC γ v c q).1 s = inClock γ v univ (exc v c q) s := hq.fst_apply hγ hv s
    rw [h2] at h1
    refine h1.congr' ?_
    obtain ⟨t, h3, h4⟩ := exists_between hG.pos
    filter_upwards [tendsto_lv.eventually (gt_mem_nhds (hG.mid t h3 h4))] with k h5
    have h6 : (EC γ v c q).1 ∈ Hit (lv k) := (hG.sg_le (lv_pos k) h5.le).1
    exact ((hk k).2 ((hk k).1.1 h6)).1 s
  · have h1 : Measurable fun p : (TwoSided × ℝ) × ℝ => speed γ v (exc v c p.1) p.2 := (((measurable_exc v c).const_mul γ).exp).const_mul _
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.real_toNNReal.aemeasurable

end MoT.S04B3B
