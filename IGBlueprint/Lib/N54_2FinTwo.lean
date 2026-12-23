import IGBlueprint.Lib.N54_2FinUnF
import IGBlueprint.Lib.N54_2FinSet
import IGBlueprint.Lib.N54_1Fin

/-!
# Node 54.2: the steps `Over` and `Under`

`over_step`, `under_step`: the steps 6 and 7, from their versions in the fibres over the first ray and from 54.1, which is
applied to two copies of one ray and to the pair in the opposite order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_9Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath StdAe)
open IGBlueprint.Lib.N29_8Fin (nu)

variable {p : Seed}

/-- The samples of two angles form a conic pair. -/
theorem frame_pair (hp : p.good) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (F : Frame p Φ S) (α β : ℝ) :
    conicPair p (plaw p) ![α, β] id fun h => ![S α h, S β h] := by
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (F.smp α).meas
      · exact (F.smp β).meas
  exact ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (F.smp α).sample
      · exact (F.smp β).sample, indep_graph measurable_id hγ⟩

theorem std_plaw : StdAe (plaw p) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  exact N24_2Fin.stdAe_std _

/-- The canonical rays of a sample have the law of the ray. -/
theorem ae_ray_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (T : N29_8Fin.Smp P p θ h γ e j)
    {Q : PlaneRay → Prop} (hQ : ∀ᵐ e ∂p.rayLaw, Q e) (k : Fin 2) : ∀ᵐ x ∂P, Q (e x k) := by
  rw [← N24_5.Closed.map_fst_entrance T.good, ← (T.law k).2] at hQ
  exact ae_of_ae_map (T.law k).1 (ae_of_ae_map measurable_fst.aemeasurable hQ)

/-- The conclusion of 54.1 for sheets, as a statement on two lines. -/
theorem reach_sheets {k b θ φ : ℝ} {e e' : PlaneRay} (he : Fine e) (he' : Fine e') {i i' n n' : ℤ}
    (h : ∀ s t v : ℝ × ℝ, (⟨sheets p θ (e.addIndex i).sequence n, sheets p φ (e'.addIndex i').sequence n', s, t, v⟩ : PostGate).valid →
      (⟨sheets p θ (e.addIndex i).sequence n, sheets p φ (e'.addIndex i').sequence n', s, t, v⟩ : PostGate).reaches k b .left) :
    Reach k b (deck (i + n) ∘ e.tipLog) (deck (i' + n') ∘ e'.tipLog) := by
  have h1 : (sheets p θ (e.addIndex i).sequence n).pos = deck (i + n) ∘ e.tipLog := logLine_pos he.log.toTipProps i n ⊤ rfl p θ
  have h2 : (sheets p φ (e'.addIndex i').sequence n').pos = deck (i' + n') ∘ e'.tipLog :=
    logLine_pos he'.log.toTipProps i' n' ⊤ rfl p φ
  have h3 : (sheets p θ (e.addIndex i).sequence n).I = univ := logLine_I he.log.toTipProps i n p θ
  have h4 : (sheets p φ (e'.addIndex i').sequence n').I = univ := logLine_I he'.log.toTipProps i' n' p φ
  rw [← h1, ← h2]
  intro s t v j hj
  refine h s t v ⟨?_, ?_, hj.2.2⟩
  · show _ ⊆ (sheets p θ (e.addIndex i).sequence n).I
    rw [h3]; exact subset_univ _
  · show _ ⊆ (sheets p φ (e'.addIndex i').sequence n').I
    rw [h4]; exact subset_univ _

theorem lf_line {S : ℝ → PlaneField → Ray} {h : PlaneField} {α : ℝ} {e : PlaneRay} {j : ℤ} (he : Fine e)
    (hj : S α h = (e.addIndex j).sequence) (i : ℤ) : lf p S h α i = deck (j + i) ∘ e.tipLog := by
  unfold lf
  rw [hj, logLine_pos he.log.toTipProps j i ⊤ rfl]

theorem nu_line {Ω : Type} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} {x : Ω} :
    (nu e j x).tipLog = deck (j x 1 - j x 0) ∘ (e x 1).tipLog := funext fun t => tipLog_addIndex _ t

theorem folds_nu {Ω : Type} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} {x : Ω} {n : ℤ}
    (h : Folds (nu e j x) n) : Folds (e x 1) n := by
  obtain ⟨s, t, hst⟩ := h
  rw [nu_line] at hst
  refine ⟨s, t, deck_inj (i := j x 1 - j x 0) ?_⟩
  rw [Function.comp_apply, Function.comp_apply] at hst
  rw [show deck _ ((e x 1).tipLog s) = _ from hst, Function.comp_apply, Function.comp_apply, deck_two, deck_two, add_comm]

/-- **Step 6.** -/
theorem over_step (hp : p.good) (hk : p.q < 4) : Over p := by
  intro Φ S F α β hαβ m hm hlt hF hn hall
  have hprob := isProb_plaw hp
  have hσ := σ_pos hp hk
  have hr := r_pos hp
  have h0 : 0 < (β - α) * p.σ := mul_pos hαβ.1 hσ
  have h1 : (β - α) * p.σ < p.r := by have := hαβ.2; rwa [lt_div_iff₀ hσ] at this
  have hlp : 2 * lp p.q = p.q / 2 * lam p.q := N54_1Fin.half_lam ⟨hp.1, hk⟩
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have h2 : (β - α) * p.σ < 2 * lam p.q := by
    have : (0 : ℝ) < m * p.r := mul_pos (by exact_mod_cast hm) hr
    nlinarith
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk (frame_pair hp F α β)
  have hd : (![α, β] : Fin 2 → ℝ) 1 - (![α, β] : Fin 2 → ℝ) 0 ∈ Ioo 0 (p.r / p.σ) := hαβ
  obtain ⟨Z, ν, κ, hν, hκ, hZ, hdis, hread, hfib⟩ := exists_fib T std_plaw hd
  have h54 := N54_1Fin.n54_1 p (plaw p) ![α, α] id (fun h => ![S α h, S α h]) ((β - α) * p.σ) hp hk (frame_pair hp F α α) h0
  have hgood := to_fib std_plaw hZ hdis (q := fun z => (Folds (rayDecode z.1) m ∧ ¬ Folds (rayDecode z.1) (m + 1) ∧
      Reach p.q ((β - α) * p.σ) (rayDecode z.1).tipLog (deck m ∘ (rayDecode z.1).tipLog)) ∧
        ¬ Meet (rayDecode z.1).tipLog (deck m ∘ (rayDecode z.2.1).tipLog)) (by
    filter_upwards [hread, h54, ae_ray_of T hF 0, ae_ray_of T hn 0, T.nice, T.seq, hall] with x b1 b2 b3 b4 b5 b6 b7
    have s0 : S α x = ((e x 0).addIndex (j x 0)).sequence := b6 0
    have s1 : S β x = ((e x 1).addIndex (j x 1)).sequence := b6 1
    simp only [b1.1, b1.2]
    refine ⟨⟨b3, b4, ?_⟩, fun hM => b7 ?_⟩
    · have h3 := reach_sheets (p := p) (θ := α) (φ := α) (k := p.q) (b := (β - α) * p.σ) (i := j x 0) (i' := j x 0)
        (n := -j x 0) (n' := m - j x 0) (b5 0).2 (b5 0).2 fun s t v hv => by
          have h4 := b2 (-j x 0) (m - j x 0) .left s t v
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s0] at h4
          have hD : Side.left.sign * ((sheets p α ((e x 0).addIndex (j x 0)).sequence (m - j x 0)).offset -
              (sheets p α ((e x 0).addIndex (j x 0)).sequence (-j x 0)).offset) = m * p.r := by
            show -1 * ((-α * p.σ - ((m - j x 0 : ℤ) : ℝ) * p.r) - (-α * p.σ - ((-j x 0 : ℤ) : ℝ) * p.r)) = _
            push_cast; ring
          rw [hD] at h4
          exact h4 (mul_pos (by exact_mod_cast hm) hr) hlt hv
      rwa [show j x 0 + -j x 0 = 0 by ring, deck_zero_fun, show j x 0 + (m - j x 0) = m by ring] at h3
    · obtain ⟨s, t, hst⟩ := hM
      rw [nu_line] at hst
      rw [lf_line (b5 0).2 s0, lf_line (b5 1).2 s1]
      refine ⟨s, t, ?_⟩
      rw [Function.comp_apply, hst, Function.comp_apply, Function.comp_apply, Function.comp_apply, deck_two, deck_two]
      congr 1; ring)
  obtain ⟨a, hA, hB⟩ := (hfib.and hgood).exists
  obtain ⟨y, hy⟩ := hB.exists
  exact over_fibre hp hk h0 h1 h2 hA hm hy.1.1 hy.1.2.1 hy.1.2.2 (hB.mono fun _ h => h.2)

/-- **Step 7.** -/
theorem under_step (hp : p.good) (hk : p.q < 4) : Under p := by
  intro Φ S F α β hαβ m hm hlt hn
  have hprob := isProb_plaw hp
  have hσ := σ_pos hp hk
  have hr := r_pos hp
  have h0 : 0 < (β - α) * p.σ := mul_pos hαβ.1 hσ
  have h1 : (β - α) * p.σ < p.r := by have := hαβ.2; rwa [lt_div_iff₀ hσ] at this
  have hlp : 2 * lp p.q = p.q / 2 * lam p.q := N54_1Fin.half_lam ⟨hp.1, hk⟩
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (β - α) * p.σ < 2 * lam p.q := by nlinarith
  obtain ⟨e, j, T⟩ := N29_8Fin.exists_smp hp hk (frame_pair hp F α β)
  have hd : (![α, β] : Fin 2 → ℝ) 1 - (![α, β] : Fin 2 → ℝ) 0 ∈ Ioo 0 (p.r / p.σ) := hαβ
  obtain ⟨Z, ν, κ, hν, hκ, hZ, hdis, hread, hfib⟩ := exists_fib T std_plaw hd
  have h54 := N54_1Fin.n54_1 p (plaw p) ![β, α] id (fun h => ![S β h, S α h]) ((β - α) * p.σ) hp hk (frame_pair hp F β α) h0
  have hgood := to_fib std_plaw hZ hdis (q := fun z => ¬ Folds (rayDecode z.1) (m + 1) ∧ ¬ Folds (rayDecode z.2.1) (m + 1) ∧
      Reach p.q ((β - α) * p.σ) (deck (-1) ∘ (rayDecode z.2.1).tipLog) (deck m ∘ (rayDecode z.1).tipLog)) (by
    filter_upwards [hread, h54, ae_ray_of T hn 0, ae_ray_of T hn 1, T.nice, T.seq] with x b1 b2 b3 b4 b5 b6
    have s0 : S α x = ((e x 0).addIndex (j x 0)).sequence := b6 0
    have s1 : S β x = ((e x 1).addIndex (j x 1)).sequence := b6 1
    simp only [b1.1, b1.2]
    refine ⟨b3, fun h => b4 (folds_nu h), ?_⟩
    have h3 := reach_sheets (p := p) (θ := β) (φ := α) (k := p.q) (b := (β - α) * p.σ) (i := j x 1) (i' := j x 0)
      (n := -j x 0 - 1) (n' := m - j x 0) (b5 1).2 (b5 0).2 fun s t v hv => by
        have h4 := b2 (-j x 0 - 1) (m - j x 0) .left s t v
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s0, s1] at h4
        have hD : Side.left.sign * ((sheets p α ((e x 0).addIndex (j x 0)).sequence (m - j x 0)).offset -
            (sheets p β ((e x 1).addIndex (j x 1)).sequence (-j x 0 - 1)).offset) = (m + 1) * p.r - (β - α) * p.σ := by
          show -1 * ((-α * p.σ - ((m - j x 0 : ℤ) : ℝ) * p.r) - (-β * p.σ - ((-j x 0 - 1 : ℤ) : ℝ) * p.r)) = _
          push_cast; ring
        rw [hD] at h4
        exact h4 (by nlinarith) (by linarith) hv
    rw [nu_line, deck_comp]
    rwa [show j x 1 + (-j x 0 - 1) = j x 1 - j x 0 + -1 by ring, show j x 0 + (m - j x 0) = m by ring] at h3)
  have hmeas : MeasurableSet {z : RayPath × (RayPath × PlaneField) | (z.1, z.2.1) ∉ MB (m + 1)} :=
    (measurable_MB (m + 1)).compl.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h5 : ∀ᵐ z ∂(ν ⊗ₘ κ), (z.1, z.2.1) ∉ MB (m + 1) := by
    refine Measure.ae_compProd_of_ae_ae hmeas ?_
    filter_upwards [hfib, hgood] with a hA hB
    obtain ⟨y₀, hy₀⟩ := hB.exists
    have h6 := under_fibre hp hk h0 h1 h2 hA hm hy₀.1 (hB.mono fun _ h => h.2.1) (hB.mono fun _ h => h.2.2)
    filter_upwards [h6, hA.pair] with y c1 c2 c3
    obtain ⟨s, t, hst⟩ := (mem_MB (z := (a, y.1)) c2.old c2.new).1 c3
    refine c1 ⟨s, t, ?_⟩
    rw [Function.comp_apply, show (rayDecode y.1).tipLog s = _ from hst, Function.comp_apply, Function.comp_apply, deck_two]
    congr 1; ring
  rw [← hdis] at h5
  filter_upwards [ae_of_ae_map hZ.aemeasurable h5, hread, T.nice, T.seq, T.nu_fine] with x c1 c2 c3 c4 c5
  have s0 : S α x = ((e x 0).addIndex (j x 0)).sequence := c4 0
  have s1 : S β x = ((e x 1).addIndex (j x 1)).sequence := c4 1
  rw [lf_line (c3 0).2 s0, lf_line (c3 1).2 s1]
  rintro ⟨s, t, hst⟩
  refine c1 ((mem_MB (z := ((Z x).1, (Z x).2.1)) (by rw [c2.1]; exact (c3 0).2) (by rw [c2.2]; exact c5)).2 ⟨s, t, ?_⟩)
  show (rayDecode (Z x).2.1).tipLog s = deck (m + 1) ((rayDecode (Z x).1).tipLog t)
  rw [c2.1, c2.2, nu_line]
  have hst' : deck (j x 1 + -1) ((e x 1).tipLog s) = deck (j x 0 + m) ((e x 0).tipLog t) := hst
  refine deck_inj (i := j x 0 - 1) ?_
  rw [Function.comp_apply, deck_two, deck_two, show j x 1 - j x 0 + (j x 0 - 1) = j x 1 + -1 by ring, hst']
  congr 1; ring

end IGBlueprint.Lib.N54_2Fin
