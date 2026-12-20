import IGBlueprint.Walk
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_5G
import IGBlueprint.Lib.N1_1Join

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-! These directed real-ray facts use the frozen `alongRay` directly.
Their elementary proofs follow N14_1Between, N14_1GraphAgreement
and N6_3Open without importing the unrelated late-node closures. -/


theorem ray_abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

theorem tendsto_rayFormula_one (s : Side) : Tendsto ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole)) (𝓝[<] 1) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
    have ha : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto (1 : ℝ)
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show (0 : ℝ) < 1 - t
        have : t < 1 := ht
        linarith
    have hb := (tendsto_inv_nhdsGT_zero.comp ha)
    have hc : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 1)
    have := hc.pos_mul_atTop one_pos hb
    refine this.congr fun t => ?_
    simp [div_eq_mul_inv]
  have h2 : Tendsto (fun t : ℝ => ((s.sign * t / (1 - t) : ℝ) : ℂ)) (𝓝[<] 1)
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul,
      ray_abs_sign, one_mul]
  refine (h.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t < 1 := ht
  simp only [Function.comp_apply, if_pos this]
  rfl

theorem continuousOn_rayFormula (s : Side) : ContinuousOn ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole)) unitInterval := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · have hev : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) =ᶠ[𝓝 t] fun u => realPt (s.sign * u / (1 - u)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [if_pos (show u < 1 from hu)]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    refine (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp ?_
    exact ((continuous_const.mul continuous_id).continuousAt).div
      (continuous_const.sub continuous_id).continuousAt (by linarith)
  · have hv : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1 = pole := by simp []
    rw [ContinuousWithinAt, if_neg (lt_irrefl (1:ℝ))]
    have hle : 𝓝[unitInterval] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union]
      exact nhdsWithin_mono _ fun u hu => by
        rcases hu.2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    refine (tendsto_sup.2 ⟨tendsto_rayFormula_one s, ?_⟩).mono_left hle
    rw [tendsto_pure_left]
    intro V hV
    rw [if_neg (lt_irrefl (1:ℝ))]
    exact mem_of_mem_nhds hV

theorem rayFormula_lt (s : Side) {t : ℝ} (ht : t < 1) : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) t = realPt (s.sign * t / (1 - t)) := by
  simp [ht]

theorem ray_formula_injective (s : Side) :
    Function.Injective (N1_1.rawOf (continuousOn_rayFormula s)) := by
  intro u v he
  have he' : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) u = (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) v := he
  have key : ∀ a b : ℝ, a < 1 → b < 1 → s.sign * a / (1 - a) = s.sign * b / (1 - b) → a = b := by
    intro a b ha hb hab
    have h1 : 0 < 1 - a := by linarith
    have h2 : 0 < 1 - b := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hab
    have hs := N4_5G.sign_ne s
    have : a * (1 - b) = b * (1 - a) := by
      have := mul_left_cancel₀ hs (by linarith [hab] : s.sign * (a * (1 - b)) = s.sign * (b * (1 - a)))
      exact this
    linarith
  apply Subtype.ext
  rcases (u.2.2).lt_or_eq with hu | hu <;> rcases (v.2.2).lt_or_eq with hv | hv
  · rw [rayFormula_lt s hu, rayFormula_lt s hv] at he'
    exact key _ _ hu hv (Complex.ofReal_injective (OnePoint.coe_injective he'))
  · rw [rayFormula_lt s hu, show (v : ℝ) = 1 from hv] at he'
    simp [] at he'
    exact absurd he' (OnePoint.coe_ne_infty _)
  · rw [rayFormula_lt s hv, show (u : ℝ) = 1 from hu] at he'
    simp [] at he'
    exact absurd he'.symm (OnePoint.coe_ne_infty _)
  · rw [hu, hv]

theorem ray_along_eq (s : Side) :
    alongRay s = Curve.ofRaw (N1_1.rawOf (continuousOn_rayFormula s)) :=
  N1_1.ofFun_eq_rawOf (continuousOn_rayFormula s)

theorem ray_along_start (s : Side) : (alongRay s).start = pt 0 := by
  rw [ray_along_eq, N4_3Rep.start_ofRaw]
  show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 0 = pt 0
  rw [rayFormula_lt s zero_lt_one]
  simp [realPt]

theorem ray_along_finish (s : Side) : (alongRay s).finish = pole := by
  rw [ray_along_eq, N4_3Rep.finish_ofRaw]
  show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1 = pole
  simp []

theorem ray_along_openTrace (s : Side) : (alongRay s).openTrace = s.physicalRay := by
  rw [ray_along_eq, N4_5B.openTrace_ofRaw (ray_formula_injective s)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) t ∈ _
    rw [rayFormula_lt s ht.2]
    refine ⟨_, ?_, rfl⟩
    show 0 < s.sign * (s.sign * t / (1 - t))
    rw [← mul_div_assoc, ← mul_assoc, N4_5G.sign_sq, one_mul]
    exact div_pos ht.1 (by linarith [ht.2])
  · rintro ⟨y, hy, rfl⟩
    have hy' : 0 < s.sign * y := hy
    set a := s.sign * y with ha
    refine ⟨⟨a / (1 + a), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩⟩,
      ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) (a / (1 + a)) = realPt y
    rw [rayFormula_lt s ((div_lt_one (by linarith)).2 (by linarith))]
    congr 2
    have h1 : (1 : ℝ) - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
    rw [h1, mul_div_assoc, div_div_div_cancel_right₀ (by linarith : (1 + a) ≠ 0), div_one, ha,
      ← mul_assoc, N4_5G.sign_sq, one_mul]

theorem normalized_prefix_run {c : Curve} {b u : ℝ} (hb : b ∈ unitInterval) (hu : u ∈ unitInterval) :
    (c.part 0 b).run u = c.run (b*u) := by
  let U : unitInterval := ⟨u,hu⟩
  let B : unitInterval := ⟨b,hb⟩
  change (c.part 0 b).run (U : ℝ) = c.run ((N1_1.scaleI B U : unitInterval) : ℝ)
  rw [N1_2.run_eq_rep (c.part 0 b) U,N1_1.rep_part c hb,N1_2.run_eq_rep]
  rfl

theorem trace_open_or_endpoint (c : Curve) : c.trace ⊆ c.openTrace ∪ {c.start, c.finish} := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inr (Or.inl (by rw [← h0]; rfl))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (Or.inr (by rw [h1]; rfl))
  · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩


end IGBlueprint.Lib.N5_2
