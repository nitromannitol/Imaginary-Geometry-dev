import IGBlueprint.Lib.N20_0GapProcess

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

variable {Ω : Type} [MeasurableSpace Ω]

/-- Future increments, based at the cut. -/
def entranceFuture (B : ℝ → Ω → ℝ) (s : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B (s + t) ω - B s ω

/-- A window of past increments based at the same cut. The rightmost coordinate
is zero, so the observation contains no value anchored at a future time. -/
def entrancePast (B : ℝ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  B (max (min s (-(n : ℝ))) (min s t)) ω - B s ω

def entrancePastSpace (B : ℝ → Ω → ℝ) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ n : ℕ, observed (entrancePast B s n)

theorem entrancePast_mono (B : ℝ → Ω → ℝ) (s : ℝ) :
    Monotone (fun n : ℕ => observed (entrancePast B s n)) := by
  intro n m hnm
  have hl : min s (-(m : ℝ)) ≤ min s (-(n : ℝ)) :=
    min_le_min_left s (neg_le_neg (Nat.cast_le.2 hnm))
  let a (t : ℝ) := max (min s (-(n : ℝ))) (min s t)
  have ha (t : ℝ) : a t ≤ s := max_le (min_le_left _ _) (min_le_left _ _)
  have hfun (t : ℝ) : (fun ω => entrancePast B s n ω t) = fun ω => entrancePast B s m ω (a t) := by
    funext ω
    simp only [entrancePast, min_eq_right (ha t), max_eq_right (hl.trans (le_max_left _ _)), a]
  have hm : Measurable[observed (entrancePast B s m)] (entrancePast B s n) := by
    letI : MeasurableSpace Ω := observed (entrancePast B s m)
    have hobs : Measurable (entrancePast B s m) := Measurable.of_comap_le le_rfl
    refine Measurable.of_eval fun t => ?_
    rw [hfun t]
    exact (measurable_pi_apply (a t)).comp hobs
  exact hm.comap_le

theorem entrancePastSpace_le {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (s : ℝ) :
    entrancePastSpace B s ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun n => (Measurable.of_eval fun t =>
    (hBm (max (min s (-(n : ℝ))) (min s t))).sub (hBm s)).comap_le

/-- The law of the future increments is Brownian from every real cut. -/
theorem isBrownianReal_entranceFuture {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    IsBrownianReal (entranceFuture B s) P := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  let a := (s + (N : ℝ)).toNNReal
  have ha : (a : ℝ) = s + (N : ℝ) := Real.coe_toNNReal _ (by linarith)
  have h₀ : -(N : ℝ) + (a : ℝ) = s := by rw [ha]; ring
  have he : (fun u ω => entranceIncrement B N (a + u) ω - entranceIncrement B N a ω) =
      entranceFuture B s := by
    funext u ω
    simp only [entranceIncrement, NNReal.coe_add, ← add_assoc, h₀, entranceFuture]
    ring
  exact he ▸ (hB N).shift a

/-- Future Brownian increments are independent of the full increment history,
which is the increasing supremum of its finite windows. -/
theorem indep_entranceFuture_past {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    Indep (entrancePastSpace B s) (observed (fun ω t => entranceFuture B s t ω)) P := by
  have hm (n : ℕ) : observed (entrancePast B s n) ≤ (inferInstance : MeasurableSpace Ω) :=
    (le_iSup (fun n' => observed (entrancePast B s n')) n).trans (entrancePastSpace_le hBm s)
  have hfm : Measurable (fun (ω : Ω) (t : ℝ≥0) => entranceFuture B s t ω) :=
    Measurable.of_eval fun t => (hBm (s + t)).sub (hBm s)
  apply indep_iSup_of_monotone _ hm hfm.comap_le (entrancePast_mono B s)
  intro n
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  let m := max N n
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 (le_max_left _ _)
  have hs : -(m : ℝ) ≤ s := by linarith
  let a := (s + (m : ℝ)).toNNReal
  have ha : (a : ℝ) = s + (m : ℝ) := Real.coe_toNNReal _ (by linarith)
  have h₀ : -(m : ℝ) + (a : ℝ) = s := by rw [ha]; ring
  let Q (ω : Ω) (u : Iic a) := entranceIncrement B m u ω
  have hfun : (fun ω u => entranceIncrement B m (a + u) ω - entranceIncrement B m a ω) =
      (fun ω u => entranceFuture B s u ω) := by
    funext ω u
    simp only [entranceIncrement, NNReal.coe_add, ← add_assoc, h₀, entranceFuture]
    ring
  have hi := (hB m).toIsPreBrownianReal.indepFun_shift a
  rw [hfun, IndepFun_iff_Indep] at hi
  refine indep_of_indep_of_le_left hi.symm ((entrancePast_mono B s (le_max_right N n)).trans ?_)
  let u (t : ℝ) := max (-(m : ℝ)) (min s t)
  have hu₀ (t : ℝ) : -(m : ℝ) ≤ u t := le_max_left _ _
  have hu₁ (t : ℝ) : u t ≤ s := max_le hs (min_le_left _ _)
  let j (t : ℝ) : Iic a := ⟨(u t + (m : ℝ)).toNNReal, by
    apply (Real.toNNReal_le_iff_le_coe).2
    rw [ha]
    linarith [hu₁ t]⟩
  have he (t : ℝ) : (fun ω => entrancePast B s m ω t) =
      fun ω => Q ω (j t) - Q ω ⟨a, mem_Iic.2 le_rfl⟩ := by
    have hj : (↑(j t).1 : ℝ) = u t + (m : ℝ) := Real.coe_toNNReal _ (by linarith [hu₀ t])
    have hj' : -(m : ℝ) + (↑(j t).1 : ℝ) = u t := by rw [hj]; ring
    funext ω
    simp only [entrancePast, min_eq_right hs, Q, entranceIncrement, hj', h₀, u]
    ring
  have hmea : Measurable[observed Q] (entrancePast B s m) := by
    letI : MeasurableSpace Ω := observed Q
    have hobs : Measurable Q := Measurable.of_comap_le le_rfl
    refine Measurable.of_eval fun t => ?_
    rw [he t]
    exact ((measurable_pi_apply (j t)).comp hobs).sub
      ((measurable_pi_apply (⟨a, mem_Iic.2 le_rfl⟩ : Iic a)).comp hobs)
  exact hmea.comap_le

end IGBlueprint.Lib.N20_0
