import IGBlueprint.Lib.PrintedP18DoubleFrom
import IGBlueprint.Lib.PrintedP18DoubleFromWhole
import IGBlueprint.Lib.PrintedP18Ray

/-!
# IG IV, Theorem 1.8, last sentence: off the other lines the line is run by flow lines

The second clause of `RayDouble` and of `InteriorDouble`: after its last stop, as long as the line
stays off `∂D_N ∖ ηᵢ([0,tᵢ))`, it is run by helper lines at every time at which it is off the other
lines (`ae_goes_off`), and in a general background by a flow line read in a small travel disk
(`ae_followsNear_off`).

`ae_fromDoubleRay` and `ae_flowFromDouble` say this at the times before the last one. The line lives
and stays off the other lines a little longer, so the last time is covered too.

The first clause, that the place of the line is read from the pieces and the field in the rest, is
not proved here. It is a hypothesis of `rayDouble_of_known` and `interiorDouble_of_known`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_1Fin

/-- A ray lives a little longer than every live time. -/
theorem eventually_live {p : Seed} {V : Window} {γ : Ray} (h : Rg p V γ) {t : ℝ}
    (ht : Ray.live V γ t) : ∀ᶠ u in 𝓝 t, Ray.live V γ u := by
  obtain ⟨n, hn⟩ := ht
  exact (eventually_lt_nhds (hn.trans_lt (N30_4FinCut.endTime_lt h n))).mono
    fun u hu => ⟨n + 1, hu.le⟩

/-- A line from inside is in the half plane at every live time. -/
theorem ray_mem_H {k θ : ℝ} {z : ℂ} {γ : Ray} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (hF : Fine (around hWin z) γ) {v : ℝ} (hv : Ray.live (around hWin z) γ v) :
    (Passage.ray hWin z γ k θ).pos v ∈ H := by
  have e : (Passage.ray hWin z γ k θ).pos v = (Ray.atClock (around hWin z) γ v).η v + z :=
    hF.pos_eq hv
  rw [e]
  exact N25_6Fin.mem_around_hWin.1 ((walks_of_rg hr).inside_at hv le_rfl)

/-! The upper half plane. -/

section Half

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **The second clause of `RayDouble`**: off the other lines the line is run by helper lines. -/
theorem ae_goes_off {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) :
    ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      (S.ray i ω).pos t ∉ S.others (.inr i) ω →
        Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) (S.others (.inr i) ω) s t := by
  obtain ⟨hk, hb, -, -, -, hγ, -⟩ := id hS
  have hF : ∀ᵐ ω ∂P, ∀ i, Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  filter_upwards [hF, hreg, ae_fromDoubleRay P S hS] with ω h1 h2 h i s hs t hst hfree hoff
  have lt : Ray.live (around hWin (S.z i)) (S.γ i ω) t := (hfree t ⟨hst.le, le_rfl⟩).1
  have hcont : ContinuousAt (S.ray i ω).pos t := localArc_cont ((h1 i).isPath.arc t lt)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((eventually_live (h2 i) lt).and
    (hcont.eventually ((S.isClosed_others (.inr i) ω).isOpen_compl.mem_nhds hoff)))
  have hfree' : ∀ v ∈ Icc s (t + δ / 2), v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
      (S.ray i ω).pos v ∉ S.stopSet i ω s := by
    intro v hv
    rcases le_total v t with hvt | htv
    · have h3 := hfree v ⟨hv.1, hvt⟩
      exact ⟨h3.1, ray_mem_H (h2 i) (h1 i) h3.1, h3.2⟩
    · have hd : dist v t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hv.2]
      have h3 := hnear hd
      exact ⟨h3.1, ray_mem_H (h2 i) (h1 i) h3.1, fun h4 => h3.2 h4.1⟩
  exact (h i s hs (t + δ / 2) (by linarith) hfree').goes t hst (by linarith) hoff

/-- **`RayDouble` from its first clause.** -/
theorem rayDouble_of_known {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P)
    (known : ∀ (i : Fin q) (u : ℚ), 0 < u → ∀ B : Set ℂ, MeasurableSet B →
      Known P (restSigma P S.record S.h S.rest)
        {ω | ∃ s : ℝ, S.rayStop i ω s ∧
          (∀ v ∈ Icc s (s + u), v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.stopSet i ω s) ∧
          (S.ray i ω).pos (s + u) ∈ B}) : RayDouble P S :=
  ⟨known, ae_goes_off P S hS⟩

end Half

/-! Every background. -/

section Whole

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- **The second clause of `InteriorDouble`**: off the other lines the line is run by a flow line
read in a small travel disk. -/
theorem ae_followsNear_off (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P)
    (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
      (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      r.position x i t ∉ r.others x i → followsNear r x i s t := by
  have hf := hl.1.2.2.2
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around d.b.U (d.z i)) (r.γ x i) := ae_all_iff.2 fun i =>
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hl.1.1 hl.1.2.1 hf.1 (hf.2.2.2.1 i)
  filter_upwards [ae_rel_of_legal P r hl, hfine, ae_flowFromDouble P r hl ho] with x H hF h
  intro i s hs t hst hfree hoff
  have lt := (hfree t ⟨hst.le, le_rfl⟩).1
  have hcont : ContinuousAt (runRay r x i).pos t := localArc_cont ((hF i).isPath.arc t lt)
  have hopen : ∀ᶠ u in 𝓝 t, (runRay r x i).pos u ∈ (r.others x i)ᶜ := by
    refine hcont.eventually ?_
    rw [runRay_pos (hF i) lt]
    exact H.others_nhds (position_mem H lt) hoff
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((eventually_live (H.rg i) lt).and hopen)
  have hfree' : ∀ v ∈ Icc s (t + δ / 2), Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
      r.position x i v ∉ pastOff r x i s := by
    intro v hv
    rcases le_total v t with hvt | htv
    · exact hfree v ⟨hv.1, hvt⟩
    · have hd : dist v t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hv.2]
      obtain ⟨h3, h4⟩ := hnear hd
      rw [runRay_pos (hF i) h3] at h4
      exact ⟨h3, fun h5 => h4 h5.1⟩
  have hpos : (withRay r i (r.γ x i)).position x i = r.position x i :=
    congrArg (Ray.atPoint d.b.U (d.z i)) (withRay_line r x i (r.γ x i))
  have key := (h i s hs (t + δ / 2) (by linarith) hfree').goes t hst (by linarith)
    (by rw [hpos]; exact hoff)
  have e := withRay_self_at r x i
  simp only [followsNear, SurveyRun.position, SurveyRun.others, field_self, tipFree_self,
    e] at key ⊢
  exact key

/-- **`InteriorDouble` from its first clause.** -/
theorem interiorDouble_of_known
    (known : ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
      (r : SurveyRun d m Ω), r.legal P → d.ordinary →
      ∀ (i : Fin n) (u : ℚ), 0 < u → ∀ B : Set ℂ, MeasurableSet B →
        Known P (restSigma P r.R r.field (points ∘ r.complement))
          {x | ∃ s : ℝ, r.current x i s ∧
            (∀ v ∈ Icc s (s + u), Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
              r.position x i v ∉ pastOff r x i s) ∧
            r.position x i (s + u) ∈ B}) : InteriorDouble := by
  intro n m Ω _ d P r hl ho _ _
  exact ⟨known n m Ω d P r hl ho, ae_followsNear_off P r hl ho⟩

end Whole

end IGBlueprint.PrintedIV.P18
