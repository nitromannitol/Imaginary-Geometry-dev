import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- Each individual mark satisfies the passive gap equation driven by the
very same continuous angular driver, irrespective of its own weight. -/
theorem passive_gap_of_global {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (i : a.Idx) :
    GapEq 1 0 0 (fun t => r.W 0-r.W t) (r.gap a i) := by
  have h0 := ((hs.2 0 (by simp)).2.2.1 i).2
  simp [cotInt] at h0
  refine ⟨((hs.1.2.1 i.val).add continuous_const).sub hs.1.1,
    ((ordered_cut_iff a r 0).1 (hs.2 0 (by simp)).1).2 i,fun t => ?_⟩
  have ht : (t:ℝ≥0∞) ≤ r.life := by simp [hl]
  have h := (hs.2 t ht).2.2.1 i
  refine ⟨((ordered_cut_iff a r t).1 (hs.2 t ht).1).2 i,h.1,?_⟩
  change r.V i.val t+a.offset i-r.W t = r.V i.val 0+a.offset i-r.W 0+Real.sqrt 1*(r.W 0-r.W t)-1*0*t+(0+2)/2*cotInt (r.gap a i) t
  norm_num
  rw [h0,h.2]
  ring

/-- The labelled angular separations contract exponentially, including
through all admissible force collisions. -/
theorem gap_contraction_of_global {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (i j : a.Idx)
    {s t : ℝ≥0} (hst : s ≤ t) :
    |r.gap a i t-r.gap a j t| ≤ Real.exp (-((t:ℝ)-s)/2)*|r.gap a i s-r.gap a j s| := by
  have h := GapContraction.gapContraction 1 0 0 (by norm_num) _ _ _
    (passive_gap_of_global hs hl i) (passive_gap_of_global hs hl j) s t hst
  convert h using 3 <;> ring

/-- A separation between initially ordered labels has finite total
variation, and zero separation persists. -/
theorem ordered_gap_separation_antitone {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) {i j : a.Idx} (hij : i ≤ j) :
    Antitone (fun t => r.gap a j t-r.gap a i t) := by
  intro s t hst
  have hb (u : ℝ≥0) : 0 ≤ r.gap a j u-r.gap a i u :=
    sub_nonneg.2 (((ordered_cut_iff a r u).1 (hs.2 u (by simp [hl])).1).1 hij)
  have h := gap_contraction_of_global hs hl j i hst
  rw [abs_of_nonneg (hb s),abs_of_nonneg (hb t)] at h
  exact h.trans (mul_le_of_le_one_left (hb s) (Real.exp_le_one_iff.2 (by
    have : (s:ℝ) ≤ t := by exact_mod_cast hst
    linarith)))

/-- The last angular gap has a one-force drift of the total weight plus
an exact bounded-variation correction from the passive separations. -/
theorem last_gap_equation {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hB0 : B 0 = 0) (hl : r.life = ⊤) (j : a.Idx) :
    let S := r.gap a j
    let E := fun t => -(1/2:ℝ)*(∑ i, a.ρ i*(r.gap a j t-r.gap a i t))
    ∀ t, S t = S 0-Real.sqrt q*B t-q*μ*t+(1+a.total/2)*cotInt S t+E t-E 0 := by
  intro S E t
  have ht : (t:ℝ≥0∞) ≤ r.life := by simp [hl]
  have h0 := hs.2 0 (by simp)
  have hW0 : r.W 0 = a.w := by
    simpa [hB0,cotInt] using h0.2.2.2
  have hV0 (i : a.Idx) : r.V i.val 0 = a.v i := by
    simpa [cotInt] using (h0.2.2.1 i).2
  have hV (i : a.Idx) : r.V i.val t = a.v i+cotInt (r.gap a i) t := ((hs.2 t ht).2.2.1 i).2
  have hW := (hs.2 t ht).2.2.2
  have hE : (∑ i, a.ρ i*(r.gap a j t-r.gap a i t)) =
      (∑ i, a.ρ i*(r.gap a j 0-r.gap a i 0))+
      a.total*cotInt S t-(∑ i,a.ρ i*cotInt (r.gap a i) t) := by
    have he (i : a.Idx) : r.gap a j t-r.gap a i t =
        r.gap a j 0-r.gap a i 0+cotInt S t-cotInt (r.gap a i) t := by
      change (r.V j.val t+a.offset j-r.W t)-(r.V i.val t+a.offset i-r.W t) =
        (r.V j.val 0+a.offset j-r.W 0)-(r.V i.val 0+a.offset i-r.W 0)+cotInt (r.gap a j) t-cotInt (r.gap a i) t
      rw [hV j,hV i,hV0 j,hV0 i]
      ring
    simp_rw [he,mul_sub,mul_add]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,CircleWord.total]
    simp only [mul_sub,Finset.sum_sub_distrib]
  dsimp [S,E]
  rw [hE]
  change r.V j.val t+a.offset j-r.W t = r.V j.val 0+a.offset j-r.W 0-Real.sqrt q*B t-q*μ*t+
    (1+a.total/2)*cotInt (r.gap a j) t+ -(1/2:ℝ)*((∑ i, a.ρ i*(r.gap a j 0-r.gap a i 0))+a.total*cotInt (r.gap a j) t-(∑ i,a.ρ i*cotInt (r.gap a i) t))-
    (-(1/2:ℝ)*(∑ i, a.ρ i*(r.gap a j 0-r.gap a i 0)))
  rw [hV j,hV0 j,hW,hW0]
  ring

end IGBlueprint.Lib.N35_2
