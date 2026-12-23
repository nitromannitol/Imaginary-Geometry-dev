import IGBlueprint.Lib.N79_1WordInj
import IGBlueprint.Lib.N24_1FinFib
import IGBlueprint.Lib.N24_1FinThr
import IGBlueprint.Lib.N35_2Fin

/-! 79.1, the word of the second reference line. The line starts at the force point `v`. The tip `w` of the stub is a
force point of weight 2, and the weight of the force point is split into a part `α` on the right of the line and a part
`β` on its left. The harmonic function is that of the one-force word which starts at the tip, and the radial tip of the
word is simple, never returns and tends to the target. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1F

open IGBlueprint
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- The driver starts at the force point; the tip of the stub carries the weight 2. -/
def forceWord (w v α β : ℝ) : CircleWord := ⟨v, [(v, α, 0), (w, 2, 0), (v, β, 1)]⟩

theorem forceWord_total (w v α β : ℝ) : (forceWord w v α β).total = α + 2 + β := by
  exact (Fin.sum_univ_three (fun i : Fin 3 => (forceWord w v α β).ρ i)).trans rfl

variable {w v α β q : ℝ}

theorem forceWord_gap (w v α β : ℝ) :
    (forceWord w v α β).gap (0 : Fin 3) = 0 ∧ (forceWord w v α β).gap (1 : Fin 3) = w - v ∧
      (forceWord w v α β).gap (2 : Fin 3) = 2 * π := by
  refine ⟨?_, ?_, ?_⟩
  · change v + 2 * π * (((0 : ℤ)) : ℝ) - v = 0
    push_cast; ring
  · change w + 2 * π * (((0 : ℤ)) : ℝ) - v = w - v
    push_cast; ring
  · change v + 2 * π * (((1 : ℤ)) : ℝ) - v = 2 * π
    push_cast; ring

theorem forceWord_ordered (hx : w - v ∈ Icc 0 (2 * π)) : (forceWord w v α β).ordered := by
  obtain ⟨g0, g1, g2⟩ := forceWord_gap w v α β
  have hmem : ∀ i : Fin 3, (forceWord w v α β).gap i ∈ Icc 0 (2 * π) := by
    intro i
    fin_cases i
    · change (forceWord w v α β).gap (0 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g0]; exact ⟨le_rfl, Real.two_pi_pos.le⟩
    · change (forceWord w v α β).gap (1 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g1]; exact hx
    · change (forceWord w v α β).gap (2 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g2]; exact ⟨Real.two_pi_pos.le, le_rfl⟩
  refine ⟨?_, hmem⟩
  change Monotone fun i : Fin 3 => (forceWord w v α β).gap i
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  fin_cases i
  · change (forceWord w v α β).gap (0 : Fin 3) ≤ (forceWord w v α β).gap (1 : Fin 3)
    rw [g0, g1]; exact hx.1
  · change (forceWord w v α β).gap (1 : Fin 3) ≤ (forceWord w v α β).gap (2 : Fin 3)
    rw [g1, g2]; exact hx.2

theorem forceWord_ends (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    N79_1S.Ends (forceWord w v α β) := by
  refine ⟨forceWord_ordered hx, Nat.succ_pos _, fun n => ?_, fun n => ?_⟩
  · change -2 < ∑ i : Fin 3, if i.val < n then (forceWord w v α β).ρ i else 0
    rw [Fin.sum_univ_three]
    change -2 < (if 0 < n then α else 0) + (if 1 < n then 2 else 0) + (if 2 < n then β else 0)
    split_ifs <;> first | omega | linarith
  · change -2 < ∑ i : Fin 3, if n ≤ i.val then (forceWord w v α β).ρ i else 0
    rw [Fin.sum_univ_three]
    change -2 < (if n ≤ 0 then α else 0) + (if n ≤ 1 then 2 else 0) + (if n ≤ 2 then β else 0)
    split_ifs <;> first | omega | linarith

/-- The split of the force weight is not seen by the harmonic function. -/
theorem forceWord_harmonic (q C : ℝ) (w v α β : ℝ) :
    (forceWord w v α β).harmonic q C = (⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).harmonic q C := by
  funext z
  have h1 : ∀ f : ℝ → ℝ → ℝ,
      ∑ i : (forceWord w v α β).Idx, f ((forceWord w v α β).ρ i) ((forceWord w v α β).v i)
        = f α v + f 2 w + f β v := by
    intro f
    change ∑ i : Fin 3, f ((forceWord w v α β).ρ i) ((forceWord w v α β).v i) = _
    rw [Fin.sum_univ_three]
    rfl
  have h2 : ∀ f : ℝ → ℝ → ℝ,
      ∑ i : (⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).Idx,
          f ((⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).ρ i) ((⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).v i)
        = f (α + β + 2) v := by
    intro f
    exact Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1 fun a b => a * b, h2 fun a b => a * b,
    h1 fun a b => a / Real.sqrt q * (1 - z * cis (-b)).arg,
    h2 fun a b => a / Real.sqrt q * (1 - z * cis (-b)).arg]
  change C - (v + (α * v + 2 * w + β * v) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-v)).arg - _
    = C - (w + (α + β + 2) * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - _
  ring

/-- What the curve of the second line needs from its radial driver. -/
theorem ae_forceWord (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧
      Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = v := by
  have hE := forceWord_ends hα hβ hx
  have ht : -2 < (forceWord w v α β).total := by
    have h := hE.pre 3
    rw [forceWord_total]
    change -2 < ∑ i : Fin 3, if i.val < 3 then (forceWord w v α β).ρ i else 0 at h
    simpa [Fin.sum_univ_three, forceWord, CircleWord.ρ] using h
  have h35 := (N35_2Fin.n35_2_of q 0 0 (forceWord w v α β) hq.1 hE.legal ht).1
  rw [zero_div] at h35
  filter_upwards [N79_1S.ae_simple2 ⟨hq.1, hq.2.le⟩ hE 0, h35,
    N24_1Fin.ae_solves (μ := 0) hq.1 hE.ord (N24_1Fin.not_killed_of_legal hE.legal)] with r hA h0 hs
  obtain ⟨hA, hinj⟩ := hA
  have e0 : RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [RadSew.shiftW]
  have hg : ∀ t, diskGenerated r.W t := fun t => e0 ▸ hA.gen 0 t
  exact ⟨hA, N23_1.continuous_radialCoverTip_of_restarts hA.cont hg hA.gen hA.tip, hinj,
    fun t => N23_1.radialCoverTip_exp hA.cont (hg t), h0.2.2, hs.2.1⟩

#print axioms forceWord_harmonic
#print axioms ae_forceWord

end IGBlueprint.Lib.N79_1F
