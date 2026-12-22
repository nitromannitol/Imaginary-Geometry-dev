import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (fwdMapInv)
open QuantumZipper.RS (shiftDrive)

theorem late_trace {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {σ : ℝ}
    (hc : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁)
    {t d : ℝ} (ht : t ∈ Ico t₁ 1)
    (hs : ∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
      ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < d) :
    ∃ l ∈ Ioo t 1, ∀ v ∈ Icc t₁ l, ∃ z ∈ shoreDisk d,
      hc.shore z = f (b v) ∧ ((Q.η (φ v)).im = 0 → z.im = 0) := by
  obtain ⟨hsh, hext⟩ := hc.trace.isLoewnerTrace_shift_and_extendFrom hc.driver_cont
    hc.driver_zero (φ t₁).coe_nonneg
  set J : ℝ → ℝ := shiftDrive Q.toDrive.realDriver (φ t₁) with hJ
  set γ : ℝ → ℂ := loewnerTip J with hγ
  have hJc : Continuous J := QuantumZipper.RS.continuous_shiftDrive hc.driver_cont _
  have hJ0 : J 0 = 0 := QuantumZipper.RS.shiftDrive_zero _ _
  set r : ℝ → ℝ := fun v => (φ v : ℝ) - (φ t₁ : ℝ) with hr
  have h01 : t₀ ≤ t₁ := hc.t_mem.2.1.le
  have hsub : Ico t₁ 1 ⊆ Ico t₀ 1 := Ico_subset_Ico_left h01
  have ht1 : t₁ ∈ Ico t₀ 1 := ⟨h01, hc.t_mem.2.2⟩
  have hmono : MonotoneOn φ (Ico t₀ 1) := hc.φ_mono.monotoneOn
  have hrnn : ∀ v ∈ Ico t₁ 1, 0 ≤ r v := fun v hv =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hmono ht1 (hsub hv) hv.1))
  have hrc : ContinuousOn r (Ico t₁ 1) :=
    (NNReal.continuous_coe.comp_continuousOn (hc.φ_cont.mono hsub)).sub continuousOn_const
  have hgc : ContinuousOn (fun v => ‖γ (r v)‖) (Ico t₁ 1) :=
    (hsh.2.1.comp hrc fun v hv => hrnn v hv).norm
  have hgt : ‖γ (r t)‖ < d := hs _ ⟨hrnn t ht, le_rfl⟩
  have hnb : {v | ‖γ (r v)‖ < d} ∈ 𝓝[Ico t₁ 1] t := (hgc t ht).eventually_lt_const hgt
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnb
  have hm : 0 < min ρ (1 - t) := lt_min hρ (by linarith [ht.2])
  set l := t + min ρ (1 - t) / 2 with hl
  have hlt : t < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith [min_le_right ρ (1 - t), ht.2]
  refine ⟨l, ⟨hlt, hl1⟩, fun v hv => ?_⟩
  have hv1 : v ∈ Ico t₁ 1 := ⟨hv.1, hv.2.trans_lt hl1⟩
  have hnorm : ‖γ (r v)‖ < d := by
    by_cases hvt : v ≤ t
    · exact hs _ ⟨hrnn v hv1, sub_le_sub_right (NNReal.coe_le_coe.2
        (hmono (hsub hv1) (hsub ht) hvt)) _⟩
    · refine hball ⟨?_, hv1⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [not_le.1 hvt])]
      have := hv.2
      rw [hl] at this
      linarith [min_le_left ρ (1 - t)]
  have h0H : (0:ℂ) ∈ QuantumZipper.Hbar := show (0:ℝ) ≤ (0:ℂ).im by simp
  have hzH : γ (r v) ∈ QuantumZipper.Hbar :=
    WangWu.extendFrom_mem_Hbar hsh hJc hJ0 (hrnn v hv1) h0H
  have hsum : (φ t₁ : ℝ) + r v = (φ v : ℝ) := by simp only [hr]; ring
  have hread : extendFrom QuantumZipper.H (fwdMapInv Q.toDrive.realDriver (φ t₁)) (γ (r v))
      = Q.η (φ v) := by
    have h1 := hext (r v) (hrnn v hv1)
    simpa only [hsum, Real.toNNReal_coe] using h1
  have hv0 : v ∈ Ioo t₀ 1 := ⟨hc.t_mem.2.1.trans_le hv.1, hv1.2⟩
  refine ⟨γ (r v), ⟨hzH, hnorm⟩, ?_, fun him => ?_⟩
  · change P (extendFrom QuantumZipper.H (fwdMapInv Q.toDrive.realDriver (φ t₁)) (γ (r v))) = _
    rw [hread, hc.φ_eq v hv0]
  · rcases (show 0 ≤ (γ (r v)).im from hzH).lt_or_eq with hz | hz
    · have h2 := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc.driver_cont hc.driver_zero
        (φ t₁).coe_nonneg (w := γ (r v)) hz).1
      rw [← hc.bdry_of_mem (ζ := γ (r v)) hz, hread] at h2
      exact absurd him (ne_of_gt h2)
    · exact hz.symm

end IGBlueprint.Lib.N27_4
