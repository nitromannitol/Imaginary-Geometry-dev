import IGBlueprint.Lib.N10_1CapMoment

/-! Before loss of the marked width, the regularization disappears
uniformly on each compact time interval. This transfers threshold hits
to the finite stopped observables. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)
open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6
open scoped Classical
variable {Ω : Type*} (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0)
  (M : ℝ) (n : ℕ)

def trueLog (t : ℝ≥0) (ω : Ω) : ℝ :=
  -(∫ s in (0 : ℝ)..t, 2 / (S.VR K.i1 s.toNNReal ω - S.W s.toNNReal ω) ^ 2)

def truePoint (t : ℝ≥0) (ω : Ω) : Pt nL nR :=
  ((S.cof t ω,trueLog K S t ω),S.B t ω)

variable {K S G T M n} {x r m : ℝ} {ω : Ω} {t : ℝ≥0}

namespace CapData
variable (D : CapData K S x r m)
include D

theorem eventually_pack_eq (hG : ∀ ω ∈ G, S.Good T ω) (hω : ω ∈ G)
    (ht : (t : ℝ≥0∞) < S.ζ ω) (hH : 0 < runWidth K S t ω)
    (hT : ∀ᶠ n in atTop, t ≤ T n ω) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, packedX K S G T M n s ω = truePoint K S s ω := by
  have hp := (hG ω hω).1
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < runWidth K S t ω :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hH)
  filter_upwards [hT,hsmall] with n hn hε s hs
  rw [packedX_eq hω (hs.2.trans hn)]
  suffices he : (pack K S G T M n s ω).2 = trueLog K S s ω by
    rw [he]; rfl
  unfold trueLog
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le s.coe_nonneg]
  intro v hv
  have hvt := (Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hs.2
  have hg := (D.stage_bounds hp ((ENNReal.coe_le_coe.mpr hvt).trans_lt ht)).1
  have hcut : floorAt K M n ≤ S.VR K.i1 v.toNNReal ω - S.W v.toNNReal ω := by
    refine (floorAt_spec K M n).2.1.trans (hε.le.trans
      ((D.anti hp ht ⟨bot_le,hvt⟩ ⟨bot_le,le_rfl⟩ hvt).trans ?_))
    exact sub_le_sub_left hg _
  simp only [logRate,Proc.Lam_of_le (S := S) hω (hvt.trans hn),Proc.Bg,if_pos hω,
    Proc.cof,D.q_eq,sub_add_cancel,max_eq_left hcut,neg_div]

theorem eventually_cross (hG : ∀ ω ∈ G, S.Good T ω) (hω : ω ∈ G)
    (ht : (t : ℝ≥0∞) < S.ζ ω) (hH : 0 < runWidth K S t ω)
    (hT : ∀ᶠ n in atTop, t ≤ T n ω) (hM : M ≤ ratioQ K (truePoint K S t ω)) :
    ∀ᶠ n in atTop, M ≤ ratioQ K (terminalPoint K S G T M n ω) := by
  have h0 := D.start
  by_cases hsmall : M ≤ ratioQ K (startPt S)
  · exact Eventually.of_forall fun n => by
      have hi : startPt S ∈ exitSet (liveRegion K) (ratioQ K) M n :=
        Or.inr (Or.inr ⟨h0.1,hsmall⟩)
      rwa [terminalPoint,if_pos hi]
  have hinit := eventually_notMem_exitSet (isOpen_liveRegion K) (liveRegion_compl K) h0.1
    (lt_of_not_ge hsmall)
  have he := D.eventually_pack_eq (M := M) hG hω ht hH hT
  have hc : ContinuousOn (truePoint K S · ω) (Icc 0 t) := by
    obtain ⟨j,hj⟩ := he.exists
    exact (continuous_packedX (K := K) (M := M) (n := j) hG ω).continuousOn.congr
      (fun s hs => (hj s hs).symm)
  have hu (s) (hs : s ∈ Icc 0 t) : truePoint K S s ω ∈ liveRegion K := by
    have hp := (hG ω hω).1
    exact D.live_of_width hp ((ENNReal.coe_le_coe.mpr hs.2).trans_lt ht)
      (hH.trans_le (D.anti hp ht hs ⟨bot_le,le_rfl⟩ hs.2)) _
  obtain ⟨j,hj⟩ := exists_level_of_continuousOn (liveRegion_compl K) (isOpen_liveRegion K) hc hu
  filter_upwards [hT,hinit,he,eventually_ge_atTop j] with n htT hi heq hn
  obtain ⟨htn,hkeep⟩ := hj n hn
  let X := packedX K S G T M n
  have hu' : X t ω ∈ liveRegion K := by
    unfold X
    rw [heq t ⟨bot_le,le_rfl⟩]
    exact hu t ⟨bot_le,le_rfl⟩
  have hm : M ≤ ratioQ K (X t ω) := by
    unfold X
    rwa [heq t ⟨bot_le,le_rfl⟩]
  have hhit : hittingBtwn X (exitSet (liveRegion K) (ratioQ K) M n) 0 n ω ≤ t :=
    hittingBtwn_le_of_mem bot_le (by exact_mod_cast htn) (Or.inr (Or.inr ⟨hu',hm⟩))
  rw [terminalPoint,if_neg hi,capExit,locStop,if_pos hω]
  erw [min_eq_left (hhit.trans htT)]
  refine le_Φ_hittingBtwn (X := X) (continuous_packedX hG ω) (continuousOn_ratioQ K)
    hu' hm htn ?_
  intro s hs
  unfold X
  rw [heq s hs]
  exact hkeep s hs

end CapData
end IGBlueprint.Lib.N10_1
