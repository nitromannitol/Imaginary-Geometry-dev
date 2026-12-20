import IGBlueprint.Lib.N10_1Sampling

/-! The upper estimate is uniform in both localizers. Use the initial
value at levels for which the starting point already lies in the exit set. -/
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

def terminalPoint (ω : Ω) : Pt nL nR :=
  if startPt S ∈ exitSet (liveRegion K) (ratioQ K) M n then startPt S
  else packedX K S G T M n (capExit K S G T M n ω) ω

def terminalValue (ω : Ω) : ℝ := livePhi K (terminalPoint K S G T M n ω)

variable {K S G T M n} {x r m : ℝ} {ω : Ω} {t : ℝ≥0}

namespace CapData
variable (D : CapData K S x r m)
include D

theorem widthScale_pos : 1 < widthScale K.B K.α :=
  lt_of_lt_of_le (by norm_num) (widthScale_ge D.hB D.hα)

theorem start_bound :
    livePhi K (startPt S) ≤ (widthScale K.B K.α / x) ^ K.a * upperFactor K.B K.α K.b := by
  refine livePhi_early D.hx D.start.1 ?_ ?_ le_rfl D.hα D.hB (zero_le_one.trans D.hb) D.ha.le ?_
  · simp [cW,cR,startPt,D.hR]
  · rw [cN,D.start.2.1]
    simp only [c2,cR,startPt,D.h2,D.hR,sub_zero]
    exact (le_div_iff₀ D.hx).mpr le_rfl
  · rw [D.start.2.1]
    exact le_mul_of_one_le_left D.hx.le D.widthScale_pos.le

theorem terminal_live (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    terminalPoint K S G T M n ω ∈ liveRegion K := by
  unfold terminalPoint
  split_ifs with h
  · exact D.start.1
  · exact keepSet_subset (packedX_mem D.sq_pos hG h (ω := ω) le_rfl)

theorem early_bound (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n) (ω : Ω) :
    livePhi K (packedX K S G T M n (driftStart K S G T M n x ω) ω) ≤
      (widthScale K.B K.α / x) ^ K.a * upperFactor K.B K.α K.b := by
  let t := driftStart K S G T M n x ω
  have ht : t ≤ capExit K S G T M n ω := widthStop_le _ _ _ _ _
  by_cases hω : ω ∈ G
  swap
  · have he := ht.trans_eq (capExit_off hω)
    have ht0 : t = 0 := nonpos_iff_eq_zero.mp he
    change livePhi K (packedX K S G T M n t ω) ≤ _
    rw [ht0,packedX,pathX,pack_zero D.sq_pos hG,Proc.Bg_zero D.sq_pos hG]
    exact D.start_bound
  have htT := ht.trans (capExit_le ω).1
  obtain ⟨hp,-,hl⟩ := hG ω hω
  have hlt := (ENNReal.coe_le_coe.mpr htT).trans_lt (hl n)
  obtain ⟨hw,-,hN⟩ := D.stage_bounds hp hlt
  have hz := keepSet_subset (packedX_mem D.sq_pos hG hinit ht)
  have he := packedX_eq (K := K) (S := S) (M := M) hω htT
  have h0 : x / widthScale K.B K.α < readWidth K S G T M n 0 ω := by
    rw [D.readWidth_zero hG]
    exact div_lt_self D.hx D.widthScale_pos
  have hcut : x / widthScale K.B K.α ≤ readWidth K S G T M n t ω :=
    widthStop_early (continuous_readWidth hG ω) h0
  refine livePhi_early D.hx hz ?_ ?_ (pack_log_nonpos ω t) D.hα D.hB
    (zero_le_one.trans D.hb) D.ha.le ?_
  · rw [he]
    simpa only [cW,cR,Proc.cof,D.q_eq,sub_add_cancel] using hw
  · refine (le_div_iff₀ hz.1).mpr ?_
    rw [he]
    exact hN
  · rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans D.widthScale_pos)).mp hcut

theorem moment {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : ∀ ω ∈ G, S.Good T ω)
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hGm : MeasurableSet[𝓖 0] G)
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    Integrable (terminalValue K S G T M n) P ∧
    (∫ ω, terminalValue K S G T M n ω ∂P) ≤
      (widthScale K.B K.α / x) ^ K.a * upperFactor K.B K.α K.b := by
  unfold terminalValue terminalPoint
  by_cases hinit : startPt S ∈ exitSet (liveRegion K) (ratioQ K) M n
  · simp only [if_pos hinit]
    exact ⟨integrable_const _,by simpa using D.start_bound⟩
  simp only [if_neg hinit]
  have hσ := capExit_stopping hB hG hGm hm hT
  obtain ⟨hi,hle⟩ := D.sampling hG hinit hm hB hσ
  refine ⟨hi,hle.trans ?_⟩
  have hpos (ω : Ω) : 0 ≤ livePhi K (packedX K S G T M n (driftStart K S G T M n x ω) ω) :=
    (livePhi_pos (keepSet_subset (packedX_mem D.sq_pos hG hinit
      (ω := ω) (widthStop_le _ _ _ _ _))) D.hα D.hB (zero_le_one.trans D.hb)).le
  have h := integral_mono_of_nonneg (μ := P) (Eventually.of_forall hpos)
    (integrable_const _) (Eventually.of_forall (D.early_bound hG hinit))
  simpa using h

end CapData
end IGBlueprint.Lib.N10_1
