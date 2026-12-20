import IGBlueprint.Lib.N10_1Variation
import IGBlueprint.Lib.N10_1Path

/-! Apply the geometric estimates to the marked path before the local stop. -/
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


structure CapData (x r m : ℝ) : Prop where
  hx : 0 < x
  q_eq : K.q = S.q
  l_eq : K.ρL = S.ρL
  r_eq : K.ρR = S.ρR
  ord : InteractingSLE.IsOrderedForceWord S.xL S.xR
  hR : S.xR K.iR = 0
  hL : S.xL K.jL = 0
  h1 : S.xR K.i1 = x
  h2 : S.xR K.i2 = 2 * x
  hq : 0 < K.q
  h4 : K.q ≤ 4
  ha : 0 < K.a
  hα : 0 < K.α
  hα1 : K.α ≤ 1
  hB : 0 ≤ K.B
  hb : 1 ≤ K.b
  hαd : K.α * (K.q / 4) ≤ (2 + r) / 2 / 2
  hd : 0 < (2 + r) / 2
  hCb : max (r - m) 0 ≤ 2 * K.α * K.b
  hJ : ∀ J : ℝ, 0 < J → J ≤ 5 / 4 + K.b →
    K.a * (J ^ (1 - K.α) / 4 + J) ≤ K.α * ((2 + r) / 2) / 2
  hleft : ∀ z, 0 ≤ z →
    ∑ j ∈ Finset.univ.filter (fun j => -S.xL j ≤ z), S.ρL j ≤ K.B
  hnear : ∀ z, 0 ≤ z → z < 2 * x →
    r ≤ ∑ i ∈ Finset.univ.filter (fun i => S.xR i ≤ z), S.ρR i
  hfar : ∀ z, 2 * x ≤ z →
    m ≤ ∑ i ∈ Finset.univ.filter (fun i => S.xR i ≤ z), S.ρR i

def runWidth (t : ℝ≥0) (ω : Ω) := S.VR K.i1 t ω - S.VR K.iR t ω

def readWidth (t : ℝ≥0) (ω : Ω) := cH K (packedX K S G T M n t ω)

variable {K S G T M n} {x r m : ℝ} {ω : Ω} {t : ℝ≥0}

namespace CapData
variable (D : CapData K S x r m)
include D

theorem sq_pos : 0 < S.q := D.q_eq ▸ D.hq

theorem start : startPt S ∈ liveRegion K ∧ cH K (startPt S) = x ∧
    ratioQ K (startPt S) = 1 / x := by
  have h : cH K (startPt S) = x := by simp [cH,c1,cR,startPt,D.h1,D.hR]
  refine ⟨⟨(by rw [h]; exact D.hx),?_,?_⟩,h,?_⟩
  · simpa [c1,cW,startPt,D.h1] using D.hx
  · simp only [c2,c1,startPt,D.h2,D.h1]
    linarith [D.hx]
  · rw [ratioQ,h,Real.exp_sub,Real.exp_log D.hx]
    simp [startPt]

theorem anti (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω) :
    AntitoneOn (runWidth K S · ω) (Icc 0 t) := by
  intro u _ v hv huv
  exact H_anti hp D.ord.2.2.1 (show S.xR K.iR ≤ S.xR K.i1 by rw [D.hR,D.h1]; exact D.hx.le) huv
    ((ENNReal.coe_le_coe.mpr hv.2).trans_lt ht)

theorem width_zero (hp : S.Path ω) : runWidth K S 0 ω = x := by
  have hp' := id hp
  change S.VR K.i1 0 ω - S.VR K.iR 0 ω = x
  have e (i : Fin nR) : S.VR i 0 ω = S.xR i := hp'.2.2.1 i
  rw [e,e,D.h1,D.hR,sub_zero]

theorem stage_bounds (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.W t ω ≤ S.VR K.iR t ω ∧ x ≤ S.VR K.i1 t ω - S.VL K.jL t ω ∧
      2 * runWidth K S t ω ≤ S.VR K.i2 t ω - S.VR K.iR t ω := by
  have h := PL_ge hp K.i1 K.jL ht
  rw [D.h1,D.hL,sub_zero] at h
  exact ⟨(id hp).2.2.2.2.2.2.2.2.1 t ht K.iR,h,
    N_two hp D.ord.2.2.1 D.hx.le D.hR D.h1 D.h2 ht⟩

theorem live_of_width (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω)
    (hH : 0 < runWidth K S t ω) (l : ℝ) :
    ((S.cof t ω,l),S.B t ω) ∈ liveRegion K := by
  obtain ⟨hw,-,h2⟩ := D.stage_bounds hp ht
  refine ⟨hH,?_,?_⟩
  · simp only [c1,cW,Proc.cof,D.q_eq,sub_add_cancel]
    exact hH.trans_le (sub_le_sub_left hw _)
  · change 0 < S.VR K.i2 t ω - S.VR K.i1 t ω
    unfold runWidth at h2 hH
    linarith

theorem drift (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω)
    (hr : S.W t ω < S.VR K.iR t ω) (hl : S.VL K.jL t ω < S.W t ω)
    (l : ℝ) (hz : ((S.cof t ω,l),S.B t ω) ∈ liveRegion K)
    (hH : widthScale K.B K.α * runWidth K S t ω ≤ x) :
    let z := ((S.cof t ω,l),S.B t ω)
    InteractingSLE.Ito.itoGen (livePhi K) z (lamX K z) ≤ 0 := by
  intro z
  have he : cW K z = S.W t ω := by simp [z,cW,Proc.cof,D.q_eq]
  obtain ⟨-,hPL,hN⟩ := D.stage_bounds hp ht
  refine livePhi_gen_le hz (by change cW K z < _; rw [he]; exact hr)
    (by change _ < cW K z; rw [he]; exact hl) ((le_div_iff₀ hz.1).mpr hN) hPL hH
    D.hα D.hα1 D.hq.le D.h4 D.hαd rfl D.hd.le D.hB (le_max_right _ _) D.hb D.hCb ?_ ?_ D.hJ
  · change cp K z ≤ _
    rw [cp_eq,he,D.l_eq]
    exact p_bound_path hp D.ord.1 D.ord.2.1 ht D.hL hl D.hleft
  · change _ - _ * ((cR K z - cW K z) / (c2 K z - cW K z)) ≤ cq K z
    rw [cq_eq,he,D.r_eq]
    exact q_bound_path hp D.ord.2.2.1 D.ord.2.2.2 ht D.hR D.h2
      (by linarith [D.hx]) hr D.hnear D.hfar

end CapData

end IGBlueprint.Lib.N10_1
