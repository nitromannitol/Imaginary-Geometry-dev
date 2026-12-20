import IGBlueprint.Lib.N10_1MarkedData

/-! On the kept interval the regularized path has the exact density.
Opening collisions form a time-null set on every good sample. -/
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

def driftStart (x : ℝ) :=
  widthStop (readWidth K S G T M n) (x / widthScale K.B K.α) n (capExit K S G T M n)

variable {K S G T M n} {x r m : ℝ} {ω : Ω} {t : ℝ≥0}

theorem packedX_eq (hω : ω ∈ G) (ht : t ≤ T n ω) :
    packedX K S G T M n t ω =
      ((S.cof t ω,(pack K S G T M n t ω).2),S.B t ω) := by
  have h := Proc.Lam_of_le (S := S) hω ht
  change ((S.Lam G (T n) t ω,_),S.Bg G t ω) = _
  rw [h,Proc.Bg,if_pos hω]
  rfl

theorem readWidth_eq (hω : ω ∈ G) (ht : t ≤ T n ω) :
    readWidth K S G T M n t ω = runWidth K S t ω := by
  rw [readWidth,packedX_eq hω ht]
  rfl

theorem continuous_readWidth (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    Continuous (readWidth K S G T M n · ω) :=
  (contDiff_cH K (n := 0)).continuous.comp (continuous_packedX hG ω)

namespace CapData
variable (D : CapData K S x r m)
include D

theorem readWidth_zero (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    readWidth K S G T M n 0 ω = x := by
  unfold readWidth packedX pathX
  rw [pack_zero D.sq_pos hG,Proc.Bg_zero (S := S) D.sq_pos hG]
  exact D.start.2.1

theorem readWidth_anti (hG : ∀ ω ∈ G, S.Good T ω) (hω : ω ∈ G) :
    AntitoneOn (readWidth K S G T M n · ω) (Icc 0 (capExit K S G T M n ω)) := by
  intro s hs u hu hsu
  obtain ⟨hp,-,hl⟩ := hG ω hω
  have hs' := hs.2.trans (capExit_le ω).1
  have hu' := hu.2.trans (capExit_le ω).1
  change readWidth K S G T M n u ω ≤ readWidth K S G T M n s ω
  rw [readWidth_eq hω hs',readWidth_eq hω hu']
  exact D.anti hp (hl n) ⟨bot_le,hs'⟩ ⟨bot_le,hu'⟩ hsu

theorem kept_density (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n)
    (hω : ω ∈ G) {u : ℝ} (hu : u.toNNReal ≤ capExit K S G T M n ω) :
    packRate K S G T M n u ω = lamX K (packedX K S G T M n u.toNNReal ω) := by
  have hfloor := (floorAt_spec K M n).2.2 _ (packedX_mem D.sq_pos hG hinit hu)
  have ht := hu.trans (capExit_le ω).1
  rw [packedX_eq hω ht] at hfloor ⊢
  simp only [packRate,Proc.lamG,if_pos hω,logRate,Proc.Lam_of_le (S := S) hω ht,Proc.Bg,
    lamX,SL,SR,cW,c1,Proc.lamc,Proc.cof,D.l_eq,D.r_eq,D.q_eq,
    sub_add_cancel] at hfloor ⊢
  rw [max_eq_left hfloor]

theorem ae_kept_drift (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n) (ω : Ω) :
    ∀ᵐ u ∂(volume.restrict (Icc ((driftStart K S G T M n x ω : ℝ≥0) : ℝ)
        (capExit K S G T M n ω))),
      InteractingSLE.Ito.itoGen (livePhi K) (packedX K S G T M n u.toNNReal ω)
        (packRate K S G T M n u ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · rw [capExit_off hω,NNReal.coe_zero]
    have h0 : driftStart K S G T M n x ω = 0 := by simp [driftStart,widthStop,capExit_off hω]
    simp [h0]
  obtain ⟨hp,-,hT⟩ := hG ω hω
  have hlate := ae_widthStop_late (H := readWidth K S G T M n)
    (σ := capExit K S G T M n) (N := n) (c := x / widthScale K.B K.α)
    (continuous_readWidth hG ω) (capExit_le ω).2 (D.readWidth_anti hG hω)
  obtain ⟨-, -, -, -, -, -, -, hL, hR, -, -, -, -, -, -, hcL,hcR,-⟩ := id hp
  filter_upwards [hlate,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcL K.jL)),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcR K.iR))] with u hwidth hu hnL hnR
  have h0 := (NNReal.coe_nonneg _).trans hu.1
  have hu' : u.toNNReal ≤ capExit K S G T M n ω := Real.toNNReal_le_iff_le_coe.mpr hu.2
  have ht := hu'.trans (capExit_le ω).1
  have hl := (ENNReal.coe_le_coe.mpr ht).trans_lt (hT n)
  have hr : S.W u.toNNReal ω < S.VR K.iR u.toNNReal ω :=
    (hR _ hl _).lt_of_ne fun h => hnR ⟨h0,hl,h⟩
  have hleft : S.VL K.jL u.toNNReal ω < S.W u.toNNReal ω :=
    (hL _ hl _).lt_of_ne fun h => hnL ⟨h0,hl,h.symm⟩
  have hreg := keepSet_subset (packedX_mem D.sq_pos hG hinit hu')
  rw [D.kept_density hG hinit hω hu',packedX_eq hω ht]
  rw [packedX_eq hω ht] at hreg
  rw [readWidth_eq hω ht] at hwidth
  refine D.drift hp hl hr hleft _ hreg ?_
  rw [mul_comm]
  exact (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (widthScale_ge D.hB D.hα))).mp hwidth

end CapData
end IGBlueprint.Lib.N10_1
