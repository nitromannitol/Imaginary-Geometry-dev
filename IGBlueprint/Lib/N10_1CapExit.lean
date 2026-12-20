import IGBlueprint.Lib.N10_1WidthStop

/-! Localize by the ratio, the size and the distance to the edge of the
smooth domain. The lower bound on the derivative denominator is chosen
from this compact set before constructing the augmented path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)

open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6
open scoped Classical

theorem continuousOn_ratioQ : ContinuousOn (ratioQ K) (liveRegion K) :=
  (continuous_fst.snd.continuousOn.sub ((contDiff_cH K (n := 0)).continuous.continuousOn.log
    fun _ h => h.1.ne')).rexp

theorem liveRegion_compl : (liveRegion K)ᶜ.Nonempty := by
  refine ⟨0,fun h => ?_⟩
  have h0 : cH K 0 = 0 := sub_self _
  exact h.1.ne' h0

theorem regularizing_level (M : ℝ) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ z ∈ keepSet (liveRegion K) (ratioQ K) M n, ε ≤ c1 K z - cW K z := by
  let A := keepSet (liveRegion K) (ratioQ K) M n
  by_cases h : A.Nonempty
  · have hc : IsCompact A := isCompact_keepSet (continuousOn_ratioQ K)
    obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn h
      (((contDiff_c1 K (n := 0)).sub (contDiff_cW K)).continuous.continuousOn)
    have h1 : p ∈ liveRegion K := keepSet_subset hp
    exact ⟨min (1 / ((n : ℝ) + 1)) (c1 K p - cW K p),
      lt_min (by positivity) h1.2.1,min_le_left _ _,
      fun _ hz => (min_le_right _ _).trans (hm hz)⟩
  · exact ⟨1 / ((n : ℝ) + 1),by positivity,le_rfl,fun z hz => (h ⟨z,hz⟩).elim⟩

def floorAt (M : ℝ) (n : ℕ) : ℝ := Classical.choose (regularizing_level K M n)

theorem floorAt_spec (M : ℝ) (n : ℕ) :
    0 < floorAt K M n ∧ floorAt K M n ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ z ∈ keepSet (liveRegion K) (ratioQ K) M n, floorAt K M n ≤ c1 K z - cW K z :=
  Classical.choose_spec (regularizing_level K M n)

variable {Ω : Type*} (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0)
  (M : ℝ) (n : ℕ)

def pack := augment K (S.Lam G (T n)) (S.Bg G) (floorAt K M n)

def packedX := pathX (pack K S G T M n) (S.Bg G)

def startPt : Pt nL nR := (((0, S.xL, S.xR),0),0)

def capExit (ω : Ω) : ℝ≥0 :=
  min (locStop G (pack K S G T M n) (S.Bg G) (liveRegion K) (ratioQ K) M n ω) (T n ω)

variable {K S G T M n}

theorem capExit_le (ω : Ω) : capExit K S G T M n ω ≤ T n ω ∧
    capExit K S G T M n ω ≤ n :=
  ⟨min_le_right _ _,(min_le_left _ _).trans (locStop_le ω)⟩

theorem capExit_off {ω : Ω} (hω : ω ∉ G) : capExit K S G T M n ω = 0 := by
  simp [capExit,locStop,hω]

theorem continuous_pack (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    Continuous (pack K S G T M n · ω) :=
  continuous_augment K (floorAt_spec K M n).1 (Proc.continuous_Lam (S := S) hG n)
    (Proc.continuous_Bg (S := S) hG) ω

theorem continuous_packedX (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    Continuous (packedX K S G T M n · ω) :=
  continuous_pathX (continuous_pack hG) (Proc.continuous_Bg (S := S) hG) ω

theorem pack_zero (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    pack K S G T M n 0 ω = (startPt S).1 := by
  rw [pack,augment_zero,Proc.Lam_zero (S := S) hq hG]
  rfl

theorem packedX_mem (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n)
    {ω : Ω} {s : ℝ≥0} (hs : s ≤ capExit K S G T M n ω) :
    packedX K S G T M n s ω ∈ keepSet (liveRegion K) (ratioQ K) M n :=
  pathX_mem_keepSet (Proc.continuous_Bg (S := S) hG) (continuousOn_ratioQ K)
    (continuous_pack hG) (pack_zero hq hG) (Proc.Bg_zero (S := S) hq hG) hinit
    (hs.trans (min_le_left _ _))

theorem capExit_stopping {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (capExit K S G T M n ω : WithTop ℝ≥0) := by
  have hl := isStoppingTime_locStop (L := M) (n := n) hB (Proc.continuous_Bg (S := S) hG)
    (continuousOn_ratioQ K) hm (continuous_pack hG) hGm
  simp only [capExit,WithTop.coe_min]
  exact hl.min hT

end IGBlueprint.Lib.N10_1
