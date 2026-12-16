import IGBlueprint.Lib.N2_6Stop
import InteractingSLE.Spec.Zhan.AvoidMart

/-!
# Node 2.6: the localizing time

`sig = min (locStop at level n of the frozen coordinates, with gauge -oN/oG and level -ε) (T m)`.
It is a stopping time, at most `n` and at most `T m`, and up to it the coordinate path stays in
the compact keep set inside `obsRegion D` (where moreover `ε ≤ oN/oG`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

variable {nL nR : ℕ}

/-- The gauge: minus the ratio `N/G`. -/
def gauge (D : ObsData nL nR) (z : Co nL nR × ℝ) : ℝ := -(oN D z / oG D z)

theorem continuousOn_gauge (D : ObsData nL nR) : ContinuousOn (gauge D) (obsRegion D) :=
  ((contDiff_oN D (n := 0)).continuous.continuousOn.div
    (contDiff_oG D (n := 0)).continuous.continuousOn fun _ hz => hz.1.ne').neg

namespace Proc

variable {Ω : Type*} (S : Proc Ω nL nR)

/-- The localizing time at levels `n` (keep set) and `m` (announcing time). -/
def sig (D : ObsData nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (ε : ℝ) (n m : ℕ) (ω : Ω) : ℝ≥0 :=
  min (InteractingSLE.Zhan.locStop G (S.Lam G (T m)) (S.Bg G) (obsRegion D) (gauge D) (-ε) n ω)
    (T m ω)

variable {S} {G : Set Ω} {T : ℕ → Ω → ℝ≥0} (D : ObsData nL nR) (ε : ℝ) (n m : ℕ)

theorem sig_le_T (ω : Ω) : S.sig D G T ε n m ω ≤ T m ω := min_le_right _ _

theorem sig_le_n (ω : Ω) : S.sig D G T ε n m ω ≤ n :=
  (min_le_left _ _).trans (InteractingSLE.Zhan.locStop_le ω)

theorem isStoppingTime_sig {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T m) t))
    (hT : IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (S.sig D G T ε n m ω : WithTop ℝ≥0) := by
  have hloc := InteractingSLE.Zhan.isStoppingTime_locStop (L := -ε) (n := n) hB
    (continuous_Bg hG) (continuousOn_gauge D) hΛm (continuous_Lam hG m) hGm
  simp only [sig, WithTop.coe_min]
  exact hloc.min hT

/-- Up to the localizing time the coordinate path stays in the keep set. -/
theorem mem_keepSet_of_le_sig (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : ((((0 : ℝ), S.xL, S.xR), 0) : Co nL nR × ℝ) ∉
      InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    {ω : Ω} {t : ℝ≥0} (ht : t ≤ S.sig D G T ε n m ω) :
    (S.Lam G (T m) t ω, S.Bg G t ω) ∈
      InteractingSLE.Zhan.keepSet (obsRegion D) (gauge D) (-ε) n :=
  InteractingSLE.Zhan.pathX_mem_keepSet (continuous_Bg hG) (continuousOn_gauge D)
    (continuous_Lam hG m) (Lam_zero hq hG m) (Bg_zero hq hG) hX0 (ht.trans (min_le_left _ _))

/-- In the keep set the ratio is at least `ε`. -/
theorem le_ratio_of_mem_keepSet {z : Co nL nR × ℝ}
    (hz : z ∈ InteractingSLE.Zhan.keepSet (obsRegion D) (gauge D) (-ε) n) :
    ε ≤ oN D z / oG D z := by
  have h := hz.2.2
  simp only [gauge] at h
  linarith

end Proc

end IGBlueprint.Lib.N2_6
