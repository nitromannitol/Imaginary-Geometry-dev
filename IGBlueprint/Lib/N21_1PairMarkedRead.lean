import IGBlueprint.Lib.N21_1PairMarkedPath
import IGBlueprint.Lib.N21_1PairExtendedRead
import IGBlueprint.Lib.N21_1PairExtendedDomination

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

variable {ι : Type*} [Fintype ι]

def markedDx (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v : MarkedPairState ι) : ℝ :=
  extendedDx q μ l r R v.1 v.2.1 + dr.driver v

def markedDy (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v : MarkedPairState ι) : ℝ :=
  extendedDy q μ l r R v.1 v.2.1 - dr.driver v

def markedDW (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v : MarkedPairState ι) : ℝ :=
  extendedDW q μ l r R v.1 v.2.1 + dr.driver v

def markedMeanD (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v w : MarkedPairState ι) : ℝ :=
  (markedDx q μ l r R dr v + markedDx q μ l r R dr w)/2

def markedWidthD (q μ l r : ℝ) (R : ℝ → ℝ) (v w : MarkedPairState ι) : ℝ :=
  extendedσ q μ l r R v.1 w.1 v.2.1 w.2.1

def markedLz (v w : MarkedPairState ι) : ℝ :=
  |v.2.2.1-w.2.2.1|+∑ i, |v.2.2.2 i-w.2.2.2 i|

def markedLzD (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v w : MarkedPairState ι) : ℝ :=
  sgnDens (v.2.2.1-w.2.2.1) (markedDW q μ l r R dr v-markedDW q μ l r R dr w)+
    ∑ i, sgnDens (v.2.2.2 i-w.2.2.2 i) (dr.marks v i-dr.marks w i)

theorem continuous_markedLz : Continuous (fun p : MarkedPairState ι × MarkedPairState ι => markedLz p.1 p.2) := by
  unfold markedLz
  fun_prop

/-- The marked original-clock equations give interval-integrable drift densities for every component. -/
theorem MarkedPairPath.read_densities {q μ l r : ℝ} (hq : 0 < q) {R : ℝ → ℝ}
    (hRc : Continuous R) {dr : MarkedPairDrifts ι} {B : Angle}
    {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r R dr B V T) (hV : Continuous V) (t : ℝ≥0) (ht : t ≤ T) :
    (IntervalIntegrable (fun u : ℝ => markedDx q μ l r R dr (V u.toNNReal)) volume 0 t ∧
     IntervalIntegrable (fun u : ℝ => markedDy q μ l r R dr (V u.toNNReal)) volume 0 t ∧
     IntervalIntegrable (fun u : ℝ => markedDW q μ l r R dr (V u.toNNReal)) volume 0 t) ∧
    (V t).1=(V 0).1+Real.sqrt q*B t+∫ u in (0:ℝ)..t, markedDx q μ l r R dr (V u.toNNReal) ∧
    (V t).2.1=(V 0).2.1-Real.sqrt q*B t+∫ u in (0:ℝ)..t, markedDy q μ l r R dr (V u.toNNReal) ∧
    (V t).2.2.1=(V 0).2.2.1+Real.sqrt q*B t+∫ u in (0:ℝ)..t, markedDW q μ l r R dr (V u.toNNReal) := by
  obtain ⟨⟨ix,iy,iw⟩,ex,ey,ew⟩ := (h.toExtendedPairPath hq).read_densities hRc hV.fst hV.snd.fst t ht
  have iF : IntervalIntegrable (fun u : ℝ => dr.driver (V u.toNNReal)) volume 0 t :=
    (dr.driver_lip.continuous.comp (hV.comp continuous_real_toNNReal)).intervalIntegrable _ _
  refine ⟨⟨ix.add iF,iy.sub iF,iw.add iF⟩,?_⟩
  rw [mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne'] at ex ey ew
  unfold markedDx markedDy markedDW
  rw [intervalIntegral.integral_add ix iF,intervalIntegral.integral_sub iy iF,intervalIntegral.integral_add iw iF]
  exact ⟨by rw [ex]; ring,by rw [ey]; ring,by rw [ew]; ring⟩

/-- Evaluation of the vector integral at a force label gives its scalar equation. -/
theorem MarkedPairPath.read_mark {q μ l r : ℝ} {R : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle}
    {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r R dr B V T) (hV : Continuous V) (i : ι) (t : ℝ≥0) (ht : t ≤ T) :
    (V t).2.2.2 i=(V 0).2.2.2 i+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i := by
  have hi : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal)) volume 0 t :=
    (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have he := congrArg (fun z : ι → ℝ => z i) (h.eq t ht).2.2.2
  change (V t).2.2.2 i= (V 0).2.2.2 i+(∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) i at he
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).intervalIntegral_comp_comm hi
  change (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i) = (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) i at hproj
  rwa [← hproj] at he

end IGBlueprint.Lib.N21_1Pair
