import IGBlueprint.Lib.N21_1PairMarkedDomination
import IGBlueprint.Lib.N21_1PairLocalData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC IGBlueprint.Lib.StrongW

variable {ι : Type*} [Fintype ι]

/-- The sum of a finite family of real integral primitives. -/
theorem isPrim_finset_sum {ι : Type*} {F f : ι → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, IsPrim (F i) (f i)) : IsPrim (fun u => ∑ i ∈ s, F i u) (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsPrim.const 0
  | insert i s his ih =>
    simpa only [Finset.sum_insert his] using (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The three signed coordinate-distance densities of a marked pair.
The angle distance includes every additional labelled force. -/
def markedLxD (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v w : MarkedPairState ι) : ℝ :=
  sgnDens (v.1-w.1) (markedDx q μ l r R dr v-markedDx q μ l r R dr w)

def markedLyD (q μ l r : ℝ) (R : ℝ → ℝ) (dr : MarkedPairDrifts ι) (v w : MarkedPairState ι) : ℝ :=
  sgnDens (v.2.1-w.2.1) (markedDy q μ l r R dr v-markedDy q μ l r R dr w)

def markedWidth (v w : MarkedPairState ι) : ℝ := pS v.1 w.1 v.2.1 w.2.1

def markedMean (v w : MarkedPairState ι) : ℝ := (v.1+w.1)/2

def markedLx (v w : MarkedPairState ι) : ℝ := |v.1-w.1|

def markedLy (v w : MarkedPairState ι) : ℝ := |v.2.1-w.2.1|

def markedCut (τ : ℝ≥0) (g : MarkedPairState ι → MarkedPairState ι → ℝ)
    (V W : ℝ≥0 → MarkedPairState ι) : ℝ → ℝ :=
  cutAt τ (posDens fun u => g (V u.toNNReal) (W u.toNNReal))

theorem markedCut_add (τ : ℝ≥0) (f g : MarkedPairState ι → MarkedPairState ι → ℝ) (V W : ℝ≥0 → MarkedPairState ι) (t : ℝ) :
    markedCut τ (fun v w => f v w+g v w) V W t=markedCut τ f V W t+markedCut τ g V W t := by
  unfold markedCut cutAt posDens
  split_ifs <;> simp

/-- Read the five real stopped primitives for the full marked system.
Only the mean gap has a Brownian term; all coordinate distances and the
width are absolutely continuous. -/
theorem marked_pair_primitives {q μ l r : ℝ} (hq : 0 < q) {R : ℝ → ℝ} (hR : Continuous R)
    {dr : MarkedPairDrifts ι} {B : Angle} {V W : ℝ≥0 → MarkedPairState ι} {τ : ℝ≥0}
    (hB : B 0=0) (hV : Continuous V) (hW : Continuous W)
    (h : MarkedPairPath q μ l r R dr B V τ) (h' : MarkedPairPath q μ l r R dr B W τ) :
    IsPrim (fun u => markedWidth (V (min u.toNNReal τ)) (W (min u.toNNReal τ)))
      (markedCut τ (markedWidthD q μ l r R) V W) ∧
    IsPrim (fun u => markedMean (V (min u.toNNReal τ)) (W (min u.toNNReal τ))-Real.sqrt q*B (min u.toNNReal τ))
      (markedCut τ (markedMeanD q μ l r R dr) V W) ∧
    IsPrim (fun u => markedLx (V (min u.toNNReal τ)) (W (min u.toNNReal τ)))
      (markedCut τ (markedLxD q μ l r R dr) V W) ∧
    IsPrim (fun u => markedLy (V (min u.toNNReal τ)) (W (min u.toNNReal τ)))
      (markedCut τ (markedLyD q μ l r R dr) V W) ∧
    IsPrim (fun u => markedLz (V (min u.toNNReal τ)) (W (min u.toNNReal τ)))
      (markedCut τ (markedLzD q μ l r R dr) V W) := by
  have hread (t : ℝ≥0) (ht : t ≤ τ) := h.read_densities hq hR hV t ht
  have hread' (t : ℝ≥0) (ht : t ≤ τ) := h'.read_densities hq hR hW t ht
  have hs (v w : MarkedPairState ι) : markedWidthD q μ l r R v w =
      (markedDx q μ l r R dr v+markedDx q μ l r R dr w)/2+
      (markedDy q μ l r R dr v+markedDy q μ l r R dr w)/2 := by
    unfold markedWidthD markedDx markedDy extendedσ
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply isPrim_stopPath_local (F := fun t => markedWidth (V t) (W t))
    · simp only [hs]
      exact (((hread τ le_rfl).1.1.add (hread' τ le_rfl).1.1).div_const 2).add
        (((hread τ le_rfl).1.2.1.add (hread' τ le_rfl).1.2.1).div_const 2)
    · intro t ht
      obtain ⟨⟨ix,iy,-⟩,ex,ey,-⟩ := hread t ht
      obtain ⟨⟨ix',iy',-⟩,ex',ey',-⟩ := hread' t ht
      simp only [hs,markedWidth,pS]
      rw [intervalIntegral.integral_add ((ix.add ix').div_const 2) ((iy.add iy').div_const 2),
        intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_add ix ix',
        intervalIntegral.integral_add iy iy',ex,ex',ey,ey']
      ring
  · apply isPrim_stopPath_local (F := fun t => markedMean (V t) (W t)-Real.sqrt q*B t)
    · exact ((hread τ le_rfl).1.1.add (hread' τ le_rfl).1.1).div_const 2
    · intro t ht
      simp only [markedMean,markedMeanD]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hread t ht).1.1 (hread' t ht).1.1,
        (hread t ht).2.1,(hread' t ht).2.1,hB]
      ring
  · apply isPrim_absStop_local (F := fun t => (V t).1-(W t).1)
    · exact (hread τ le_rfl).1.1.sub (hread' τ le_rfl).1.1
    · intro t ht
      rw [intervalIntegral.integral_sub (hread t ht).1.1 (hread' t ht).1.1,(hread t ht).2.1,(hread' t ht).2.1]
      ring
  · apply isPrim_absStop_local (F := fun t => (V t).2.1-(W t).2.1)
    · exact (hread τ le_rfl).1.2.1.sub (hread' τ le_rfl).1.2.1
    · intro t ht
      rw [intervalIntegral.integral_sub (hread t ht).1.2.1 (hread' t ht).1.2.1,(hread t ht).2.2.1,(hread' t ht).2.2.1]
      ring
  · have hw : IsPrim (fun u => |(V (min u.toNNReal τ)).2.2.1-(W (min u.toNNReal τ)).2.2.1|)
        (markedCut τ (fun v w => sgnDens (v.2.2.1-w.2.2.1) (markedDW q μ l r R dr v-markedDW q μ l r R dr w)) V W) := by
      apply isPrim_absStop_local (F := fun t => (V t).2.2.1-(W t).2.2.1)
      · exact (hread τ le_rfl).1.2.2.sub (hread' τ le_rfl).1.2.2
      · intro t ht
        rw [intervalIntegral.integral_sub (hread t ht).1.2.2 (hread' t ht).1.2.2,
          (hread t ht).2.2.2,(hread' t ht).2.2.2]
        ring
    have hmark (i : ι) : IsPrim (fun u => |(V (min u.toNNReal τ)).2.2.2 i-(W (min u.toNNReal τ)).2.2.2 i|)
        (markedCut τ (fun v w => sgnDens (v.2.2.2 i-w.2.2.2 i) (dr.marks v i-dr.marks w i)) V W) := by
      have hi : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal) i) volume 0 t := fun t =>
        ((continuous_apply i).comp (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal))).intervalIntegrable _ _
      have hi' : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => dr.marks (W u.toNNReal) i) volume 0 t := fun t =>
        ((continuous_apply i).comp (dr.marks_lip.continuous.comp (hW.comp continuous_real_toNNReal))).intervalIntegrable _ _
      apply isPrim_absStop_local (F := fun t => (V t).2.2.2 i-(W t).2.2.2 i)
      · exact (hi τ).sub (hi' τ)
      · intro t ht
        rw [intervalIntegral.integral_sub (hi t) (hi' t),h.read_mark hV i t ht,h'.read_mark hW i t ht]
        ring
    have hall := hw.add (isPrim_finset_sum Finset.univ (fun i _ => hmark i))
    refine hall.congr (fun _ => rfl) (fun u => ?_)
    unfold markedCut markedLzD cutAt posDens
    split_ifs <;> simp

end IGBlueprint.Lib.N21_1Pair
