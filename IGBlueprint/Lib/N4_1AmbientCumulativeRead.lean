import IGBlueprint.Lib.N6_1Side
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_1AmbientReferenceSumRead
import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N4_1MeanExpansion

/-! Equal side cumulatives determine every weighted read of the
initial marks, even when coincident marks have different multiplicity. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N4_1
open N6_1 N14_1 N2_2Ito N15_1M InteractingSLE.Sec7.Lemma71B InteractingSLE.MartChar.RealFlow

theorem ambient_cumulative_weighted_sums {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (f : ℝ → ℝ) :
    (∑ i,w.ρL i*f (w.xL i))=(∑ i,v.ρL i*f (v.xL i)) ∧
      (∑ i,w.ρR i*f (w.xR i))=(∑ i,v.ρR i*f (v.xR i)) := by
  have helper {l₁ l₂ : Marks} (h₁ : ∀ p∈l₁,0≤p.1) (h₂ : ∀ p∈l₂,0≤p.1)
      (he : ∀ r,ccum l₁ r=ccum l₂ r) (g : ℝ → ℝ) : msum l₁ g=msum l₂ g := by
    exact msum_eq_of_cum (S:=(∅ : Finset Unit)) (α:=fun _ => 0) (β:=fun _ => 0) h₁ h₂
      (by simp) (by simp) (he 0) (fun y _ _ => he y) (by simp)
  have hneg (u : Word) (hu : u.ordered) : ∀ p∈negM u.left,0≤p.1 := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.1 hp
    exact neg_nonneg.2 (left_nonpos hu hm)
  have hL : msum (negM w.left) (fun z => f (-z))=msum (negM v.left) (fun z => f (-z)) :=
    helper (hneg w hw) (hneg v hv) (fun r => by
      rw [ccum_negM,ccum_negM]
      exact h .left r) _
  rw [msum_negM,msum_negM] at hL
  simp only [neg_neg] at hL
  exact ⟨hL,helper (l₁:=w.right) (l₂:=v.right) (fun p hp => right_nonneg hw hp)
    (fun p hp => right_nonneg hv hp) (fun r => h .right r) f⟩

theorem ambient_cumulative_record_innovation {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (q : ℝ) (W : ℝ≥0 → ℝ) (t : ℝ≥0) :
    recordInnovation q w.xL w.ρL w.xR w.ρR W t=recordInnovation q v.xL v.ρL v.xR v.ρR W t := by
  have hL := (ambient_cumulative_weighted_sums hw hv h
    (fun x => (-1/2)*(-rightImg (fun s => -Ito.rpath W s) (-x) t-x))).1
  have hR := (ambient_cumulative_weighted_sums hw hv h
    (fun x => (-1/2)*(rightImg (Ito.rpath W) x t-x))).2
  unfold recordInnovation
  have hl : (∑ i,(-w.ρL i/2)*(-rightImg (fun s => -Ito.rpath W s) (-w.xL i) t-w.xL i))=
      ∑ i,(-v.ρL i/2)*(-rightImg (fun s => -Ito.rpath W s) (-v.xL i) t-v.xL i) := by
    convert hL using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hr : (∑ i,(-w.ρR i/2)*(rightImg (Ito.rpath W) (w.xR i) t-w.xR i))=
      ∑ i,(-v.ρR i/2)*(rightImg (Ito.rpath W) (v.xR i) t-v.xR i) := by
    convert hR using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hl,hr]

theorem ambient_cumulative_reference_sum {Y : Type} [MeasurableSpace Y] {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (h : ∀ s r, w.cum s r=v.cum s r)
    (q : ℝ) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (φ : HTest) (n : ℕ) :
    ambientReferenceSum q w R φ n=ambientReferenceSum q v R φ n := by
  have he : (fun t c => recordInnovation q w.xL w.ρL w.xR w.ρR (R c).2 (min t (R c).1.toNNReal))=
      (fun t c => recordInnovation q v.xL v.ρL v.xR v.ρR (R c).2 (min t (R c).1.toNNReal)) :=
    funext fun t => funext fun c => ambient_cumulative_record_innovation hw hv h q _ _
  unfold ambientReferenceSum
  rw [he]

theorem ambient_cumulative_reference_active_mean {Y : Type} {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (h : ∀ s r, w.cum s r=v.cum s r)
    (q : ℝ) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) :
    ambientReferenceActiveMean q w R d z=ambientReferenceActiveMean q v R d z := by
  let t := (R d).1.toNNReal
  let W := (R d).2
  let F := ambientLiveForward (fun t (_ : Unit) => W t) () z t
  have hL := (ambient_cumulative_weighted_sums hw hv h
    (fun x => arg (F-(min 0 (recordLeft x W t-W t):ℝ))/π)).1
  have hR := (ambient_cumulative_weighted_sums hw hv h
    (fun x => 1-arg (F-(max 0 (recordRight x W t-W t):ℝ))/π)).2
  unfold ambientReferenceActiveMean ambientActiveMean
  change (if 0<F.im then lam q*(1-2*(arg F/π)-
      (∑ i,w.ρL i*(arg (F-(min 0 (recordLeft (w.xL i) W t-W t):ℝ))/π))+
      (∑ i,w.ρR i*(1-arg (F-(max 0 (recordRight (w.xR i) W t-W t):ℝ))/π)))-_ else 0)=_
  rw [hL,hR]

theorem ambient_cumulative_initial_mean {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (q : ℝ) {z : ℂ} (hz : z∈H) :
    w.mean q z=v.mean q z := by
  rw [mean_expansion w q hw hz,mean_expansion v q hv hz]
  rw [(ambient_cumulative_weighted_sums hw hv h (fun x => arg (z-(x:ℂ))/π)).1,
    (ambient_cumulative_weighted_sums hw hv h (fun x => 1-arg (z-(x:ℂ))/π)).2]

end IGBlueprint.Lib.N4_1
