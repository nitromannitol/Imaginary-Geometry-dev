import IGBlueprint.Lib.N35_2ProjectionInverse
import IGBlueprint.Lib.N21_1PairRecordCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad

def fusedCutWord (a : CircleWord) (w : ℝ) : CircleWord :=
  ⟨w,List.ofFn fun i : a.Idx => (w-a.offset i,a.ρ i,a.turns i)⟩

theorem measurable_fusedCutWord (a : CircleWord) : Measurable (fusedCutWord a) := by
  apply measurable_comap_iff.2
  refine measurable_id.prodMk ?_
  apply measurable_comap_iff.2
  apply Measurable.of_eval
  intro n
  change Measurable (fun w => (List.ofFn fun i : a.Idx => (w-a.offset i,a.ρ i,a.turns i))[n]?)
  by_cases hn : n < a.data.length
  · simp only [List.getElem?_ofFn,hn,dif_pos]
    exact IGBlueprint.Lib.RMk.measurable_some' ((measurable_id.sub_const (a.offset ⟨n,hn⟩)).prodMk (measurable_const (a := (a.ρ ⟨n,hn⟩,a.turns ⟨n,hn⟩))))
  · simp only [List.getElem?_ofFn,hn,dif_neg]
    exact measurable_const

theorem fused_cut_word_eq {a : CircleWord} {r : Radial} {t : ℝ≥0}
    (h : ∀ i : a.Idx, r.gap a i t=0) :
    r.atCut a t=fusedCutWord a (r.W t) := by
  have he (i : a.Idx) : r.V i.val t = r.W t-a.offset i := by
    have h' := h i
    unfold Radial.gap at h'
    linarith
  simp only [Radial.atCut,fusedCutWord,he]

/-- An artificial continuous path realizes every prescribed fused cut
word at time zero. This permits a single measurable event of record
shapes to be used for conditional law transport. -/
def fusedCutPath (a : CircleWord) (w : ℝ) : Radial :=
  ⟨fun _ => w,fun i _ => if h : i < a.data.length then w-a.offset ⟨i,h⟩ else 0,⊤⟩

theorem fusedCutPath_word (a : CircleWord) (w : ℝ) :
    (fusedCutPath a w).atCut a 0 = fusedCutWord a w := by
  simp [fusedCutPath,Radial.atCut,fusedCutWord]

theorem fusedCutPath_gap (a : CircleWord) (w : ℝ) (i : a.Idx) :
    (fusedCutPath a w).gap a i 0 = 0 := by
  simp [fusedCutPath,Radial.gap]
  
theorem fusedWord_legal {a : CircleWord} (hc : -2 < a.total) : (fusedWord a).legal := by
  apply zero_gap_legal
  · intro i
    unfold CircleWord.gap
    rw [one_v,one_offset]
    simp [CircleWord.one]
  · unfold CircleWord.total
    simp only [one_ρ]
    change -2 < ∑ _ : Fin 1, a.total
    simpa using hc

end IGBlueprint.Lib.N35_2
