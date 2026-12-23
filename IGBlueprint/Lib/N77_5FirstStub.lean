import IGBlueprint.Lib.N77_3FinFirst
import IGBlueprint.Lib.N15_4FinStop

/-!
# Node 77.5: the rest of a chord after a stop charges every neighbourhood

`chord_supp`: the chord of a legal word with one mark on each side is close, with positive probability, to every simple
chord of the closed half-plane. `tail_supp`: after a prefix stop, the rest of the chord of the word `(l; r)` is the
image, under a chart of a component of the complement of the cut, of a chord law with that property. This is the Markov
input for a tip of a retained stub.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_5First

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.StrongMarkov

/-- The chord law charges every neighbourhood of every simple chord of the closed half-plane. -/
def FullChords (ν : Measure Curve) : Prop :=
  ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt ν A

theorem supp_one {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) {w : Word} (hw : w.legal) {b : Side → ℝ}
    (h : ∀ s, (w.atSide s).map Prod.snd = [b s]) : Supp q w := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  refine supp_step hk hw fun v hv hv0 hvw => ?_
  have h1 : v.atMostOne := one_of_snd (b := b) fun s => by rw [hvw]; exact h s
  refine supp_rev ⟨hq.1, hq.2⟩ hv h1 (supp_step hk (N7_1K.legal_check hv) fun u hu hu0 huw => ?_)
  refine supp_tot hk hk.2 hu hu0 fun s => ?_
  have h2 := total_check v s.opp
  rw [N9_4Fin.opp_opp', hv0] at h2
  rw [total_list, huw, ← total_list, h2]

/-- **Full support** for a legal word with one mark on each side. -/
theorem chord_supp {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) {w : Word} (hw : w.legal) {b : Side → ℝ}
    (h : ∀ s, (w.atSide s).map Prod.snd = [b s]) : FullChords (chordal q w) := by
  intro A hA hc ε hε
  obtain ⟨a, ha, h1⟩ := push hA hc (half_pos hε)
  have hm : MeasurableSet {B : Curve | A.fd B < ε} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  refine ⟨_, hm, subset_rfl, pos_iff_ne_zero.2 fun h0 => ?_⟩
  refine supp_one hq hw h a ha _ (half_pos hε) (measure_mono_null (fun B hB => ?_) h0)
  have h2 : a.fd B < ε / 2 := hB
  show A.fd B < ε
  have := Lib.fd_triangle A a B
  linarith

theorem reword_snd (a : Stage) (l r : ℝ) (t : ℝ≥0) (s : Side) :
    ((a.reword (.adjacent l r) t).atSide s).map Prod.snd = [s.select l r] := by
  cases s <;> rfl

/-- **The rest of the chord after a prefix stop** is a chord with full support, seen through a chart. -/
theorem tail_supp {q l r : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (hl : -2 < l) (hr : -2 < r)
    {S : PrefixStop} (hS : S.Valid) :
    IGBlueprint.Conditional ((chordal q (.adjacent l r)).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        (IsProbabilityMeasure ν' ∧ FullChords ν') ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  set w : Word := .adjacent l r with hw_def
  have hw : w.legal := N7_1.legal_adj hl hr
  have hq0 : 0 < q := hq.1
  have hsnd : ∀ s, (w.atSide s).map Prod.snd = [s.select l r] := fun s => by cases s <;> rfl
  have hL : -2 < ∑ i, min (w.ρL i) 0 := by
    have : ∑ i, min (w.ρL i) 0 = min l 0 := by
      show ∑ i : Fin 1, min (w.ρL i) 0 = min l 0
      rw [Fin.sum_univ_one]; rfl
    rw [this]; exact lt_min hl (by norm_num)
  have hR : -2 < ∑ i, min (w.ρR i) 0 := by
    have : ∑ i, min (w.ρR i) 0 = min r 0 := by
      show ∑ i : Fin 1, min (w.ρR i) 0 = min r 0
      rw [Fin.sum_univ_one]; rfl
    rw [this]; exact lt_min hr (by norm_num)
  have hgood := ae_goodSt hq0 hw.1 hL hR
  have h0 : IsProbabilityMeasure (chordal q w) ∧ FullChords (chordal q w) :=
    ⟨StageLaw.isProbabilityMeasure_chordal hq0 hw.1, chord_supp hq hw hsnd⟩
  by_cases hc0 : c0 ∈ S.hits
  · exact restart_c0 (R := fun _ _ ν' => IsProbabilityMeasure ν' ∧ FullChords ν') hq0 hw.1 hS hgood hc0 h0
  refine restart_word (R := fun _ _ ν' => IsProbabilityMeasure ν' ∧ FullChords ν')
    hq0 hw.1 hL hR hS ?_ h0
  have hlegal := N15_4Fin.ae_legal_all hq0 hw (hgood.mono fun a ha => ha.2.1)
    (hgood.mono fun a ha => ha.2.2.1)
  filter_upwards [hgood, ae_wordM hq0 hw.1 hL hR, hlegal] with a ha hm hlg hp
  have hpos : 0 < (hitE S a).toNNReal :=
    ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
  rw [← segment_hitE hS ha hp, ← reword_eq_segWord w ha hm hpos]
  exact ⟨StageLaw.isProbabilityMeasure_chordal hq0 (hlg _).1,
    chord_supp hq (hlg _) (reword_snd a l r _)⟩

end IGBlueprint.Lib.N77_5First
