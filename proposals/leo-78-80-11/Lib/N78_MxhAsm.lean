import IGBlueprint.Lib.N78_MxhTxt
import IGBlueprint.Lib.N78_MxhHed
import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 78.1: `ChamberStep` from the three plane steps

`good_sig`: the chart of `famLaw` is good for `exists_psi`. `ready_wrd`, `wrd_marks`: its word. `law_fit`: the law of `famLaw` goes to the law of the chamber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM segChart segWord)

attribute [-instance] IGBlueprint.curveTopology

theorem famLaw_eq (p : PairParameters) (A : Curve) (j : Bool) (S B : Curve) (n : ℕ) :
    famLaw p A j S B n = inChart (sig A j S n B) (chordal p.q (wrd p A j S n B)) := by
  unfold famLaw sig wrd
  split_ifs with h
  · rfl
  · unfold inChart
    have e : (fun c : Curve => c.map id) = id := funext fun c => N1_1.map_id c
    rw [e, Measure.map_id]

theorem good_id : Good id := ⟨continuousOn_id, injOn_id _, fun p _ h h' => h (by rwa [image_id] at h')⟩

theorem swap_marks (p : PairParameters) : p.swap.left = p.right ∧ p.swap.right = p.left := by
  constructor
  · show (p.r - (p.r - p.d)) / lam p.q - 2 = p.d / lam p.q - 2
    ring
  · rfl

theorem swap_good {p : PairParameters} (hp : p.good) : p.swap.good :=
  ⟨hp.1, by show 0 < p.r - p.d; linarith [hp.2.2], by show p.r - p.d < p.r; linarith [hp.2.1]⟩

theorem word_ready {p : PairParameters} (hp : p.good) : p.word.ready := by
  have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  refine N37_3.adjacent_ready ?_ ?_
  · show -2 < (p.r - p.d) / lam p.q - 2
    linarith [div_pos (sub_pos.2 hp.2.2) hl]
  · show -2 < p.d / lam p.q - 2
    linarith [div_pos hp.2.1 hl]

theorem moving_ready {p : PairParameters} (hp : p.good) (j : Bool) : (movingWord p j).ready := by
  cases j
  exacts [word_ready hp, word_ready (swap_good hp)]

/-- **The chart is good.** -/
theorem good_sig {p : PairParameters} {s : ℝ} {j : Bool} {x : DirectedPair} (hg : Gd p s j x) {n : ℕ} (hn : n ∈ lensIdx (pr x j)) :
    Good (sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j))) := by
  unfold sig
  split_ifs with h
  · obtain ⟨rfl, hT⟩ := h
    obtain ⟨y, s', t', χ, a, t, -, -, -, -, -, -, -, -, -, ha, -, hr, -, ht, -, e⟩ := hed hg hn hT
    show Good (segChart (headT x.2 n (orderedPrefix x.1 s) x.1))
    rw [e]
    obtain ⟨U, hU, hc, -, h1⟩ := StrongMarkov.segChart_chord ha ht
    have him : segChart (a.segment t) '' half = U := hc.1.2.2.1.image_eq
    have hUs : U ⊆ half := by
      obtain ⟨z, -, rfl⟩ := hU
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    refine ⟨hc.2, hc.1.2.2.1.injOn, fun q hq hq' => ?_⟩
    rw [him]
    by_cases hp : q = pole
    · rw [hp, h1]; exact fun h => by
        obtain ⟨z, -, e⟩ := hUs h
        exact OnePoint.coe_ne_infty _ e
    · have hd : (⟨a.reword p.swap.word t, segChart (a.segment t)⟩ : ChordData).good := by
        refine ⟨hr t, ?_, ?_⟩
        · show Extended _ half (segChart (a.segment t) '' half); rw [him]; exact hc
        · show segChart (a.segment t) '' half ⊆ half; rw [him]; exact hUs
      have := N11_4Gate.boundary_off hd hq hq' hp
      rw [← him]; exact this
  · exact good_id

/-- The word is ready. -/
theorem ready_wrd {p : PairParameters} (hp : p.good) {s : ℝ} {j : Bool} {x : DirectedPair} (hg : Gd p s j x) {n : ℕ} (hn : n ∈ lensIdx (pr x j)) :
    (wrd p (pr x j) j (orderedPrefix x.1 s) n (pr x (!j))).ready := by
  unfold wrd
  split_ifs with h
  · obtain ⟨rfl, hT⟩ := h
    obtain ⟨y, s', t', χ, a, t, -, -, -, -, -, -, -, -, -, ha, hm, hr, -, ht, -, e⟩ := hed hg hn hT
    show (segWord p.swap.word (headT x.2 n (orderedPrefix x.1 s) x.1)).ready
    rw [e, ← StrongMarkov.reword_eq_segWord p.swap.word ha hm ht]
    exact hr t
  · exact moving_ready hp j

/-- The word of the slit has the weights of the two paths. -/
theorem wrd_marks {p : PairParameters} {s : ℝ} {x : DirectedPair} (hg : Gd p s true x) {n : ℕ} (hn : n ∈ lensIdx x.2)
    (hT : TipIn x.2 n (orderedPrefix x.1 s)) :
    let w := segWord p.swap.word (headT x.2 n (orderedPrefix x.1 s) x.1)
    w = ⟨[(mks w .left, p.right)], [(mks w .right, p.left)]⟩ := by
  obtain ⟨y, s', t', χ, a, t, -, -, -, -, -, -, -, -, -, ha, hm, hr, -, ht, -, e⟩ := hed hg hn hT
  intro w
  have hw : w = a.reword p.swap.word t := by
    show segWord _ (headT _ _ _ _) = _
    rw [e, StrongMarkov.reword_eq_segWord p.swap.word ha hm ht]
  obtain ⟨e1, e2⟩ := swap_marks p
  rw [hw, ← e1, ← e2]
  rfl

/-- **The word of the chamber.** -/
theorem word_fit (hM : MarkStep) {p : PairParameters} (hp : p.good) {s : ℝ} {j : Bool} {m : ℕ} {x : DirectedPair} {I : AnnularCut} {B : DirectedPair}
    {D₀ D : Chamber} {n : ℕ} {c : ℝ} (hg : Gd p s j x) (hC : Cut p s j m x I B D₀) (hD : D ∈ full I (pr B j) (!j)) (hF : Fit s j m x I D n c) :
    I.word p (!j) (pr B j) D = N61_1.wdil c (wrd p (pr x j) j (orderedPrefix x.1 s) n (pr x (!j))) := by
  cases j
  · show p.word = N61_1.wdil c (wrd p x.1 false (orderedPrefix x.1 s) n x.2)
    rw [show wrd p x.1 false (orderedPrefix x.1 s) n x.2 = p.word from ite_eq_right (by simp)]
    exact (ExtWangWuLevel.wdil_adjacent _ _ _).symm
  · have ht := hF.tip rfl
    show I.word p false B.2 D = N61_1.wdil c (wrd p x.2 true (orderedPrefix x.1 s) n x.1)
    by_cases h : D.enter = I.start false
    · have hT := ht.2 h
      have hm := hM p s m x I B D₀ D n c hp hg hC hD hF h
      rw [show wrd p x.2 true (orderedPrefix x.1 s) n x.1 = segWord p.swap.word (headT x.2 n (orderedPrefix x.1 s) x.1) from ite_eq_left ⟨rfl, hT⟩]
      have h1 := N78_Mhg.word_of (p := p) (I := I) (A := B.2) (s := false) (y := mks (segWord p.swap.word (headT x.2 n (orderedPrefix x.1 s) x.1)))
        (F := D.chart ∘ dilation c) hD.1.2.1 hF.pos (fun _ _ => rfl) (fun _ _ σ => hm σ)
      rw [h1]
      congr 1
      unfold N78_Mhg.wd
      rw [ite_eq_right (by simp), ite_eq_left h]
      exact (wrd_marks hg hF.mid.1 hT).symm
    · have hT : ¬ TipIn x.2 n (orderedPrefix x.1 s) := fun hT => h (ht.1 hT)
      rw [show wrd p x.2 true (orderedPrefix x.1 s) n x.1 = p.swap.word from ite_eq_right fun h => hT h.2]
      unfold AnnularCut.word
      simp only [Bool.false_eq_true, ite_false, h]
      exact (ExtWangWuLevel.wdil_adjacent _ _ _).symm

/-- **`ChamberStep` from the three plane steps**, for one law with almost surely good pairs. -/
theorem chamber_of (hF : FitStep) (hM : MarkStep) (hE : PieceStep) (hG : ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
    ∀ u : ℝ, SingleTips P u → ∀ (j : Bool) (k : ℕ), ∀ᵐ x ∂P, Gd p (u - (k : ℝ)) j x) : ChamberStep := by
  intro p P hp hP u hu j k m
  refine ⟨{x | Gd p (u - (k : ℝ)) j x}, hG p P hp hP u hu j k, fun x hx I B h1 h2 h3 h4 h5 h6 h7 h8 D₀ h9 h10 h11 => ?_⟩
  have C : Cut p (u - (k : ℝ)) j m x I B D₀ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨n, hn, hf⟩ := hF p _ j m x I B D₀ hp hx C
  refine ⟨n, hn, fun D => (hf D).choose_spec.mid, fun D => ?_⟩
  obtain ⟨c, F⟩ := hf D
  have hl : n D ∈ lensIdx (pr x j) := F.mid.1
  have hσ := good_sig hx hl
  have hw := ready_wrd hp hx hl
  have hq : flowing p.q := hp.1
  have hc : ContinuousOn (D.1.chart ∘ dilation c) (closure half) := by
    refine (N79_1Rul.chart_cont D.2.1.2.1).comp (N61_1.continuous_dilation F.pos.ne').continuousOn fun z hz =>
      N6_5.dilation_mapsTo_closure_half F.pos hz
  obtain ⟨ψ, h13, h14⟩ := exists_psi hσ hc
  refine ⟨ψ, h13, ?_, fun y hy hk B' hB hB' => ?_⟩
  · rw [famLaw_eq, law_psi hσ hq hw h13 h14, word_fit hM hp hx C D.2 F, N78_Mhg.law_dil hq.1 hw.1 D.2.1.2.1 F.pos fun _ _ => rfl]
  · obtain ⟨k1, k2⟩ := Prod.ext_iff.1 hk
    obtain ⟨k2, -⟩ := Prod.ext_iff.1 k2
    obtain ⟨e, he, e1, e2⟩ := hE p _ j m x y I B B' D₀ D.1 (n D) c hp hx C D.2 F hy k1 k2 hB hB'
    rw [e2, e1, h14 e he]

end IGBlueprint.Lib.N78_Mxh
