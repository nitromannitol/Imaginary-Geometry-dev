import IGBlueprint.Lib.N78_MzbCor
import IGBlueprint.Lib.N78_MzbStg
import IGBlueprint.Lib.N78_Myx
import IGBlueprint.Lib.N78_MyzOpn
import IGBlueprint.Lib.N78_MugEx

/-!
# Node 78.1, `HeadWordStep`: the word of the last chamber and the word of the head

`words_agree`: on one witness the two words have the same heights at `t` and `b t`, off finitely many points, for both moving paths, with and without a stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz
open IGBlueprint.Lib.N78_Mxw (goes HeadOK headChart headArg headWord LineOK)
open IGBlueprint.Lib.N78_Myp (Tr Pic)
open IGBlueprint.Lib.N78_Myp.Pic (Z)
open IGBlueprint.Lib.N78_Mxh (Gd)
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters}

/-- Off the outer edge the terminal word has the heights of the word of the chamber. -/
theorem term_heights {I : AnnularCut} {A : Curve} {D : Chamber} {second : Bool} {v : Word} (hv : I.terminalWord p second A D v)
    (hw : (I.word p second A D).ordered) (q : ℝ) {x : ℝ} (h0 : x ≠ 0) (h1 : x ∉ v.breaks) (h2 : x ∉ (I.word p second A D).breaks)
    (h3 : D.chart (realPt x) ∉ I.oneEdge) : v.heights q x = (I.word p second A D).heights q x := by
  obtain ⟨e, he⟩ := ray_of h0
  have hs : e.sign * |x| = x := (N79_1RulWal.ray_abs he).1
  rw [N79_1RulBnk.cum_heights hv.1.1 q he h1, N79_1RulBnk.cum_heights hw q he h2, hv.2.1 e |x| (abs_nonneg x) (by rwa [hs])]

/-- The edge is closed. -/
theorem edge_closed {F B : Curve} (ho : N78_Mxt.Ov F B) (hF : N78_Mxt.Full F) {z : ℂ} (hz : Holds F z) (o : OuterObservation) :
    IsClosed (edgeOf (lensAtSeed F z) o) := by
  obtain ⟨-, -, i, e, -⟩ := N78_Myw.seed_lens ho hF hz
  exact (edge_meas (l := lensAtSeed F z) (O := fun _ => o) (e ▸ N78_Myw.look_cont' ho) measurable_const).1 default

/-- **The two words agree**, on one witness. -/
theorem words_agree {s : ℝ} {j : Bool} {x x' : DirectedPair} (hp : p.good) (hx : orderedLifts (liftA x) (liftB x) x) {I : AnnularCut} {B : DirectedPair}
    (hg : Gd p s j x') (hpr : pr x' j = pr x j) (hst : I.stub = orderedPrefix x'.1 s) (hI : I.marked) (hsep : I.separated) (hsm : I.stubMark)
    (hB : crossProp I x' B) {D₀ : Chamber} (hD : D₀ ∈ I.disks (pr B j) (!j)) (hne : (closure D₀.U ∩ I.oneEdge).Nonempty) {z : ℂ} (hz : Holds (pr x j) z)
    {X : Curve} (hX : (lensAtSeed (pr x j) z).traversal (relativeLift (heldLift (pr x j)) (pr x' (!j))).packedLine = X) (hXs : X.trace ⊆ closure half)
    {S : Stop} {E : Set Sph} (hal : S.alive E X) (hT : TipFits (lensAtSeed (pr x j) z) I.stub S X)
    (hcut : ∀ S' : PrefixStop, S = some S' → ∃ (a : Stage) (T : ℝ≥0), a ∈ StrongMarkov.GoodSt ∧ a ∈ StrongMarkov.wordM (movingWord p j) ∧
      N78_Myq.Cut (movingWord p j) a T ∧ a.segment T = S.head X) (hhX : (S.head X).trace ⊆ X.trace ∨ S = none)
    (hw₁ : (headWord S (movingWord p j) (S.head X)).ordered) {F : SphereMap} {T : Set ℂ} (hF : ChamberFits (lensAtSeed (pr x j) z) I D₀ T E (S.head X).finish F)
    (hpE : pole ∈ E) {V : Set Sph} (hV : V ⊆ half) (hFV : Extended F half V) {φ : ℂ → ℂ} {b : ℝ → ℝ} (Tr₁ : Tr E (headChart S (S.head X)) F φ b) :
    (I.word p (!j) (pr B j) D₀).ordered ∧ ∀ t ∈ Z E F, t ≠ 0 → t ∉ (I.word p (!j) (pr B j) D₀).breaks → b t ∉ (headWord S (movingWord p j) (S.head X)).breaks →
      (I.word p (!j) (pr B j) D₀).heights p.q t = (headWord S (movingWord p j) (S.head X)).heights p.q (b t) ∧
        ((∀ᶠ u : ℝ in 𝓝 t, (localCoord F u).im = 0) → Tendsto (headArg S (S.head X)) (𝓝[H] (b t : ℂ)) (𝓝 0)) := by
  obtain ⟨hcr, -, -, hl1, hl2, -⟩ := hB
  have ho : I.ordered B := hcr.1
  have htip : I.stub.finish ∉ x'.2.trace := hst ▸ hg.off
  have h0 : pt 0 ∈ closure half := N78_2Mark.realPt_mem_closure 0
  have hch : D₀.chart (pt 0) = D₀.enter := (N79_1Rul.chart_strip hD.2.1).1.2.1
  have hlook : look (lensAtSeed (pr x j) z) (S.head X).finish = I.logPoint (value D₀.enter) := by
    rw [← hF.start, hF.same _ h0, hch]
  have hstop : ∀ S' : PrefixStop, S = some S' → I.logPoint (value D₀.enter) = I.stub.finish := by
    rintro S' rfl
    rw [← hlook]; exact hT.2 (Option.some_ne_none _)
  -- without a stop
  have plain : S = none → I.word p (!j) (pr B j) D₀ = movingWord p j → (movingWord p j).ordered → (∃ l r, movingWord p j = Word.adjacent l r) →
      (I.word p (!j) (pr B j) D₀).ordered ∧ ∀ t ∈ Z E F, t ≠ 0 → t ∉ (I.word p (!j) (pr B j) D₀).breaks → b t ∉ (headWord S (movingWord p j) (S.head X)).breaks →
        (I.word p (!j) (pr B j) D₀).heights p.q t = (headWord S (movingWord p j) (S.head X)).heights p.q (b t) ∧
          ((∀ᶠ u : ℝ in 𝓝 t, (localCoord F u).im = 0) → Tendsto (headArg S (S.head X)) (𝓝[H] (b t : ℂ)) (𝓝 0)) := by
    rintro rfl e hmo ⟨l, r, hlr⟩
    refine ⟨e ▸ hmo, fun t ht hne _ _ => ⟨?_, fun _ => ?_⟩⟩
    · obtain ⟨σ, hσ⟩ := ray_of hne
      rw [e]
      show (movingWord p j).heights p.q t = (movingWord p j).heights p.q (b t)
      rw [hlr] at hmo ⊢
      exact adj_heights hmo hσ (tr_ray Tr₁ ht hσ)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using ((arg_none _).2 hu).symm
  have hmo : (movingWord p j).ordered := (N78_Mst.moving_ready p hp j).1
  cases j
  · -- the second path moves
    rcases S with _ | S'
    · exact plain rfl rfl hmo ⟨_, _, rfl⟩
    · refine absurd ?_ htip
      rw [← hstop S' rfl]
      exact enter_read (s := true) (A := B.1) (B := B.2) hI hsep ho hl2 hD hne
  · -- the first path moves
    rcases S with _ | S'
    · have hns : D₀.enter ≠ I.start false := fun h1 => by
        refine htip ?_
        have h2 : look (lensAtSeed x.2 z) (pt 0) ∈ x.2.trace := lens_start (j := true) hx hz
        have h3 : x'.2 = x.2 := hpr
        have h5 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
        have h4 : I.logPoint (value (I.start false)) = I.stub.finish := hI.2.2.2.2.2.1
        have h6 : look (lensAtSeed x.2 z) (Curve.const (pt 0)).finish = I.logPoint (value D₀.enter) := hlook
        rw [h5, h1, h4] at h6
        rw [h3, ← h6]; exact h2
      exact plain rfl ((ite_eq_right (t := p.word) Bool.false_ne_true).trans (ite_eq_right hns)) hmo ⟨_, _, rfl⟩
    · have he := enter_start (B := B.1) hI ho hl2 hD htip (hstop S' rfl)
      obtain ⟨a, T, hG, hm, hc, hseg⟩ := hcut S' rfl
      have hq : x'.2 = x.2 := hpr
      have hz' : Holds x'.2 z := by rw [hq]; exact hz
      have T2 := two_of hg hz' (X := X) (by rw [hq]; exact hX) hXs
      rw [hq] at T2
      have hwI := (N78_Mug.word_ready hp hI (s := false) (A := B.2) (B := B.1) ho hD).1
      refine ⟨hwI, fun t ht hne' hb hb₁ => ?_⟩
      have Tr₂ := Tr₁
      have hw₂ := hw₁
      have hb₂ := hb₁
      have hsub := hhX.resolve_right (Option.some_ne_none _)
      rw [← hseg] at hsub
      simp only [headChart, headWord] at Tr₂ hw₂ hb₂
      rw [← hseg] at Tr₂ hw₂ hb₂
      have key := some_core (q := p.q) hG hm hc S' T2 hsub hI hsm hg.lifts hst ho hl2 hD he hFV hV hF.same hF.edge hpE Tr₂ hw₂ hwI ht hne' hb hb₂
      rw [hseg] at key
      exact key

end IGBlueprint.Lib.N78_Mzb
