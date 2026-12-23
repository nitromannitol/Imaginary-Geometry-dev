import IGBlueprint.Lib.N14_4FinExPsh
import IGBlueprint.Lib.N14_4DeletionAssembly
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_1Pocket

/-!
# Node 14.4: the pair of the last two paths right of a given path

`H141 k`: node 14.1 at `k`. `fib_of`: right of a left curve `c` there is a law of an ordered pair, whose first marginal is the
law of the last path for the word with right weight raised by two, and which has the two conditional laws of the last two sites.
`inner_aem`: the law of an inner path is measurable in its two neighbours, along a law of ordered triples.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N14_4FinPr
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)
open IGBlueprint.Lib.N14_4FinPr (rd)

variable {k : ℝ} {w : Word} {b c : Curve} {f F G : SphereMap}

/-- Node 14.1 at `k`, in its frozen text. -/
def H141 (k : ℝ) : Prop := ∀ (w : Word), w.legal → ∀ (U : Region) (a b : Sph) (f : SphereMap), StripChart f U a b →
  (∃! μ, BichordIn f k w μ) ∧
  ∀ μ, BichordIn f k w μ → μ.map Prod.fst = chordIn f k (w.more 0 2) ∧ μ.map Prod.snd = chordIn f k (w.more 2 0)

/-- The word with the right weight at the origin raised by two. -/
def up (w : Word) : Word := ⟨w.left, (0, 2) :: w.right⟩

/-- The push of curves by a chart, as a Borel map. -/
def psh (f : SphereMap) : Curve → Curve := mapOnTrace (closure half) f

theorem psh_eq {x : Curve} (hx : halfChord x) : psh f x = x.map f := mapOnTrace_apply hx.2.2

theorem psh_meas (hf : Emb f) : Measurable (psh f) := measurable_mapOnTrace isCompact_K hf.cont

theorem rd_meas (hf : Emb f) : Measurable (rd f) :=
  measurable_mapOnTrace (isCompact_K.image_of_continuousOn hf.cont) (N14_1.continuousOn_inverseOn isCompact_K hf.cont hf.inj)

theorem law_push {r : ℝ} {u : Word} (hk : 0 < k) (hu : u.ordered) (hf : Emb f) (hG : Emb G) (hr : 0 < r)
    (he : EqOn F ((f ∘ G) ∘ N17_2Chart.aff r 0) (closure half)) :
    (chordIn G k (N61_1.wdil r u)).map (psh f) = chordIn F k u := by
  rw [← N17_2Chart.dilation_eq] at he
  have hu' := N61_1.ordered_wdil hr hu
  rw [chordIn, chordIn, N14_1.inChart_dilated_word hk hu hr (hf.comp hG).cont he, inChart,
    AEMeasurable.map_map_of_aemeasurable (psh_meas hf).aemeasurable (N14_1.aemeasurable_map_chordal hk hu' hG.cont)]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk hu'] with x hx
  show psh f (x.map G) = x.map (f ∘ G)
  rw [psh, mapOnTrace_apply (N17_2Comp.trace_map_subset isCompact_K hx hG.cont hG.maps isClosed_closure)]
  exact N17_2Chart.map_map isCompact_K isCompact_K hx hG.cont hG.maps hf.cont

/-- The converse of `ShoreL`. -/
theorem shoreL_push (hk : 0 < k) (h : OrderedPair c b) :
    (shoreLaw k (pw w (rgt c)) (alongRay .left) (rd (rgt c) b) true false).map (psh (rgt c)) = shoreLaw k w c b false false := by
  obtain ⟨hG, r, hr, he⟩ := chart_left h
  exact law_push (u := ⟨[], []⟩) hk nil_ordered (btw_right (lft_of h)).emb hG hr he

/-- The converse of `ShoreR`. -/
theorem shoreR_push (hk : 0 < k) (hw : w.ordered) {a : Curve} (h : OrderedPair c a) (ha : Lft a) :
    (shoreLaw k (pw w (rgt c)) (rd (rgt c) a) (alongRay .right) false true).map (psh (rgt c)) =
      shoreLaw k w a (alongRay .right) false true := by
  obtain ⟨hG, ho, r, hr, he, hwd⟩ := chart_right hw h ha
  have e := law_push hk ho (btw_right (lft_of h)).emb hG hr he
  rw [hwd] at e
  exact e

theorem in_id {v : Word} {ν : Measure (Curve × Curve)} (h : Bichord k v ν) : BichordIn id k v ν := by
  have e : (fun xy : Curve × Curve => (xy.1.map id, xy.2.map id)) = id := funext fun xy =>
    Prod.ext (N1_1.map_id _) (N1_1.map_id _)
  exact ⟨ν, h, by rw [HasLawOn, e]; exact ⟨aemeasurable_id, Measure.map_id⟩⟩

theorem chordIn_id (v : Word) : chordIn id k v = chordal k v := by
  unfold chordIn inChart; simp only [N1_1.map_id, Measure.map_id']

/-- **The pair right of `c`.** -/
theorem fib_of (H : H141 k) (hk : ordinary k) (hw : w.legal) (hc : Lft c) : ∃ P : Measure (Curve × Curve),
    IsProbabilityMeasure P ∧ P.map Prod.fst = shoreLaw k (up w) c (alongRay .right) false true ∧
    (∀ᵐ z ∂P, OrderedPair c z.1 ∧ OrderedPair c z.2 ∧ OrderedPair z.1 z.2) ∧
    Given P Prod.snd Prod.fst (fun y => shoreLaw k w c y false false) ∧
    Given P Prod.fst Prod.snd (fun x => shoreLaw k w x (alongRay .right) false true) := by
  have B := btw_right hc
  have hS := B.emb.strip B.zero
  have hray : bank (rgt c) .right = Side.right.physicalRay := B.right.trans (ray_open_trace .right)
  have hv : (pw w (rgt c)).legal := (legal_right_rechart hw hS hray).1
  obtain ⟨⟨μ, hμ, -⟩, hM⟩ := H _ hv _ _ _ _ hS
  have hm1 := (hM μ hμ).1
  obtain ⟨ν, hν, hlaw⟩ := hμ
  have hν1 := ((H _ hv _ _ _ _ N17_2Close.stripChart_id).2 ν (in_id hν)).1
  rw [chordIn_id] at hν1
  have := hν.1
  have hoff : ∀ᵐ z ∂ν, Rgt z.1 := by
    have hl := N14_1.legal_more' hv (a := 0) (b := 2) le_rfl zero_le_two
    have h1 : ∀ᵐ x ∂ν.map Prod.fst, Disjoint x.realTrace Side.left.ray := by
      rw [hν1]
      refine N14_1.ae_avoid_full_of_threshold hk hl .left fun r hr => ?_
      have : ((pw w (rgt c)).more 0 2).cum .left r = 0 := by
        rw [N14_1.cum_list']
        show (([(0, 0)] : Marks).map _).sum = _
        simp
      rw [this]; exact N9_3Fin.avoid_nonpos hk
    filter_upwards [hν.2.1, ae_of_ae_map measurable_fst.aemeasurable h1] with z hz hz'
    exact ⟨hz.1.1, hz.1.2.2.1, N14_1.disjoint_physical hz'⟩
  have hgood : ∀ᵐ z ∂ν, OrderedPair z.1 z.2 ∧ Rgt z.1 := hν.2.1.and hoff
  set f := rgt c with hf
  have hP := psh_meas B.emb
  have hR := rd_meas B.emb
  have hΦ : Measurable (Prod.map (psh f) (psh f)) := (hP.comp measurable_fst).prodMk (hP.comp measurable_snd)
  have hμe : μ = ν.map (Prod.map (psh f) (psh f)) := by
    rw [← hlaw.2]
    exact Measure.map_congr (hgood.mono fun z hz => Prod.ext (psh_eq hz.1.1.1).symm (psh_eq hz.1.1.2.1).symm)
  have key : ∀ᵐ z ∂ν, OrderedPair c (psh f z.1) ∧ OrderedPair c (psh f z.2) ∧ OrderedPair (psh f z.1) (psh f z.2) ∧
      rd f (psh f z.1) = z.1 ∧ rd f (psh f z.2) = z.2 := hgood.mono fun z hz => by
    have h2 := rgt_of hz.1
    rw [psh_eq hz.2.chord, psh_eq h2.chord]
    exact ⟨push_one hc B hz.2, push_one hc B h2, push_pair B hz.1,
      (push_pull B.emb B.zero hz.2.chord hz.2.simple).2.2.2.2, (push_pull B.emb B.zero h2.chord h2.simple).2.2.2.2⟩
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμe]; exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  · exact hm1.trans (right_pocket_marginal_eq hk.1 hw hS hray)
  · rw [hμe]
    exact AeFactor.ae_map_of_ae hΦ (key.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  · rw [hμe]
    refine N14_1.given_map hΦ measurable_snd measurable_fst ?_
    refine N14_1.given_kernel_congr (given_transform measurable_snd measurable_fst hν.2.2.1 hP hP (key.mono fun z hz => hz.2.2.2.2)) ?_
    refine AeFactor.ae_map_of_ae (hP.comp measurable_snd) (key.mono fun z hz => ?_)
    exact shoreL_push hk.1 hz.2.1
  · rw [hμe]
    refine N14_1.given_map hΦ measurable_fst measurable_snd ?_
    refine N14_1.given_kernel_congr (given_transform measurable_fst measurable_snd hν.2.2.2 hP hP (key.mono fun z hz => hz.2.2.2.1)) ?_
    refine AeFactor.ae_map_of_ae (hP.comp measurable_fst) (key.mono fun z hz => ?_)
    exact shoreR_push hk.1 hw.1 hz.1 (lft_of hz.2.2.1)

end IGBlueprint.Lib.N14_4FinEx
