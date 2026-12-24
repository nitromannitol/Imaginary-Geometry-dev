import IGBlueprint.Lib.N79_1DmaOrd
import IGBlueprint.Lib.N79_1DmaSta
import IGBlueprint.Lib.N79_1DmaClk
import IGBlueprint.Lib.N79_1DkxTch

/-!
# Node 79.1, `ContactNext`: a contact of a line with the inner edge

`edge_again`: a line which runs along an edge line and comes to the inner edge, after a time off it, at a point which is no mark of the word of the edge line is on the edge again
at once (`again`, for the stage behind the edge line). `further`: a later contact on the same side of the start is further from it (`order_up`, `order_down`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dma

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1Dlm (EdgeStage eW toStrip toStrip_inj toStrip_real edge_stage)
open IGBlueprint.Lib.N79_1RulOrd (Graph Tail start_value)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Dkx (prefix_run ext_run lines_level AtLevel)

variable {p : PairParameters} {I : AnnularCut}

/-- **Along one edge line.** -/
theorem edge_again {S : Set Sample} (hS : ∀ q ∈ S, ∀ s, q.1.cum s 0 < avoid p.q → Early q.2.1) {j : Bool} {c ε x : ℝ} {h : Fld I.window} {X : Stage} {g : HField}
    (hst : EdgeStage p I j c ε x S h X g) (hL : (I.edgeLine p j c ε x h).Simple) {A : Curve} (hA : A.Simple) {a b s y : ℝ} (ha : 0 ≤ a) (has : a < s)
    (hsb : s < b) (hb : b ≤ 1) (hsub : (A.part a b).subarc (I.edgeLine p j c ε x h)) (hy : A.run s = pt ((y : ℂ) * Complex.I)) (hm : x - y ∉ (eW p I j c ε x).marks)
    (hoff : ∃ d > (0:ℝ), ∀ t ∈ Ioo (s - d) s, A.run t ∉ I.base) :
    ∀ e > (0:ℝ), ∃ t ∈ Ioo s (s + e), t < b ∧ ∃ y' : ℝ, A.run t = pt ((y' : ℂ) * Complex.I) := by
  intro e he
  obtain ⟨d, hd, hoff⟩ := hoff
  have hab := has.trans hsb
  obtain ⟨p₀, q₀, hp0, hpq, hq1, -, γ, γa, γb, γc, γm, -, γr, -⟩ := N79_1Nest.piece_change hA hL ha hab hb hsub
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ms : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  -- a time after `s`
  have h1 : s < min b (s + e) := lt_min hsb (by linarith)
  obtain ⟨s₂, h2, h3⟩ := exists_between h1
  have ms₂ : s₂ ∈ Icc a b := ⟨(has.trans h2).le, (h3.trans_le (min_le_left _ _)).le⟩
  have hs₂b : s₂ < b := h3.trans_le (min_le_left _ _)
  have hσ : γ s < γ s₂ := γm ms ms₂ h2
  have hσ0 : 0 < γ s := hp0.trans_lt (γa ▸ γm ma ms has)
  have hσ1 : γ s₂ < 1 := (γb ▸ γm ms₂ mb hs₂b).trans_le hq1
  obtain ⟨t₁, ht₁, m, mc, mm, m0, m1, mr⟩ := stage_clock hst hL (x₁ := γ s₂) ⟨hσ0.trans hσ, hσ1⟩
  have hG := hst.good
  have i0 : (0:ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.1.le⟩
  have i1 : t₁ ∈ Icc 0 t₁ := ⟨ht₁.1.le, le_rfl⟩
  have inv : ∀ v ∈ Icc 0 (γ s₂), ∃ r ∈ Icc 0 t₁, m r = v := fun v hv => intermediate_value_Icc ht₁.1.le mc (by rw [m0, m1]; exact hv)
  -- the path is on the line exactly where the edge line is on the edge
  have real : ∀ r ∈ Icc 0 t₁, ∀ v : ℝ, (I.edgeLine p j c ε x h).run (m r) = pt ((v : ℂ) * Complex.I) ↔ X.path.run r = realPt (x - v) := fun r hr v => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hG.finite r ⟨hr.1, hr.2.trans_lt ht₁.2⟩)
    have hz' : X.path.run r = pt z := hz.symm
    have h4 : toStrip x ((x - v : ℝ) : ℂ) = (v : ℂ) * Complex.I := by rw [toStrip_real]; push_cast; ring
    rw [(mr r hr).1, hz', ← h4]
    exact ⟨fun h => congrArg pt (toStrip_inj x (OnePoint.coe_injective h)), fun h => by rw [show z = ((x - v : ℝ) : ℂ) from OnePoint.coe_injective h]; rfl⟩
  obtain ⟨tc, itc, etc⟩ := inv (γ s) ⟨hσ0.le, hσ.le⟩
  have tc0 : 0 < tc := lt_of_le_of_ne itc.1 fun h => hσ0.ne (by rw [← etc, ← h, m0])
  have tc1 : tc < t₁ := lt_of_le_of_ne itc.2 fun h => hσ.ne (by rw [← etc, h, m1])
  have hx : X.path.run tc = realPt (x - y) := (real tc itc y).1 (by rw [etc, γr s ms, hy])
  -- before the contact
  set l := max a (s - d) with hl
  have hls : l < s := max_lt has (by linarith)
  have ml : l ∈ Icc a b := ⟨le_max_left _ _, (hls.trans hsb).le⟩
  have hγl : γ l < γ s := γm ml ms hls
  have hγl0 : 0 ≤ γ l := hp0.trans (γa ▸ γm.monotoneOn ma ml (le_max_left _ _))
  obtain ⟨tl, itl, etl⟩ := inv (γ l) ⟨hγl0, (hγl.trans hσ).le⟩
  have htl : tl < tc := (mm.lt_iff_lt itl itc).1 (by rw [etl, etc]; exact hγl)
  have before : ∀ r ∈ Ioo (tc - (tc - tl)) tc, ∀ v : ℝ, X.path.run r ≠ realPt v := fun r hr v e1 => by
    have hr1 : tl < r := by have := hr.1; linarith
    have ir : r ∈ Icc 0 t₁ := ⟨itl.1.trans hr1.le, hr.2.le.trans itc.2⟩
    have h4 : γ l < m r := etl ▸ mm itl ir hr1
    have h5 : m r < γ s := etc ▸ mm ir itc hr.2
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc hls.le (γc.mono (Icc_subset_Icc ml.1 ms.2)) (show m r ∈ Icc (γ l) (γ s) from ⟨h4.le, h5.le⟩)
    have it : t ∈ Icc a b := ⟨ml.1.trans ht.1, ht.2.trans ms.2⟩
    have h6 : l < t := lt_of_le_of_ne ht.1 fun h => h4.ne (by rw [← et, h])
    have h7 : t < s := lt_of_le_of_ne ht.2 fun h => h5.ne (by rw [← et, h])
    refine hoff t ⟨(le_max_right _ _).trans_lt h6, h7⟩ ?_
    have h8 := (real r ir (x - v)).2 (by rw [sub_sub_cancel]; exact e1)
    rw [← γr t it, et, h8]
    exact ⟨_, by simp, rfl⟩
  obtain ⟨r, hr, -, v, hv⟩ := again hS hG ⟨tc0, tc1.trans ht₁.2⟩ hx hm ⟨tc - tl, by linarith, before⟩ (t₁ - tc) (by linarith)
  have hr2 : r < t₁ := by have := hr.2; linarith
  have ir : r ∈ Icc 0 t₁ := ⟨(tc0.trans hr.1).le, hr2.le⟩
  have h4 : γ s < m r := etc ▸ mm itc ir hr.1
  have h5 : m r < γ s₂ := m1 ▸ mm ir i1 hr2
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc h2.le (γc.mono (Icc_subset_Icc ms.1 ms₂.2)) (show m r ∈ Icc (γ s) (γ s₂) from ⟨h4.le, h5.le⟩)
  have it : t ∈ Icc a b := ⟨ms.1.trans ht.1, ht.2.trans ms₂.2⟩
  have h6 : s < t := lt_of_le_of_ne ht.1 fun h => h4.ne (by rw [← et, h])
  have h7 : s₂ < s + e := h3.trans_le (min_le_right _ _)
  refine ⟨t, ⟨h6, ht.2.trans_lt h7⟩, ht.2.trans_lt hs₂b, x - v, ?_⟩
  rw [← γr t it, et]
  exact (real r ir (x - v)).2 (by rw [sub_sub_cancel]; exact hv)

theorem graph_tail {M : ℝ} {B : Curve} {W : ℂ} (G : Graph M B W) : Tail (ext B) W :=
  ⟨by rw [← G.start]; exact G.good.start_re, fun t ht => by rw [Graph.ext_neg t ht, G.start], fun _ ht => G.re_nonneg ht⟩

/-- **A later contact is further from the start.** -/
theorem further {M d : ℝ} {B : Curve} (G : Graph M B ((d : ℂ) * Complex.I)) {s t y y' : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (h1 : B.run s = pt ((y : ℂ) * Complex.I)) (h2 : B.run t = pt ((y' : ℂ) * Complex.I)) : (d < y → d < y' → y < y') ∧ (y < d → y' < d → y' < y) := by
  have e1 := (ext_run G ⟨hs, hst.le.trans ht⟩).1 h1
  have e2 := (ext_run G ⟨hs.trans hst.le, ht⟩).1 h2
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := order_up G.proper (graph_tail G) hs (by rw [e1]; simp) (by rw [e1]; simpa using a) hst (by rw [e2]; simp) (by rw [e2]; simpa using b)
    simpa [e1, e2] using this
  · have := order_down G.proper (graph_tail G) hs (by rw [e1]; simp) (by rw [e1]; simpa using a) hst (by rw [e2]; simp) (by rw [e2]; simpa using b)
    simpa [e1, e2] using this

/-- **Near a contact off the height `d` the contacts are on the same side of `d`.** -/
theorem near_side {A : Curve} {s y d : ℝ} (hy : A.run s = pt ((y : ℂ) * Complex.I)) (hd : y ≠ d) :
    ∃ η > 0, ∀ t, |t - s| < η → ∀ v : ℝ, A.run t = pt ((v : ℂ) * Complex.I) → |v - y| < |y - d| := by
  have hpos : 0 < |y - d| := abs_pos.2 (sub_ne_zero.2 hd)
  have hO : IsOpen (pt '' {z : ℂ | |z.im - y| < |y - d|}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hmem : A.run s ∈ pt '' {z : ℂ | |z.im - y| < |y - d|} := by
    rw [hy]; exact ⟨(y : ℂ) * Complex.I, by simpa using hpos, rfl⟩
  obtain ⟨η, h1, h2⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run A)) s hmem
  refine ⟨η, h1, fun t ht v e1 => ?_⟩
  obtain ⟨z, hz, e2⟩ := h2 (show t ∈ Metric.ball s η by rwa [Metric.mem_ball, Real.dist_eq])
  have e3 : z = (v : ℂ) * Complex.I := OnePoint.coe_injective (e2.trans e1)
  rw [e3] at hz; simpa using hz

/-- The heights of the marks of all edge lines from rational heights. -/
def bad (p : PairParameters) (I : AnnularCut) : Set ℝ := ⋃ i : ℚ × ℚ × ℚ, {y | (i.2.2 : ℝ) - y ∈ (eW p I false i.1 i.2.1 i.2.2).marks}

theorem bad_countable (p : PairParameters) (I : AnnularCut) : (bad p I).Countable := by
  refine countable_iUnion fun i => ?_
  refine ((N7_1H.finite_marks (eW p I false i.1 i.2.1 i.2.2)).countable.image fun z => (i.2.2 : ℝ) - z).mono ?_
  intro y hy
  exact ⟨(i.2.2 : ℝ) - y, hy, sub_sub_cancel _ _⟩

end IGBlueprint.Lib.N79_1Dma
