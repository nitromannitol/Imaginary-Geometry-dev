import MoT.S08JB
import MoT.S08FJ
import MoT.S08IB
import MoT.S08ID

/-!
# Piece 8i, part I: the reverse block of one chord

`Blok a T q`: the path `q` is the reverse block of the good chord `a`, which ends at the contact time `T`. No probability here.
* `gG`, `gJ`: the Borel functions of piece 8f; `posP`: the coordinate of the cut in one chart of the component of the gap;
* `Blok.gap_at`: an open time lies in one excursion; `Blok.phys`: the current chart, mapped to the time zero, is the physical chart;
* `Blok.free_at`, `Blok.move_chart`, `Blok.displacement`, `Blok.cut_at_gap`, `Blok.apart_at`: the clauses of `Run.Geom` for one chord.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal Classical

namespace MoT.S08I
open Anc6 Anc8 Sk08

/-- The Borel functions of piece 8f for the chord: the chart and the displacement of the cut, read from the driver ahead. -/
def gG : C(ℝ≥0, ℝ × ℝ) × ℂ → ℂ := S08F.chart_chord.choose
def gJ : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → ℝ := S08F.chart_chord.choose_spec.choose
theorem measurable_gG : Measurable gG := S08F.chart_chord.choose_spec.choose_spec.1
theorem measurable_gJ : Measurable gJ := S08F.chart_chord.choose_spec.choose_spec.2.1

/-- The separation read from a marked path. -/
def sepP (q : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) : ℝ := (q t).2 - (q t).1

/-- The initial zero `0` and the block ends `T, T + 1, …`. -/
def stopP (T : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | j + 1 => T + j

/-- The coordinate of the arc in one strip chart of the component of the gap. -/
def cutX {a : Stage} {T : ℝ≥0} (g : ArcGap a T) : ℝ → ℝ := if h : ∃ x F y, ArcChart g F x y then h.choose else 0

/-- The position of the cut at the reverse time `t`. -/
def posP (a : Stage) (T t : ℝ≥0) : ℝ := if h : ∃ g : ArcGap a T, T - t ∈ Ioo g.1.1 g.1.2 then cutX h.choose (T - t : ℝ≥0) else 0

/-- The path `q` is the reverse block of the good chord `a` up to the contact time `T`. -/
structure Blok (a : Stage) (T : ℝ≥0) (q : C(ℝ≥0, ℝ × ℝ)) : Prop where
  good : Good a
  last : T ∈ zeros a
  path : ∀ s, q s = (chordTip a T s, chordForce a T s)

theorem gap_unique {F : Set ℝ≥0} {a b a' b' v : ℝ≥0} (h : Lev.IsGap F a b) (h' : Lev.IsGap F a' b') (hv : v ∈ Ioo a b) (hv' : v ∈ Ioo a' b') :
    a = a' ∧ b = b' := by
  have key : ∀ {a b a' b' : ℝ≥0}, Lev.IsGap F a b → Lev.IsGap F a' b' → v ∈ Ioo a b → v ∈ Ioo a' b' → a' ≤ a ∧ b ≤ b' := fun {a b a' b'} h h' hv hv' =>
    ⟨not_lt.1 fun h1 => h.empty a' ⟨h1, hv'.1.trans hv.2⟩ h'.left, not_lt.1 fun h1 => h.empty b' ⟨hv.1.trans hv'.2, h1⟩ h'.right⟩
  exact ⟨le_antisymm (key h' h hv' hv).1 (key h h' hv hv').1, le_antisymm (key h h' hv hv').2 (key h' h hv' hv).2⟩

theorem gap_zero {a : Stage} {T t : ℝ≥0} : chordGap a T t = 0 ↔ T - t ∈ zeros a := sub_eq_zero

theorem cutX_spec {a : Stage} {T : ℝ≥0} (h : S08A.Chord a) (g : ArcGap a T) : ∃ F y, ArcChart g F (cutX g) y := by
  obtain ⟨F, x, y, hc⟩ := S08B.exists_arcChart h g
  have h1 : ∃ x F y, ArcChart g F x y := ⟨x, F, y, hc⟩
  rw [cutX, dite_eq_left h1]
  exact h1.choose_spec

theorem posP_eq {a : Stage} {T t : ℝ≥0} (g : ArcGap a T) (hg : T - t ∈ Ioo g.1.1 g.1.2) : posP a T t = cutX g (T - t : ℝ≥0) := by
  have h1 : ∃ g : ArcGap a T, T - t ∈ Ioo g.1.1 g.1.2 := ⟨g, hg⟩
  rw [posP, dite_eq_left h1]
  have h2 := gap_unique h1.choose.2.1 g.2.1 h1.choose_spec hg
  rw [show h1.choose = g from Subtype.ext (Prod.ext h2.1 h2.2)]

/-- The inside of an excursion is swallowed when it closes. -/
theorem inside_hull {a : Stage} {T : ℝ≥0} (h : S08A.Chord a) (g : ArcGap a T) {v : ℝ≥0} (hv : g.1.2 ≤ v) : g.inside ⊆ fwdHull a.realDriver v := by
  intro z hz
  set g' : ArcGap a v := ⟨g.1, g.2.1, hv⟩ with hg'
  have hz' : z ∈ g'.inside := hz
  obtain ⟨w, hw, he⟩ := S08A.isComp_inside h g'
  have h1 : z ∈ connectedComponentIn (H \ a.track v) w := he ▸ hz'
  have h2 : connectedComponentIn (H \ a.track v) z = g'.inside := by rw [he, connectedComponentIn_eq h1]
  have h3 := (connectedComponentIn_subset _ _ h1).1
  rw [S08B.hull_eq h]
  refine ⟨h3, Or.inr ?_⟩
  rw [(S08A.isCompact_track h).isClosed.closure_eq]
  have h4 := S08A.bounded_inside h g'
  rw [← h2] at h4
  exact h4

namespace Blok

variable {a : Stage} {T : ℝ≥0} {q : C(ℝ≥0, ℝ × ℝ)} (b : Blok a T q)
include b

theorem sep_eq (t : ℝ≥0) : sepP q t = chordGap a T t := by rw [sepP, b.path]; exact chordGap_eq a T t

theorem sep_zero {t : ℝ≥0} : sepP q t = 0 ↔ T - t ∈ zeros a := by rw [b.sep_eq]; exact gap_zero

theorem sep_nonneg (t : ℝ≥0) : 0 ≤ sepP q t := by
  rw [b.sep_eq]; exact sub_nonneg.2 (b.good.gap_nonneg _)

theorem sep_stop (j : ℕ) : sepP q (stopP T j) = 0 := by
  rw [b.sep_zero]
  cases j with
  | zero => simpa [stopP] using b.last
  | succ j => rw [stopP, tsub_eq_zero_of_le le_self_add]; exact b.good.zero_mem

theorem lt_end {t : ℝ≥0} (h : 0 < sepP q t) : t < T := by
  by_contra! h1
  rw [b.sep_eq, b.good.gap_after h1] at h
  exact lt_irrefl _ h

/-- Between two open times without contact there is one excursion. -/
theorem gap_at {s t : ℝ≥0} (hst : s ≤ t) (h : ∀ r ∈ Icc s t, 0 < sepP q r) :
    ∃ g : ArcGap a T, T - s ∈ Ioo g.1.1 g.1.2 ∧ T - t ∈ Ioo g.1.1 g.1.2 := by
  have hcl : IsClosed (zeros a) := isClosed_eq (b.good.cts.2 _ _) b.good.cts.1
  have hsT := b.lt_end (h s ⟨le_rfl, hst⟩)
  have htT := b.lt_end (h t ⟨hst, le_rfl⟩)
  set v := T - t with hv
  have hvn : v ∉ zeros a := fun h1 => (h t ⟨hst, le_rfl⟩).ne' (b.sep_zero.2 h1)
  have hB : (zeros a ∩ Ici v).Nonempty := ⟨T, b.last, show T - t ≤ T from tsub_le_self⟩
  have hA : (zeros a ∩ Iic v).Nonempty := ⟨0, b.good.zero_mem, show (0 : ℝ≥0) ≤ T - t from zero_le⟩
  have hbd : BddAbove (zeros a ∩ Iic v) := ⟨v, fun _ h => h.2⟩
  have h1 : sInf (zeros a ∩ Ici v) ∈ zeros a ∩ Ici v := (hcl.inter isClosed_Ici).csInf_mem hB (OrderBot.bddBelow _)
  have h2 : sSup (zeros a ∩ Iic v) ∈ zeros a ∩ Iic v := (hcl.inter isClosed_Iic).csSup_mem hA hbd
  have h3 : sSup (zeros a ∩ Iic v) < v := lt_of_le_of_ne h2.2 fun e => hvn (e ▸ h2.1)
  have h4 : v < sInf (zeros a ∩ Ici v) := lt_of_le_of_ne h1.2 fun e => hvn (e ▸ h1.1)
  have h5 : Lev.IsGap (zeros a) (sSup (zeros a ∩ Iic v)) (sInf (zeros a ∩ Ici v)) := by
    refine ⟨h3.trans h4, h2.1, h1.1, fun r hr hrz => ?_⟩
    rcases le_total r v with h | h
    · exact absurd (le_csSup hbd (show r ∈ zeros a ∩ Iic v from ⟨hrz, h⟩)) (not_le.2 hr.1)
    · exact absurd (csInf_le (OrderBot.bddBelow (zeros a ∩ Ici v)) (show r ∈ zeros a ∩ Ici v from ⟨hrz, h⟩)) (not_le.2 hr.2)
  refine ⟨⟨(_, _), h5, csInf_le (OrderBot.bddBelow (zeros a ∩ Ici v)) (show T ∈ zeros a ∩ Ici v from ⟨b.last, show T - t ≤ T from tsub_le_self⟩)⟩, ⟨?_, ?_⟩, h3, h4⟩
  · exact h3.trans_le (tsub_le_tsub_left hst T)
  · by_contra! h6
    have h7 : sInf (zeros a ∩ Ici v) ≤ T := h6.trans tsub_le_self
    refine (h (T - sInf (zeros a ∩ Ici v)) ⟨?_, ?_⟩).ne' (b.sep_zero.2 (by rw [tsub_tsub_cancel_of_le h7]; exact h1.1))
    · exact le_tsub_of_add_le_left (by rw [← tsub_add_cancel_of_le hsT.le]; exact add_le_add_left h6 s)
    · exact tsub_le_iff_left.2 (by rw [← tsub_add_cancel_of_le htT.le]; exact add_le_add_left h1.2 t)

/-- The marked path ahead of the reverse time `t` is the driver after the forward time `T - t`. -/
theorem look {t r : ℝ≥0} (ht : t ≤ T) (hr : r ≤ t) : lk q t r = aheadH a (T - t) r := by
  have e : T - (t - r) = T - t + r := by
    rw [tsub_eq_iff_eq_add_of_le (tsub_le_self.trans ht), add_assoc, add_tsub_cancel_of_le hr, tsub_add_cancel_of_le ht]
  rw [lk_apply, b.path, b.path]
  simp only [chordTip, chordForce, aheadH, e, sub_sub_sub_cancel_right]

/-- The transition to the end of the block is the physical chart. -/
theorem tr_end (t : ℝ≥0) : EqOn (tr q t T) (fwdMapInv a.realDriver ((T - t : ℝ≥0) : ℝ)) H := by
  intro z hz
  refine (InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc (S08B.cW b.good.ch) (continuous_bk' _ _) (S08B.W0 b.good.ch) (bk_zero' _ _) (NNReal.coe_nonneg _)
    (fun r hr => ?_) hz).symm
  show a.W r.toNNReal = bk q T r.toNNReal
  have h1 : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans tsub_le_self
  unfold bk
  rw [b.path, b.path]
  simp only [chordTip, tsub_self, tsub_tsub_cancel_of_le h1, b.good.W_zero]
  ring

theorem cut {t : ℝ≥0} {g : ArcGap a T} {F : ℂ → ℂ} {x y : ℝ → ℝ} (hc : ArcChart g F x y) (hg : T - t ∈ Ioo g.1.1 g.1.2) :
    S08B.Cut a g F x y (T - t) := ⟨b.good.ch, hc, hg⟩

omit b in
theorem le_end {t : ℝ≥0} {g : ArcGap a T} (hg : T - t ∈ Ioo g.1.1 g.1.2) : t ≤ T := by
  by_contra! h
  have := hg.1
  rw [tsub_eq_zero_of_le h.le] at this
  exact absurd this not_lt_bot

/-- Piece 8f at the reverse time `t`. -/
theorem read {t : ℝ≥0} {g : ArcGap a T} {F : ℂ → ℂ} {x y : ℝ → ℝ} (hc : ArcChart g F x y) (hg : T - t ∈ Ioo g.1.1 g.1.2) :
    (∀ z ∈ S, strip a F x (T - t) z = gG (lk q t, z)) ∧
      ∀ r : ℝ≥0, T - t + r < g.1.2 → x (T - t : ℝ≥0) - x ((T - t + r : ℝ≥0) : ℝ) = gJ (lk q t, r) := by
  have ht := le_end hg
  exact S08F.chart_chord.choose_spec.choose_spec.2.2 (b.cut hc hg) (lk q t) fun s hs => b.look ht (by
    have h1 : T - t + s ≤ T - t + t := by rw [tsub_add_cancel_of_le ht]; exact hs.trans g.2.2
    exact le_of_add_le_add_left h1)

/-- **The current chart is the physical chart.** -/
theorem phys {t : ℝ≥0} {g : ArcGap a T} {F : ℂ → ℂ} {x y : ℝ → ℝ} (hc : ArcChart g F x y) (hg : T - t ∈ Ioo g.1.1 g.1.2) {z : ℂ} (hz : z ∈ S) :
    gG (lk q t, z) ∈ H ∧ tr q t T (gG (lk q t, z)) = F (z + x (T - t : ℝ≥0)) := by
  have h1 := S08B.inside_out b.good.ch g hg.2 ((S08B.chart_bij b.good.ch g hc).mapsTo (S08B.add_mem_S (x (T - t : ℝ≥0)) hz))
  have h2 : gG (lk q t, z) = a.centered (T - t) (F (z + x (T - t : ℝ≥0))) := ((b.read hc hg).1 z hz).symm
  have h3 := S08B.centered_mem b.good.ch h1
  rw [h2]
  refine ⟨h3, ?_⟩
  rw [b.tr_end t h3]
  exact QuantumZipper.RS.fwdMapInv_fwdMap (S08B.cW b.good.ch) (S08B.W0 b.good.ch) (NNReal.coe_nonneg _) h1

theorem free_at {t : ℝ≥0} (h : 0 < sepP q t) : FreeEnd .half (fun z => gG (lk q t, z)) 0 (sepP q t : ℝ) := by
  obtain ⟨g, -, hg⟩ := b.gap_at le_rfl (s := t) (t := t) fun r hr => by rwa [le_antisymm hr.2 hr.1]
  obtain ⟨F, x, y, hc⟩ := S08B.exists_arcChart b.good.ch g
  rw [b.sep_eq]
  exact S08J.freeEnd_congr (fun z hz => ((b.read hc hg).1 z hz).symm) (b.cut hc hg).free_end

theorem move_chart {s t : ℝ≥0} (hst : s ≤ t) (h : ∀ r ∈ Icc s t, 0 < sepP q r) {z : ℂ} (hz : z ∈ S) :
    gG (lk q t, z) = tr q s t (gG (lk q s, z + ((posP a T t - posP a T s : ℝ) : ℂ))) := by
  obtain ⟨g, hs, ht⟩ := b.gap_at hst h
  obtain ⟨F, y, hc⟩ := cutX_spec b.good.ch g
  have hz' : z + ((posP a T t - posP a T s : ℝ) : ℂ) ∈ S := S08B.add_mem_S _ hz
  have h1 := b.phys hc ht hz
  have h2 := b.phys hc hs hz'
  refine (conf_tr q t T).inj h1.1 (tr_mem q s t h2.1) ?_
  rw [tr_comp q hst (le_end ht) h2.1, h1.2, h2.2, posP_eq g hs, posP_eq g ht]
  congr 1; push_cast; ring

theorem displacement {s t : ℝ≥0} (hst : s ≤ t) (h : ∀ r ∈ Icc s t, 0 < sepP q r) : posP a T t - posP a T s = gJ (lk q t, t - s) := by
  obtain ⟨g, hs, ht⟩ := b.gap_at hst h
  obtain ⟨F, y, hc⟩ := cutX_spec b.good.ch g
  have e : T - t + (t - s) = T - s := by rw [tsub_add_tsub_cancel (le_end ht) hst]
  have h1 := (b.read hc ht).2 (t - s) (by rw [e]; exact hs.2)
  rw [e] at h1
  rw [← h1, posP_eq g hs, posP_eq g ht]

/-- The gaps of the reverse block are excursions of the chord. -/
theorem gap_to {c d : ℝ≥0} (h : Lev.IsGap {t | sepP q t = 0} c d) : d ≤ T ∧ Lev.IsGap (zeros a) (T - d) (T - c) := by
  have hd : d ≤ T := by
    by_contra! hn
    obtain ⟨t, h1, h2⟩ := exists_between (max_lt h.lt hn)
    refine h.empty t ⟨(le_max_left _ _).trans_lt h1, h2⟩ (b.sep_zero.2 ?_)
    rw [tsub_eq_zero_of_le ((le_max_right c T).trans h1.le)]; exact b.good.zero_mem
  refine ⟨hd, tsub_lt_tsub_left_of_le hd h.lt, b.sep_zero.1 h.right, b.sep_zero.1 h.left, fun v hv hvz => ?_⟩
  have hvT : v ≤ T := hv.2.le.trans tsub_le_self
  refine h.empty (T - v) ⟨lt_tsub_comm.1 hv.2, (tsub_lt_iff_tsub_lt hvT hd).2 hv.1⟩ (b.sep_zero.2 (by rwa [tsub_tsub_cancel_of_le hvT]))

theorem cut_at_gap {c d : ℝ≥0} (h : Lev.IsGap {t | sepP q t = 0} c d) : ContinuousOn (posP a T) (Ioo c d) ∧
    StrictMonoOn (posP a T) (Ioo c d) ∧ posP a T '' Ioo c d = univ := by
  obtain ⟨hd, hg⟩ := b.gap_to h
  have hcT : c ≤ T := h.lt.le.trans hd
  set g : ArcGap a T := ⟨(T - d, T - c), hg, tsub_le_self⟩ with hgd
  obtain ⟨F, y, hc⟩ := cutX_spec b.good.ch g
  have hin : ∀ t ∈ Ioo c d, T - t ∈ Ioo g.1.1 g.1.2 := fun t ht =>
    ⟨tsub_lt_tsub_left_of_le hd ht.2, tsub_lt_tsub_left_of_le (ht.2.le.trans hd) ht.1⟩
  have hin' : ∀ t ∈ Ioo c d, ((T - t : ℝ≥0) : ℝ) ∈ Ioo (g.1.1 : ℝ) g.1.2 := fun t ht =>
    ⟨NNReal.coe_lt_coe.2 (hin t ht).1, NNReal.coe_lt_coe.2 (hin t ht).2⟩
  have he : EqOn (posP a T) (fun t => cutX g (T - t : ℝ≥0)) (Ioo c d) := fun t ht => posP_eq g (hin t ht)
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.congr (hc.run.cont.comp ?_ hin') he
    exact (NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).continuousOn
  · intro s hs t ht hst
    rw [he hs, he ht]
    exact hc.run.anti (hin' t ht) (hin' s hs) (NNReal.coe_lt_coe.2 (tsub_lt_tsub_left_of_le (ht.2.le.trans hd) hst))
  · refine eq_univ_of_forall fun r => ?_
    obtain ⟨v, hv, hr⟩ : r ∈ cutX g '' Ioo (g.1.1 : ℝ) g.1.2 := by rw [hc.run.onto]; trivial
    lift v to ℝ≥0 using g.1.1.coe_nonneg.trans hv.1.le
    have hv1 : T - d < v := NNReal.coe_lt_coe.1 hv.1
    have hv2 : v < T - c := NNReal.coe_lt_coe.1 hv.2
    have hvT : v ≤ T := hv2.le.trans tsub_le_self
    have hm : T - v ∈ Ioo c d := ⟨lt_tsub_comm.1 hv2, (tsub_lt_iff_tsub_lt hvT hd).2 hv1⟩
    exact ⟨T - v, hm, by rw [he hm]; show cutX g (T - (T - v) : ℝ≥0) = r; rw [tsub_tsub_cancel_of_le hvT]; exact hr⟩

theorem apart_at {s r t : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) (h0 : sepP q r = 0) (h : 0 < sepP q t) :
    Disjoint (tr q s t '' H) ((fun z => gG (lk q t, z)) '' S) := by
  obtain ⟨g, -, hg⟩ := b.gap_at le_rfl (s := t) (t := t) fun r hr => by rwa [le_antisymm hr.2 hr.1]
  obtain ⟨F, x, y, hc⟩ := S08B.exists_arcChart b.good.ch g
  have htT := le_end hg
  have hrT := hrt.trans htT
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, he⟩
  have h1 := b.phys hc hg hz
  have he' : gG (lk q t, z) = tr q s t w := he
  rw [he', tr_comp q (hsr.trans hrt) htT hw, ← tr_comp q hsr hrT hw, b.tr_end r (tr_mem q s r hw)] at h1
  have h2 := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (S08B.cW b.good.ch) (S08B.W0 b.good.ch) (NNReal.coe_nonneg (T - r)) (tr_mem q s r hw)).2
  rw [h1.2] at h2
  refine h2 (inside_hull b.good.ch g ?_ ((S08B.chart_bij b.good.ch g hc).mapsTo (S08B.add_mem_S _ hz)))
  by_contra! h3
  exact g.2.1.empty (T - r) ⟨hg.1.trans_le (tsub_le_tsub_left hrt T), h3⟩ (b.sep_zero.1 h0)

end Blok

end MoT.S08I
