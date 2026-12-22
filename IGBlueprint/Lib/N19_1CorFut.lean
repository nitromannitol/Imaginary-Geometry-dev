import IGBlueprint.Lib.N19_1CorFill
import IGBlueprint.Lib.N16_1FinRst
import IGBlueprint.Lib.N17_1FinDom
import IGBlueprint.Lib.N6_5FinSame
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N15_3Hit

/-!
# Node 19.1, corrected: the word and the law of the future

`Fut`: the readings of the word of the restart at the first visit of `-x`. `rst_fill`: the restart of a filling chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N16_1Fin IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.LiftedFuture InteractingSLE InteractingSLE.MartChar.RealFlow

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem img_iff {V : ℝ → ℝ} (hV : Continuous V) {t y : ℝ} (ht : 0 ≤ t) (hy : Alive V y t) (z : ℝ) :
    rightImg V z t ≤ gImg V y t ↔ z ≤ y := by
  constructor
  · intro h
    by_contra hn
    have hz := not_le.1 hn
    have h1 := (cflow_lt_and_sub_le hV hy hz ht ⟨ht, le_rfl⟩).1
    rw [rightImg_eq_gImg hV ht (hy.of_le hV hz.le ht)] at h
    unfold gImg at h
    linarith
  · intro h
    rw [← rightImg_eq_gImg hV ht hy]
    exact rightImg_mono_index hV ht h

/-- The readings of the word `v` of the chart `f` after the first visit of `-x`. -/
structure Fut (w : Word) (x : ℝ) (f : SphereMap) (v : Word) (ℓ : ℝ) : Prop where
  ordered : v.ordered
  pos : 0 < ℓ
  left : ∀ r > 0, ∃ y > x, f (realPt (-r)) = realPt (-y) ∧ v.cum .left r = w.cum .left y
  mid : ∀ r, 0 ≤ r → r < ℓ → v.cum .right r = 0
  right : ∀ r > ℓ, ∃ y > 0, f (realPt r) = realPt y ∧ v.cum .right r = w.cum .right y

variable {w : Word} {x : ℝ} {a : Stage} {t : ℝ≥0}

theorem fut_of (hw : w.ordered) (h : First a t x) (hf : N6_4Fin.Fine w a) (hv : (a.reword w t).ordered) :
    Fut w x (segChart (a.segment t)) (a.reword w t) (ell a t) := by
  have hW := realDriver_cont h.good.2.2.1.1
  have ht := NNReal.coe_nonneg t
  have hWt : a.toDrive.realDriver t = a.W t := by
    show a.W ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hr : ∀ j, a.toDrive.right w j t - a.W t = rightImg a.toDrive.realDriver (w.xR j) t - a.toDrive.realDriver t :=
    fun j => by rw [hf.right j t, hWt]
  have hl : ∀ i, a.toDrive.left w i t - a.W t =
      -(rightImg (-a.toDrive.realDriver) (-w.xL i) t) - a.toDrive.realDriver t := fun i => by
    rw [hf.left i t, hWt]; rfl
  have hell : ∀ j, ell a t ≤ a.toDrive.right w j t - a.W t := fun j => by
    rw [hr]; exact sub_le_sub_right (rightImg_mono_index hW ht (hw.2.2.2 j)) _
  have hR0 : ∀ j, a.W t ≤ a.toDrive.right w j t := fun j => by linarith [hell j, h.ell_pos]
  refine ⟨hv, h.ell_pos, fun r hr0 => ?_, fun r _ hr1 => ?_, fun r hr1 => ?_⟩
  · obtain ⟨y, hy, hyr⟩ := h.exists_lco (v := -r) (by linarith)
    refine ⟨y, hy, by rw [seg_real h.good h.pos, ← hyr, h.bext_lco hy]; rfl, ?_⟩
    rw [N15_3H.cum_reword_left]
    show _ = ∑ i : Fin w.left.length, if |w.xL i| ≤ y then w.ρL i else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    have hal := h.alive hy
    have h0 : -a.toDrive.realDriver t ≤ rightImg (-a.toDrive.realDriver) (-w.xL i) t := le_rightImg hW.neg _ ht
    have e : |a.toDrive.left w i t - a.W t| ≤ r ↔ |w.xL i| ≤ y := by
      rw [hl, abs_of_nonpos (by linarith), abs_of_nonpos (hw.2.1 i), ← img_iff hW.neg ht hal]
      unfold lco at hyr
      constructor <;> intro _ <;> linarith
    simp only [e]
  · rw [N15_3.cum_reword_right a w t hR0]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (not_le.2 (hr1.trans_le (hell j)))
  · obtain ⟨y, hy, hal, hyg⟩ := attain hW ht (x := 0) (c := r + a.toDrive.realDriver t) (by unfold ell at hr1; linarith)
    refine ⟨y, hy, ?_, ?_⟩
    · have h1 := N17_1Fin.bext_alive h.good hal
      rw [hyg, add_sub_cancel_right] at h1
      rw [seg_real h.good h.pos, h1]; rfl
    · rw [N15_3.cum_reword_right a w t hR0, N15_3.cum_right_eq w hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : a.toDrive.right w j t - a.W t ≤ r ↔ w.xR j ≤ y := by
        rw [hr, ← img_iff hW ht hal, hyg]
        constructor <;> intro _ <;> linarith
      simp only [e]

/-- **The word of the future is filling.** -/
theorem Fut.filling {K : ℝ} (hK : 8 ≤ K) (hw : w.filling K) {f : SphereMap} {v : Word} {ℓ : ℝ} (hx : 0 < x)
    (h : Fut w x f v ℓ) : v.filling K := by
  have hc : 0 ≤ crit K := by unfold crit; linarith
  have key : ∀ s, ∀ r > 0, r ≠ ℓ → -2 < v.cum s r ∧ v.cum s r ≤ crit K := by
    intro s r hr hn
    cases s
    · obtain ⟨y, hy, -, e⟩ := h.left r hr
      rw [e]; exact ⟨hw.1.2 _ _ (by linarith), hw.2 _ _ (by linarith)⟩
    · rcases lt_or_gt_of_ne hn with h1 | h1
      · rw [h.mid r hr.le h1]; exact ⟨by norm_num, hc⟩
      · obtain ⟨y, hy, -, e⟩ := h.right r h1
        rw [e]; exact ⟨hw.1.2 _ _ hy.le, hw.2 _ _ hy.le⟩
  have key' : ∀ s r, 0 ≤ r → -2 < v.cum s r ∧ v.cum s r ≤ crit K := by
    intro s r hr
    have h1 : ∀ᶠ z in 𝓝[>] r, z ≠ ℓ := by
      by_cases e : r = ℓ
      · filter_upwards [self_mem_nhdsWithin] with z hz he
        exact absurd (show r < z from hz) (by rw [he, e]; exact lt_irrefl _)
      · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds e)
    obtain ⟨z, ⟨h2, h3⟩, h4⟩ := (((N7_3Fin.cum_right_cont h.ordered s r)).and h1 |>.and self_mem_nhdsWithin).exists
    have := key s z (lt_of_le_of_lt hr h4) h3
    rwa [h2] at this
  exact ⟨⟨h.ordered, fun s r hr => (key' s r hr).1⟩, fun s r hr => (key' s r hr).2⟩

/-- The data of the cut. -/
def Cut (w : Word) (x : ℝ) (X : Curve) (v : Word) : Prop :=
  ∃ a t, First a t x ∧ a.segment t = X ∧ Fut w x (segChart X) v (ell a t)

/-- **The restart of a filling chord at the first visit of `-x`.** -/
theorem rst_fill {K : ℝ} (hK : 8 ≤ K) (hw : w.filling K) (hx : 0 < x) :
    ∃ κ : Curve → Measure Curve, Given (chordal K w) (stopAt x).cut (stopAt x).tail κ ∧
      ∀ᵐ c ∂chordal K w, ∃ v, Cut w x ((stopAt x).cut c) v ∧ v.filling K ∧
        HasLawOn (chordal K v) (fun d => d.map (segChart ((stopAt x).cut c))) (κ ((stopAt x).cut c)) := by
  have hK0 : 0 < K := by linarith
  have hS := stopAt_valid x
  have hgood := N6_5Fin.ae_goodSt_legal hK0 hw.1
  have hwm := N6_5Fin.ae_wordM_legal hK0 hw.1
  have hc0 : c0 ∉ (stopAt x).hits := c0_off hx
  obtain ⟨κ, hG, hae⟩ := restart_live hK0 hw.1.1 hS hgood hc0 (Λ := fun y => chordal K (segWord w y))
    (R := fun c f ν' => ∃ v, Cut w x c v ∧ f = segChart c ∧ ν' = chordal K v) (by
      filter_upwards [hgood, hwm] with a ha hm hp
      have hpos : 0 < (hitE (stopAt x) a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
      show chordal K (a.reword w (hitE (stopAt x) a).toNNReal) = chordal K (segWord w ((stopAt x).cut a.path))
      rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp]) (by
      filter_upwards [hgood, N6_4Fin.ae_fine hK0 hw.1, hwm] with a ha hf hm hp
      obtain ⟨t, h5, h6⟩ := first_of_live hx ha hp
      refine ⟨a.reword w t, ⟨a, t, h5, h6, ?_⟩, rfl, ?_⟩
      · rw [← h6]
        exact fut_of hw.1.1 h5 hf (N6_4Fin.reword_ordered hw.1.1 hf t)
      · show chordal K (segWord w _) = _
        rw [← h6, ← reword_eq_segWord w ha hm h5.pos])
  have hl : ∀ᵐ c ∂chordal K w, c ∈ (stopAt x).live := by
    have hfin : ∀ᵐ c ∂chordal K w, halfChord c := by
      refine (ae_map_iff (PathMeasurable.aemeasurable_path hK0 hw.1.1) measurableSet_halfChord).2 ?_
      filter_upwards [hgood] with a ha
      exact (nice_of_goodSt ha).halfChord
    filter_upwards [visit_filling (by linarith) hw (x := -x) (by linarith), hfin] with c h1 h2
    exact live_of_visit h1 h2.2.1
  rw [Measure.restrict_eq_self_of_ae_mem hl] at hG hae
  refine ⟨κ, hG, ?_⟩
  filter_upwards [ae_of_ae_map hG.1 hae] with c h1
  obtain ⟨U, f, ν', -, -, ⟨v, h3, rfl, rfl⟩, h4⟩ := h1
  exact ⟨v, h3, h3.choose_spec.choose_spec.2.2.filling hK hw hx, h4⟩

end IGBlueprint.Lib.N19_1Cor
