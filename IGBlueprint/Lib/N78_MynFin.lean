import IGBlueprint.Lib.N78_MynZip
import IGBlueprint.Lib.N78_MynArc
import IGBlueprint.Lib.N78_MynCht
import IGBlueprint.Lib.N78_MynRed

/-!
# Node 78.1, `ChamberStep`: `MarkStep`

**`markStep`**: in the chamber of the tip the marks of the word of the slit go to the nearest base points. Between the mark and the base point the two readings of the
chart would give a common arc of the two paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myn
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxh (Gd Cut Fit mks MarkStep sig)
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N14_1FinTrcFwd (img img_real)
open IGBlueprint.Lib.StrongMarkov (GoodSt segChart segWord)

attribute [-instance] IGBlueprint.curveTopology

/-- An interval between two numbers read on a side. -/
theorem between (σ : Side) {u v : ℝ} (h : σ.sign * u < σ.sign * v) : ∃ α β : ℝ, α < β ∧ ∀ y ∈ Ioo α β, σ.sign * u < σ.sign * y ∧ σ.sign * y < σ.sign * v := by
  cases σ <;> simp only [Side.sign] at h ⊢
  · exact ⟨v, u, by linarith, fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  · exact ⟨u, v, by linarith, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

theorem sign_inj {σ : Side} {u v : ℝ} (h : σ.sign * u = σ.sign * v) : u = v := by
  cases σ <;> simp only [Side.sign] at h <;> linarith

/-- **`MarkStep`**. -/
theorem markStep : MarkStep := by
  intro p s m x I B D₀ D n c hp hg hC hD hF he σ
  have hn : n ∈ lensIdx x.2 := hF.mid.1
  have hT : TipIn x.2 n (orderedPrefix x.1 s) := (hF.tip rfl).2 he
  have hc := hF.pos
  obtain ⟨y, s', t', χ, a, t, S, hχ, -, -, -, -, hh, -, hχy, ha, hm, -, -, ht, -, hs⟩ := N78_Mxh.hed hg hn hT
  have hv : (lensAt x.2 n).valid := (N78_Mxt.Lf_inc (⟨n, hn⟩ : lensIdx x.2)).1.1
  have hword : p.swap.word = Word.adjacent p.swap.left p.swap.right := rfl
  rw [hs, hword, mks_zip ha (hword ▸ hm) ht, N61_1.dilation_realPt]
  set M := img a t σ 0 with hM
  have hM0 : 0 ≤ σ.sign * M := (img_real ha ht σ (by simp)).2
  obtain ⟨r, hr, hr1, hr2, hr3⟩ := first_real hC.marked hC.cross.1.1 hD he σ
  -- the reading of the chart
  have read : ∀ z : ℝ, I.logPoint (value (D.chart (realPt (c * z)))) = expPacked ((lensAt x.2 n).chart (a.zipChart t (realPt z))) := fun z => by
    have h1 := hF.read (realPt z) (N9_8.realPt_mem_closure_half z)
    have h2 : sig x.2 true (orderedPrefix x.1 s) n x.1 = segChart (a.segment t) := by
      unfold sig; rw [ite_eq_left ⟨rfl, hT⟩, hs]
    rw [N61_1.dilation_realPt] at h1
    refine h1.trans ?_
    show expPacked ((lensAt x.2 n).chart (sig x.2 true (orderedPrefix x.1 s) n x.1 (realPt z))) = _
    rw [h2, StrongMarkov.segChart_spec ha ht (N9_8.realPt_mem_closure_half z)]
  set g : ℝ → Sph := fun z => (lensAt x.2 n).chart (a.zipChart t (realPt z)) with hgd
  have gc : Continuous g := hv.2.2.1.comp_continuous (zip_cont ha ht) (zip_mem ha ht)
  have gn : ∀ {α β : ℝ}, α < β → ∀ q, ¬ ∀ z ∈ Ioo α β, g z = q := fun {α β} hαβ q h => by
    have hmid : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    exact zip_two ha ht hαβ (a.zipChart t (realPt ((α + β) / 2))) fun u hu =>
      hv.2.2.2.1.injOn (zip_mem ha ht u) (zip_mem ha ht _) ((h u hu).trans (h _ hmid).symm)
  have sc : ∀ z, σ.sign * (c * z) = c * (σ.sign * z) := fun z => by ring
  have hq : c * (r / c) = r := mul_div_cancel₀ _ hc.ne'
  have hq0 : 0 < σ.sign * (r / c) := by
    have h1 : 0 < σ.sign * r := hr
    rw [← hq, sc] at h1
    exact pos_of_mul_pos_right h1 hc.le
  rcases lt_trichotomy (σ.sign * M) (σ.sign * (r / c)) with h | h | h
  · -- between the mark and the base point the held path is on the first path
    exfalso
    obtain ⟨α, β, hαβ, hb⟩ := between σ h
    obtain ⟨b, hbl, hba⟩ := wall_arc hg hn σ
    refine no_common hbl (free_run hg.lifts) hαβ gc.continuousOn (fun z hz => ?_) (gn hαβ) fun z hz => ?_
    · obtain ⟨u, hu, e⟩ := zip_out ha ht (hb z hz).1
      simp only [hgd, e]; exact hba u hu
    · have h1 : c * z ∈ σ.ray := by
        show 0 < σ.sign * (c * z)
        rw [sc]; exact mul_pos hc (hM0.trans_lt (hb z hz).1)
      obtain ⟨w, hw⟩ := hr2 _ h1 (by rw [← hq, sc, sc]; exact mul_lt_mul_of_pos_left (hb z hz).2 hc)
      show expPacked ((lensAt x.2 n).chart (a.zipChart t (realPt z))) ∈ _
      rw [← read z, hw]
      exact edge_stub hg hC w
  · rw [sign_inj h, hq]; exact hr1
  · -- between the base point and the mark the head is on the held path
    exfalso
    obtain ⟨α, β, hαβ, hb⟩ := between σ h
    refine no_common hg.moves.lifts.2.1 (free_run hg.moves.lifts) hαβ gc.continuousOn (fun z hz => ?_) (gn hαβ) fun z hz => ?_
    · have h1 := zip_in ha ht (show 0 < σ.sign * z from hq0.trans (hb z hz).1) (hb z hz).2
      rw [← hs, hh] at h1
      exact head_arc hg hn S hχ (Ioo_subset_Icc_self hχy) h1
    · have h1 : c * z ∈ σ.ray := by
        show 0 < σ.sign * (c * z)
        rw [sc]; exact mul_pos hc (hq0.trans (hb z hz).1)
      obtain ⟨w, hw, k, hk⟩ := hr3 _ h1 (by nth_rw 1 [← hq]; rw [sc, sc]; exact mul_lt_mul_of_pos_left (hb z hz).1 hc)
      show expPacked ((lensAt x.2 n).chart (a.zipChart t (realPt z))) ∈ _
      rw [← read z, hw]
      show I.logPoint w ∈ _
      rw [← I.logPoint_deck k w]
      exact held_read hg hC hk

end IGBlueprint.Lib.N78_Myn
