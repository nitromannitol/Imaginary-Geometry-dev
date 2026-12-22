import IGBlueprint.Lib.N6_4FinWords
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N6_3Zip

/-!
# Node 6.4: the chord of `wa` misses the closed gap

Almost every chord of `wa l β a b` avoids `[a, b]`: node 5.1 on the open interval, where the right
weights add up to zero, and node 4.4 at the two marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE

theorem ae_ne_site {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {s : Side} {x : ℝ}
    (hx : x ∈ w.sites s) (hs : x ∈ s.ray) (hcov : ∃ y ∈ w.sites s, |y| < |x|)
    (hn : crit k < w.cum s |x|) : ∀ᵐ c ∂chordal k w, realPt x ∉ c.trace := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hR, hXm, hlaw⟩ := hS
  have h1 := N4_4.ae_ne_of_runs_covered hk hw.1 hx hs hcov hn hR
  have hlife := N6_3.life_eq_top_of_legal hw hR
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXm]
  have hm : MeasurableSet {c : Curve | realPt x ∉ c.trace} :=
    (N17_2Ends.isClosed_mem_trace (realPt x)).measurableSet.compl
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXm) hm]
  filter_upwards [h1, hlife, hR.2.2] with ω h2 h3 h4 h5
  obtain ⟨t, ht⟩ := N23_1.exists_tip_of_realTrace h4.2 h3 h5
  exact h2 t (by rw [h3]; exact le_top) ht

theorem ae_miss {k a b β : ℝ} {l : Marks} (hk : flowing k) (hw : (wa l β a b).legal)
    (ha : 0 < a) (hab : a < b) (hβ : -2 < β) :
    ∀ᵐ c ∂chordal k (wa l β a b), ∀ y ∈ Icc a b, realPt y ∉ c.trace := by
  have hb := ha.trans hab
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hcr : crit k = k / 2 - 4 := rfl
  have hs0 : (0 : ℝ) ∈ (wa l β a b).sites .right := ⟨β, by simp [wa, Word.atSide, Side.select]⟩
  have hsa : a ∈ (wa l β a b).sites .right := ⟨-β, by simp [wa, Word.atSide, Side.select]⟩
  have hsb : b ∈ (wa l β a b).sites .right := ⟨β, by simp [wa, Word.atSide, Side.select]⟩
  have hray : ∀ {x : ℝ}, 0 < x → x ∈ Side.right.ray := fun hx => by
    simpa [Side.ray, Side.sign] using hx
  have hcum : ∀ x, a ≤ x → x < b → (wa l β a b).cum .right |x| = 0 := by
    intro x hx hx'
    rw [cum_cl]
    show cl [((0 : ℝ), β), (a, -β), (b, β)] |x| = 0
    have h0 : 0 < x := ha.trans_le hx
    simp [cl, abs_of_pos ha, abs_of_pos hb, abs_of_pos h0, hx, not_le.2 hx', h0.le]
  have hcumb : (wa l β a b).cum .right |b| = β := by
    rw [cum_cl]
    show cl [((0 : ℝ), β), (a, -β), (b, β)] |b| = β
    simp [cl, abs_of_pos ha, abs_of_pos hb, hab.le, hb.le]
  have h1 := N5_1Full.n5_1_full k (wa l β a b) .right (Ioo a b) 0 ho (N5_2.ready_of_legal hw)
    ⟨isOpen_Ioo, isConnected_Ioo hab, fun x hx => hray (ha.trans hx.1), fun x hx =>
      hcum x hx.1.le hx.2⟩ (by show k / 2 - 2 ≤ 0; linarith [hk.2])
  have h2 := ae_ne_site ho hw hsa (hray ha) ⟨0, hs0, by simpa using ha.ne'⟩
    (by rw [hcum a le_rfl hab, hcr]; linarith [hk.2])
  have h3 := ae_ne_site ho hw hsb (hray hb) ⟨0, hs0, by simpa using hb.ne'⟩
    (by rw [hcumb, hcr]; linarith [hk.2])
  filter_upwards [h1, h2, h3] with c c1 c2 c3 y hy hyc
  rcases hy.1.eq_or_lt with rfl | h
  · exact c2 hyc
  rcases hy.2.eq_or_lt with rfl | h'
  · exact c3 hyc
  exact disjoint_left.1 c1 (show y ∈ c.realTrace from hyc) ⟨h, h'⟩

end IGBlueprint.Lib.N6_4Fin
