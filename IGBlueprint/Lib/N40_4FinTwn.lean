import IGBlueprint.Lib.N40_4FinFrn
import IGBlueprint.Lib.N40_4FinSdt

/-!
# Node 40.4: the tail after the next piece

`Tlw.next`: if the past of the state together with the strand up to `t` is the past of the state together with the points of the crossing up
to `τ`, then the tail of the crossing after `τ` is read in the chart of the next state.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N42_4Fin (strand_int point_new)

variable {c c' : SwitchState} {G : ℂ → ℂ} {B : ℂ → ℝ} {a : Stage} {w : Word} {t : ℝ≥0}
  {I J : Set ℝ} {Z Z' : ℝ → ℂ} {W : ℝ≥0 → ℝ} {τ : ℝ}

/-- The times at which a regular strand is in the half-plane are dense. -/
theorem int_dense (ha : Reg w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) : Icc 0 t ⊆ closure {r | r ∈ Icc 0 t ∧ a.η r ∈ H} := by
  intro r hr
  refine mem_closure_iff.2 fun U hU hrU => ?_
  have h3 : r ∈ closure (Ioo 0 t) := by rw [closure_Ioo h0.ne]; exact hr
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 h3 U hU hrU
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds ((hU.inter isOpen_Ioo).mem_nhds ⟨hs, hs'⟩) ⟨0, hs'.1⟩
  obtain ⟨v, hv, hv'⟩ := strand_int ha hl ((ENNReal.coe_le_coe.2 hs'.2.le).trans ht)
  have h4 := hl' ⟨hv.1, hv.2.le⟩
  exact ⟨v, h4.1, ⟨h4.2.1.le, h4.2.2.le⟩, hv'⟩

theorem im_nonneg_cl {z : ℂ} (h : z ∈ closure H) : 0 ≤ z.im :=
  closure_minimal (fun _ h => le_of_lt h) (isClosed_le continuous_const Complex.continuous_im) h

theorem run_dense (R : Run J Z') {r : ℝ} (hr : r ∈ J) (hτ : r ≤ τ) : r ∈ closure {r | (r ∈ J ∧ r ≤ τ) ∧ Z' r ∈ H} := by
  refine mem_closure_iff.2 fun U hU hrU => ?_
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds ((hU.inter R.op).mem_nhds ⟨hrU, hr⟩) ⟨r - 1, by linarith⟩
  have h1 : Icc ((l + r) / 2) r ⊆ J := fun x hx => (hl' ⟨by linarith [hx.1], hx.2⟩).2
  obtain ⟨v, hv, hv'⟩ := R.dense _ _ (by linarith) h1
  exact ⟨v, (hl' ⟨by linarith [hv.1], hv.2.le⟩).1, ⟨h1 ⟨hv.1.le, hv.2.le⟩, hv.2.le.trans hτ⟩, hv'⟩

theorem tail_match (T : Tlw c G B I Z W J Z') (S : Geo c.chart c.past) (hr : Reg w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hτ : τ ∈ J)
    (hN : ∀ r ∈ J, pt (Z r) ∉ c.past.trace)
    (hP : c.past.trace ∪ (fun r => c.chart (pt (a.η r))) '' Iic t = c.past.trace ∪ (fun r => pt (Z r)) '' (J ∩ Iic τ)) :
    a.η '' Icc 0 t = (runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal ∧ a.η t = Z' τ := by
  have R := T.run
  have hv := run_valid R
  have h1 : a.η '' Icc 0 t = (runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal := by
    have k1 : IsClosed (a.η '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hr.cont.continuousOn).isClosed
    have k2 : IsClosed ((runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal) := (isCompact_Icc.image_of_continuousOn hv.1.continuousOn).isClosed
    apply subset_antisymm
    · have : {r | r ∈ Icc 0 t ∧ a.η r ∈ H} ⊆ a.η ⁻¹' ((runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal) := by
        rintro r ⟨hr1, hH⟩
        have hn := point_new S hH
        rcases (hP ▸ Or.inr ⟨r, hr1.2, rfl⟩ : c.chart (pt (a.η r)) ∈ c.past.trace ∪ (fun r => pt (Z r)) '' (J ∩ Iic τ)) with h | ⟨r', hr', e⟩
        · exact absurd h hn.2
        · have e : c.chart (pt (Z' r')) = c.chart (pt (a.η r)) := by rw [T.zip r' hr'.1]; exact e
          have hc := chart_back S hH (im_nonneg_cl (R.mem r' hr'.1).1) e
          show a.η r ∈ (runPath J Z').η '' Icc 0 (ck J Z' τ).toNNReal
          rw [run_track R hτ, ← hc]
          exact Or.inr ⟨r', hr', rfl⟩
      rintro _ ⟨r, hr1, rfl⟩
      exact closure_minimal this (k2.preimage hr.cont) (int_dense hr h0 ht hr1)
    · rw [run_track R hτ]
      rintro _ (rfl | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le⟩, hr.gen.1.1⟩
      have k3 : r ∈ closure {r | (r ∈ J ∧ r ≤ τ) ∧ Z' r ∈ H} := run_dense R hr1 hr2
      have k4 : ContinuousWithinAt Z' {r | (r ∈ J ∧ r ≤ τ) ∧ Z' r ∈ H} r := (R.cont r hr1).mono fun x hx => hx.1.1
      have k5 := k4.mem_closure_image k3
      refine closure_minimal ?_ k1 k5
      rintro _ ⟨r', ⟨⟨h2, h3⟩, h4⟩, rfl⟩
      have e : c.chart (pt (Z' r')) = pt (Z r') := T.zip r' h2
      rcases (hP ▸ Or.inr ⟨r', ⟨h2, h3⟩, rfl⟩ : pt (Z r') ∈ c.past.trace ∪ (fun r => c.chart (pt (a.η r))) '' Iic t) with h | ⟨v, hv1, e'⟩
      · exact absurd h (hN r' h2)
      · have e' : c.chart (pt (a.η v)) = c.chart (pt (Z' r')) := by rw [e]; exact e'
        exact ⟨v, ⟨zero_le, hv1⟩, chart_back S h4 (hr.gen.2.1 v ((ENNReal.coe_le_coe.2 hv1).trans ht)) e'⟩
  refine ⟨h1, ?_⟩
  have j : InjOn a.η (Icc 0 t) := hr.inj.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht
  have := ends_same hr.cont.continuousOn hv.1.continuousOn j (run_inj R).injOn h1 (hr.gen.1.1.trans run_zero.symm)
  rw [this, run_ck R hτ]

/-- **The tail after the next piece.** -/
theorem Tlw.next (T : Tlw c G B I Z W J Z') (S : Geo c.chart c.past) (hr : Reg w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hτ : τ ∈ J)
    (hN : ∀ r ∈ J, pt (Z r) ∉ c.past.trace)
    (hP : c.past.trace ∪ (fun r => c.chart (pt (a.η r))) '' Iic t = c.past.trace ∪ (fun r => pt (Z r)) '' (J ∩ Iic τ))
    (h1 : c'.chart = c.chart ∘ a.zipChart t) :
    ∃ Z'', Tlw c' (G ∘ a.unzip t) (fun z => B (a.unzip t z) + lg a t z) I Z W (J ∩ Ioi τ) Z'' := by
  obtain ⟨h2, h3⟩ := tail_match T S hr h0 ht hτ hN hP
  exact T.cut hr h0 ht hτ h2 h3 h1

end IGBlueprint.Lib.N40_4Fin
