import IGBlueprint.Lib.N62_6FinSte
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N19_1RepEnum
import IGBlueprint.Lib.N7_4FinS

/-!
# Node 62.6, east: the visits of the right half-line are unbounded

`ae_far`: a chord whose only mark is the root, with a weight below `avoid k` on the right, visits the positive reals beyond every radius. The event "no visit beyond `R`" has
the same probability for all `R > 0`, by scaling, and for `R -> 0` this probability is `0` by 6.2. `ae_far_line`: the same for the line of a field with constant data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_1 (wdil chordal_wdil' continuous_dilation)

variable {k : ℝ} {w : Word}

/-- A word without marks off the root does not change under scaling. -/
theorem wdil_self (hm : ∀ x ∈ w.marks, x = 0) (r : ℝ) : wdil r w = w := by
  have h : ∀ l : Marks, (∀ p ∈ l, p.1 = 0) → l.map (fun p => (r * p.1, p.2)) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun p hp => ?_
    refine Prod.ext ?_ rfl
    show r * p.1 = p.1
    rw [hl p hp, mul_zero]
  have h1 := h w.left fun p hp => hm _ (N6_4Fin.mem_marks.2 (.inr (.inl ⟨p, hp, rfl⟩)))
  have h2 := h w.right fun p hp => hm _ (N6_4Fin.mem_marks.2 (.inr (.inr ⟨p, hp, rfl⟩)))
  unfold wdil
  rw [h1, h2]

/-- No visit between `r` and `s`. -/
def NoVis (r s : ℝ) : Set Curve := {c | Disjoint c.trace (realPt '' Icc r s)}

theorem noVis_meas (r s : ℝ) : MeasurableSet (NoVis r s) :=
  N19_1Rep.meas_miss (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem noVis_dil {l : ℝ} (hl : 0 < l) (r s : ℝ) (c : Curve) : c.map (dilation l) ∈ NoVis (l * r) (l * s) ↔ c ∈ NoVis r s := by
  have h1 : (c.map (dilation l)).trace = dilation l '' c.trace := trace_map' (continuous_dilation hl.ne').continuousOn
  have h2 : realPt '' Icc (l * r) (l * s) = dilation l '' (realPt '' Icc r s) := by
    rw [image_image]
    simp only [N7_4Fin.dil_real]
    rw [← image_image realPt (fun x => l * x), image_mul_left_Icc' hl]
  show Disjoint _ _ ↔ Disjoint _ _
  rw [h1, h2, disjoint_image_iff]
  intro p q e
  have := congrArg (dilation l⁻¹) e
  rwa [N7_4Fin.dil_undo hl.ne', N7_4Fin.dil_undo hl.ne'] at this

/-- **The visits are unbounded.** -/
theorem ae_far (hk : flowing k) (hw : w.ready) (hm : ∀ x ∈ w.marks, x = 0) (hc : w.cum .right 0 < avoid k) :
    ∀ᵐ c ∂chordal k w, ∀ R : ℝ, ∃ x > R, realPt x ∈ c.trace := by
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set μ := chordal k w with hμ
  -- no visit beyond `r`
  let A : ℝ → Set Curve := fun r => ⋂ n : ℕ, NoVis r n
  have hA : ∀ r, MeasurableSet (A r) := fun r => MeasurableSet.iInter fun n => noVis_meas r n
  have memA : ∀ r c, c ∈ A r ↔ ∀ x ≥ r, realPt x ∉ c.trace := fun r c => by
    simp only [A, mem_iInter]
    constructor
    · intro h x hx hx'
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact disjoint_left.1 (h n) hx' ⟨x, ⟨hx, hn⟩, rfl⟩
    · intro h n
      refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨x, hx, rfl⟩ := hp'
      exact h x hx.1 hp
  have hsc : ∀ l > 0, ∀ r, μ (A (l * r)) = μ (A r) := fun l hl r => by
    have hD : Measurable fun c : Curve => c.map (dilation l) := N61_1.measurable_cmap (continuous_dilation hl.ne')
    have h1 : μ = μ.map fun c => c.map (dilation l) := by
      rw [hμ, ← chordal_wdil' hk.1 hw.1 hl, wdil_self hm]
    conv_lhs => rw [h1]
    rw [Measure.map_apply hD (hA _)]
    congr 1
    ext c
    rw [mem_preimage, memA, memA]
    have hv : ∀ x, realPt (l * x) ∈ (c.map (dilation l)).trace ↔ realPt x ∈ c.trace := fun x => by
      rw [trace_map' (continuous_dilation hl.ne').continuousOn, ← N7_4Fin.dil_real]
      refine ⟨fun ⟨q, hq, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
      have := congrArg (dilation l⁻¹) e
      rw [N7_4Fin.dil_undo hl.ne', N7_4Fin.dil_undo hl.ne'] at this
      exact this ▸ hq
    constructor
    · intro h x hx hx'
      exact h (l * x) (mul_le_mul_of_nonneg_left hx hl.le) ((hv x).2 hx')
    · intro h x hx hx'
      refine h (x / l) ((le_div_iff₀ hl).2 (by linarith [mul_comm l r])) ((hv _).1 ?_)
      rwa [mul_div_cancel₀ _ hl.ne']
  have h0 : μ (⋂ n : ℕ, A (1 / ((n:ℝ) + 1))) = 0 := by
    have h1 := N6_2Germ.n6_2_full k w .right ⟨hk.1, hk.2.le⟩ hw hc
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro c hc' h2
    obtain ⟨t, ht, x, hx, e⟩ := h2 1 one_pos
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    exact (memA _ c).1 (mem_iInter.1 hc' n) x hn.le (e ▸ ⟨t, ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩, rfl⟩)
  have h2 : ∀ n : ℕ, μ (A (1 / ((n:ℝ) + 1))) = μ (A 1) := fun n => by
    have := hsc (1 / ((n:ℝ) + 1)) (by positivity) 1
    rwa [mul_one] at this
  have h3 : μ (A 1) = 0 := by
    have anti : Antitone fun n : ℕ => A (1 / ((n:ℝ) + 1)) := fun n m hnm c hc' => by
      rw [memA] at hc' ⊢
      intro x hx
      refine hc' x (le_trans ?_ hx)
      exact one_div_le_one_div_of_le (by positivity) (by have : (n:ℝ) ≤ m := by exact_mod_cast hnm
                                                         linarith)
    have h4 := tendsto_measure_iInter_atTop (μ := μ) (fun n : ℕ => (hA (1 / ((n:ℝ) + 1))).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    rw [h0] at h4
    refine tendsto_nhds_unique ?_ h4
    simp only [Function.comp_def, h2]
    exact tendsto_const_nhds
  have h5 : ∀ n : ℕ, μ (A ((n:ℝ) + 1)) = 0 := fun n => by
    have := hsc ((n:ℝ) + 1) (by positivity) 1
    rwa [mul_one, h3] at this
  filter_upwards [ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (h5 n)] with c hc' R
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have h6 := hc' n
  rw [memA] at h6
  push Not at h6
  obtain ⟨x, hx, h7⟩ := h6
  exact ⟨x, by linarith [show (n:ℝ) + 1 ≤ x from hx], h7⟩

/-- **The visits of the line of a field with constant data are unbounded.** -/
theorem ae_far_line (hk : flowing k) {c₀ φ : ℝ} (hφ : |c₀ + φ * chi k| < lam k) (ha : c₀ + φ * chi k < lam k * (1 + avoid k)) (v : ℝ) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ R : ℝ, ∃ x > R, realPt x ∈ (chd (two c₀ c₀) k v φ h).trace := by
  have hla := N9_5Fin.lam_pos hk.1
  have hb := two_valid c₀ c₀
  have hw : ((two c₀ c₀).word k v φ).legal := const_legal hk.1 hφ v
  have hm : ∀ x ∈ ((two c₀ c₀).word k v φ).marks, x = 0 := fun x hx => by
    rcases (N5_2Fin.word_marks hb k v φ x).1 hx with h | h
    · exact h
    · rw [two_limL, two_limR, ite_self, ite_self] at h
      exact absurd rfl h
  have hc : ((two c₀ c₀).word k v φ).cum .right 0 < avoid k := by
    have h := N5_2Fin.cum_right_lim hk.1 hb v φ le_rfl
    rw [two_limR, ite_self] at h
    by_contra hn
    nlinarith [not_lt.1 hn]
  refine line_ae hk hb (Q := fun p => ∀ R : ℝ, ∃ x > R, realPt x ∈ p.1.trace) ?_
  have h1 := ae_far hk (N5_2.ready_of_legal hw) hm hc
  rw [← N15_6.paired_fst hk.1 hw.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

end IGBlueprint.Lib.N62_6Fin
