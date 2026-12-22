import IGBlueprint.Lib.N7_4FinBP
import IGBlueprint.Lib.N7_4FinLMA
import IGBlueprint.Lib.N7_4FinMCB
import IGBlueprint.Lib.N7_4FinYCJ
import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: the means after both cuts

`GB`: the mean of a function of the two lines after both cuts, the second line first. `mean_eq`: the mean depends
only on the two pieces. `sum_A`, `sum_B`: the two lines, read from the cuts in the two orders.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet pt_mem_farSet)

variable {k : ℝ} {s : Side} {w : Word}

/-- Both lines of the joint law are paths of the closed half-plane; the first one starts at the origin, the second
one at `e`. -/
theorem jw_paths (hk : 0 < k) (hw : w.ordered) (e : ℝ) : ∀ᵐ z ∂Jw k s w e,
    (z.1.trace ⊆ closure half ∧ z.1.start = pt 0) ∧ z.2.trace ⊆ closure half ∧ z.2.start = realPt e := by
  refine ae_jw (Q := fun Y => Y.trace ⊆ closure half ∧ Y.start = realPt e) hk hw e (ae_start hk hw) ?_
  filter_upwards [ae_start hk (N5_2.word_ordered _ _ _ _ : (oword k s w e).ordered)] with Y ⟨h3, h4⟩
  obtain ⟨h5, -, h6⟩ := N7_3Fin.map_facts h3 (N17_2Chart.continuous_aff one_pos e).continuousOn
  refine ⟨?_, ?_⟩
  · rw [h6]
    exact (image_mono h3).trans (N17_2Chart.mapsTo_aff one_pos _).image_subset
  · rw [h5, h4, ← realPt_zero, aff_realPt, mul_zero, zero_add]

/-- **The mean after the cuts depends on the two pieces only.** -/
theorem mean_eq (hk : 0 < k) {σ α : Curve} {w₁ w₂ : Word} {e₁ e₂ : ℝ} {f g : SphereMap} {C₁ C₂ : ℝ}
    (h : At k s w σ α w₁ e₁ f C₁) (h' : At k s w σ α w₂ e₂ g C₂) (hw : w₁.ordered) (hσ : pole ∉ σ.trace)
    (hα : pole ∉ α.trace) (ht : σ.finish ∈ half) (ht' : α.finish ∈ half) (hm : σ.trace ∩ α.trace ⊆ {pt 0})
    (Ψ : Curve × Curve → ℝ≥0∞) :
    ∫⁻ z, Ψ (σ.join (z.1.map f), α.join (z.2.map f)) ∂Jw k s w₁ e₁ =
      ∫⁻ z, Ψ (σ.join (z.1.map g), α.join (z.2.map g)) ∂Jw k s w₂ e₂ := by
  obtain ⟨rfl, rfl, h1⟩ := h.unique h' hσ hα ht ht' hm
  refine lintegral_congr_ae ?_
  filter_upwards [jw_paths hk hw e₁] with z hz
  rw [N17_2Chart.map_congr hz.1.1 h1, N17_2Chart.map_congr hz.2.1 h1]

/-- The pieces, the second line first. -/
def sgB (s : Side) (R : ℝ) (b a : Stage) : Curve :=
  (a.segment (cT (fB s R b) a)).map (yC s 0 b (cT (farSet R) b))

/-- The mean after both cuts, the second line first. -/
def GB (k : ℝ) (s : Side) (w : Word) (R : ℝ) (Ψ : Curve × Curve → ℝ≥0∞) (b a : Stage) : ℝ≥0∞ :=
  ∫⁻ z, Ψ ((sgB s R b a).join (z.1.map (yC s 0 b (cT (farSet R) b) ∘ a.zipChart (cT (fB s R b) a))),
      (sgA R b).join (z.2.map (yC s 0 b (cT (farSet R) b) ∘ a.zipChart (cT (fB s R b) a))))
    ∂Jw k s (mW k (yW k s w 0 b (cT (farSet R) b)) a (cT (fB s R b) a))
      (mE s (yE s 0 b (cT (farSet R) b)) a (cT (fB s R b) a))

theorem finish_map {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : N7_3Fin.Pre f)
    (h : c.finish ∈ half) : (c.map f).finish ∈ half := by
  rw [(N7_3Fin.map_facts hc hf.cont).2.1]; exact hf.up h

/-- **The two orders give the same mean for the same pieces.** -/
theorem GA_GB (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {R : ℝ} {a b : Stage}
    (ha : Ok₁ s w R a) (hb : Ok₂ k s w R a b) {a' b' : Stage}
    (hb' : Slt s.opp (oword k s w 0) b' (cT (farSet R) b') ∧ (b'.segment (cT (farSet R) b')).finish ∈ half)
    (ha' : Slt s (yW k s w 0 b' (cT (farSet R) b')) a' (cT (fB s R b') a') ∧
      (a'.segment (cT (fB s R b') a')).finish ∈ half)
    (h : (sgA R a, alA s R a b) = (sgB s R b' a', sgA R b')) (Ψ : Curve × Curve → ℝ≥0∞) :
    GA k s w R Ψ a b = GB k s w R Ψ b' a' := by
  obtain ⟨C, h1⟩ := stA hk hcan ha hb
  obtain ⟨C', h2⟩ := stB hk hcan hb'.1 hb'.2 ha'.1 ha'.2
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  change At k s w (sgB s R b' a') (sgA R b') _ _ _ _ at h2
  rw [← e1, ← e2] at h2
  have hG := ha.1.geo
  have hG' := hb'.1.geo
  have hm : (sgA R a).trace ∩ (alA s R a b).trace ⊆ {pt 0} := by
    rw [← realPt_zero]; exact meet_seg ha.1 (by simp) hb.1
  have h3 := mean_eq hk h1 h2 (wdOf_ordered _ _ _) hG.fin (by rw [e2]; exact hG'.fin) ha.2
    (by rw [e2]; exact hb'.2) hm Ψ
  unfold GA GB JA
  rw [h3, e1, e2]

/-- The same in one order. -/
theorem GA_GA (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {R : ℝ} {a b a' b' : Stage}
    (ha : Ok₁ s w R a) (hb : Ok₂ k s w R a b) (ha' : Ok₁ s w R a') (hb' : Ok₂ k s w R a' b')
    (h : (sgA R a, alA s R a b) = (sgA R a', alA s R a' b')) (Ψ : Curve × Curve → ℝ≥0∞) :
    GA k s w R Ψ a b = GA k s w R Ψ a' b' := by
  obtain ⟨C, h1⟩ := stA hk hcan ha hb
  obtain ⟨C', h2⟩ := stA hk hcan ha' hb'
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  rw [← e1, ← e2] at h2
  have hG := ha.1.geo
  have hG' := hb.1.geo
  have hm : (sgA R a).trace ∩ (alA s R a b).trace ⊆ {pt 0} := by
    rw [← realPt_zero]; exact meet_seg ha.1 (by simp) hb.1
  have hP : N7_3Fin.Pre (cA s R a) := pre_comp ha.1.chart (N7_3Fin.Emb.aff one_pos _)
  have hp : pole ∉ (alA s R a b).trace := by
    unfold alA
    rw [(N7_3Fin.map_facts hG'.sub hP.cont).2.2]
    rintro ⟨q, hq, e⟩
    rcases N7_3Fin.closed_cases (hG'.sub hq) with h3 | h3 | ⟨y, rfl⟩
    · exact N42_1Fin.pole_not_half (e ▸ hP.up h3)
    · exact hG'.fin (h3 ▸ hq)
    · have h4 : a.zipChart (cT (farSet R) a) (realPt (1 * y + eA s R a)) = pole := by
        rw [← aff_realPt]; exact e
      have h5 := (stA₁ hk hcan ha (exists_eps ha.1.pre.cont _).choose_spec).seen _ (realPt_mem _) _
        N17_2Chart.pole_mem (h4.trans hG.inf.symm) (by rw [h4]; exact hG.fin)
        (by rw [h4, mem_const0]; exact fun h => OnePoint.coe_ne_infty (0 : ℂ) h.symm)
      exact N42_1Fin.realPt_ne_pole _ h5
  have h3 := mean_eq hk h1 h2 (wdOf_ordered _ _ _) hG.fin hp ha.2 (finish_map hG'.sub hP hb.2) hm Ψ
  unfold GA JA
  rw [h3, e1, e2]

end IGBlueprint.Lib.N7_4Fin
