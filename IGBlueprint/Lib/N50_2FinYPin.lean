import IGBlueprint.Lib.N50_2FinYScl
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N63_1FinRea

/-!
# Node 50.2, step `LowStep`: a property of the critical field which sees constants

`Pn K g`: for almost all scales `t` the field `scaleField t g` has the critical boundary value on the positive ray. It holds almost surely (`pn_ae`), it does not
see the scale (`Pn.scale`), and it holds for at most one of the fields `shift g c` (`Pn.shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (rev_in law_rev' meas_revSigned)
open IGBlueprint (plainFill)

variable {K : ℝ}

/-- The boundary value on the positive ray. -/
def Pn₀ (K : ℝ) (g : HField) : Prop := boundaryValue (-reverseSigned K g) (Ioi 0) (-lam (dual (dual K)))

theorem plain_valid (k : ℝ) : (plainHeights k).valid := fun x hx => by
  have h0 : x ≠ 0 := fun h => hx (by rw [h]; exact Finset.mem_coe.2 (Finset.mem_singleton.2 rfl))
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    show ite _ _ _ = ite _ _ _
    rw [ite_eq_left hy, ite_eq_left h]
  · filter_upwards [lt_mem_nhds h] with y hy
    show ite _ _ _ = ite _ _ _
    rw [ite_eq_right (not_lt.2 (le_of_lt hy)), ite_eq_right (not_lt.2 (le_of_lt h))]

theorem pn₀_ae (hK : 0 < K) : ∀ᵐ g ∂(criticalPair K).field K, Pn₀ K g := by
  have h1 : ∀ᵐ f ∂(plainHeights (dual (dual K))).law, boundaryValue f (Ioi 0) (-lam (dual (dual K))) := by
    filter_upwards [N63_1Fin.bv_ae (plain_valid (dual (dual K)))] with f hf
    refine hf _ _ ?_ fun t ht => ?_
    · rw [Set.disjoint_left]; intro t ht h
      exact (ne_of_gt (show (0 : ℝ) < t from ht)) (Finset.mem_singleton.1 (Finset.mem_coe.1 h))
    · show ite _ _ _ = _
      rw [ite_eq_right (not_lt.2 (le_of_lt ht))]
  have h2 : ((criticalPair K).field K).map (fun g => -reverseSigned K g) = (plainHeights (dual (dual K))).law := by
    have e : (plainHeights (dual (dual K))).law.map (fun T : HField => -T) = Word.bare.field K := N36_2Fin.neg_plain hK
    have e' : (Word.bare.field K).map (fun T : HField => -T) = (plainHeights (dual (dual K))).law := by
      rw [← e, Measure.map_map N34_5FinDsk.meas_neg N34_5FinDsk.meas_neg]
      convert Measure.map_id
      exact funext fun T => neg_neg T
    rw [← e', ← law_rev' hK, Measure.map_map N34_5FinDsk.meas_neg (meas_revSigned K)]; rfl
  rw [← h2] at h1
  exact ae_of_ae_map (N34_5FinDsk.meas_neg.comp (meas_revSigned K)).aemeasurable h1

theorem sg_rev (K : ℝ) (g : HField) : signedIn (dual K) (-reverseSigned K g) = g := by
  have h1 := N48_1Fin.rev_in K (signedIn (dual K) (-reverseSigned K g))
  have h2 : ∀ f : HField, signedIn (dual K) f = reverseSigned K (-f) := fun f => by
    rw [N48_1Fin.rev_exch, neg_neg, N48_1Fin.in_exch]
  rw [h2, neg_neg, N48_1Fin.rev_rev]

/-- **The boundary value sees constants.** -/
theorem pn₀_shift {g : HField} {c : ℝ} (h : Pn₀ K g) (h' : Pn₀ K (shift g c)) : c = 0 := by
  have e : -reverseSigned K (shift g c) = shift (-reverseSigned K g) (-c) := by
    conv_lhs => rw [← sg_rev K g, ← neg_neg c, ← in_shift, rev_in, neg_neg]
  unfold Pn₀ at h h'
  rw [e] at h'
  have h1 := N59_2Fin.boundaryValue_unique isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ (N62_8Fin.bv_shift (c := -c) h) h'
  linarith

theorem scale_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (g : HField) : scaleField t (scaleField s g) = scaleField (s * t) g := by
  obtain ⟨h1, h2⟩ := N36_2Fin.Scl.bij_scale hs
  obtain ⟨k1, k2⟩ := N36_2Fin.Scl.bij_scale ht
  show pullAdd hWin _ (0 : ℂ → ℝ) (pullAdd hWin _ (0 : ℂ → ℝ) g) = pullAdd hWin _ (0 : ℂ → ℝ) g
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := (0 : ℂ → ℝ)) (b := (0 : ℂ → ℝ)) h1 h2.injOn h2.mapsTo continuousOn_const k1 k2.injOn k2.mapsTo continuousOn_const]
  congr 1
  · funext z; show (s : ℂ) * (t * z) = ((s * t : ℝ) : ℂ) * z; push_cast; ring
  · funext z; simp

/-- The boundary value for almost all scales. -/
def Pn (K : ℝ) (g : HField) : Prop := ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → Pn₀ K (scaleField t g)

theorem pn_ae (hF : N48_3Fin.Fill K (plainFill K)) (hK : 0 < K) : ∀ᵐ g ∂(criticalPair K).field K, Pn K g := by
  obtain ⟨B, -, h1, h2⟩ := bad_set hF hK (pn₀_ae hK)
  filter_upwards [h2] with g hg
  filter_upwards [hg] with t ht h0
  exact (h1 t g h0 ht).1

theorem Pn.scale {g : HField} (h : Pn K g) {s : ℝ} (hs : 0 < s) : Pn K (scaleField s g) := by
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ).map (s * ·), 0 < t → Pn₀ K (scaleField t g) := by
    rw [Real.map_volume_mul_left hs.ne']; exact Measure.ae_smul_measure h _
  filter_upwards [ae_of_ae_map (measurable_const_mul s).aemeasurable h1] with t ht h0
  rw [scale_scale hs h0]
  exact ht (mul_pos hs h0)

theorem Pn.shift {g : HField} {c : ℝ} (h : Pn K g) (h' : Pn K (shift g c)) : c = 0 := by
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → c = 0 := by
    filter_upwards [h, h'] with t h1 h2 h0
    have h3 := h2 h0
    rw [scale_shift h0] at h3
    exact pn₀_shift (h1 h0) h3
  by_contra hc
  have h2 : Ioi (0 : ℝ) ⊆ {t | ¬(0 < t → c = 0)} := fun t ht hh => hc (hh ht)
  have h3 := measure_mono_null h2 (ae_iff.1 h1)
  simp at h3

end IGBlueprint.Lib.N50_2Fin.LowY
