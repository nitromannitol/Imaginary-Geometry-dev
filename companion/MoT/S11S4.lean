import MoT.S11S4B
import MoT.S11S1C

/-!
# 11.S4: the lengths of `H` and `J` on the forced slit (text §11.2, `13-roots.tex` 168 to 177)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11S4

open MoT.Anc MoT.Sk03 MoT.Sk11

variable {γ w : ℝ}

/-- All insertions of the slit are below `Q`. -/
theorem insertions (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : alphaS γ w < Q γ ∧ -(2 / γ) < Q γ ∧ thetaS γ w < Q γ := by
  have h0 := hγ.1
  have h2 : 0 < 2 / γ := by positivity
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have h1 : alphaS γ w < Q γ := by
    rw [hQ, alphaS, div_lt_iff₀ h0]
    have : (2 / γ + γ / 2) * γ = 2 + γ ^ 2 / 2 := by field_simp
    rw [this]; linarith
  exact ⟨h1, by rw [hQ]; linarith, by unfold thetaS; linarith⟩

theorem open_offTwo : IsOpen offTwo := (Set.toFinite _).isClosed.isOpen_compl

theorem cont_mean : ContinuousOn (meanS γ w) (points hWin ∪ onLine offTwo) := by
  have h1 := cont_log (2 / γ) 0 (J := offTwo) (by simp [offTwo])
  have h2 := cont_log (alphaS γ w) 1 (J := offTwo) (by simp [offTwo])
  have h3 := h1.sub h2
  refine h3.congr fun z _ => ?_
  simp [meanS]

/-- `c log|x + b|` is bounded above on a compact interval without `-b`. -/
theorem bdd_log (c b R : ℝ) (hR : R < |b|) : ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → c * Real.log ‖(x : ℂ) + b‖ ≤ M := by
  have hc : ContinuousOn (fun x : ℝ => c * Real.log ‖(x : ℂ) + b‖) (Icc (-R) R) := by
    refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx => norm_ne_zero_iff.2 fun h => ?_)
    have h1 : x = -b := by
      have : ((x + b : ℝ) : ℂ) = 0 := by push_cast; exact h
      linarith [Complex.ofReal_eq_zero.1 this]
    have h2 := abs_le.2 hx
    rw [h1, abs_neg] at h2
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨M, fun x hx => hM ⟨x, abs_le.1 hx, rfl⟩⟩

/-- **Finite length of `H`** on bounded intervals, also through `-1` and `0`. -/
theorem fin_H (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → HField}
    (hg : S03F1.IsFree hWin S03F1.kerH P g) :
    ∀ᵐ ω ∂P, ∀ x x' : ℝ, edgeLen γ offTwo (g ω + regular hWin (meanS γ w)) (Icc x x') < ⊤ := by
  obtain ⟨hα, h2, -⟩ := insertions hγ hw
  obtain ⟨M₀, hM₀⟩ := bdd_log (-alphaS γ w) 1 (1 / 2) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := bdd_log (2 / γ) (-1) (1 / 2) (by norm_num)
  have c0 := cont_log (-alphaS γ w) 1 (J := {x | x + (0 : ℝ) ∈ offTwo}) (by simp [offTwo])
  have c1 := cont_log (2 / γ) (-1) (J := {x | x + (-1 : ℝ) ∈ offTwo}) (by simp [offTwo])
  have R0 := root_fin hγ h2 hg 0 open_offTwo (by simp [offTwo]) (cont_mean (γ := γ) (w := w)) (R := 1 / 2)
    (fun z _ => by simp [meanS]; ring) c0 hM₀
  have R1 := root_fin hγ hα hg (-1) open_offTwo (by simp [offTwo]) (cont_mean (γ := γ) (w := w)) (R := 1 / 2)
    (fun z _ => by simp [meanS]; ring) c1 hM₁
  filter_upwards [good_free hγ hg, R0, R1] with ω H1 F0 F1 x x'
  have HH := (((H1.sub hγ open_offTwo (subset_univ offTwo)).1).add hγ (cont_mean (γ := γ) (w := w))).1
  have hcp : ∀ a b : ℝ, (∀ t ∈ Icc a b, t ≠ -1 ∧ t ≠ 0) → edgeLen γ offTwo (g ω + regular hWin (meanS γ w)) (Icc a b) < ⊤ :=
    fun a b hab => HH.good.lim.2.1 _ isCompact_Icc fun t ht => by simpa [offTwo] using hab t ht
  have C1 := hcp x (-3 / 2) fun t ht => ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have C2 := hcp (1 / 2) x' fun t ht => ⟨by linarith [ht.1], by linarith [ht.1]⟩
  have hsub : Icc x x' ⊆ (Icc x (-3 / 2) ∪ Icc (1 / 2) x') ∪ (Icc (0 - 1 / 2) (0 + 1 / 2) ∪ Icc (-1 - 1 / 2) (-1 + 1 / 2)) := fun t ht => by
    simp only [mem_union, mem_Icc]
    rcases le_total t (-3 / 2) with h | h
    · exact Or.inl (Or.inl ⟨ht.1, h⟩)
    rcases le_total (1 / 2) t with h' | h'
    · exact Or.inl (Or.inr ⟨h', ht.2⟩)
    rcases le_total t (-1 / 2) with h3 | h3
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨C1, C2⟩)
  · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨F0, F1⟩)

/-- The clauses about `K₀ = G - θ_* log|z|`: good off `0`, finite on bounded intervals. -/
theorem fin_K (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}
    (hG : S03F1.IsFree hWin S03F1.kerH P G) :
    ∀ᵐ ω ∂P, Good γ {0}ᶜ (fieldK γ w (G ω)) ∧ ∀ R : ℝ, edgeLen γ {0}ᶜ (fieldK γ w (G ω)) (Icc (-R) R) < ⊤ := by
  have hl : ContinuousOn (fun z : ℂ => -thetaS γ w * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
    simpa using cont_log (-thetaS γ w) 0 (J := {0}ᶜ) (by simp)
  have R0 := fun n : ℕ => root_fin hγ (insertions hγ hw).2.2 hG 0 isOpen_compl_singleton (by simp) hl (v := fun _ => 0) (R := n) (M := 0)
    (fun z _ => by simp) continuousOn_const fun _ _ => le_rfl
  filter_upwards [good_free hγ hG, ae_all_iff.2 R0] with ω H1 F0
  refine ⟨(((H1.sub hγ isOpen_compl_singleton (subset_univ ({0}ᶜ : Set ℝ))).1).add hγ hl).1, fun R => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact (measure_mono (Icc_subset_Icc (by linarith) (by linarith))).trans_lt (F0 n)

/-- `H - m` is a free field. -/
theorem free_of_lawS {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → HField} {σ : Test hWin} (hσ : ∫ z, σ z = 1)
    (hP : IsProbabilityMeasure P) (hH : HasLawOn P H (lawS γ w σ)) :
    S03F1.IsFree hWin S03F1.kerH P fun ω => H ω + -regular hWin (meanS γ w) := by
  have hm : AEMeasurable (fun ω => H ω + -regular hWin (meanS γ w)) P := (meas_add _).comp_aemeasurable hH.1
  have e : P.map (fun ω => H ω + -regular hWin (meanS γ w)) = gaussField hWin (S03F1.pinT S03F1.kerH σ) := by
    have h1 : P.map (fun ω => H ω + -regular hWin (meanS γ w)) = (P.map H).map fun h => h + -regular hWin (meanS γ w) := by
      rw [AEMeasurable.map_map_of_aemeasurable (meas_add _).aemeasurable hH.1]; rfl
    rw [h1, hH.2, lawS, Measure.map_map (meas_add _) (meas_add _)]
    have h2 : ((fun h : HField => h + -regular hWin (meanS γ w)) ∘ fun G => G + regular hWin (meanS γ w)) = id := by
      funext G; exact add_neg_cancel_right _ _
    rw [h2, Measure.map_id]
  obtain ⟨P', hP'⟩ := S03F1.exists_free .half
  have h3 := S03F1.isGaussField_of_exists (S03F1.free_pin_smooth .half σ hσ hP')
  rw [← e] at h3
  exact free_smooth ((S03F1.isGauss_iff_law hm).2 h3)

/-- **11.S4.** The lengths of `H` and `J` exist off their logarithms, follow all charts at once, and are finite through `-1`, `0` and `y`. -/
theorem slit_len : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ),
    ∀ᵐ ω ∂P, SlitLen γ w σ (S ω) (G ω) := by
  intro γ w hγ hw Ω _ P S G σ hS
  have hP := hS.field.prob
  have hH := (MoT.S11S1.prezip_law_aux hγ hw hS).2.2
  have hg := free_of_lawS hS.mass hP hH
  filter_upwards [good_free hγ hg, fin_H hγ hw hg, fin_K hγ hw (free_semi hS.field)] with ω H1 F1 HK
  have HH := (((H1.sub hγ open_offTwo (subset_univ offTwo)).1).add hγ (cont_mean (γ := γ) (w := w))).1
  simp only [neg_add_cancel_right] at HH F1
  set C := pinC γ w σ (S ω) (G ω) with hC
  have hc : ContinuousOn (fun _ : ℂ => -C) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const
  have HJ : Good γ {0}ᶜ (fieldJ γ w σ (S ω) (G ω)) := (HK.1.add hγ hc).1
  have e2 : edgeLen γ offTwo (fieldS γ w σ (S ω) (G ω)) = qLenOn γ offTwo (fieldS γ w σ (S ω) (G ω)) := edgeLen_half _ _ _
  have e0 : edgeLen γ {0}ᶜ (fieldJ γ w σ (S ω) (G ω)) = qLen γ (fieldJ γ w σ (S ω) (G ω)) := edgeLen_half _ _ _
  refine ⟨?_, e2 ▸ HH.supp, HH.rule hγ, fun x x' => e2 ▸ F1 x x', ?_, e0 ▸ HJ.supp, HJ.rule hγ, fun x x' => ?_⟩
  · have := HH.good.lim
    rwa [e2, edgeSeq_half] at this
  · have := HJ.good.lim
    rwa [e0, edgeSeq_half] at this
  · rw [← e0]
    refine (measure_mono (t := Icc (-max |x| |x'|) (max |x| |x'|)) fun t ht => abs_le.1 (abs_le_max_abs_abs ht.1 ht.2)).trans_lt ?_
    exact HK.1.add_fin hγ hc measurableSet_Icc (M := -C) (fun _ _ => le_rfl) (HK.2 _)

end MoT.S11S4
