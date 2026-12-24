import IGBlueprint.Lib.N79_1DkfGph
import IGBlueprint.Lib.N79_1DkfGrn
import IGBlueprint.Lib.N80_5FinGan
import IGBlueprint.Lib.N79_1Select

/-!
# Node 79.1: the cut grown along the first line

`growthCut_prefix`: a cut grown along a piece of a line is grown along the line. `growthCut_same`: on almost every field all lines give one cut of each modulus.
`growChoice`: the grown cut is a measurable function of the field. The stopped lines are measurable; growth along a line is an analytic relation, so it has a
measurable choice for each of the lines; at almost every field these choices are equal from some line on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMeas

variable {p : PairParameters} {I : AnnularCut}

/-- **A cut grown along a piece of a line is grown along the line.** -/
theorem growthCut_prefix {A B : Curve} {s : ℝ} {J : AnnularCut} (hA : A.start ≠ A.finish) (hAB : A.Prefix B) (h : I.growthCut A s J) : I.growthCut B s J := by
  obtain ⟨τ, hτ, he⟩ := hAB
  obtain ⟨ho, hm, hmod, ht, hst, T, hT, hstub, hg⟩ := h
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h0 => hA ?_
    subst he
    rw [N31_6.finish_part, ← h0]
    show (B.part 0 0).run 0 = _
    rw [N1_1.part_run B ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, mul_zero]
  have hpp : A.part 0 T = B.part 0 (τ * T) := by
    rw [← he]
    exact N1_1.part_part B hτ ⟨hT.1.le, hT.2.le⟩
  rw [hpp] at hstub hg
  exact ⟨ho, hm, hmod, ht, hst, τ * T, ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩, hstub, hg⟩

theorem start_ne {h : Fld I.window} {s : Bool} {A : Curve} (hA : I.lineBefore p h s A) : A.start ≠ A.finish := fun e => by
  obtain ⟨w, hw, e1⟩ := hA.2.2.1
  rw [← e, hA.2.1] at e1
  have h1 : w = (if s then I.force else I.driver) * Complex.I := OnePoint.coe_injective e1
  rw [h1] at hw
  simp at hw

/-- On almost every field, all first lines give at most one cut of each modulus. -/
theorem growthCut_same (hp : p.good) (hI : I.marked) (hs : I.separated) : ∀ᵐ h ∂I.gaussian p, ∀ s J J', I.grownIn p h s J → I.grownIn p h s J' → J = J' := by
  filter_upwards [linesNested p I hp hI hs false, linesDriven p I hp hI hs] with h hn hd s J J' hJ hJ'
  obtain ⟨A, hA, hJ⟩ := hJ
  obtain ⟨A', hA', hJ'⟩ := hJ'
  exact QGrow.growth_det p I J J' h s A A' hI hs hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hJ hJ'

/-- The levels of the stopped lines, from some number on. -/
theorem levels (hm : 0 < I.modulus) : ∃ N : ℕ, ∀ n : ℕ, 1 / (((N + n : ℕ) : ℝ) + 1) < I.modulus := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hm
  refine ⟨N, fun n => lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN⟩
  push_cast; linarith [n.cast_nonneg (α := ℝ)]

/-- Every line is a piece of the stopped lines from some number on. -/
theorem prefix_late {h : Fld I.window} (hm : 0 < I.modulus) (hn : ∀ A B, I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    {N : ℕ} {F : ℕ → Curve} (hF : ∀ n, I.lineBefore p h false (F n) ∧ ∃ w, (F n).finish = pt w ∧ w.re = I.modulus - 1 / (((N + n : ℕ) : ℝ) + 1))
    {A : Curve} (hA : I.lineBefore p h false A) : ∀ᶠ n in atTop, A.Prefix (F n) := by
  obtain ⟨M, hM, hb⟩ := QLines.trace_bound I hm A hA.2.2.2.1
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
  filter_upwards [h1.eventually (gt_mem_nhds (sub_pos.2 hM))] with n h2
  simp only [Function.comp_apply] at h2
  rw [Nat.add_comm] at h2
  rcases hn A (F n) hA (hF n).1 with h3 | ⟨u, hu, e⟩
  · exact h3
  · exfalso
    obtain ⟨w, hw, hr⟩ := (hF n).2
    have h4 : pt w ∈ A.trace := ⟨u, hu, by rw [← hw, ← e, N31_6.finish_part]⟩
    linarith [hb w h4]

/-- **The grown cut of modulus `s` as a measurable function of the field.** -/
theorem growChoice (hp : p.good) (hI : I.marked) (hs : I.separated) (hl : LevelLines p I) {s : ℝ} (hsm : s ∈ Ioo 0 I.modulus) :
    ∃ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) ∧ ∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
  have : Nonempty AnnularCut := ⟨I⟩
  obtain ⟨N, hN⟩ := levels hm
  choose L hL hae using fun n => hl false (N + n) (hN n)
  obtain ⟨Y, mY, sY, Q, hQ, hiff⟩ := QMeas.growthAnalytic
  have hQ' : MeasurableSet {z : (Curve × AnnularCut) × Y | ((((I, s), z.1.1), z.1.2), z.2) ∈ Q} :=
    hQ.preimage (((((measurable_const.prodMk measurable_const).prodMk measurable_fst.fst).prodMk measurable_fst.snd)).prodMk measurable_snd)
  obtain ⟨G, hG, hsel⟩ := N79_1Select.exists_select hQ' fun n : ℕ => (I.gaussian p).map (L n)
  have hsel' : ∀ᵐ h ∂I.gaussian p, ∀ n, (∃ J y, ((((I, s), L n h), J), y) ∈ Q) → ∃ y, ((((I, s), L n h), G (L n h)), y) ∈ Q :=
    ae_all_iff.2 fun n => ae_of_ae_map (hL n).aemeasurable (hsel n)
  have key : ∀ᵐ h ∂I.gaussian p, ∃ J, I.grownIn p h s J ∧ ∀ᶠ n in atTop, G (L n h) = J := by
    filter_upwards [hsel', ae_all_iff.2 hae, linesNested p I hp hI hs false, linesDriven p I hp hI hs, growthCut_same hp hI hs] with h h1 h2 h3 h4 h5
    have h6 : ∀ n, I.lineBefore p h false (L n h) ∧ ∃ w, (L n h).finish = pt w ∧ w.re = I.modulus - 1 / (((N + n : ℕ) : ℝ) + 1) := fun n => ⟨(h2 n).1, (h2 n).2.1⟩
    obtain ⟨A, J, hA, hJ⟩ := QGrown.grown_exists I hI hs (I.lineBefore p h false) (fun x hx => by
      have h7 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
      obtain ⟨n, hn⟩ := (h7.eventually (gt_mem_nhds (sub_pos.2 hx))).exists
      simp only [Function.comp_apply] at hn
      rw [Nat.add_comm] at hn
      obtain ⟨h8, w, hw, hr⟩ := h6 n
      refine ⟨L n h, h8, ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1⟩, h4 _ h8, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [show value ((L n h).run 1) = w from congrArg value hw, hr]
      linarith) s hsm
    refine ⟨J, ⟨A, hA, hJ⟩, ?_⟩
    filter_upwards [prefix_late hm h3 h6 hA] with n hn
    have hb : ∀ J, I.growthCut (L n h) s J ↔ ∃ y, ((((I, s), L n h), J), y) ∈ Q := fun J =>
      hiff I J s (L n h) hI ⟨(h6 n).1.1, (h6 n).1.2.1, (h6 n).1.2.2.1, (h6 n).1.2.2.2.1⟩
    obtain ⟨y, hy⟩ := (hb J).1 (growthCut_prefix (start_ne hA) hn hJ)
    exact h5 s _ _ ⟨_, (h6 n).1, (hb _).2 (h1 n ⟨J, y, hy⟩)⟩ ⟨A, hA, hJ⟩
  obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real AnnularCut
  have hF : ∃ F : Fld I.window → AnnularCut, ∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h) ∧ ∀ᶠ n in atTop, G (L n h) = F h := by
    refine ⟨fun h => Classical.epsilon fun J => I.grownIn p h s J ∧ ∀ᶠ n in atTop, G (L n h) = J, key.mono fun h hh => ?_⟩
    exact Classical.epsilon_spec (p := fun J => I.grownIn p h s J ∧ ∀ᶠ n in atTop, G (L n h) = J) hh
  obtain ⟨F, hF⟩ := hF
  refine ⟨F, he.aemeasurable_comp_iff.1 ?_, hF.mono fun _ h => h.1⟩
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n h => e (G (L n h))) (fun n => (he.measurable.comp (hG.comp (hL n))).aemeasurable) (hF.mono fun h hh => ?_)
  exact tendsto_const_nhds.congr' (hh.2.mono fun n hn => by simp only [Function.comp_apply, hn])

end IGBlueprint.Lib.N79_1Dkf
