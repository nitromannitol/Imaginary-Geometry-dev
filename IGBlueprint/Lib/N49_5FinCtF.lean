import IGBlueprint.Lib.N49_5FinCtE

/-!
# Node 49.5: the step `CutStep`

The law of the path behind the full fusion depends on the side only (`law_side`), and the targets near `u` have the full fusion of `u`. So the
probability that the late labels have no cut in the window `(1/(m+1), η)` is small for large `m`, uniformly in the label (`side_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N51_1Fin

variable {K : ℝ} {w : Word} {u : ℂ} {δ δ' η η' : ℝ}

theorem Evw.anti (h : δ' ≤ δ) {r : Radial} (hr : r ∈ Evw δ η) : r ∈ Evw δ' η := fun k => by
  obtain ⟨a, b, h1, h2, m, h3, h4, h5⟩ := hr k
  exact ⟨a, b, h1, h2, m, h3, h4, h.trans h5⟩

theorem Win.mono (h : η ≤ η') {X : Curve} (hX : Win δ η X) : Win δ η' X := by
  obtain ⟨t, h1, h2, h3, h4⟩ := hX
  exact ⟨t, h1, h2, fun s hs => (h3 s hs).trans h, h4⟩

/-- **Fatou.** If each late event has probability at most `ε`, so has the event that all late events happen. -/
theorem fatou {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℕ → Set Ω} {ε : ℝ≥0∞} (h : ∀ n, P (B n) ≤ ε) :
    P {x | ∀ᶠ n in atTop, x ∈ B n} ≤ ε := by
  have e : {x | ∀ᶠ n in atTop, x ∈ B n} = ⋃ k : ℕ, {x | ∀ n, k ≤ n → x ∈ B n} := by
    ext x; simp only [mem_iUnion]; exact eventually_atTop
  have hm : Monotone fun k : ℕ => {x | ∀ n, k ≤ n → x ∈ B n} := fun a b hab x hx n hn => hx n (hab.trans hn)
  rw [e, hm.measure_iUnion]
  exact iSup_le fun k => (measure_mono (t := B k) fun x (hx : ∀ n, k ≤ n → x ∈ B n) => hx k le_rfl).trans (h k)

/-- **One side.** -/
theorem side_cut (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) {v : ℕ → ℂ} (hv : ∀ n, v n ∈ H) (s : Side)
    (hs : s.rootLaw K {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} = 0) (hf : IsFiniteMeasure (s.rootLaw K)) :
    ∀ᵐ g ∂w.field K, (∀ᶠ n in atTop, Fusion.side (fusedAt K w g (v n)) = s) →
      ∃ m : ℕ, ∃ᶠ n in atTop, rst' K w (v n) g ∈ Evw (1 / ((m : ℝ) + 1)) η := by
  have hK0 : 0 < K := by linarith [hK.1]
  let C : ℕ → Set HField := fun m => {h | rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η}
  have hC : ∀ m, MeasurableSet (C m) := fun m => ((meas_rI hK0 s) (meas_Evw _ _)).compl
  have hanti : Antitone C := fun a b hab h hh hm => by
    have h1 : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact hh (Evw.anti (one_div_le_one_div_of_le (by positivity) (by linarith)) hm)
  have hlim : Tendsto (fun m => s.rootLaw K (C m)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := s.rootLaw K) (fun m => (hC m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ m, C m) = {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} := by ext h; simp only [mem_iInter]; rfl
    rwa [h2, hs] at h1
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  let B : ℕ → ℕ → Set HField := fun m n => {g | Fusion.side (fusedAt K w g (v n)) = s ∧ Fusion.unsigned (fusedAt K w g (v n)) ∈ C m}
  have hB : ∀ m n, w.field K (B m n) ≤ s.rootLaw K (C m) := fun m n => by
    show w.field K {g | _ ∧ _} ≤ _
    rw [law_side h35 hK hw (hv n) s (hC m)]
    exact mul_le_of_le_one_left' prob_le_one
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' hlim fun m => (measure_mono ?_).trans (fatou (hB m))) bot_le
  intro g hg
  have hg' := not_forall.1 hg
  obtain ⟨h1, h2⟩ := hg'
  push Not at h2
  have h3 := h2 m
  show ∀ᶠ n in atTop, g ∈ B m n
  filter_upwards [h1, h3] with n a b
  refine ⟨a, fun hm => b ?_⟩
  unfold rst'
  rwa [a]

/-- **The step `CutStep`.** -/
theorem cutStep : CutStep := by
  intro h35 K w hK hw z hz hE u hu v hv hl
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  -- the sides which occur
  have key : ∀ s : Side, w.field K {g | Fusion.side (fusedAt K w g u) = s} ≠ 0 → ∀ η : ℝ, 0 < η →
      s.rootLaw K {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} = 0 := by
    intro s hs η hη
    obtain ⟨i, hi⟩ : ∃ i, w.field K {g | Fusion.side (fusedAt K w g (z i)) = s} ≠ 0 := by
      by_contra hn
      push Not at hn
      refine hs ?_
      have h1 : ∀ᵐ g ∂w.field K, ¬Fusion.side (fusedAt K w g u) = s := by
        have h2 : ∀ᵐ g ∂w.field K, ∀ i, ¬Fusion.side (fusedAt K w g (z i)) = s := ae_all_iff.2 fun i => by
          rw [ae_iff]; simpa only [not_not] using hn i
        have h3 : ∀ᵐ g ∂w.field K, ∀ i, pt (z i) ∈ Fusion.cell (fusedAt K w g u) → Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g (z i)) :=
          ae_all_iff.2 fun i => N51_1Fin.sameStep h35 K w hK hw u hu (z i) (hzH i)
        filter_upwards [h2, h3, aft_ae h35 hK hw hu] with g a b c e
        have hO : IsOpen (pt ⁻¹' Fusion.cell (fusedAt K w g u)) := (Tre.atPoint_open (B := Fusion.past (fusedAt K w g u)) (q := u)).preimage OnePoint.continuous_coe
        obtain ⟨y, hy, i, rfl⟩ := mem_closure_iff.1 (hz.1.2 (show u ∈ points hWin from hu)) _ hO c.mem
        exact a i ((b i hy).2.2.1.symm.trans e)
      rw [ae_iff] at h1; simpa only [not_not] using h1
    exact ev_side h35 hK hw (hzH i) (hE i) hi hη
  have hfin : ∀ s : Side, IsFiniteMeasure (s.rootLaw K) := fun s => by
    have hK0 : 0 < K := by linarith [hK.1]
    have h0 : IsProbabilityMeasure (N49_2Fin.JR K s) := N15_8Fin.isProb_field K _
    have h1 := (N49_2Fin.law_root (s := s) hK0 0).2
    have h2 : (s.rootLaw K).map (rootSigned K 0) univ = 1 := by rw [h1]; exact measure_univ
    rw [Measure.map_apply_of_aemeasurable (N49_2Fin.law_root (s := s) hK0 0).1 MeasurableSet.univ, preimage_univ] at h2
    refine ⟨?_⟩
    rw [h2]; exact ENNReal.one_lt_top
  have h1 : ∀ s : Side, ∀ᵐ g ∂w.field K, ∀ j : ℕ, Fusion.side (fusedAt K w g u) = s → (∀ᶠ n in atTop, Fusion.side (fusedAt K w g (v n)) = s) →
      ∃ m : ℕ, ∃ᶠ n in atTop, rst' K w (v n) g ∈ Evw (1 / ((m : ℝ) + 1)) (1 / ((j : ℝ) + 2)) := fun s => by
    by_cases hs : w.field K {g | Fusion.side (fusedAt K w g u) = s} = 0
    · have h2 : ∀ᵐ g ∂w.field K, ¬Fusion.side (fusedAt K w g u) = s := by rw [ae_iff]; simpa only [not_not] using hs
      filter_upwards [h2] with g a j b
      exact absurd b a
    · refine ae_all_iff.2 fun j => ?_
      filter_upwards [side_cut h35 hK hw (fun n => (hv n).1) s (key s hs (1 / ((j : ℝ) + 2)) (by positivity)) (hfin s)] with g a _ b
      exact a b
  have h3 : ∀ᵐ g ∂w.field K, ∀ n, pt (v n) ∈ Fusion.cell (fusedAt K w g u) → Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g (v n)) :=
    ae_all_iff.2 fun n => N51_1Fin.sameStep h35 K w hK hw u hu (v n) (hv n).1
  filter_upwards [h1 .left, h1 .right, h3, aft_ae h35 hK hw hu, ae_all_iff.2 fun n => aft_ae h35 hK hw (hv n).1] with g a1 a2 a3 a4 a5 η hη
  have hO : IsOpen (Fusion.cell (fusedAt K w g u)) := Tre.atPoint_open (B := Fusion.past (fusedAt K w g u)) (q := u)
  have hsame : ∀ᶠ n in atTop, Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g (v n)) :=
    (hl.eventually ((hO.preimage OnePoint.continuous_coe).mem_nhds a4.mem)).mono fun n hn => a3 n hn
  obtain ⟨c, hc, hball⟩ := ball_in hO a4.mem
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  have hj' : 1 / ((j : ℝ) + 2) ≤ η := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hj.le
  have hj1 : 1 / ((j : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0:ℝ) ≤ j := j.cast_nonneg
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∃ᶠ n in atTop, rst' K w (v n) g ∈ Evw (1 / ((m : ℝ) + 1)) (1 / ((j : ℝ) + 2)) := by
    rcases hs : Fusion.side (fusedAt K w g u) with _ | _
    · exact a1 j hs (hsame.mono fun n hn => hn.2.2.1.symm.trans hs)
    · exact a2 j hs (hsame.mono fun n hn => hn.2.2.1.symm.trans hs)
  refine ⟨c * (1 / ((m : ℝ) + 1)), by positivity, (hm.and_eventually (hsame.and (hl.eventually hball))).mono ?_⟩
  rintro n ⟨b1, b2, b3⟩
  have h := a5 n
  have hb := b3 (hv n).1 _ _ (fun _ hx => RadSew.radialDomain_subset_D hx) (b2.1.trans h.cell)
  have h4 := cv_tail h.gen h.gen' h.later hc hb hj1 (Evw.cv h.whole' h.gen' (by positivity) b1)
  have h5 := (win_of h.whole h.gen hj1 h4).mono hj'
  have e : fullLift K w (v n) g = liftC (radialTarget K w (v n) g) := trace_eq h.whole h.gen _ h.start
  rwa [e]

end IGBlueprint.Lib.N49_5Fin
