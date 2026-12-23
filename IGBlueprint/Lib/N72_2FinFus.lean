import IGBlueprint.Lib.N72_2FinNoz
import IGBlueprint.Lib.N47_2FinFus

/-!
# Node 72.2, no full fusion: finite radial words with an angular drift

The restart argument of 47.2 (`N47_2FinFus`) for the laws `radial q μ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin N20_1Z InteractingSLE.Sec2.Assembly

variable {a b : CircleWord} {ε q μ : ℝ}

section Systems

variable {r : Radial} {B : Angle} {m i₀ : a.Idx}

/-- The gaps are a system. -/
theorem sys_top' (hq : 0 ≤ q) (h : Run a q μ r B) (hc : ∀ t, Cls a ε (r.atCut a t)) (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) :
    Sys a.ρ (-Real.sqrt q) ε m i₀ (r.gap a) (fun t => B t + Real.sqrt q * μ * t) :=
  ⟨h.cont, h.mem, fun i t => ⟨h.mono _ _ t (hi i), h.mono _ _ t (hm i)⟩, h.nc, fun i t => by
    have := h.eq i t; have h2 := Real.mul_self_sqrt hq; linear_combination this + μ * t * h2, fun t y => cut_low (hc t) y⟩

/-- The reflected gaps are a system. -/
theorem sys_bot' (hq : 0 ≤ q) (h : Run a q μ r B) (hc : ∀ t, Cls a ε (r.atCut a t)) (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) :
    Sys a.ρ (Real.sqrt q) ε i₀ m (fun i t => 2 * π - r.gap a i t) (fun t => B t + Real.sqrt q * μ * t) := by
  refine ⟨fun i => continuous_const.sub (h.cont i), fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun t y => ?_⟩
  · have := h.mem i t; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · exact ⟨sub_le_sub_left (h.mono _ _ t (hm i)) _, sub_le_sub_left (h.mono _ _ t (hi i)) _⟩
  · obtain ⟨h1, h2, h3⟩ := h.nc i t
    refine ⟨h1.mono fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩, h3, ?_⟩
    simpa using h2
  · have := h.eq i t
    have h2 := Real.mul_self_sqrt hq
    simp only [cotInt_refl, mul_neg, Finset.sum_neg_distrib]
    linear_combination (-1 : ℝ) * this - μ * t * h2
  · refine (cut_high (hc t) (2 * π - y)).trans_eq (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
    constructor <;> intro h <;> linarith

end Systems

/-- **One start.** The observed gap `f` is the last gap or the reflected first gap. -/
theorem ae_start' (hq : 1 ≤ q) (hε : 0 < ε) (hb : Cls a ε b) (htot : q / 2 - 2 ≤ a.total) {f : Radial → Angle} {e : ℝ}
    (he : e ^ 2 = q) {m i₀ : a.Idx} {X : a.Idx → Radial → Angle} (hf : f = X m) (hXo : ∀ i, Obs (X i))
    (hXc : ∀ i r, Continuous r.W → (∀ i, Continuous (r.V i)) → Continuous (X i r)) {s : ℝ}
    (hs : ∀ r, r.atCut a 0 = b → X m r 0 = s)
    (hS : ∀ (r : Radial) (B : Angle), Run a q μ r B → (∀ t, Cls a ε (r.atCut a t)) → Sys a.ρ e ε m i₀ (fun i => X i r) (fun t => B t + Real.sqrt q * μ * t)) :
    ∀ᵐ r ∂radial q μ b, f r 0 ∈ Ioo 0 (y₀ a.ρ) → ¬∃ t, f r t = 0 ∧ ∀ u ≤ t, f r u < y₀ a.ρ := by
  have hq0 : 0 < q := one_pos.trans_le hq
  by_cases hs0 : s ∈ Ioo 0 (y₀ a.ρ)
  swap
  · filter_upwards [ae_good (μ := μ) hq0 hε hb] with r hr h
    rw [hf, hs r hr.2] at h; exact absurd h hs0
  obtain ⟨P, hP, F, Y, hY, hYc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq0 hb.ord (hb.not_killed hε)
  rw [← hL]
  refine N21_1Pair.ae_radial_of_experiment hY.2.1 hYc ?_
  have h1 := ae_no_zero' (P := P) (c := Real.sqrt q * μ) (𝓕 := F) (ρ := a.ρ) (e := e) (ε := ε) (m := m) (i₀ := i₀) (X := fun i t c => X i (Y c) t)
    (B := N21_1Pair.codeNoise) hY.2.2.1 N21_1Pair.continuous_codeNoise N21_1Pair.codeNoise_zero
    (fun i t => by
      obtain ⟨F1, k1, e1⟩ := hXo i t t le_rfl
      have hp : Measurable[F t] fun c => (Y c).past t := hY.2.2.2.1 t
      simp only [e1]; exact k1.comp hp)
    (fun i c => hXc i _ (hYc c).1 (hYc c).2)
    (by
      filter_upwards [hY.2.2.2.2] with c hc
      have hB := N21_1Pair.codeNoise_zero c
      have hl := life_eq_top hε hb hc hB
      exact hS _ _ (run_of_solves hb.sib hc hl hB) fun t => cls_cut hb hc hB (by rw [hl]; exact le_top))
    hε (by rw [he]; exact hq) (by rw [he]; exact htot) hs0.1
    (by
      filter_upwards [hY.2.2.2.2] with c hc
      refine hs _ ?_
      rw [← atCut_eq hb.sib]; exact N21_1Pair.radial_atCut_zero hc (N21_1Pair.codeNoise_zero c)) hs0.2
  filter_upwards [h1] with c hc _
  rw [hf]; exact hc

/-- **The restart**: the mean of the restarted laws over an event of the record. -/
theorem restart_eq' (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) (s : ℝ≥0) {A : Set (ℝ≥0 × Hist × CircleWord)}
    (hA : MeasurableSet A) {M : Set Radial} (hM : MeasurableSet M) :
    radial q μ b {r | r.record a s ∈ A ∧ r.rest s ∈ M} =
      ∫⁻ r in {r | r.record a s ∈ A}, radial q μ (r.atCut a s) M ∂radial q μ b := by
  have hG := N21_1Pair.radialMarkov_given_all (μ := μ) hq hb.ord (fun _ => s) (recordStop_const s)
  have hrec : ∀ r : Radial, r.record b s = r.record a s := fun r => by
    unfold Radial.record; rw [atCut_eq hb.sib]
  rw [Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [ae_good (μ := μ) hq hε hb] with r hr
    show (s : ℝ≥0∞) < r.life
    rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
  simp only [hrec] at hG
  exact hG.2.2.2.2 A M hA hM

/-- **All times.** -/
theorem ae_never' (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) {f : Radial → Angle} (hf : Obs f)
    (hfc : ∀ r, Good a ε q μ r → Continuous (f r)) (hfr : ∀ r (u t : ℝ≥0), f (r.rest u) t = f r (u + t))
    (hfa : ∀ (r r' : Radial) (s : ℝ≥0), r'.atCut a 0 = r.atCut a s → f r' 0 = f r s) (hfn : ∀ r, Good a ε q μ r → ∀ t, 0 ≤ f r t)
    {y : ℝ} (hy : 0 < y)
    (h : ∀ b, Cls a ε b → ∀ᵐ r ∂radial q μ b, f r 0 ∈ Ioo 0 y → ¬∃ t, f r t = 0 ∧ ∀ u ≤ t, f r u < y)
    (h0 : ∀ᵐ r ∂radial q μ b, 0 < f r 0) : ∀ᵐ r ∂radial q μ b, ∀ t, 0 < f r t := by
  -- the event of a collapse in `[0, c]` without a visit to `y`
  set M : ℚ≥0 → Set Radial := fun c => visitEv f 0 0 c \ visitEv f y 0 c with hM
  have hMm : ∀ c, MeasurableSet (M c) := fun c => (measurableSet_visitEv hf 0 0 c).diff (measurableSet_visitEv hf y 0 c)
  have hgood := ae_good (μ := μ) hq hε hb
  -- restarts at rational times
  have key : ∀ s c : ℚ≥0, ∀ᵐ r ∂radial q μ b, ¬(f r s ∈ Ioo 0 y ∧ r.rest s ∈ M c) := by
    intro s c
    obtain ⟨F, hF, hFe⟩ := hf s s le_rfl
    set A : Set (ℝ≥0 × Hist × CircleWord) := {p | F p.2.1 ∈ Ioo 0 y} with hA
    have hAm : MeasurableSet A := (hF.comp (measurable_fst.comp measurable_snd)) measurableSet_Ioo
    have h1 := restart_eq' (μ := μ) hq hε hb s hAm (hMm c)
    have h2 : radial q μ b {r | r.record a s ∈ A ∧ r.rest s ∈ M c} = 0 := by
      rw [h1]
      refine le_antisymm ((lintegral_mono_ae ?_).trans_eq (lintegral_zero (μ := (radial q μ b).restrict _))) zero_le
      have hnull : NullMeasurableSet {r : Radial | r.record a s ∈ A} (radial q μ b) := by
        have : {r : Radial | r.record a s ∈ A} = {r | f r s ∈ Ioo 0 y} := by ext r; simp [hA, Radial.record, hFe]
        rw [this]
        have hm : Measurable fun r => f r s := by simp only [hFe]; exact hF.comp (measurable_past _)
        exact (hm measurableSet_Ioo).nullMeasurableSet
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem₀ hnull] with r hr hrA
      have hb' := hr.1.cut s
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).le
      filter_upwards [h _ hb', ae_good (μ := μ) hq hε hb'] with r' h1 h2
      rintro ⟨h3, h4⟩
      have hc := hfc r' h2.1
      obtain ⟨t, ht, h5⟩ := (mem_visitEv hc zero_le).1 h3
      have hno : ∀ u ≤ t, f r' u ≠ y := fun u hu he => h4 ((mem_visitEv hc zero_le).2 ⟨u, ⟨zero_le, hu.trans ht.2⟩, he⟩)
      have h6 : f r' 0 ∈ Ioo 0 y := by rw [hfa r r' s h2.2, hFe]; exact hrA
      refine h1 h6 ⟨t, h5, fun u hu => ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc (zero_le : 0 ≤ u) hc.continuousOn ⟨h6.2.le, hcon⟩
      exact hno v (hv.2.trans hu) he
    have h3 := measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [h3] with r hr hcon
    exact hr ⟨by show F (r.past s) ∈ Ioo 0 y; rw [← hFe]; exact hcon.1, hcon.2⟩
  have hall := ae_all_iff.2 fun s => ae_all_iff.2 fun c => key s c
  filter_upwards [hgood, hall, h0] with r hr h1 h2 t
  have hc := hfc r hr.1
  refine lt_of_le_of_ne (hfn r hr.1 t) fun h3 => ?_
  -- the first zero
  set S : Set ℝ≥0 := {u | f r u = 0} with hS
  have hSc : IsClosed S := isClosed_singleton.preimage hc
  have hSm : sInf S ∈ S := hSc.csInf_mem ⟨t, h3.symm⟩ (OrderBot.bddBelow _)
  set T := sInf S
  have hTpos : 0 < T := by
    refine pos_of_ne_zero fun h => ?_
    have : f r T = 0 := hSm
    rw [h] at this; exact h2.ne' this
  have hbef : ∀ u < T, 0 < f r u := fun u hu => lt_of_le_of_ne (hfn r hr.1 u) fun h =>
    absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ S from h.symm)) (not_le.2 hu)
  have hnear : ∀ᶠ u in 𝓝 T, f r u < y := hc.continuousAt.eventually (Iio_mem_nhds (by rw [show f r T = 0 from hSm]; exact hy))
  obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds hnear ⟨0, hTpos⟩
  obtain ⟨v, hv, hv2⟩ := exists_Ico_subset_of_mem_nhds hnear ⟨T + 1, lt_add_of_pos_right T one_pos⟩
  obtain ⟨s, hs1, hs2⟩ := nnrat_btwn hl
  have hsv : (s : ℝ≥0) < v := hs2.trans hv
  obtain ⟨c, hc1, hc2⟩ := nnrat_btwn (show T - s < v - s from tsub_lt_tsub_right_of_le hs2.le hv)
  have hcr : Continuous (f (r.rest s)) := by
    rw [show f (r.rest s) = fun t => f r (s + t) from funext (hfr r s)]
    exact hc.comp (continuous_const.add continuous_id)
  refine h1 s c ⟨⟨hbef s hs2, hl2 ⟨hs1, hs2.le⟩⟩, ?_, ?_⟩
  · refine (mem_visitEv hcr zero_le).2 ⟨T - s, ⟨zero_le, hc1.le⟩, ?_⟩
    rw [hfr, add_tsub_cancel_of_le hs2.le]; exact hSm
  · intro h4
    obtain ⟨u, hu, he⟩ := (mem_visitEv hcr zero_le).1 h4
    rw [hfr] at he
    have h5 : s + u < v := lt_tsub_iff_left.1 (hu.2.trans_lt hc2)
    have h6 : f r (s + u) < y := by
      rcases le_total (s + u) T with h | h
      · exact hl2 ⟨hs1.trans_le le_self_add, h⟩
      · exact hv2 ⟨h, h5⟩
    exact h6.ne he

end IGBlueprint.Lib.N72_2Fin
