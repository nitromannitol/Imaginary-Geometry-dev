import LQGMetric.Papers.CONF.S3D112M2
import MoT.S09B2AC
import MoT.S06O4
import MoT.S06P1BJ1
import MoT.S06O3

/-!
# Piece 9b2a, part F: Lemmas 6.1 and 6.2 for the pinned field

`known_at`: a random continuous function which is known, at a random point which is known, is known.
`cut_field`: for a field in the disk, free given `𝒟` with the mean of 7.2, and a chart known from `𝒟` with the free end of 6.2, there is a pin `c` for which
the field in the strip has good modes, `fresh` has the law of the mixed field, and `fresh` is independent of a σ-algebra which knows all modes at the cut.

Used from others: 6.O4 (`S06O4.beyond_cut_univ`), 6.J1 (`S06P1B.modes_random`), 6.O2, 6.O3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc6 S05M6

/-! ## A random function at a random point -/

theorem meas_at_pt {α : Type} [MeasurableSpace α] {f : α → ℂ → ℂ} {D : Set ℂ} (hf : ∀ z ∈ D, Measurable fun a => f a z) {p : α → ℂ}
    (hp : Measurable p) {C : Set α} (hC : MeasurableSet C) (h : ∀ a ∈ C, p a ∈ D ∧ ContinuousOn (f a) D) :
    Measurable fun a => if a ∈ C then f a (p a) else 0 := by
  rcases D.eq_empty_or_nonempty with h0 | h0
  · have e : (fun a => if a ∈ C then f a (p a) else 0) = fun _ => 0 := by
      funext a
      by_cases ha : a ∈ C
      · exact absurd (h a ha).1 (by simp [h0])
      · simp [ha]
    rw [e]; exact measurable_const
  have : Nonempty D := h0.to_subtype
  let q : ℕ → D := TopologicalSpace.denseSeq D
  have hex : ∀ (n : ℕ) (a : α), ∃ i, a ∉ C ∨ dist (p a) (q i) < 1 / ((n : ℝ) + 1) := fun n a => by
    by_cases ha : a ∈ C
    · obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq D).exists_dist_lt ⟨p a, (h a ha).1⟩ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨i, Or.inr hi⟩
    · exact ⟨0, Or.inl ha⟩
  let N : ℕ → α → ℕ := fun n a => Nat.find (hex n a)
  have hN : ∀ n, Measurable (N n) := fun n => measurable_find _ fun i =>
    hC.compl.union (measurableSet_lt (hp.dist measurable_const) measurable_const)
  have hg : ∀ n, Measurable fun a => if a ∈ C then f a (q (N n a)) else 0 := fun n =>
    Measurable.ite hC ((measurable_from_prod_countable_right (f := fun r : ℕ × α => f r.2 (q r.1)) fun i => hf _ (q i).2).comp
      ((hN n).prodMk measurable_id)) measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun a => ?_)
  by_cases ha : a ∈ C
  · simp only [ite_eq_left ha]
    refine ((h a ha).2 _ (h a ha).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (q _).2⟩)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact ((Nat.find_spec (hex n a)).resolve_left (not_not.2 ha)).le
  · simp only [ite_eq_right ha]; exact tendsto_const_nhds

theorem known_at {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ → ℂ} {D : Set ℂ}
    (hf : ∀ z ∈ D, KnownBy 𝒟 P fun ω => f ω z) {p : Ω → ℂ} (hp : KnownBy 𝒟 P p) (h : ∀ᵐ ω ∂P, p ω ∈ D ∧ ContinuousOn (f ω) D) :
    KnownBy 𝒟 P fun ω => f ω (p ω) := by
  have h1 := @meas_at_pt Ω (S05M6.star 𝒟 P) f D (fun z hz => (hf z hz).star) p hp.star {ω | p ω ∈ D ∧ ContinuousOn (f ω) D}
    (star_of_ae h) fun a ha => ha
  exact (knownBy_of_star h1).congr (h.mono fun ω hω => ite_eq_left hω)

/-! ## The field beyond the cut -/

theorem reg_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine S03S2.fext fun φ => ?_
  rw [S03S2.reg_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  simp only [zero_mul, integral_zero]; rfl

theorem front_not {F : ℂ → ℂ} {D : Window} (hF : Conf F quantumStrip D) {u : ℂ} (hu : u ∈ frontier (points D)) : u ∉ F '' points quantumStrip := by
  rintro ⟨z, hz, rfl⟩
  have h : F z ∈ points D ∩ frontier (points D) := ⟨hF.maps hz, hu⟩
  have h0 : points D ∩ frontier (points D) = ∅ := IsOpen.inter_frontier_eq D.isOpen
  rw [h0] at h
  exact h

theorem meas_seq {Ω : Type} {_ : MeasurableSpace Ω} {a : ℕ → Ω → ℝ} (h : ∀ n, Measurable (a n)) : Measurable fun ω n => a n ω :=
  measurable_pi_iff.2 h

/-- **6.1 and 6.2 for the field with a pin.** -/
theorem cut_field {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℂ → ℂ}
    {U V : Ω → ℂ} {g : Ω → Fld dWin} (hh : FreeGiven 𝒟 P dWin S03F1.kerD (fun ω => Anc6.Frame.disk.mean γ (w + 2) (U ω) (V ω)) g)
    (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) (hU : Measurable[𝒟] U) (hV : Measurable[𝒟] V)
    (hE : ∀ᵐ ω ∂P, FreeEnd .disk (F ω) (U ω) (V ω)) :
    ∃ c : Ω → ℝ, AEMeasurable c P ∧ AEMeasurable (fun ω => chg γ quantumStrip (F ω) (shift (g ω) (c ω))) P ∧
      (∀ᵐ ω ∂P, GoodModes (chg γ quantumStrip (F ω) (shift (g ω) (c ω)))) ∧
      HasLawOn P (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (shift (g ω) (c ω)))) mixField ∧
      ∃ 𝒪 : MeasurableSpace Ω, 𝒪 ≤ mΩ ∧
        (∀ n, ∃ a : Ω → ℝ, Measurable[𝒪] a ∧ (fun ω => mode n (chg γ quantumStrip (F ω) (shift (g ω) (c ω))) 0) =ᵐ[P] a) ∧
        Indep 𝒪 (MeasurableSpace.comap (fun ω => fresh (wedgeDrift γ w) (chg γ quantumStrip (F ω) (shift (g ω) (c ω)))) inferInstance) P := by
  have hP := hh.prob
  have hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip Anc6.Frame.disk.win := hE.mono fun _ h => h.conf
  have hg : AEMeasurable g P := by have := hh.meas; rwa [Measure.restrict_univ] at this
  have hcm : AEMeasurable (fun ω => pinC .disk (F ω) (g ω)) P := aemeasurable_pinC (D := .disk) hh.le hF hc hg
  have hsh : AEMeasurable (fun ω => shift (g ω) (pinC .disk (F ω) (g ω))) P := S03F1.aemeasurable_shift hg hcm
  have hh' : FreeGiven 𝒟 P dWin S03F1.kerD (fun ω => Anc6.Frame.disk.mean γ (w + 2) (U ω) (V ω))
      (fun ω => shift (g ω) (pinC .disk (F ω) (g ω))) :=
    ⟨hh.prob, hh.le, hh.event, by rwa [Measure.restrict_univ], fun φ hφ => by
      simpa only [S03F1.shift_eval, hφ, mul_zero, add_zero] using hh.char φ hφ⟩
  have hHm := aemeasurable_chg γ hsh hc fun z hz => (hF z hz).mono hh.le le_rfl |>.aemeasurable
  have hJ : FreeGivenOn 𝒟 P univ dWin S03F1.kerD
      (fun ω z => ∑ j : Fin 3, (![2 / γ, -((w + 2) / γ), -(Q γ - w / (2 * γ))] j) * Real.log ‖z - ![U ω, V ω, 0] j‖)
      (fun ω => shift (g ω) (pinC .disk (F ω) (g ω))) := by
    convert hh' using 3 with ω z
    simp [Fin.sum_univ_three, Anc6.Frame.mean]
    ring
  have hconst : ∀ {β : Type} [MeasurableSpace β] (b : β), KnownBy 𝒟 P fun _ : Ω => b := fun b =>
    KnownBy.of_measurable (@measurable_const _ _ _ 𝒟 _)
  have hmod : ∀ᵐ ω ∂P, S06O2.ModeGood (chg γ quantumStrip (F ω) (shift (g ω) (pinC .disk (F ω) (g ω)))) := by
    have h1 := S06P1B.modes_random hγ (S03F1.Model.disk) (m' := 0) (F := F) (p' := fun _ => Fin.elim0) (c' := fun _ => Fin.elim0) hJ
      (fun z hz => by rw [indicator_univ]; exact KnownBy.of_measurable (hF z hz))
      (fun j => by
        rw [indicator_univ]
        fin_cases j
        · exact KnownBy.of_measurable hU
        · exact KnownBy.of_measurable hV
        · exact hconst 0)
      (fun j => by rw [indicator_univ]; exact hconst _) (fun j => j.elim0) (fun j => j.elim0)
      (hE.mono fun ω h _ => ⟨h.conf, fun j => by
        fin_cases j
        · exact front_not h.conf h.tip
        · exact front_not h.conf h.force
        · exact h.zero rfl, fun j => j.elim0⟩)
    filter_upwards [h1] with ω h2
    have h3 := h2 (mem_univ ω) 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
    rwa [reg_zero, add_zero] at h3
  have hH := hmod.mono fun ω h => S06O3.goodModes_of_modeGood h
  obtain ⟨k1, k2, k3⟩ := S06O4.beyond_cut_univ hγ .disk hh' hF hE hH (pinned (D := .disk) hF hc g)
  refine ⟨_, hcm, hHm, hH, k2, ?_⟩
  choose a ha ha' using k1
  have hb : ∀ n, AEMeasurable (fun ω => mode n (chg γ quantumStrip (F ω) (shift (g ω) (pinC .disk (F ω) (g ω)))) 0) P := fun n =>
    ((S06O2.measurable_mode_left n 0).comp_aemeasurable hHm).congr (hmod.mono fun ω h => (congrFun (S06O3.mode_eq h n) 0).symm)
  let b : Ω → ℕ → ℝ := fun ω n => (hb n).mk _ ω
  have hbm : Measurable b := measurable_pi_iff.2 fun n => (hb n).measurable_mk
  refine ⟨MeasurableSpace.comap b inferInstance, hbm.comap_le, fun n => ⟨fun ω => b ω n, ?_, (hb n).ae_eq_mk⟩, ?_⟩
  · exact (measurable_pi_apply n).comp (comap_measurable b)
  · have hab : ∀ᵐ ω ∂P, b ω = fun n => a n ω := by
      filter_upwards [ae_all_iff.2 fun n => (hb n).ae_eq_mk, ae_all_iff.2 ha'] with ω h1 h2
      funext n; exact (h1 n).symm.trans (h2 n)
    rw [Indep_iff] at k3 ⊢
    rintro _ t ⟨T, hT, rfl⟩ ht
    have e : b ⁻¹' T =ᵐ[P] (fun ω n => a n ω) ⁻¹' T := hab.mono fun ω h => by
      show (b ω ∈ T) = ((fun n => a n ω) ∈ T); rw [h]
    rw [measure_congr e, measure_congr (e.inter (ae_eq_refl t))]
    exact k3 _ t (meas_seq ha hT) ht

end MoT.S09B2A
