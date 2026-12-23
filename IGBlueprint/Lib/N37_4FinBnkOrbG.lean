import IGBlueprint.Lib.N37_4FinBnkOrbB
import IGBlueprint.Lib.N37_4FinBnkOrbC
import IGBlueprint.Lib.N37_4FinBnkOrbF

/-!
# Node 37.4, `OrbitStep`: the lift of the entrance pair, and rays with the same past

`exists_ent_lift`: almost surely the recharted field is the class of a disc field, which gives the inward path and lies in a given set of full
measure. `rec_same`: two nice rays with the same trace up to `s` have the same record. `rechart_slide`: the rechart of a shifted field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N40_2Rep (Choice dlaw fieldLaw dlaw_coupling redD measurable_redD exists_restart record_word contOn_harmonic restrict_add' restrict_shift')
open IGBlueprint.Lib.N22_1Fin (SamePast slide dirFld)
open IGBlueprint.Lib.N29_1 (ExteriorRecord cutExteriorField)

variable {p : Seed} {G : CircleWord → DiskField → Radial}

/-- The mean of the disc field at the word `a`. -/
abbrev mnW (p : Seed) (a : CircleWord) : DiskField := regular dWin (a.harmonic p.q p.C)

/-- A set of full measure for the field with zero mean, moved by the mean. -/
theorem ae_mean {E : Set DiskField} (mE : MeasurableSet E) (hE : ∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), g ∈ E) (a : CircleWord) :
    ∀ᵐ b ∂fieldLaw p a, b - mnW p a ∈ E := by
  unfold fieldLaw
  rw [N21_1Pair.diskGffLaw_eq_map_add ((contOn_harmonic a p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)]
  refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable ((N25_2.measurable_sub_fld _) mE)).2 (hE.mono fun g hg => ?_)
  show g + _ - _ ∈ E
  rwa [add_sub_cancel_right]

/-- **The disc field of the entrance pair.** -/
theorem exists_ent_lift (hp : p.good) (hk : p.q < 4) (hG : Choice p G) {E : Set DiskField} (mE : MeasurableSet E)
    (hE : ∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), g ∈ E) (s : ℝ) :
    ∀ᵐ x ∂entrance p, ∃ b : DiskField, redD p b = x.1.rechart p s x.2 ∧ x.1.inward s = G (x.1.record p.ρ s).2.2 b ∧
      b - mnW p (x.1.record p.ρ s).2.2 ∈ E := by
  have hr := N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  obtain ⟨L, hL, hLm, hLp, hLd⟩ := exists_restart hp s
  let S : Set (ExteriorRecord × DiskPair) := {y | codR (G y.1.2.2 y.2.2) = codR y.2.1 ∧ y.2.2 - mnW p y.1.2.2 ∈ E}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun y : ExteriorRecord × DiskPair => y.1.2.2 := measurable_fst.snd.snd
    refine (measurableSet_eq_fun (measurable_codR.comp (hG.meas.comp (h1.prodMk measurable_snd.snd))) (measurable_codR.comp measurable_snd.fst)).inter ?_
    exact (N40_2Rep.measurable_subD.comp (measurable_snd.snd.prodMk ((N40_2Rep.measurable_harm p).comp h1))) mE
  have h1 := N40_2Rep.ae_exists_lift (measurable_redD p) (N40_2Rep.measurableSet_redD hr) hL hLm hLp hS (by
    filter_upwards [hLd, N40_2Rep.ae_generated hp] with x h2 he
    obtain ⟨-, h3⟩ := record_word hp he s
    rw [h2]
    have h4 : ∀ᵐ y ∂dlaw p (x.1.record p.ρ s).2.2, G (x.1.record p.ρ s).2.2 y.2 = y.1 := (hG.ver _ h3).2
    have h5 := ae_mean (p := p) mE hE (x.1.record p.ρ s).2.2
    rw [← (dlaw_coupling hp.1 h3.1).2] at h5
    filter_upwards [h4, ae_of_ae_map measurable_snd.aemeasurable h5] with y h6 h7
    exact ⟨congrArg codR h6, h7⟩)
  filter_upwards [h1, N29_7Fin.ae_ray_entrance hp hk, N40_2Rep.ae_generated hp] with x ⟨b, h2, h3, h4⟩ h5 h6
  refine ⟨b, h2, codR_inj ⟨N21_2Fin.cont_inward h6 s, fun i => ?_⟩ h3.symm, h4⟩
  have h7 : Continuous fun t : ℝ≥0 => x.1.X (s + t) := h5.1.full.st.1.2.2.comp (continuous_const.add NNReal.continuous_coe)
  by_cases hi : i = 0
  · subst hi; exact (N21_2Fin.cont_inward h6 s).sub h7
  · have : (x.1.inward s).V i = fun _ => 0 := funext fun t => ite_eq_right hi
    rw [this]; exact continuous_const

/-- **Two nice rays with the same trace have the same past up to turns.** -/
theorem past_same {e e' : PlaneRay} {s : ℝ} (h : N28_4Fin.Nice e) (h' : N28_4Fin.Nice e') (hη : ∀ t ≤ s, e'.η t = e.η t) :
    ∃ n : ℤ, SamePast (e.addIndex n) e' s := by
  have hg := h.full.can.2
  have hg' := h'.full.can.2
  have h1 : e.prefixTo s = e'.prefixTo s := N26_1Fin.prefix_congr (hg' s).1 fun t ht => hη t ht
  exact (N26_1Fin.past_unique h.full.st.1 h'.full.st.1 (hg s).1 (hg' s).1 (hg s).2 (hg' s).2 h1).2

theorem rec_same {e e' : PlaneRay} {s : ℝ} {n : ℤ} (h : SamePast (e.addIndex n) e' s) (ρ : ℝ) : e'.record ρ s = e.record ρ s := by
  have hU (t : ℝ) (ht : t ≤ s) : cis (e'.U t) = cis (e.U t) := by
    rw [← h.U (mem_Iic.2 ht)]; exact N26_1Fin.cis_add_turns _ _
  have hX (t : ℝ) (ht : t ≤ s) : e'.X t = e.X t := (h.X (mem_Iic.2 ht)).symm
  have hη (t : ℝ) (ht : t ≤ s) : e'.η t = e.η t := (h.η (mem_Iic.2 ht)).symm
  have h1 : e'.past s = e.past s := by
    funext t
    show (cis (e'.U (min t s)), e'.X (min t s), e'.η (min t s)) = _
    rw [hU _ (min_le_right _ _), hX _ (min_le_right _ _), hη _ (min_le_right _ _)]; rfl
  have h2 : e'.initial ρ s = e.initial ρ s := by
    show CircleWord.reciprocal (-(cis (e'.U s)).arg) (-(cis (e'.U s)).arg - e'.X s) ρ = _
    rw [hU s le_rfl, hX s le_rfl]; rfl
  unfold PlaneRay.record; rw [h1, h2]

/-- The rechart depends on the trace only. -/
theorem rechart_same {e e' : PlaneRay} {s : ℝ} {n : ℤ} (h : SamePast (e.addIndex n) e' s) (p : Seed) (y : WPField p.r) :
    e'.rechart p s y = e.rechart p s y := by
  rw [N21_2Fin.rechart_eq, N21_2Fin.rechart_eq]
  exact congrArg (reduceField p.r) (N40_2Rep.cut_congr h p y.rep).symm

/-- **The rechart of the shifted field.** -/
theorem rechart_slide {e : PlaneRay} {s : ℝ} (he : e.generated) (hp : p.good) {y : WPField p.r} {b : DiskField} (h : redD p b = e.rechart p s y)
    (c : Ix →₀ ℤ) : e.rechart p s (slide (dirFld ⊤ (sm c) 1) y) = redD p (b + thD e s c) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨C, hC⟩ := sm_bdd c
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (slide (dirFld ⊤ (sm c) 1) y))
  obtain ⟨i, hi⟩ := N25_2Pin.reduce_eq_iff.1 (show reduceField p.r (restrictField punctured b) = reduceField p.r (cutExteriorField p e s y.rep) from h)
  have h1 : e.rechart p s (slide (dirFld ⊤ (sm c) 1) y) = reduceField p.r (cutExteriorField p e s (slide (dirFld ⊤ (sm c) 1) y).rep) := rfl
  rw [h1]
  refine N25_2Pin.reduce_eq_iff.2 ⟨j - i, ?_⟩
  have h2 : cutExteriorField p e s (y.rep + dirFld ⊤ (sm c) 1) = shift (restrictField punctured (b + thD e s c)) (i * p.r) := by
    rw [dir_one, N40_2Rep.cut_tilt he p s _ (sm c).2.1.continuous hC, hi, restrict_add', N22_1Fin.shift_add]
  have h3 : cutExteriorField p e s (y.rep + dirFld ⊤ (sm c) 1) =
      shift (cutExteriorField p e s (slide (dirFld ⊤ (sm c) 1) y).rep) (j * p.r) := by
    rw [← N40_2Rep.cut_shift he, ← hj]
  have h4 : restrictField punctured (b + thD e s c) = shift (shift (restrictField punctured (b + thD e s c)) (i * p.r)) (-(i * p.r)) := by
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  rw [h4, ← h2, h3, N25_2Pin.shift_shift]
  congr 1; push_cast; ring

end IGBlueprint.Lib.N37_4Fin
