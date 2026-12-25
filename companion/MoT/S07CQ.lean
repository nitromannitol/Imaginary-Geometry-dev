import MoT.S07CP
import MoT.S07CO

/-!
# 7.3, part Q: assembly

`free_aux` (no force) and `force_aux` (with a force), from `core`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Ito InteractingSLE.Sec2.Restart
open QuantumZipper QuantumZipper.StrongMarkov
open MoT.S03F1 (kerH)
open scoped NNReal

namespace MoT.S07C

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {γ r : ℝ}

/-- The restart of a good Brownian motion. -/
theorem restart_bm {B₁ : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (B₁ · ω)) (hB : IsFilteredBrownianReal 𝓕 B₁ P) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    IsFilteredBrownianReal (restartFiltration 𝓕 σ hσ) (smShift B₁ σ) P := by
  have h := isFilteredBrownianReal_restart_cond hB hc hσ (A := univ) MeasurableSet.univ (by simp)
  rwa [cond_univ] at h

theorem shift_cont {B₁ : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (B₁ · ω)) (σ : Ω → ℝ≥0) (ω : Ω) :
    Continuous (smShift B₁ σ · ω) :=
  ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const

omit [IsProbabilityMeasure P] mΩ in
theorem joint {m : MeasurableSpace Ω} {t : ℝ} {f : Ω → ℝ → ℝ} (h1 : ∀ s, Measurable fun ω => f ω s)
    (h2 : ∀ ω, Continuous (f ω)) : Measurable fun p : Ω × ℝ => f p.1 (min p.2 t) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (ω : Ω) => f ω (min s t))
    (fun ω => (h2 ω).comp (continuous_id.min continuous_const)) fun s => h1 _
  exact h.comp measurable_swap

omit [IsProbabilityMeasure P] mΩ in
theorem ite_aux {m : MeasurableSpace Ω} {t : ℝ} {G : Set Ω} (hG : MeasurableSet G) {b : Ω → ℝ} (hb : Measurable fun ω => min (b ω) t)
    {f : Ω × ℝ → ℝ} (hf : Measurable f) [∀ p : Ω × ℝ, Decidable (p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ b p.1)] :
    Measurable fun p : Ω × ℝ => if p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ b p.1 then f p else 0 := by
  have hs : MeasurableSet {p : Ω × ℝ | p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ b p.1} := by
    have e : {p : Ω × ℝ | p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ b p.1} =
        (Prod.fst ⁻¹' G) ∩ ({p | 0 < min p.2 t} ∩ {p | min p.2 t ≤ min (b p.1) t}) := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, le_min_iff, min_le_right, and_true]
    rw [e]
    have h1 : Measurable fun p : Ω × ℝ => min p.2 t := measurable_snd.min measurable_const
    exact (measurable_fst hG).inter ((measurableSet_lt measurable_const h1).inter
      (measurableSet_le h1 (hb.comp measurable_fst)))
  exact Measurable.ite hs hf measurable_const

omit [IsProbabilityMeasure P] in
/-- The inverse gap after `σ`, on a good event and up to `T - σ`, is progressive. -/
theorem prog_aux {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) {X Y : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[𝓕 t] (X t))
    (hXc : ∀ ω, Continuous (X · ω)) (hYm : ∀ t, Measurable[𝓕 t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω)) {σ T : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (t : ℝ≥0)
    [∀ p : Ω × ℝ, Decidable (p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ ((T p.1 - σ p.1 : ℝ≥0) : ℝ))] :
    Measurable[(restartFiltration 𝓕 σ hσ t).prod inferInstance] fun p : Ω × ℝ =>
      if p.1 ∈ G ∧ 0 < min p.2 t ∧ min p.2 t ≤ ((T p.1 - σ p.1 : ℝ≥0) : ℝ) then
        (Y (σ p.1 + (min p.2 t).toNNReal) p.1 - X (σ p.1 + (min p.2 t).toNNReal) p.1)⁻¹ else 0 := by
  have hGt : MeasurableSet[restartFiltration 𝓕 σ hσ t] G := measurableSpace_le_restartFiltration hσ t _
    (hσ.le_measurableSpace_of_const_le (fun ω => WithTop.coe_le_coe.2 (zero_le (a := σ ω))) G hG)
  have hb : Measurable[restartFiltration 𝓕 σ hσ t] fun ω => min ((T ω - σ ω : ℝ≥0) : ℝ) (t : ℝ) := by
    have hs : IsStoppingTime (restartFiltration 𝓕 σ hσ) fun ω => ((min (T ω - σ ω) t : ℝ≥0) : WithTop ℝ≥0) := by
      have h := (st_sub hσ hT).min_const t
      convert h using 1
      funext ω; exact WithTop.coe_min _ _
    have h1 := (st_meas hs).mono (hs.measurableSpace_le_of_le_const fun ω => WithTop.coe_le_coe.2 (min_le_right _ t)) le_rfl
    have h2 := measurable_subtype_coe.comp h1
    convert h2 using 1
    funext ω; exact (NNReal.coe_min _ _).symm
  -- a continuous adapted process, restarted and frozen at `t`
  have hP : ∀ {Z : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable[𝓕 t] (Z t)) → (∀ ω, Continuous (Z · ω)) →
      Measurable[(restartFiltration 𝓕 σ hσ t).prod inferInstance] fun p : Ω × ℝ => Z (σ p.1 + (min p.2 t).toNNReal) p.1 := by
    intro Z hZ hZc
    have hp : IsStronglyProgressive 𝓕 Z := StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hZ t).stronglyMeasurable) hZc
    have h := joint (t := t) (f := fun ω s => Z (σ ω + min s.toNNReal t) ω)
      (m := restartFiltration 𝓕 σ hσ t)
      (fun s => (measurable_restart_eval hp hσ (min s.toNNReal t)).mono
        ((restartFiltration 𝓕 σ hσ).mono (min_le_right _ _)) le_rfl)
      (fun ω => (hZc ω).comp (continuous_const.add (continuous_real_toNNReal.min continuous_const)))
    have e : (fun p : Ω × ℝ => Z (σ p.1 + (min p.2 (t : ℝ)).toNNReal) p.1) =
        fun p => Z (σ p.1 + min (min p.2 (t : ℝ)).toNNReal t) p.1 := by
      funext p
      have : (min p.2 (t : ℝ)).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _)
      simp only [min_eq_left this]
    rw [e]; exact h
  exact ite_aux (m := restartFiltration 𝓕 σ hσ t) hGt hb ((hP hYm hYc).sub (hP hXm hXc)).inv

theorem free_aux (hγ : 0 < γ) (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {K : Ω → HField}
    (hK : Anc6.FreeGiven hT.measurableSpace P hWin kerH (fun _ z => 2 / γ * Real.log ‖z‖) K)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin kerH (fun _ z => 2 / γ * Real.log ‖z‖)
      (fun ω => chg γ hWin (S07A.FRev (fun t => γ * B t.toNNReal ω) (σ ω) (T ω)) (K ω)) := by
  obtain ⟨B₁, hc, h0, hB₁, hae⟩ := good_bm hB hF
  have hmn : ∀ Z, mn γ 0 Z = fun z => 2 / γ * Real.log ‖z‖ := fun Z => by funext z; simp [mn]
  have D : Dat (restartFiltration 𝓕 σ hσ) P (smShift B₁ σ) (fun _ _ => 0) :=
    ⟨restart_bm hc hB₁ hσ, shift_cont hc σ, fun ω => by simp [smShift], fun t => measurable_const,
      fun ω => integrable_zero _ _ _⟩
  have H := core (r := 0) hγ hσ hT D (Y := fun t ω => γ * B₁ t ω) (fun t => (hB₁.2.1 t).const_mul γ)
    (fun ω => continuous_const.mul (hc ω))
    (Eventually.of_forall fun ω _ s _ => by simp only [drv, pth, smShift, Real.toNNReal_coe]; ring)
    (Z0 := fun _ => 0) (ZT := fun ω => -drv γ 0 (pth (smShift B₁ σ) ω) (fun _ => 0) (T ω - σ ω : ℝ≥0)) measurable_const
    (Eventually.of_forall fun ω _ => ⟨fun s => -drv γ 0 (pth (smShift B₁ σ) ω) (fun _ => 0) s, by
      simp [drv, pth, smShift], rfl, fun s _ => by simp [drv, pth, smShift], fun h => absurd rfl h⟩)
    (K := K) (by simp only [hmn]; exact hK)
  refine fgo_congr H ?_ (Eventually.of_forall fun ω _ => hmn _)
  filter_upwards [hae] with ω h _
  simp only [h]

theorem force_aux (hγ : 0 < γ) (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P) {U V : ℝ≥0 → Ω → ℝ}
    {T : Ω → ℝ≥0} (hU : ∀ t, Measurable[𝓕 t] (U t)) (hV : ∀ t, Measurable[𝓕 t] (V t))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0))
    (hm : ∀ᵐ ω ∂P, S07A.RevMarked (fun t => U t.toNNReal ω) (fun t => V t.toNNReal ω) 0 (T ω))
    (hd : ∀ᵐ ω ∂P, ∀ t ≤ T ω,
      U t ω = U 0 ω + γ * B t ω - r * ∫ x in (0 : ℝ)..t, (V x.toNNReal ω - U x.toNNReal ω)⁻¹)
    {K : Ω → HField}
    (hK : Anc6.FreeGiven hT.measurableSpace P hWin kerH
      (fun ω => Anc6.Frame.half.mean γ r 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) K)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin kerH
      (fun ω => Anc6.Frame.half.mean γ r 0 ((V (σ ω) ω - U (σ ω) ω : ℝ) : ℂ))
      (fun ω => chg γ hWin (S07A.FRev (fun t => U t.toNNReal ω) (σ ω) (T ω)) (K ω)) := by
  classical
  have hmn : ∀ Z : ℝ, Anc6.Frame.half.mean γ r 0 (Z : ℂ) = mn γ r Z := fun Z => by
    funext z; simp [mn, Anc6.Frame.mean]
  simp only [hmn] at hK ⊢
  obtain ⟨B₁, hc, h0, hB₁, hae⟩ := good_bm hB hF
  obtain ⟨X, hXm, hXc, hXe⟩ := good_stop hF hU hT (hm.mono fun ω h => h.contU)
  obtain ⟨Y, hYm, hYc, hYe⟩ := good_stop hF hV hT (hm.mono fun ω h => h.contV)
  obtain ⟨G, hG, hGa, hGp⟩ := good_set hF (hm.and (hd.and (hae.and (hXe.and hYe))))
  -- the inverse gap after `σ`
  let R : Ω → ℝ → ℝ := fun ω s => (Y (σ ω + s.toNNReal) ω - X (σ ω + s.toNNReal) ω)⁻¹
  let S : Set (Ω × ℝ) := {p | p.1 ∈ G ∧ 0 < p.2 ∧ p.2 ≤ (T p.1 - σ p.1 : ℝ≥0)}
  let ζ : Ω → ℝ → ℝ := fun ω s => if (ω, s) ∈ S then R ω s else 0
  -- one good path
  have pt : ∀ ω ∈ G, σ ω ≤ T ω →
      (∀ s ∈ Icc (0 : ℝ) (T ω - σ ω : ℝ≥0), X (σ ω + s.toNNReal) ω - X (σ ω) ω = drv γ r (pth (smShift B₁ σ) ω) (ζ ω) s) ∧
      (∀ s ∈ Icc (0 : ℝ) (T ω - σ ω : ℝ≥0), Y (σ ω + s.toNNReal) ω - X (σ ω + s.toNNReal) ω =
        (Y (σ ω) ω - X (σ ω) ω) - 2 * (∫ x in (0 : ℝ)..s, ζ ω x) - drv γ r (pth (smShift B₁ σ) ω) (ζ ω) s) ∧
      (∀ᵐ s, s ∈ Icc (0 : ℝ) (T ω - σ ω : ℝ≥0) → Y (σ ω + s.toNNReal) ω - X (σ ω + s.toNNReal) ω ≠ 0 ∧
        ζ ω s = (Y (σ ω + s.toNNReal) ω - X (σ ω + s.toNNReal) ω)⁻¹) ∧
      IntegrableOn (R ω) (Ioc 0 (T ω - σ ω : ℝ≥0)) := by
    intro ω hω hσT
    obtain ⟨g1, g2, g3, g4, g5⟩ := hGp ω hω
    have eT : ((T ω - σ ω : ℝ≥0) : ℝ) = (T ω : ℝ) - σ ω := NNReal.coe_sub hσT
    have eS : ∀ s : ℝ, 0 ≤ s → ((σ ω : ℝ) + s).toNNReal = σ ω + s.toNNReal := fun s hs => by
      rw [Real.toNNReal_add (NNReal.coe_nonneg _) hs, Real.toNNReal_coe]
    have eL : ∀ s : ℝ, 0 ≤ s → s ≤ (T ω : ℝ) - σ ω → σ ω + s.toNNReal ≤ T ω := fun s hs hs' => by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hs]; linarith
    have vX : ∀ s : ℝ, 0 ≤ s → s ≤ (T ω : ℝ) - σ ω → X (σ ω + s.toNNReal) ω = U ((σ ω : ℝ) + s).toNNReal ω :=
      fun s hs hs' => by rw [g4, min_eq_left (eL s hs hs'), eS s hs]
    have vY : ∀ s : ℝ, 0 ≤ s → s ≤ (T ω : ℝ) - σ ω → Y (σ ω + s.toNNReal) ω = V ((σ ω : ℝ) + s).toNNReal ω :=
      fun s hs hs' => by rw [g5, min_eq_left (eL s hs hs'), eS s hs]
    have wX : X (σ ω) ω = U (σ ω : ℝ).toNNReal ω := by rw [g4, min_eq_left hσT, Real.toNNReal_coe]
    have wY : Y (σ ω) ω = V (σ ω : ℝ).toNNReal ω := by rw [g5, min_eq_left hσT, Real.toNNReal_coe]
    have hdet := det (γ := γ) (r := r) (β := fun t => B t.toNNReal ω) (ζ := ζ ω) (a := σ ω) g1 (fun t ht => by
        have h := g2 t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
        rw [Real.coe_toNNReal _ ht.1] at h
        simpa using h) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hσT⟩ (fun s hs hs' => by
        have hmem : (ω, s) ∈ S := ⟨hω, hs, by rw [eT]; exact hs'⟩
        simp only [ζ, if_pos hmem, R, vX s hs.le hs', vY s hs.le hs'])
    obtain ⟨d1, d2, d3, d4⟩ := hdet
    rw [eT]
    have w : ∀ s ∈ Icc (0 : ℝ) ((T ω : ℝ) - σ ω), X (σ ω + s.toNNReal) ω - X (σ ω) ω =
        drv γ r (pth (smShift B₁ σ) ω) (ζ ω) s := fun s hs => by
      rw [vX s hs.1 hs.2, wX, d1 s hs]
      simp only [drv, pth, smShift, g3, eS s hs.1, Real.toNNReal_coe]
    refine ⟨w, fun s hs => ?_, ?_, ?_⟩
    · rw [← w s hs, vX s hs.1 hs.2, vY s hs.1 hs.2, wX, wY]; exact d2 s hs
    · filter_upwards [d3] with s h hs
      rw [vX s hs.1 hs.2, vY s hs.1 hs.2]; exact h hs
    · refine d4.congr_fun (fun s hs => ?_) measurableSet_Ioc
      simp only [R, vX s hs.1.le hs.2, vY s hs.1.le hs.2]
  have hXp : IsStronglyProgressive 𝓕 X := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (hXm t).stronglyMeasurable) hXc
  have hYp : IsStronglyProgressive 𝓕 Y := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (hYm t).stronglyMeasurable) hYc
  have hprog : ∀ t : ℝ≥0, Measurable[(restartFiltration 𝓕 σ hσ t).prod inferInstance]
      fun p : Ω × ℝ => ζ p.1 (min p.2 t) := fun t => by
    exact prog_aux hG hXm hXc hYm hYc hσ hT t
  have D : Dat (restartFiltration 𝓕 σ hσ) P (smShift B₁ σ) ζ := by
    refine ⟨restart_bm hc hB₁ hσ, shift_cont hc σ, fun ω => by simp [smShift], hprog, fun ω => ?_⟩
    by_cases hω : ω ∈ G ∧ σ ω ≤ T ω
    · have e : ζ ω = (Ioc (0 : ℝ) (T ω - σ ω : ℝ≥0)).indicator (R ω) := by
        funext s
        simp only [ζ, S, mem_ofPred_eq, hω.1, true_and, indicator, mem_Ioc]
      rw [e]
      exact (integrable_indicator_iff measurableSet_Ioc).2 (pt ω hω.1 hω.2).2.2.2
    · have e : ζ ω = fun _ => 0 := by
        funext s
        refine if_neg fun h => hω ⟨h.1, ?_⟩
        by_contra h'
        have h2 := h.2.1.trans_le h.2.2
        rw [tsub_eq_zero_of_le (not_le.1 h').le] at h2
        exact lt_irrefl _ h2
      rw [e]; exact integrable_zero _ _ _
  have H := core (r := r) hγ hσ hT D hXm hXc (Z0 := fun ω => Y (σ ω) ω - X (σ ω) ω)
    (ZT := fun ω => V (T ω) ω - U (T ω) ω) ?_ ?_ ?_ hK
  · refine fgo_congr H ?_ ?_
    · filter_upwards [hGa] with ω hω hσT
      obtain ⟨g1, g2, g3, g4, g5⟩ := hGp ω hω
      congr 1
      funext z
      unfold S07A.FRev
      refine ReverseFlow.revMap_congr_drive z fun s hs => ?_
      have hσT' : σ ω ≤ T ω := hσT
      have h1 : ((σ ω : ℝ) + s).toNNReal ≤ T ω := Real.toNNReal_le_iff_le_coe.2 (by linarith [hs.2])
      simp only [g4, min_eq_left h1, Real.toNNReal_coe, min_eq_left hσT']
    · filter_upwards [hGa] with ω hω hσT
      obtain ⟨g1, g2, g3, g4, g5⟩ := hGp ω hω
      have hσT' : σ ω ≤ T ω := hσT
      simp only [g4, g5, min_eq_left hσT']
  · filter_upwards [hGa] with ω hω hσT s hs
    have h := (pt ω hω hσT).1 s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (by rw [add_comm] at hs; exact (le_tsub_iff_right hσT).2 hs)⟩
    rwa [Real.toNNReal_coe] at h
  · have h1 := (measurable_stoppedValue hYp hσ).sub (measurable_stoppedValue hXp hσ)
    exact h1
  · filter_upwards [hGa] with ω hω hσT
    obtain ⟨g1, g2, g3, g4, g5⟩ := hGp ω hω
    obtain ⟨p1, p2, p3, -⟩ := pt ω hω hσT
    refine ⟨fun s => Y (σ ω + s.toNNReal) ω - X (σ ω + s.toNNReal) ω, by simp, ?_, fun s hs => ?_, fun _ => p3⟩
    · simp only [Real.toNNReal_coe, add_tsub_cancel_of_le hσT, g4, g5, min_self]
    · simpa using p2 s hs

end MoT.S07C
