import IGBlueprint.Lib.N29_2ClosedA

/-!
# Nodes 29.1 and 29.2 from 27.5 and 28.2: no common part of two rays

The declarations of the named modules, word for word, with the proved versions of 21.2, 21.3, 22.1,
23.1, 24.1, 24.4 and 28.3 (`N24_5Closed`, `N28_4FinRkA` to `RkE`) in place of the frozen ones, and
with the exact frozen 27.5 and 28.2 as hypotheses where they are used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_2Closed

/-! From `N29_1Sampling`. -/

section

open IGBlueprint.Lib.N29_1
open MeasureTheory
open IGBlueprint

/-- The field used in a sample at one fixed angle has the whole-plane field law after reduction. -/
theorem RaySample.hasLaw_reduced {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} (hp : p.good)
    (hγ : RaySample (.plane p.r) p P 0 θ h γ) :
    HasLawOn P (fun ω => reduceField p.r (moveField ⊤ 0 (θ * p.σ) (h ω))) (wpField p.r) := by
  obtain ⟨-, -, hsample⟩ := hγ
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hsample
  obtain ⟨e, he, -⟩ := hsample
  refine ⟨measurable_snd.comp_aemeasurable he.1, ?_⟩
  rw [← N24_5.Closed.map_snd_entrance hp, ← he.2, AEMeasurable.map_map_of_aemeasurable
    measurable_snd.aemeasurable he.1]
  rfl

end


/-! From `N29_1Dyadic`. -/

section

open IGBlueprint.Lib.N29_1
open MeasureTheory
open IGBlueprint

/-- Dyadic invariance holds jointly for the normalized rays recovered at two angles from the
same reduced field. -/
theorem hasLawOn_dyadic_ray_pair {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (d : ℝ) :
    HasLawOn (wpField p.r) (fun h => (dyadicRay (F h), dyadicRay (F (h.raise d))))
      ((wpField p.r).map (fun h => (F h, F (h.raise d)))) := by
  have hr := N21_2.seed_r_pos hp
  have hraise := measurable_modField_raise hr d
  have hd : Measurable (dyadicRay) := N24_5.measurable_viewedAt _
  have hD : Measurable (dyadicField p) := N24_5.measurable_inChart_scale hr two_ne_zero _
  have hm : Measurable fun h : WPField p.r => (F h, F (h.raise d)) := hF.1.prodMk (hF.1.comp hraise)
  have hbase := ae_planeVersion_dyadic hp hF hInv
  have hraised : ∀ᵐ h ∂wpField p.r, F (dyadicField p (h.raise d)) = dyadicRay (F (h.raise d)) := by
    refine ae_of_ae_map (p := fun h : WPField p.r => F (dyadicField p h) = dyadicRay (F h))
      hraise.aemeasurable ?_
    rw [wpField_map_raise hp d]
    exact hbase
  have he : (fun h : WPField p.r => (F (dyadicField p h), F ((dyadicField p h).raise d))) =ᵐ[wpField p.r]
      fun h => (dyadicRay (F h), dyadicRay (F (h.raise d))) := by
    filter_upwards [hbase, hraised] with h hh hhr
    simp only [← dyadicField_raise hp, hh, hhr]
  refine ⟨((hd.comp hF.1).prodMk (hd.comp (hF.1.comp hraise))).aemeasurable, ?_⟩
  rw [← Measure.map_congr he]
  change (wpField p.r).map ((fun h => (F h, F (h.raise d))) ∘ dyadicField p) = _
  rw [← Measure.map_map hm hD, wpField_map_dyadic hp hInv]

end


/-! From `N29_1Tail`. -/

section

open IGBlueprint.Lib.N29_1
open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

/-- Two rays recovered from one reduced field at different angle constants agree everywhere
whenever they share a directed tail, under the entrance-law invariance. -/
theorem ae_normalized_pair_eq_of_common_tail {p : Seed} (hp : p.good)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (d : ℝ)
    (hgood : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    ∀ᵐ y ∂wpField p.r, N24_5.STail (F y).path (F (y.raise d)).path →
      (F y).path = (F (y.raise d)).path ∧ (F y).η = (F (y.raise d)).η := by
  let Y := fun y : WPField p.r => (F y, F (y.raise d))
  let μ := (wpField p.r).map Y
  have hm : Measurable Y := hF.1.prodMk (hF.1.comp (measurable_modField_raise (N21_2.seed_r_pos hp) d))
  have hW : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI : IsProbabilityMeasure (wpField p.r) := hW.1
  haveI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hD : Measurable dyadicRay := N24_5.measurable_viewedAt _
  have hinv : μ.map (Prod.map dyadicRay dyadicRay) = μ := by
    change ((wpField p.r).map Y).map (Prod.map dyadicRay dyadicRay) = μ
    rw [Measure.map_map (hD.prodMap hD) hm]
    exact (hasLawOn_dyadic_ray_pair hp hF hInv d).2
  have hgood₀ : ∀ᵐ y ∂wpField p.r, (F y).generated ∧
      Tendsto (F y).η atTop (Bornology.cobounded ℂ) := by
    have hE : ∀ᵐ x ∂entrance p, x.1.generated ∧ Tendsto x.1.η atTop (Bornology.cobounded ℂ) := by
      refine ae_of_ae_map (p := fun e : PlaneRay =>
        e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) measurable_fst.aemeasurable ?_
      rwa [N24_5.Closed.map_fst_entrance hp]
    rw [entrance_eq_map hp hF] at hE
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hE
  have hgood₁ : ∀ᵐ y ∂wpField p.r, (F (y.raise d)).generated ∧
      Tendsto (F (y.raise d)).η atTop (Bornology.cobounded ℂ) := by
    refine ae_of_ae_map (p := fun y : WPField p.r =>
      (F y).generated ∧ Tendsto (F y).η atTop (Bornology.cobounded ℂ))
      (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable ?_
    rwa [wpField_map_raise hp d]
  have hpair := ae_of_ae_map hm.aemeasurable (ae_path_eq_of_common_tail hinv)
  filter_upwards [hgood₀, hgood₁, hpair] with y h₀ h₁ h
  exact h h₀.1 h₁.1 h₀.2 h₁.2

end


/-! From `N29_1TailBank`. -/

section

open IGBlueprint.Lib.N29_1
open MeasureTheory Filter
open IGBlueprint

/-- A stationary two-angle sample cannot share a directed tail. On a common tail the whole paths
and normalized records agree. The two actual aligned samples then give incompatible bank means. -/
theorem ae_no_common_tail_of_angle_samples {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hd : 0 < (θ 1 - θ 0) * p.σ) (hdr : (θ 1 - θ 0) * p.σ < p.r) :
    ∀ᵐ ω ∂P, ¬ N24_5.STail
      (F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h ω)))).path
      (F (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)))).path := by
  let d := (θ 1 - θ 0) * p.σ
  let H := fun ω => moveField ⊤ 0 (θ 0 * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  obtain ⟨G, hG⟩ := N24_5.Closed.exists_F hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    hG.mono fun _ he => ⟨he.1, he.2.2.2.1⟩
  have hpr := ae_planeVersion_of_property hp hF hG
  have hpr' : ∀ᵐ y ∂wpField p.r, N24_5.Pr G (F (y.raise d)) := by
    refine ae_of_ae_map (p := fun y : WPField p.r => N24_5.Pr G (F y))
      (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable ?_
    rw [wpField_map_raise hp d]
    exact hpr
  have hpair := ae_normalized_pair_eq_of_common_tail hp hF hInv d hgood
  have hrec : ∀ᵐ y ∂wpField p.r, (F y).generated ∧
      (N24_5.STail (F y).path (F (y.raise d)).path → F y = F (y.raise d)) := by
    filter_upwards [hpr, hpr', hpair] with y h₀ h₁ heq
    refine ⟨h₀.1, fun ht => ?_⟩
    have hpath := (heq ht).1
    obtain ⟨hU, hη⟩ := N24_5.pathProp _ _ h₀.1 h₁.1 h₀.2.2.2.1 h₁.2.2.2.1
      h₀.2.2.1 h₁.2.2.1 hpath
    exact N24_5.eq_of_pr h₀ h₁ hU hη
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hrec' : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧
      (N24_5.STail (F (Y ω)).path (F ((Y ω).raise d)).path → F (Y ω) = F ((Y ω).raise d)) := by
    refine ae_of_ae_map (p := fun y : WPField p.r => (F y).generated ∧
      (N24_5.STail (F y).path (F (y.raise d)).path → F y = F (y.raise d))) hY.1 ?_
    rw [hY.2]
    exact hrec
  filter_upwards [hrec', ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF] with ω he ha hb
  obtain ⟨i, hi, -⟩ := ha
  obtain ⟨j, hj, -⟩ := hb
  have hred : reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)) = (Y ω).raise d :=
    reduced_plane_angle_eq hp (h ω) (θ 0) (θ 1)
  have hshift : moveField ⊤ 0 (θ 1 * p.σ) (h ω) = shift (H ω) d := by
    dsimp only [H, d]
    rw [moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift]
    congr 1
    ring
  rw [hred, hshift] at hj
  rw [hred]
  intro ht
  rw [← he.2 ht] at hj
  exact no_aligned_height_between_of_reciprocal (N24_5Ray.atTip_of_generated he.1 0).1
    (N21_2.seed_r_pos hp) hd hdr hi hj

end


/-! From `N29_1ShareAssembly`. -/

section

open IGBlueprint.Lib.N29_1
open MeasureTheory Set Filter Topology
open IGBlueprint

/-- The two actual conic-angle samples have no shared projected piece once all
their lifted contacts satisfy the full local rule. The no-common-tail proof uses
the existing stationary entrance-law and normalized-field recovery theorem. -/
theorem ae_no_sharedAny_of_all_contacts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hd : 0 < (θ 1 - θ 0) * p.σ) (hdr : (θ 1 - θ 0) * p.σ < p.r)
    (hRule : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (G : Fld O), LocalRule p.q (fun _ => univ) G
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t) :
    ∀ᵐ x ∂P, ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0) := by
  let Y := fun (k : Fin 2) ω => reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h ω))
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (N28_4Fin.Rk.ae_logProps hp hq)
  have hFQ := ae_planeVersion_of_property hp hF hQ
  have hY (k : Fin 2) : ∀ᵐ ω ∂P, (F (Y k ω)).generated ∧ LogProps (F (Y k ω)) := by
    have hl := RaySample.hasLaw_reduced hp (hg.2.2.2.1 k)
    apply ae_of_ae_map (p := fun y => (F y).generated ∧ LogProps (F y)) hl.1
    rwa [hl.2]
  filter_upwards [hY 0, hY 1, ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF, N28_4Fin.Rk.ae_isLine' hp hq hg,
    ae_no_common_tail_of_angle_samples hp hg hF hInv hd hdr, hRule] with x he hf ha hb hline ht hR
  obtain ⟨i, -, hγ⟩ := ha
  obtain ⟨j, -, hδ⟩ := hb
  let e := F (Y 0 x)
  let f := F (Y 1 x)
  have hExpA (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 0) p (θ 0) m).pos r) = e.η r := by
    rw [hγ, exp_logLine he.2 i m p (θ 0) r, atPoint_sequence he.2.toTipProps i r]
  have hExpB (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) m).pos r) = f.η r := by
    rw [hδ, exp_logLine hf.2 j m p (θ 1) r, atPoint_sequence hf.2.toTipProps j r]
  intro hshared
  exact ht (common_tail_of_projected_shared he.1 hf.1 he.2.infty hf.2.infty
    (fun i j => ⟨hline 0 (θ 0) i, hline 1 (θ 1) j⟩) hExpA hExpB hR hshared)

end


/-! From `N29_1ContactReduction`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory
open IGBlueprint

/-- Under the field-determination and entrance-invariance inputs the actual
conic-angle samples share no pieces and never run along one another's lifts. -/
theorem ae_no_shared_and_no_runAlong (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0)) ∧
      ∀ i j : ℤ, ∀ s t : ℝ, s < t →
        ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc s t ⊆
          range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos := by
  have hσ : 0 < p.σ := by
    have hs := Real.sqrt_pos.2 hp.1
    have hsq := Real.sq_sqrt hp.1.le
    change 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2
    rw [sub_pos]
    apply (lt_div_iff₀ hs).2
    nlinarith
  have hd : 0 < (θ 1 - θ 0)*p.σ := mul_pos (sub_pos.2 hb) hσ
  have hdr : (θ 1 - θ 0)*p.σ < p.r :=
    (lt_div_iff₀ hσ).1 ((sub_le_self _ ha).trans_lt hc)
  have hRule := N28_4Fin.Rk.ae_localRule_all_contacts h27 h28 hp hq hg
  filter_upwards [ae_no_sharedAny_of_all_contacts hp hq hg hF hInv hd hdr hRule,
    N28_4Fin.Rk.ae_isLine' hp hq hg] with x hno hline
  refine ⟨hno, fun i j s t hst => ?_⟩
  have hno' := fun h => hno ((sharedAny_project_decks i j).1 h)
  exact no_runAlong_reverse_of_no_sharedAny
    (properLine_of_isLine (hline 0 (θ 0) i)) (properLine_of_isLine (hline 1 (θ 1) j))
    (hline 0 (θ 0) i).1 (hline 1 (θ 1) j).1 hno' hst

end


/-! From `N29_2CanonicalPair`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

/-- Both actual selected log lines of a conic pair are the canonical-section line readouts,
translated by their common initial deck and the relative canonical offset. -/
theorem ae_canonical_pair_readout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (L : WPField p.r → ℝ → ℂ)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e) :
    ∀ᵐ ω ∂P,
      let H := moveField ⊤ 0 (θ 0 * p.σ) (h ω)
      let y := reduceField p.r H
      let m := ⌊H (unitTest ⊤) / p.r⌋
      let d := (θ 1 - θ 0) * p.σ
      let k := angleOffset p d y
      (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L y ∧
      (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ (deck k ∘ L (y.raise d)) ∧
      (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ (deck 1 ∘ L y) := by
  let H := fun ω => moveField ⊤ 0 (θ 0 * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  let d := (θ 1 - θ 0) * p.σ
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hQ := ae_planeVersion_of_property hp hF hreg
  have hreg0 : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧ LogProps (F (Y ω)) := by
    refine ae_of_ae_map hY.1 (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
    rwa [hY.2]
  have hreg1 : ∀ᵐ ω ∂P, (F ((Y ω).raise d)).generated ∧ LogProps (F ((Y ω).raise d)) := by
    have hQr : ∀ᵐ y ∂wpField p.r, (F (y.raise d)).generated ∧ LogProps (F (y.raise d)) := by
      refine ae_of_ae_map (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable
        (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
      rwa [wpField_map_raise hp d]
    refine ae_of_ae_map hY.1 (p := fun y => (F (y.raise d)).generated ∧ LogProps (F (y.raise d))) ?_
    rwa [hY.2]
  filter_upwards [hreg0, hreg1, ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF] with ω h0 h1 ha hb
  obtain ⟨i, hi, hγ0⟩ := ha
  obtain ⟨j, hj, hγ1⟩ := hb
  have hred : reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)) = (Y ω).raise d :=
    reduced_plane_angle_eq hp (h ω) (θ 0) (θ 1)
  have hshift : moveField ⊤ 0 (θ 1 * p.σ) (h ω) = shift (H ω) d := by
    dsimp only [H, d]
    rw [moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift]
    congr 1
    ring
  let m := ⌊H ω (unitTest ⊤) / p.r⌋
  let k := angleOffset p d (Y ω)
  have hi' := hread (H ω) h0.1 h0.2.ne i hi
  have hj' := hread (moveField ⊤ 0 (θ 1 * p.σ) (h ω))
    (hred.symm ▸ h1.1) (hred.symm ▸ h1.2.ne) j hj
  rw [hred, hshift, floor_shift_eq hp] at hj'
  change deck i ∘ (F (Y ω)).tipLog = deck m ∘ L (Y ω) at hi'
  change deck j ∘ (F ((Y ω).raise d)).tipLog = deck (m + k) ∘ L ((Y ω).raise d) at hj'
  rw [hred] at hγ1
  change (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos = deck m ∘ L (Y ω) ∧
    (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos = deck m ∘ (deck k ∘ L ((Y ω).raise d)) ∧
    (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos = deck m ∘ (deck 1 ∘ L (Y ω))
  rw [hγ0, hγ1, logLine_pos h0.2.toTipProps i 0 ⊤ rfl p (θ 0),
    logLine_pos h1.2.toTipProps j 0 ⊤ rfl p (θ 1), logLine_pos h0.2.toTipProps i 1 ⊤ rfl p (θ 0)]
  simp only [add_zero, hi', hj']
  refine ⟨True.intro, ?_, ?_⟩
  · funext t
    simp [Function.comp_def, deck_deck, add_comm]
  · funext t
    have hiEq := congrFun hi' t
    change deck i ((F (Y ω)).tipLog t) = deck m (L (Y ω) t) at hiEq
    change deck (i + 1) ((F (Y ω)).tipLog t) = deck m (deck 1 (L (Y ω) t))
    rw [← deck_deck, hiEq, deck_deck, deck_deck, add_comm m 1]

end

end IGBlueprint.Lib.N29_2Closed
