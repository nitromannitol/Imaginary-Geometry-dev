import IGBlueprint.Lib.N53_1FinLft
import IGBlueprint.Lib.N53_1FinHSep
import IGBlueprint.Lib.N53_1FinHEnd
import IGBlueprint.Lib.N46_2FinMeaF

/-!
# Node 53.1: `HitStep` from `LandStep`

`band_null`: the event that a logarithm of a label is in the band is measurable up to a null set (the first part of the proof is copied from
`liftStep'` in `N53_1FinLft`). **`hitStep_of`**: `HitStep` from the landing of the arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N42_4Fin (Lq exists_vals aem_walls aem_sector r_pos prob_wp)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift secIdx secIdx_shift measurable_secIdx exists_walls_smp)
open IGBlueprint.Lib.N40_3Fin (of_plaw)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N29_8Fin (nu)
open IGBlueprint.Lib.N29_7Fin (Fine sheet_zero)

variable {K : ℝ} {p : Seed} {v : ℂ}

/-- **The event that a logarithm is in the band.** -/
theorem band_null (hK : narrow K) (hp : p.sector K) (hv : v ≠ 0) (n j : ℤ) :
    NullMeasurableSet {x : WPField p.r | deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r)))} (wpField p.r) := by
  have hW := aem_walls hp
  have hF := aem_sector hp
  obtain ⟨ℓ, hℓ, hl⟩ := exists_vals hp
  have m1 : ∀ q : ℚ, Measurable fun x => (ℓ (hW.mk _ x)).1 q := fun q =>
    (measurable_pi_apply q).comp (measurable_fst.comp (hℓ.comp hW.measurable_mk))
  have m2 : ∀ q : ℚ, Measurable fun x => (ℓ (hW.mk _ x)).2 q := fun q =>
    (measurable_pi_apply q).comp (measurable_snd.comp (hℓ.comp hW.measurable_mk))
  -- on a measurable set of full measure the values at rational times are those of the walls
  obtain ⟨N, hN, hNm, hNe⟩ := ((ae_of_ae_map hW hl).and hW.ae_eq_mk).exists_measurable_mem
  have hN : ∀ᵐ x ∂wpField p.r, x ∈ N := hN
  let f₁ : WPField p.r → ℝ → ℂ := fun x => if x ∈ N then (wallLines p (walls p x)).1.pos else fun _ => 0
  let f₂ : WPField p.r → ℝ → ℂ := fun x => if x ∈ N then (wallLines p (walls p x)).2.pos else fun _ => 0
  have n1 : ∀ q : ℚ, Measurable fun x => f₁ x q := fun q => by
    have e : (fun x => f₁ x q) = fun x => if x ∈ N then (ℓ (hW.mk _ x)).1 q else 0 := funext fun x => by
      by_cases h : x ∈ N
      · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
        rw [ite_eq_left h, ite_eq_left h, ← (hNe x h).2]; exact (hNe x h).1.1 q
      · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
        rw [ite_eq_right h, ite_eq_right h]
    rw [e]; exact Measurable.ite hNm (m1 q) measurable_const
  have n2 : ∀ q : ℚ, Measurable fun x => f₂ x q := fun q => by
    have e : (fun x => f₂ x q) = fun x => if x ∈ N then (ℓ (hW.mk _ x)).2 q else 0 := funext fun x => by
      by_cases h : x ∈ N
      · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
        rw [ite_eq_left h, ite_eq_left h, ← (hNe x h).2]; exact (hNe x h).1.2 q
      · show (if x ∈ N then _ else _ : ℝ → ℂ) q = _
        rw [ite_eq_right h, ite_eq_right h]
    rw [e]; exact Measurable.ite hNm (m2 q) measurable_const
  have key : ∀ j : ℤ, NullMeasurableSet {x | deck j v.log ∈ sectorInterior p (walls p x)} (wpField p.r) := fun j => by
    obtain ⟨E₁, k1, e1⟩ := N29_1.exists_measurableSet_mem_upSet' (f := f₁) n1 (measurable_const (a := deck j v.log))
    obtain ⟨E₂, k2, e2⟩ := N29_1.exists_measurableSet_mem_downSet (f := f₂) n2 (measurable_const (a := deck j v.log))
    refine (k1.inter k2).nullMeasurableSet.congr ?_
    filter_upwards [hN, off_ae hK hp hv] with x a1 ⟨_, a2, _⟩
    have b1 : f₁ x = (wallLines p (walls p x)).1.pos := ite_eq_left a1
    have b2 : f₂ x = (wallLines p (walls p x)).2.pos := ite_eq_left a1
    have c1 := e1 x (b1 ▸ a2.la)
    have c2 := e2 x (b2 ▸ a2.lc)
    rw [b1] at c1; rw [b2] at c2
    exact propext (and_congr c1 c2)
  have hI : AEMeasurable (fun x => secIdx p (sectorField p x)) (wpField p.r) := (measurable_secIdx p).comp_aemeasurable hF
  have h1 : NullMeasurableSet (⋃ m : ℤ, (fun x => secIdx p (sectorField p x)) ⁻¹' {m} ∩ {x | deck (j - n + m) v.log ∈ sectorInterior p (walls p x)})
      (wpField p.r) := .iUnion fun m => (hI.nullMeasurableSet_preimage (measurableSet_singleton m)).inter (key _)
  refine h1.congr ?_
  filter_upwards [off_ae hK hp hv, N48_6Fin.shf_ae hp] with x ⟨a1, _, a3⟩ a4
  have h2 : deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) ↔ deck (j - n) v.log ∈ sectorInterior p (sectorWalls p x.rep) := by
    rw [← band_shf a1.la a1.lc (a4 n).1 (a4 n).2, deck_deck, add_sub_cancel]
  refine propext (Iff.trans ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨_, rfl, (a3 _).2 h⟩⟩ h2.symm)
  obtain ⟨m, hm, h⟩ := mem_iUnion.1 h
  have hm : secIdx p (sectorField p x) = m := hm
  exact (a3 _).1 (hm ▸ h)

/-- **`HitStep` from the landing of the arms.** -/
theorem hitStep_of (hL : LandStep) : HitStep := by
  intro K p v hK hp hv
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have hσ := (N40_3Fin.sigma_facts hp).1
  have key : ∀ j : ℤ, ∃ f : RegularPair → Bool, Measurable f ∧ ∀ᵐ h ∂wpField p.r, ∀ n : ℤ,
      (h ∈ {x : WPField p.r | deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r)))} →
        f (regularPair p (shift h.rep (n * p.r)) (deck j v.log)) = true) ∧
      (h ∈ {x : WPField p.r | deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r)))}ᶜ →
        f (regularPair p (shift h.rep (n * p.r)) (deck j v.log)) = false) := fun j => by
    refine exists_read sepb_pair (N22_1Fin.measurable_reduceField p.r) (fun x => ⟨x.rep, N21_2.reduce_rep (N21_2.seed_r_pos hg) x⟩)
      (fun n => (N46_2Fin.measStep p hg hk (deck j v.log) n).1) (fun n => band_null hK hp hv n j) (fun n => (band_null hK hp hv n j).compl)
      ((ends_ae hL hK hp hv).and (ae_all_iff.2 fun i : ℤ => gl_ae hp (ang i))) ?_
    rintro x x' n n' ⟨a1, a2⟩ ⟨b1, b2⟩ hx hx' he
    obtain ⟨⟨c1, c2⟩, i₁, i₂, ⟨t₁, σ₁, T₁⟩, ⟨t₂, σ₂, T₂⟩, c3⟩ := a1 n j
    obtain ⟨⟨d1, d2⟩, k₁, k₂, ⟨s₁, τ₁, U₁⟩, ⟨s₂, τ₂, U₂⟩, d3⟩ := b1 n' j
    have e1 := same_angle hσ c1 d1 (congrArg Prod.fst he) (a2 i₁ n) (b2 k₁ n') T₁ U₁
    have e2 := same_angle hσ c2 d2 (congrArg Prod.snd he) (a2 i₂ n) (b2 k₂ n') T₂ U₂
    exact hx' (d3.2 (e1 ▸ e2 ▸ c3.1 hx))
  choose hit h1 h2 using key
  refine ⟨hit, h1, ?_⟩
  filter_upwards [ae_all_iff.2 h2] with h h3 n j
  obtain ⟨a1, a2⟩ := h3 j n
  refine ⟨fun h4 => ?_, a1⟩
  by_contra h5
  rw [a2 h5] at h4
  exact Bool.false_ne_true h4

end IGBlueprint.Lib.N53_1Fin
