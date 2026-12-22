import IGBlueprint.Lib.N9_4FinBdd
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.Lib.N9_1Closed

/-!
# Node 9.4: the reference law and the signed law of a two-wall profile

`change_val`, `absP`: the profile with the absolute displacements. `ref_stat`: the reference law is
stationary for it (from 7.4). `aem_mark`: the side derivatives at the marks are a.e. measurable.
`Q_facts`: the signed law as a quotient of integrals. `list_tight`: a finite union bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

/-- The statement of 7.4. -/
abbrev H74 : Prop := ∀ (k : ℝ) (p : Profile), ordinary k → p.valid → p.endsOK →
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k)

theorem change_val {u : Wall} (hu : u.valid) (g : ℝ → ℝ) (r : ℝ) : (u.change g).val r = g (u.val r) := by
  obtain ⟨j, hj⟩ := initial (p := fun i => u.pos i) hu.1 r
  have h2 : u.val r = vW u j := by
    unfold Wall.val vW
    exact congrArg _ (Finset.sum_congr rfl fun i _ => if_congr (hj i) rfl rfl)
  rw [h2, ← vW_change hu g j]
  unfold Wall.val vW
  refine congrArg _ (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
  have h3 := pos_change u g (Fin.cast (length_change u g) i)
  have h4 := hj (Fin.cast (length_change u g) i)
  rw [← h3] at h4
  exact h4

/-- The profile with the absolute displacements. -/
def absP (p : Profile) : Profile := ⟨fun s => (p.wall s).change abs, p.one, p.r⟩

variable {k : ℝ} {p : Profile}

theorem absP_valid (hp : p.valid) : (absP p).valid := ⟨fun s => valid_change (hp.1 s) abs, hp.2⟩

theorem absP_val (hp : p.valid) (s : Side) (r : ℝ) : ((absP p).wall s).val r = |(p.wall s).val r| :=
  change_val (hp.1 s) abs r

theorem absP_ends (hp : p.valid) : (absP p).endsOK := fun s _ => by
  refine ⟨abs_nonneg _, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, ∀ m ∈ ((absP p).wall s).steps, m.1 ≤ r := by
    obtain ⟨r, hr⟩ := (((absP p).wall s).steps.map Prod.fst).toFinset.finite_toSet.bddAbove
    exact ⟨r, fun m hm => hr (by simpa using ⟨m.2, hm⟩)⟩
  rw [← high_val hr, absP_val hp]
  exact abs_nonneg _

theorem absP_bounded (hp : p.valid) {n : ℕ} {B : ℝ} (h : p.bounded n B) : (absP p).bounded n B := fun s =>
  ⟨(length_change _ _).le.trans (h s).1, fun r hr => by
    show |((absP p).wall s).val r| ≤ B
    rw [absP_val hp, abs_abs]; exact (h s).2 r hr⟩

theorem ref_prob (hk : 0 < k) (hp : p.valid) : IsProbabilityMeasure (p.reference k) := by
  rw [ref_eq hp]
  exact StageLaw.isProbabilityMeasure_chordal hk (ref_legal hk hp).1

/-- **Almost every path is good.** -/
theorem ref_good (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) : ∀ᵐ c ∂p.reference k, Good c := by
  have h := part_mid hko hp
  rw [ref_eq hp] at h ⊢
  filter_upwards [h, ae_ref hko hp] with c h2 h3
  exact ⟨(isMiddle_iff h1).1 h2.1, fun s => h3.2.2 s (Or.inl h1)⟩

/-- **The reference law is stationary for the absolute displacements.** -/
theorem ref_stat (h74 : H74) (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    (absP p).stationary k (p.reference k) := by
  have hq := absP_valid hp
  have h2 : (absP p).reference k = p.reference k := ref_congr hko.1 hq hp h1 h1 fun s r _ => by
    rw [absP_val hp, abs_abs]
  have h3 : chordal k ((absP p).actual k) = p.reference k := by
    rw [← h2]
    unfold Profile.actual Profile.reference Profile.protectedWord
    have ho : ∀ f, ((absP p).wordFor k f).ordered := fun f => by
      rw [wordFor_eq hq]; exact Shp.ordered _ _
    refine N14_1.chordal_eq_of_cum hko.1 (ho _) (ho _) fun s r hr => ?_
    rw [cum_word hq (Or.inl h1) k _ hr, cum_word hq (Or.inl h1) k _ hr]
    simp only [absP_val hp, abs_abs, id]
  have := ref_prob hko.1 hp
  have h4 : (absP p).restricted k = p.reference k := by
    unfold Profile.restricted
    rw [h3]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have h := part_mid hko hq
    rw [h2] at h
    exact h.mono fun c hc => hc.1.2.2
  have h5 : (absP p).ordinaryLaw k = p.reference k := by
    unfold Profile.ordinaryLaw normalize
    rw [h4, measure_univ, inv_one, one_smul]
  rw [← h5]
  exact (h74 k _ hko hq (absP_ends hp)).2.2

/-- **The side derivatives at the marks are a.e. measurable.** -/
theorem aem_mark (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) {s : Side} {m : ℝ × ℝ}
    (hm : m ∈ (p.wall s).steps) : AEMeasurable (fun c => sideD c (s.sign * m.1)) (p.reference k) := by
  have hW : WP p s = p.wall s := WP_req (Or.inl h1)
  rw [← hW] at hm
  obtain ⟨i, rfl⟩ := List.get_of_mem hm
  rw [ref_eq hp]
  have h := aem_d (shpP p hp) (σ := valP p hp k abs) hko (ref_legal hko.1 hp) (s := s)
    ((ae_ref hko hp).mono fun c hc => hc.2.1.2 s (Or.inl h1)) i
  exact h

theorem aem_dens (hko : ordinary k) (hp : p.valid) : AEMeasurable (p.density k) (p.reference k) := by
  have h := aem_denE hko hp (protected_gt hko.1 hp) fun s h => protected_ge hp h
  rw [ref_eq hp]
  refine (Real.measurable_exp.comp_aemeasurable h).congr ?_
  exact (ae_ref hko hp).mono fun c hc => (density_eq hp hc.2.2).symm

/-! ### The signed law -/

theorem wt_univ (hko : ordinary k) (hp : p.valid) : p.weighted k univ < ⊤ ↔
    Integrable (p.density k) (p.reference k) := by
  unfold Profile.weighted weight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm := (aem_dens hko hp).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[p.reference k] p.density k := (part_mid hko hp).mono fun c hc => hc.2.le
  rw [← hasFiniteIntegral_iff_ofReal h0]
  exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩

/-- **The signed law as a quotient of integrals.** -/
theorem Q_facts (hko : ordinary k) (hp : p.valid) (hf : p.weighted k univ < ⊤) :
    IsProbabilityMeasure (p.Q k) ∧ p.Q k ≪ p.reference k ∧ Integrable (p.density k) (p.reference k) ∧
      0 < ∫ c, p.density k c ∂p.reference k ∧
      ∀ f : Curve → ℝ, ∫ c, f c ∂p.Q k =
        (∫ c, f c * p.density k c ∂p.reference k) / ∫ c, p.density k c ∂p.reference k := by
  have hi := (wt_univ hko hp).1 hf
  have h0 : 0 ≤ᵐ[p.reference k] p.density k := (part_mid hko hp).mono fun c hc => hc.2.le
  have hpos := part_pos hko hp
  have hm : p.weighted k univ = ENNReal.ofReal (∫ c, p.density k c ∂p.reference k) := by
    unfold Profile.weighted weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi h0]
  have hi0 : 0 < ∫ c, p.density k c ∂p.reference k := by rw [hm] at hpos; exact ENNReal.ofReal_pos.1 hpos
  refine ⟨⟨?_⟩, ?_, hi, hi0, fun f => ?_⟩
  · show ((p.weighted k univ)⁻¹ • p.weighted k) univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hf.ne
  · exact Measure.AbsolutelyContinuous.smul_left (withDensity_absolutelyContinuous _ _) _
  · show ∫ c, f c ∂((p.weighted k univ)⁻¹ • p.weighted k) = _
    rw [integral_smul_measure, hm, ENNReal.toReal_inv, ENNReal.toReal_ofReal hi0.le, div_eq_inv_mul, smul_eq_mul]
    congr 1
    show ∫ c, f c ∂(p.reference k).withDensity _ = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ (aem_dens hko hp).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (h0.mono fun c hc => ?_)
    show (ENNReal.ofReal _).toReal • _ = _
    rw [ENNReal.toReal_ofReal hc, smul_eq_mul, mul_comm]

/-! ### A finite union bound -/

theorem list_tight {ν : Measure Curve} [IsFiniteMeasure ν] {L ε : ℝ} (X : List ℝ)
    (hX : ∀ x ∈ X, ν.real {c | L < sideD c x} ≤ ε) {A : Set Curve}
    (hA : ∀ᵐ c ∂ν, c ∈ A → ∃ x ∈ X, L < sideD c x) : ν.real A ≤ X.length * ε := by
  have h1 : ν.real {c | ∃ x ∈ X, L < sideD c x} ≤ X.length * ε := by
    clear hA
    induction X with
    | nil => simp
    | cons x X ih =>
      have e : {c | ∃ y ∈ x :: X, L < sideD c y} = {c | L < sideD c x} ∪ {c | ∃ y ∈ X, L < sideD c y} := by
        ext c; simp
      rw [e]
      refine (measureReal_union_le _ _).trans ?_
      have := ih fun y hy => hX y (List.mem_cons_of_mem _ hy)
      have h2 := hX x List.mem_cons_self
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  exact hA

end IGBlueprint.Lib.N9_4Fin
