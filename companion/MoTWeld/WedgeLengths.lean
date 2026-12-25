import MoTWeld.DiskReadings
import MoTWeld.LengthExponent
import MoTWeld.StableDensity

/-!
# The second clause of 76.3: the beads of the wedge and the density of their lengths

`wedge_readings`: almost surely all beads of the wedge have all readings, and the beads before a time have finite total lengths. `wedge_densities`: the
pair of the total lengths before `T` has a jointly continuous density, positive in the open quadrant and zero off it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Wedge

open MoT.Anc

/-- What almost every field of the intensity has, all beads of the collection have. The property need not be measurable. -/
theorem ae_beads {N : Measure (Fld quantumStrip)} [SigmaFinite N] {M : Measure BeadSequence}
    (h : Lev.IsPoisson points₇₆ ((volume.restrict (Ioi 0)).prod N) M) {p : Fld quantumStrip → Prop} (hp : ∀ᵐ k ∂N, p k) :
    ∀ᵐ D ∂M, ∀ n, p (D n).2.field := by
  let Z := toMeasurable N {k | ¬ p k}
  have hZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have h0 : N Z = 0 := by rw [measure_toMeasurable]; exact hp
  let A : Set (ℝ × Fld quantumStrip) := Prod.snd ⁻¹' Z
  have hA : MeasurableSet A := measurable_snd hZ
  have z : ((volume.restrict (Ioi 0)).prod N) A = 0 := Measure.quasiMeasurePreserving_snd.preimage_null h0
  have a := POIA.lintegral_lintegral h (measurable_one.indicator hA)
  simp_rw [lintegral_indicator_one hA] at a
  replace a := a.trans z
  have mz : AEMeasurable (fun D => points₇₆ D A) M := ((Measure.measurable_coe hA).comp measurable_points).aemeasurable
  filter_upwards [(lintegral_eq_zero_iff' mz).1 a] with D hD n
  by_contra c
  have e : WedgePoisson.hit A D = ∅ := by
    have hD' : points₇₆ D A = 0 := hD
    rw [WedgePoisson.points_apply D hA] at hD'
    simpa using hD'
  have m : n ∈ WedgePoisson.hit A D := subset_toMeasurable N _ c
  rw [e] at m
  exact m

/-- Finite total lengths before `T`, from the integrability of the small lengths. -/
theorem ae_finite {γ : ℝ} {N : Measure (Fld quantumStrip)} [SigmaFinite N] {M : Measure BeadSequence}
    (hf : ∀ᵐ k ∂N, ∀ s, WedgePoisson.len γ s k ≠ ⊤) (hs : ∫⁻ k, ENNReal.ofReal (min 1 ((lens γ k).1 + (lens γ k).2)) ∂N < ⊤)
    (h : Lev.IsPoisson points₇₆ ((volume.restrict (Ioi 0)).prod N) M) (T : ℝ) :
    ∀ᵐ D ∂M, ∀ s, sideMass γ D s (Ioo 0 T) < ⊤ := by
  have key := fun ξ => (WedgePoisson.char_functional h (WedgePoisson.measurable_tst γ T ξ) (WedgePoisson.small_tst hs ξ)).1
  filter_upwards [ae_beads h hf, key (1, 0), key (0, 1)] with D h0 h1 h2 s
  have hb : ∀ᵐ p ∂points₇₆ D, ∀ s, WedgePoisson.len γ s p.2 ≠ ⊤ := by
    have mb : MeasurableSet {p : ℝ × Fld quantumStrip | ∀ s, WedgePoisson.len γ s p.2 ≠ ⊤} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun s => ((WedgePoisson.measurable_len γ s).comp measurable_snd) (measurableSet_singleton ⊤).compl
    unfold points₇₆
    rw [Measure.ae_sum_iff' mb]
    exact fun n => (ae_dirac_iff mb).2 (h0 n)
  have go : ∀ ξ : ℝ × ℝ, (∀ k, dot ξ (lens γ k) = (WedgePoisson.len γ s k).toReal) → Integrable (WedgePoisson.tst γ T ξ) (points₇₆ D) →
      sideMass γ D s (Ioo 0 T) < ⊤ := by
    intro ξ hξ hi
    rw [WedgePoisson.sideMass_eq]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hi.2
    filter_upwards [hb] with p hp
    by_cases hq : p ∈ WedgePoisson.early T
    · rw [indicator_of_mem hq, WedgePoisson.tst, indicator_of_mem hq, hξ, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hp s)]
    · rw [indicator_of_notMem hq]; exact zero_le
  cases s
  · exact go (1, 0) (fun k => by simp [dot, lens, WedgePoisson.len]) h1
  · exact go (0, 1) (fun k => by simp [dot, lens, WedgePoisson.len]) h2

/-- **The readings of the wedge**, the first part of the second clause of 76.3. -/
theorem wedge_readings :
    ∀ (γ W : ℝ) (M : Measure BeadSequence), Rng γ W → quantumWedge γ W M → wedgeReadings γ M := by
  intro γ W M hr hM
  obtain ⟨-, N, hN, -, h⟩ := (WedgePoisson.wedgePoisson γ W M hr).1 hM
  obtain ⟨hσ, hg⟩ := (Readings.disk_readings γ W hr).2.2.2 N hN
  have J := JumpLaw.jumpLaw γ W N hr hN
  have ml := WedgePoisson.measurable_lens γ
  have hf : ∀ᵐ k ∂N, ∀ s, WedgePoisson.len γ s k ≠ ⊤ := by
    filter_upwards [ae_of_ae_map ml.aemeasurable J.pos] with k hk s c
    cases s
    · exact hk.1.ne' (show (WedgePoisson.len γ .left k).toReal = 0 by rw [c]; rfl)
    · exact hk.2.ne' (show (WedgePoisson.len γ .right k).toReal = 0 by rw [c]; rfl)
  have hs := J.small
  rw [lintegral_map (by fun_prop) ml] at hs
  filter_upwards [ae_beads h hg, ae_all_iff.2 fun n : ℕ => ae_finite hf hs h n] with D h1 h2
  refine ⟨h1, fun T _ s => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) (h2 n s)
  by_cases hk : (D k).1 ∈ Ioo 0 T
  · rw [ite_eq_left hk, ite_eq_left ⟨hk.1, hk.2.trans_le hn⟩]
  · rw [ite_eq_right hk]; exact zero_le

/-- The exponent of the lengths is in `(0,1)`. -/
theorem index_mem {γ W : ℝ} (hr : Rng γ W) : 1 - 2 * W / γ ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < γ ^ 2 := pow_pos hr.1.1 2
  have h1 : 2 * W / γ ^ 2 < 1 := by rw [div_lt_one h]; linarith [hr.2.2]
  have h2 : 0 < 2 * W / γ ^ 2 := div_pos (by linarith [hr.2.1]) h
  constructor <;> linarith

/-- **The densities of the two total lengths**, the second part of the second clause of 76.3. -/
theorem wedge_densities :
    ∀ (γ W : ℝ) (M : Measure BeadSequence), Rng γ W → quantumWedge γ W M → ∃ q, hasBeadDensities γ M q := by
  intro γ W M hr hM
  obtain ⟨hP, N, hN, -, h⟩ := (WedgePoisson.wedgePoisson γ W M hr).1 hM
  obtain ⟨q, h1, h2, h3, h4⟩ := Quadrant.stableDensity _ (index_mem hr) _ (JumpLaw.jumpLaw γ W N hr hN)
  refine ⟨q, h1, fun T hT => ?_, h3, h4⟩
  obtain ⟨m, hc⟩ := WedgePoisson.lengthExponent γ W N M hr hN h T hT
  refine ⟨m, h2 T _ hT ⟨by rw [Measure.map_apply_of_aemeasurable m MeasurableSet.univ, preimage_univ, measure_univ]⟩ (fun ξ => ?_) ?_⟩
  · have mc : Measurable fun z => cis (dot ξ z) := Quadrant.continuous_cis.measurable.comp (Quadrant.measurable_dot ξ)
    rw [integral_map m mc.aestronglyMeasurable]
    exact hc ξ
  · have ms : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} :=
      (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff m ms).2 (ae_of_all _ fun D => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩)

end MoT.Weld.Wedge
