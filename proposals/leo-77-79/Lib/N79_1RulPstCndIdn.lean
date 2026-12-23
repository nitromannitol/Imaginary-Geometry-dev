import IGBlueprint.Lib.N79_1RulPstCndSit

/-!
# `CondStep`: the identity in the disk

`Sit.disk_id`: on an event of the stop on which the open set `O` is in the exterior of the path, the field in the disk at a test in `O` is replaced by the
mean and the variance, given the field at any other test. `Sit.proj`: the projection identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Sit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric N79_1RulPst
open IGBlueprint.Lib.N25_1Fin (egau)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)
open InteractingSLE.Coupling (projFactor)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {D : Chamber} {a : ℂ → ℝ} {w : Word} {Lv : Set Curve}
  {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} {W : Curve → ℝ} {κ : Measure (Fld I.window)} {S : Fld I.window → Curve}

/-- The stop is one which counts, and `O` is in the exterior. -/
def Sees (D : Chamber) (Lv : Set Curve) (O : Set ℂ) (C : Curve) : Prop := C ∈ Lv ∧ ∃ X t, At D C X t ∧ O ⊆ X.exterior t

variable (T : Sit p I second A D a w Lv E M W κ S)
include T

theorem read_char (h m : Fld I.window) (V : Window) (χ ψ : HTest) :
    cis (readDisk p I second D a h (χ + ψ)) = cis (∫ z, Rdg.add p I second D a z * (χ + ψ : HTest) z) * cis (h (up T.conf I.window (χ + ψ))) ∧
    cis (readDisk p I second D a m χ) * ev2 V (up T.conf I.window χ) (up T.conf I.window ψ) * cis (readDisk p I second D a h ψ) =
      cis (∫ z, Rdg.add p I second D a z * (χ + ψ : HTest) z) * rhs V m h (up T.conf I.window χ) (up T.conf I.window ψ) := by
  have h0 : ∀ φ : HTest, ∫ z, Rdg.add p I second D a z * φ z = readDisk p I second D a 0 φ := fun φ => by
    rw [T.read]; show _ = (0 : ℝ) + _; rw [zero_add]
  constructor
  · rw [T.read, cis_add']; ring
  · rw [T.read, T.read, cis_add', cis_add', h0 (χ + ψ), map_add, ← h0, ← h0, cis_add']
    unfold rhs; ring

/-- **The identity in the disk.** -/
theorem disk_id {L : Fld I.window → Curve} (hL : Measurable L) (hLe : L =ᵐ[κ] S) {G : Set Curve} (hG : MeasurableSet G) {O : Set ℂ} (hO : IsOpen O)
    (hOH : O ⊆ H) (hgood : ∀ᵐ h ∂κ, L h ∈ G → Sees D Lv O (L h)) {χ : HTest} (hχ : tsupport (χ : ℂ → ℝ) ⊆ O) (ψ : HTest) :
    ∫ h in L ⁻¹' G, cis (readDisk p I second D a h (χ + ψ)) ∂κ = ∫ h in L ⁻¹' G, cis (readDisk p I second D a (M 0 h) χ) *
      egau (greenCov (pre (place I D) (offTwo I A (L h))) (χ + ψ : HTest) (χ + ψ : HTest) - greenCov (pre (place I D) (offTwo I A (L h))) ψ ψ) *
        cis (readDisk p I second D a h ψ) ∂κ := by
  have := T.prob
  let N : Window := ⟨place I D '' O, SmallGammaGeodesics.CC.isOpen_image_conf hO (T.conf.1.mono hOH) (T.conf.2.injOn.mono hOH)⟩
  have hN : N ≤ T.box := by rintro _ ⟨z, hz, rfl⟩; exact T.conf.2.mapsTo (hOH hz)
  have key := up_id T.mark T.conf T.box_le (κ := κ.restrict (L ⁻¹' G)) hL (A := A) (fun C => T.clo C) (T.mean.mono_measure Measure.restrict_le_self) hN
    (fun i j hi => T.pair i j L hL hLe G hG (by
      filter_upwards [hgood, hLe, T.harm, T.val] with h b1 b2 b3 b4 b5
      obtain ⟨c1, X, t, c2, c3⟩ := b1 b5
      rw [b2] at c1 c2 ⊢
      obtain ⟨-, d2, -, -, d5⟩ := b4 c1 X t c2
      obtain ⟨-, e2, -⟩ := T.one b3 c2 d2 d5
      have hsub : tsupport (tfam I.window i : ℂ → ℝ) ⊆ place I D '' X.exterior t := hi.trans (image_mono c3)
      exact ⟨hsub.trans (by rintro _ ⟨z, hz, rfl⟩; exact d2 z hz), fun k hk => e2 k hk _ hsub⟩)) (χ := χ)
    (fun z hz => ⟨hOH (hχ hz), mem_image_of_mem _ (hχ hz)⟩) ψ
  rw [integral_congr_ae (Eventually.of_forall fun h => (T.read_char h 0 ⊥ χ ψ).1), integral_const_mul, key, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have h1 := (T.read_char h (M 0 h) (offTwo I A (L h)) χ ψ).2
  rw [ev2_up T.conf T.box_le (adm_two T.mark A (L h)) (T.clo (L h))] at h1
  exact h1.symm

/-- **The projection identity.** -/
theorem proj {L : Fld I.window → Curve} (hL : Measurable L) (hLe : L =ᵐ[κ] S) {G : Set Curve} (hG : MeasurableSet G) {V : Window} (hV : (V : Set ℂ) ⊆ H)
    (hgood : ∀ᵐ h ∂κ, L h ∈ G → Sees D Lv (V : Set ℂ) (L h)) (g : zsSub (V : Set ℂ)) (Ξ : HTest) :
    ∫ h in L ⁻¹' G, cis (readDisk p I second D a h (lapTest V g + Ξ)) ∂κ = projFactor V g Ξ * ∫ h in L ⁻¹' G, cis (readDisk p I second D a h Ξ) ∂κ := by
  rw [T.disk_id hL hLe hG V.isOpen hV hgood ((InteractingSLE.LocalSets.tsupport_lapTest_subset hV g).trans g.2.2.2) Ξ, ← integral_const_mul]
  refine setIntegral_congr_ae (hL hG) ?_
  filter_upwards [hgood, hLe, T.harm, T.val] with h b1 b2 b3 b4 b5
  obtain ⟨c1, X, t, c2, c3⟩ := b1 b5
  rw [b2] at c1 c2 ⊢
  obtain ⟨-, d2, -, -, d5⟩ := b4 c1 X t c2
  obtain ⟨k1, -, -, -, k5⟩ := T.one b3 c2 d2 d5
  rw [proj_one (pre_open T.conf _) (pre_sub _ _) k5 hV (c3.trans k1) g Ξ]

end IGBlueprint.Lib.N79_1RulPst.Sit
