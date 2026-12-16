import IGBlueprint.Lib.N6_3Stub
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 6.3: stubs under a spherical isometry

An isometry of the sphere keeps constant-clock representatives (`rep_cmap`), hence commutes with
stubs (`stub_cmap`). The end exchange `z ↦ -1/z` is such an isometry (`iso_exchange`), so germ
sets of the exchanged terminal reference pull back to germ sets at the start (IG.tex 2342-2346:
"in the same physical domain").
-/

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N1_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-! ### Representatives under an isometry -/

theorem tvSet_rawMap {f : Sph → Sph} (hf : Iso f) (p : RawCurve) (t : I) (δ : ℝ) :
    N4_3Rep.tvSet (rawMap hf p) t δ = N4_3Rep.tvSet p t δ := by
  unfold N4_3Rep.tvSet
  simp only [rawMap_apply, show ∀ x y, sdist (f x) (f y) = sdist x y from hf]

theorem clock_rawMap {f : Sph → Sph} (hf : Iso f) (p : RawCurve) (t : I) :
    Curve.clock (rawMap hf p) t = Curve.clock p t :=
  clock_eq_of_tv fun n => by
    unfold N4_3Rep.tv
    rw [N4_3Rep.tv_eq, N4_3Rep.tv_eq, tvSet_rawMap]

theorem rawMap_mem_CS {f : Sph → Sph} (hf : Iso f) {p : RawCurve} (hp : p ∈ CS) :
    rawMap hf p ∈ CS := by
  intro t
  rw [clock_rawMap, clock_rawMap]
  exact cs_iff.1 hp t

theorem rep_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) :
    (cmap hf c).rep = rawMap hf c.rep := by
  have hc : cmap hf c = Curve.ofRaw (rawMap hf c.rep) := by
    conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
    rfl
  refine injOn_ofRaw (rep_mem _) (rawMap_mem_CS hf (rep_mem c)) ?_
  rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _)]
  exact hc

theorem start_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) : (cmap hf c).start = f c.start := by
  rw [start_eq_rep, start_eq_rep, rep_cmap]; rfl

theorem firstTime_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) (r : ℝ) :
    (cmap hf c).firstTime (outside (cmap hf c).start r) = c.firstTime (outside c.start r) := by
  unfold Curve.firstTime
  congr 2
  ext t
  simp only [mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [run_of_mem ht, run_of_mem ht, rep_cmap, start_cmap, outside_eq, outside_eq, mem_setOf_eq,
    mem_setOf_eq, rawMap_apply, hf]

theorem part_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) {t : ℝ} (ht : t ∈ I) :
    (cmap hf c).part 0 t = cmap hf (c.part 0 t) := by
  rw [part_eq_scale _ ht, part_eq_scale c ht, cmap_ofRaw, rep_cmap]
  rfl

/-- **Stubs commute with isometries.** -/
theorem stub_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) (r : ℝ) :
    (cmap hf c).stub r = cmap hf (c.stub r) := by
  rw [stub_eq, stub_eq, firstTime_cmap]
  exact part_cmap hf c ⟨N2_9.firstTime_nonneg c _, N2_9.firstTime_le_one c _⟩

/-! ### The end exchange is an isometry -/

theorem exchange_pole : exchange pole = pt 0 := by
  show atInfinity (fun z : ℂ => ((-1 : ℝ) : ℂ) * z) (pt 0) = pt 0
  simp [atInfinity, pt]

theorem exchange_zero : exchange (pt 0) = pole := by
  show atInfinity (fun z : ℂ => ((-1 : ℝ) : ℂ) * z) (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
  simp [atInfinity, pole]

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  show atInfinity (fun z : ℂ => ((-1 : ℝ) : ℂ) * z) (if z = 0 then pole else pt z⁻¹) = pt (-z⁻¹)
  simp [atInfinity, pt, hz]

theorem sq_inv {z : ℂ} (hz : z ≠ 0) : √(1 + ‖-z⁻¹‖ ^ 2) = √(1 + ‖z‖ ^ 2) / ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [norm_neg, norm_inv, show 1 + ‖z‖⁻¹ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]

theorem norm_inv_sub {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖-z⁻¹ - -w⁻¹‖ = ‖z - w‖ / (‖z‖ * ‖w‖) := by
  rw [show -z⁻¹ - -w⁻¹ = (z - w) / (z * w) by field_simp; ring, norm_div, norm_mul]

theorem sdist_exchange_pole (x : Sph) :
    sdist (exchange pole) (exchange x) = sdist pole x := by
  induction x using OnePoint.rec with
  | infty =>
    show sdist (exchange pole) (exchange pole) = sdist pole pole
    rw [IGBlueprint.Lib.CurveBorel.sdist_self, IGBlueprint.Lib.CurveBorel.sdist_self]
  | coe w =>
    show sdist (exchange pole) (exchange (pt w)) = sdist pole (pt w)
    by_cases hw : w = 0
    · subst hw
      rw [exchange_pole, exchange_zero, sdist_pt_pole, sdist_pole_pt]
    · rw [exchange_pole, exchange_pt hw, sdist_pt_pt, sdist_pole_pt, sq_inv hw]
      congr 2
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hs : 0 < √(1 + ‖w‖ ^ 2) := by positivity
      rw [zero_sub, norm_neg, norm_neg, norm_inv, norm_zero]
      field_simp
      simp

theorem sdist_exchange_zero (x : Sph) :
    sdist (exchange (pt 0)) (exchange x) = sdist (pt 0) x := by
  induction x using OnePoint.rec with
  | infty =>
    show sdist (exchange (pt 0)) (exchange pole) = sdist (pt 0) pole
    rw [IGBlueprint.Lib.CurveBorel.sdist_comm, sdist_exchange_pole,
      IGBlueprint.Lib.CurveBorel.sdist_comm]
  | coe w =>
    show sdist (exchange (pt 0)) (exchange (pt w)) = sdist (pt 0) (pt w)
    by_cases hw : w = 0
    · subst hw
      rw [IGBlueprint.Lib.CurveBorel.sdist_self, IGBlueprint.Lib.CurveBorel.sdist_self]
    · rw [exchange_zero, exchange_pt hw, sdist_pole_pt, sdist_pt_pt, sq_inv hw]
      congr 2
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hs : 0 < √(1 + ‖w‖ ^ 2) := by positivity
      rw [zero_sub, norm_neg, norm_zero]
      field_simp
      simp

/-- **The end exchange preserves the spherical distance.** -/
theorem iso_exchange : Iso exchange := by
  intro x y
  induction x using OnePoint.rec with
  | infty => exact sdist_exchange_pole y
  | coe z =>
    by_cases hz : z = 0
    · subst hz; exact sdist_exchange_zero y
    induction y using OnePoint.rec with
    | infty =>
      show sdist (exchange (pt z)) (exchange pole) = sdist (pt z) pole
      rw [IGBlueprint.Lib.CurveBorel.sdist_comm, sdist_exchange_pole,
        IGBlueprint.Lib.CurveBorel.sdist_comm]
    | coe w =>
      show sdist (exchange (pt z)) (exchange (pt w)) = sdist (pt z) (pt w)
      by_cases hw : w = 0
      · subst hw
        rw [IGBlueprint.Lib.CurveBorel.sdist_comm, sdist_exchange_zero,
          IGBlueprint.Lib.CurveBorel.sdist_comm]
      rw [exchange_pt hz, exchange_pt hw, sdist_pt_pt, sdist_pt_pt, sq_inv hz, sq_inv hw,
        norm_inv_sub hz hw]
      congr 2
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hm : 0 < ‖w‖ := norm_pos_iff.2 hw
      field_simp

end IGBlueprint.Lib.N6_3
