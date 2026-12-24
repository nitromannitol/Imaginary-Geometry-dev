import IGBlueprint.Lib.N42_4FinIns
import IGBlueprint.Lib.N21_2FinPull

/-!
# Node 69.1: all lenses at once, with a free scale

`lens_back2`: as `N42_4Fin.lens_back`, the bad set may see two points of the half-plane and their images. `dilF`: the field in the scaled half-plane;
`dil_field`: the field of the scaled lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N40_4Fin (walls LineP Two gap_injOn)
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls dil)
open IGBlueprint.Lib.N29_8Plane (Hs Cd toCode ext0 ext0_eq Key ArgOK lensF lensF_ext lensA fld fld0 fld0_eq fld_eq Conf measurable_fld0)

variable {p : Seed} {K : ℝ} {J : Walls → Measure PlaneField} {d : Walls} {l : Lens} {n j : ℕ} {k : ℤ} {ℓ : Walls → Lq}

/-- What the bad set sees of two points. -/
abbrev Pts : Type := (ℂ × ℂ) × ℂ × ℂ

/-- **From one lens to all lenses**, with two points. -/
theorem lens_back2 (hp : p.sector K) (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {T : Type} [MeasurableSpace T]
    {z : PlaneField → T} (hz : AEMeasurable z ((wpField p.r).map (sectorField p))) {B : Set (Pts × HField × T)}
    (hB : MeasurableSet B)
    (h : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ w ∈ H, ∀ w' ∈ H,
      (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 y, z y) ∉ B) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ w ∈ H, ∀ w' ∈ H,
      (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 (sectorField p x), z (sectorField p x)) ∉ B := by
  have := prob_wp hp
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  have hzx : ∀ᵐ x ∂wpField p.r, z (sectorField p x) = hz.mk z (sectorField p x) := ae_of_ae_map (aem_sector hp) hz.ae_eq_mk
  let R : ℕ → ℕ → ℤ → Set ((Walls × PlaneField) × ((Cd × Eq2) × (Hs × Hs))) := fun n j k => {q | Rl n j k (ℓ q.1.1) q.2.1.1 q.2.1.2 ∧
    ((((q.2.2.1 : ℂ), q.2.1.1.1.1 q.2.2.1), ((q.2.2.2 : ℂ), q.2.1.1.1.1 q.2.2.2)), fld0 p 0 (q.1.2, q.2.1.1), hz.mk z q.1.2) ∈ B}
  have hRm : ∀ n j k, MeasurableSet (R n j k) := fun n j k => by
    have h1 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × (Hs × Hs)) => (ℓ q.1.1, q.2.1) :=
      (hℓ.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × (Hs × Hs)) =>
        (((q.2.2.1 : ℂ), q.2.1.1.1.1 q.2.2.1), ((q.2.2.2 : ℂ), q.2.1.1.1.1 q.2.2.2)) := by
      have : Continuous fun q : (Cd × Eq2) × (Hs × Hs) => (((q.2.1 : ℂ), q.1.1.1.1 q.2.1), ((q.2.2 : ℂ), q.1.1.1.1 q.2.2)) := by fun_prop
      exact this.measurable.comp measurable_snd
    have h3 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × (Hs × Hs)) => fld0 p 0 (q.1.2, q.2.1.1) :=
      (measurable_fld0 p 0).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    have h4 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × (Hs × Hs)) => hz.mk z q.1.2 :=
      hz.measurable_mk.comp (measurable_snd.comp measurable_fst)
    exact (measurableSet_setOfPred.2 ((meas_rl n j k).comp h1)).inter ((h2.prodMk (h3.prodMk h4)) hB)
  have hN := fun n j k => N27_1Fin.proj_null (std_pair hp) (hRm n j k)
  have key : ∀ {d : Walls} {y : PlaneField} {l : Lens} {n j : ℕ} {k : ℤ}, Gd p d → Vl p ℓ d → l.occupied p d → l.scaled → Key l n j k →
      z y = hz.mk z y → ((∃ q, ((d, y), q) ∈ R n j k) ↔ ∃ w ∈ H, ∃ w' ∈ H,
        (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 y, z y) ∈ B) := by
    intro d y l n j k hd hv hl hs hk hy
    constructor
    · rintro ⟨⟨⟨c, e⟩, w, w'⟩, h1, h2⟩
      obtain ⟨h3, h4⟩ := rl_unique hd hv hl hs hk h1
      refine ⟨w, w.2, w', w'.2, ?_⟩
      have h5 : fld0 p 0 (y, c) = l.field p 0 y := (fld0_eq p 0 (show c ∈ Conf from ⟨h1.chart.diff, h1.chart.inj⟩) y).trans (h4 y)
      have h6 : c.1.1 w = l.liftMap w := (ext0_eq _ w.2).symm.trans (h3 w w.2)
      have h7 : c.1.1 w' = l.liftMap w' := (ext0_eq _ w'.2).symm.trans (h3 w' w'.2)
      rw [hy, ← h5, ← h6, ← h7]; exact h2
    · rintro ⟨w, hw, w', hw', h2⟩
      obtain ⟨c, e, h1⟩ := rl_exists hd hv hl hs hk
      obtain ⟨h3, h4⟩ := rl_unique hd hv hl hs hk h1
      refine ⟨((c, e), ⟨w, hw⟩, ⟨w', hw'⟩), h1, ?_⟩
      have h5 : fld0 p 0 (y, c) = l.field p 0 y := (fld0_eq p 0 (show c ∈ Conf from ⟨h1.chart.diff, h1.chart.inj⟩) y).trans (h4 y)
      have h6 : c.1.1 ⟨w, hw⟩ = l.liftMap w := (ext0_eq _ hw).symm.trans (h3 w hw)
      have h7 : c.1.1 ⟨w', hw'⟩ = l.liftMap w' := (ext0_eq _ hw').symm.trans (h3 w' hw')
      show (((w, c.1.1 ⟨w, hw⟩), (w', c.1.1 ⟨w', hw'⟩)), fld0 p 0 (y, c), hz.mk z y) ∈ B
      rw [h5, h6, h7, ← hy]; exact h2
  have hzf := ae_fib hp hJ (q := fun _ y => z y = hz.mk z y) hzx
  have hgood : ∀ᵐ d ∂(wpField p.r).map (walls p), Gd p d ∧ Vl p ℓ d ∧ (∀ᵐ y ∂J d, z y = hz.mk z y) ∧
      ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ w ∈ H, ∀ w' ∈ H,
        (((w, l.liftMap w), (w', l.liftMap w')), l.field p 0 y, z y) ∉ B := by
    filter_upwards [ae_gd hp, hv, hzf, h] with d a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have hb : ∀ᵐ x ∂wpField p.r, ∀ n j k, J (walls p x) {y | (walls p x, y) ∈ {x | ∃ q, (x, q) ∈ R n j k}} = 0 →
      (walls p x, sectorField p x) ∉ {x | ∃ q, (x, q) ∈ R n j k} :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => back2 hp hJ (hN n j k)
  filter_upwards [ae_of_ae_map (aem_walls hp) hgood, hb, hzx] with x ⟨a1, a2, a3, a4⟩ a5 a6 l hl hs w hw w' hw' hwB
  obtain ⟨n, j, k, hk⟩ := exists_key2 (a1.lift hl) hs
  refine a5 n j k (measure_eq_zero_iff_ae_notMem.2 ?_) ((key a1 a2 hl hs hk a6).2 ⟨w, hw, w', hw', hwB⟩)
  filter_upwards [a3, a4 l hl hs] with y b1 b2 b3
  obtain ⟨v, hv, v', hv', b4⟩ := (key a1 a2 hl hs hk b1).1 b3
  exact b2 v hv v' hv' b4

/-! ### The scale -/

/-- The field in the half-plane scaled by `r`. -/
def dilF (r : ℝ) (g : HField) : HField := pullAdd hWin (fun z => (r : ℂ) * z) (fun _ => 0) g

theorem dil_maps {r : ℝ} (hr : 0 < r) : MapsTo (fun z : ℂ => (r : ℂ) * z) H H := fun z hz => by
  show 0 < ((r : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hr hz

theorem dil_inj {r : ℝ} (hr : 0 < r) : Function.Injective (fun z : ℂ => (r : ℂ) * z) :=
  mul_right_injective₀ (by exact_mod_cast hr.ne')

theorem measurable_dilF : Measurable fun q : HField × Ioi (0 : ℝ) => dilF q.2 q.1 :=
  N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun r : Ioi (0 : ℝ) => fun z => ((r : ℝ) : ℂ) * z) (fun _ _ => 0)
    (fun _ => by fun_prop) (fun r => (dil_inj r.2).injOn) (fun r => dil_maps r.2)
    (fun z _ => (Complex.measurable_ofReal.comp measurable_subtype_coe).mul_const z) (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem occupied_dil {r : ℝ} (hr : 0 < r) (h : l.occupied p d) : (dil l r).occupied p d :=
  ⟨N29_7Fin.incident_dil hr h.1, N29_7Fin.agrees_dil hr h.2.1, N29_7Fin.agrees_dil hr h.2.2⟩

end IGBlueprint.Lib.N69_1Fin
