import IGBlueprint.Lib.N42_4FinSec
import IGBlueprint.Lib.N5_2FinH
import IGBlueprint.Lib.N29_8PlaneCode

/-!
# Node 42.4: from one lens given the walls to all lenses at once

`rl_unique`, `rl_exists`: the relation of `Lib/N42_4FinMsr.lean` fixes the scaled occupied lens. `lens_back`: if, given the walls, for every
scaled occupied lens almost surely no point of the half-plane is bad, then almost surely no lens has a bad point. The bad set is any
Borel set in the point, its image, the field of the lens, and a further function of the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_4Fin (walls LineP Two gap_injOn)
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls)
open IGBlueprint.Lib.N29_8Plane (Hs Cd toCode ext0 ext0_eq Key ArgOK lensF lensF_ext lensA fld fld0 fld0_eq fld_eq Conf measurable_fld0)

variable {p : Seed} {K : ℝ} {J : Walls → Measure PlaneField} {d : Walls} {l : Lens} {n j : ℕ} {k : ℤ} {ℓ : Walls → Lq}

instance : StandardBorelSpace Hs := N29_8Plane.isOpen_Hp.measurableSet.standardBorel

/-- The facts about the two walls, for a value of the walls. -/
structure Gd (p : Seed) (d : Walls) : Prop where
  two : Two (wallLines p d).1.pos (wallLines p d).2.pos
  low : LineP (wallLines p d).1
  upp : LineP (wallLines p d).2

theorem Gd.inj (h : Gd p d) : InjOn Complex.exp ((wallLines p d).1.gapRegion (wallLines p d).2) :=
  gap_injOn h.two.lo h.two.le h.two.next

theorem Gd.lift (h : Gd p d) (hl : l.occupied p d) : LiftOK l := (exists_walls h.two.lo h.two.up hl.1.1 hl.1.2.2).1

theorem ae_gd (hp : p.sector K) : ∀ᵐ d ∂(wpField p.r).map (walls p), Gd p d :=
  ae_walls hp ((ae_wls hp).mono fun _ h => ⟨h.two, h.low, h.upp⟩)

/-- The values of the lines at the rational times. -/
def Vl (p : Seed) (ℓ : Walls → Lq) (d : Walls) : Prop :=
  (∀ s : ℚ, (wallLines p d).1.pos s = (ℓ d).1 s) ∧ ∀ s : ℚ, (wallLines p d).2.pos s = (ℓ d).2 s

/-- **The relation fixes the lens.** -/
theorem rl_unique (h : Gd p d) (hv : Vl p ℓ d) (hl : l.occupied p d) (hs : l.scaled) (hk : Key l n j k) {c : Cd} {e : Eq2}
    (hR : Rl n j k (ℓ d) c e) : (∀ z ∈ H, ext0 c.1.1 z = l.liftMap z) ∧ ∀ g, fld p 0 (toCode c) g = l.field p 0 g := by
  have e1 : (c.2.1.1 : ℝ → ℂ) = (wallLines p d).1.pos :=
    Rat.denseRange_cast.equalizer c.2.1.1.continuous h.two.lo.cont (funext fun s => (hR.lineA s).trans (hv.1 s).symm)
  have e2 : (c.2.1.2 : ℝ → ℂ) = (wallLines p d).2.pos :=
    Rat.denseRange_cast.equalizer c.2.1.2.continuous h.two.up.cont (funext fun s => (hR.lineB s).trans (hv.2 s).symm)
  have hC := hR.chart; have hE := hR.ends
  rw [e1, e2] at hC hE
  have h1 := code_eq h.two.lo h.two.up h.two.le h.inj hl.1 hs hk.pt hk.sInf hC hE
  exact ⟨h1, fld_eq (c := toCode c) h1 (arg2_eq hl.1.1 hk hR.arg hC.diff hC.injOn h1)⟩

/-- **A lens has a code.** -/
theorem rl_exists (h : Gd p d) (hv : Vl p ℓ d) (hl : l.occupied p d) (hs : l.scaled) (hk : Key l n j k) :
    ∃ (c : Cd) (e : Eq2), Rl n j k (ℓ d) c e := by
  have hL := h.lift hl
  obtain ⟨e, he⟩ := ends2_ok h.two.lo h.two.up h.two.le hl.1 hL
  exact ⟨((lensF hL, lensA (lens_arg2 hl.1.1).1), (⟨_, h.two.lo.cont⟩, ⟨_, h.two.up.cont⟩), ContinuousMap.const _ (pt 0),
    ContinuousMap.const _ 0), e, hv.1, hv.2, chart2_ok h.two.lo h.two.up h.inj hl.1 hs hk hL, arg2_ok hl.1.1 hk hL, he⟩

/-- **A null measurable set is almost surely missed at the walls whose fibre is null.** -/
theorem back2 (hp : p.sector K) (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {N : Set (Walls × PlaneField)}
    (hN : NullMeasurableSet N ((wpField p.r).map fun x => (walls p x, sectorField p x))) :
    ∀ᵐ x ∂wpField p.r, J (walls p x) {y | (walls p x, y) ∈ N} = 0 → (walls p x, sectorField p x) ∉ N := by
  have := prob_wp hp
  have hm := (aem_walls hp).prodMk (aem_sector hp)
  obtain ⟨N', hN', hNN⟩ := hN
  have h1 : ∀ᵐ x ∂wpField p.r, (walls p x, sectorField p x) ∈ N ↔ (walls p x, sectorField p x) ∈ N' :=
    (ae_of_ae_map hm hNN).mono fun x hx => iff_of_eq hx
  have h2 := ae_fib hp hJ (q := fun d y => (d, y) ∈ N ↔ (d, y) ∈ N') h1
  have h3 := N5_2Fin.ae_of_given_on hJ (S := N'ᶜ) hN'.compl (A := fun d => J d {y | (d, y) ∈ N} = 0) (h2.mono fun d hd h0 => by
    filter_upwards [hd, measure_eq_zero_iff_ae_notMem.1 h0] with y a1 a2 a3
    exact a2 (a1.2 a3))
  filter_upwards [h1, h3] with x a1 a2 a3 a4
  exact a2 a3 (a1.1 a4)

/-- **From one lens to all lenses.** -/
theorem lens_back (hp : p.sector K) (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {T : Type} [MeasurableSpace T]
    {z : PlaneField → T} (hz : AEMeasurable z ((wpField p.r).map (sectorField p))) {B : Set ((ℂ × ℂ) × HField × T)}
    (hB : MeasurableSet B)
    (h : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ w ∈ H,
      ((w, l.liftMap w), l.field p 0 y, z y) ∉ B) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ w ∈ H,
      ((w, l.liftMap w), l.field p 0 (sectorField p x), z (sectorField p x)) ∉ B := by
  have := prob_wp hp
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  have hzx : ∀ᵐ x ∂wpField p.r, z (sectorField p x) = hz.mk z (sectorField p x) := ae_of_ae_map (aem_sector hp) hz.ae_eq_mk
  -- the bad set and its projection
  let R : ℕ → ℕ → ℤ → Set ((Walls × PlaneField) × ((Cd × Eq2) × Hs)) := fun n j k => {q | Rl n j k (ℓ q.1.1) q.2.1.1 q.2.1.2 ∧
    (((q.2.2 : ℂ), q.2.1.1.1.1 q.2.2), fld0 p 0 (q.1.2, q.2.1.1), hz.mk z q.1.2) ∈ B}
  have hRm : ∀ n j k, MeasurableSet (R n j k) := fun n j k => by
    have h1 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × Hs) => (ℓ q.1.1, q.2.1) :=
      (hℓ.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × Hs) => q.2.1.1.1.1 q.2.2 := by
      have : Continuous fun q : (Cd × Eq2) × Hs => q.1.1.1.1 q.2 := by fun_prop
      exact this.measurable.comp measurable_snd
    have h3 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × Hs) => fld0 p 0 (q.1.2, q.2.1.1) :=
      (measurable_fld0 p 0).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    have h4 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × Hs) => hz.mk z q.1.2 :=
      hz.measurable_mk.comp (measurable_snd.comp measurable_fst)
    have h5 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × Hs) => (q.2.2 : ℂ) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
    exact (measurableSet_setOfPred.2 ((meas_rl n j k).comp h1)).inter ((((h5.prodMk h2).prodMk (h3.prodMk h4))) hB)
  have hN := fun n j k => N27_1Fin.proj_null (std_pair hp) (hRm n j k)
  -- the bad set of a value of the walls
  have key : ∀ {d : Walls} {y : PlaneField} {l : Lens} {n j : ℕ} {k : ℤ}, Gd p d → Vl p ℓ d → l.occupied p d → l.scaled → Key l n j k →
      z y = hz.mk z y → ((∃ q, ((d, y), q) ∈ R n j k) ↔ ∃ w ∈ H, ((w, l.liftMap w), l.field p 0 y, z y) ∈ B) := by
    intro d y l n j k hd hv hl hs hk hy
    constructor
    · rintro ⟨⟨⟨c, e⟩, w⟩, h1, h2⟩
      obtain ⟨h3, h4⟩ := rl_unique hd hv hl hs hk h1
      refine ⟨w, w.2, ?_⟩
      have h5 : fld0 p 0 (y, c) = l.field p 0 y := (fld0_eq p 0 (show c ∈ Conf from ⟨h1.chart.diff, h1.chart.inj⟩) y).trans (h4 y)
      have h6 : c.1.1 w = l.liftMap w := (ext0_eq _ w.2).symm.trans (h3 w w.2)
      rw [hy, ← h5, ← h6]; exact h2
    · rintro ⟨w, hw, h2⟩
      obtain ⟨c, e, h1⟩ := rl_exists hd hv hl hs hk
      obtain ⟨h3, h4⟩ := rl_unique hd hv hl hs hk h1
      refine ⟨((c, e), ⟨w, hw⟩), h1, ?_⟩
      have h5 : fld0 p 0 (y, c) = l.field p 0 y := (fld0_eq p 0 (show c ∈ Conf from ⟨h1.chart.diff, h1.chart.inj⟩) y).trans (h4 y)
      have h6 : c.1.1 ⟨w, hw⟩ = l.liftMap w := (ext0_eq _ hw).symm.trans (h3 w hw)
      show (((w : ℂ), c.1.1 ⟨w, hw⟩), fld0 p 0 (y, c), hz.mk z y) ∈ B
      rw [h5, h6, ← hy]; exact h2
  have hzf := ae_fib hp hJ (q := fun _ y => z y = hz.mk z y) hzx
  have hgood : ∀ᵐ d ∂(wpField p.r).map (walls p), Gd p d ∧ Vl p ℓ d ∧ (∀ᵐ y ∂J d, z y = hz.mk z y) ∧
      ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ w ∈ H, ((w, l.liftMap w), l.field p 0 y, z y) ∉ B := by
    filter_upwards [ae_gd hp, hv, hzf, h] with d a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have hb : ∀ᵐ x ∂wpField p.r, ∀ n j k, J (walls p x) {y | (walls p x, y) ∈ {x | ∃ q, (x, q) ∈ R n j k}} = 0 →
      (walls p x, sectorField p x) ∉ {x | ∃ q, (x, q) ∈ R n j k} :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => back2 hp hJ (hN n j k)
  filter_upwards [ae_of_ae_map (aem_walls hp) hgood, hb, hzx] with x ⟨a1, a2, a3, a4⟩ a5 a6 l hl hs w hw hwB
  obtain ⟨n, j, k, hk⟩ := exists_key2 (a1.lift hl) hs
  refine a5 n j k (measure_eq_zero_iff_ae_notMem.2 ?_) ((key a1 a2 hl hs hk a6).2 ⟨w, hw, hwB⟩)
  filter_upwards [a3, a4 l hl hs] with y b1 b2 b3
  obtain ⟨w', hw', b4⟩ := (key a1 a2 hl hs hk b1).1 b3
  exact b2 w' hw' b4

/-- **The fields of all gaps.** -/
theorem lawStep : LawStep := by
  intro K p Φ hp hΦ
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  set N := toMeasurable (gapHeights p.q).law {g | ¬ Φ g} with hNd
  have hN0 : (gapHeights p.q).law N = 0 := by rw [hNd, measure_toMeasurable]; exact ae_iff.1 hΦ
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h1 := lens_back hp hJ (T := Unit) (z := fun _ => ()) aemeasurable_const (B := {q | q.2.1 ∈ N})
    ((measurable_fst.comp measurable_snd) hNm) (hR.mono fun d hd l hl _ => by
      obtain ⟨h2, h3⟩ := hd.2 l hl
      have h4 : ∀ᵐ y ∂J d, l.field p 0 y ∉ N := by
        have : ∀ᵐ g ∂(J d).map (l.field p 0), g ∉ N := by rw [h3]; exact measure_eq_zero_iff_ae_notMem.1 hN0
        exact ae_of_ae_map h2 this
      exact h4.mono fun y hy _ _ h => hy h)
  filter_upwards [h1] with x hx l hl hs
  by_contra hn
  exact hx l hl hs Complex.I N29_8Plane.I_mem (subset_toMeasurable _ _ hn)

end IGBlueprint.Lib.N42_4Fin
