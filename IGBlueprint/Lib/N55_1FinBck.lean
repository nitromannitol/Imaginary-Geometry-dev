import IGBlueprint.Lib.N42_4FinBak
import IGBlueprint.Lib.N40_4FinEqu

/-!
# Node 55.1: from one lens to all lenses, with the lift of the lens as a function

`code_back`: the form of `N42_4Fin.lens_back` in which the bad set may read the whole lift of the lens, the two walls and further parameters.
So it applies to the boundary values of the lens. The proof is the same: the codes of `Lib/N42_4FinMsr.lean` fix the lens, and the projection
of a Borel set is null measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N40_4Fin (walls LineP Two gap_injOn)
open IGBlueprint.Lib.N29_8Plane (Hs Cd toCode ext0 ext0_eq Key fld fld0 fld0_eq fld_eq Conf measurable_fld0)

variable {p : Seed} {K : ℝ} {J : Walls → Measure PlaneField} {d : Walls} {l : Lens} {n j : ℕ} {k : ℤ} {ℓ : Walls → Lq}

/-- The lift of the lens and the two walls as continuous functions. -/
structure Rel (p : Seed) (l : Lens) (d : Walls) (q : C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) : Prop where
  lift : ∀ z : Hs, q.1 z = l.liftMap z
  low : ⇑q.2.1 = (wallLines p d).1.pos
  upp : ⇑q.2.2 = (wallLines p d).2.pos

theorem Rel.uniq {q q' : C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))} (h : Rel p l d q) (h' : Rel p l d q') : q = q' :=
  Prod.ext (ContinuousMap.ext fun z => (h.lift z).trans (h'.lift z).symm)
    (Prod.ext (DFunLike.coe_injective (h.low.trans h'.low.symm)) (DFunLike.coe_injective (h.upp.trans h'.upp.symm)))

theorem rel_code (h : Gd p d) (hv : Vl p ℓ d) (hl : l.occupied p d) (hs : l.scaled) (hk : Key l n j k) {c : Cd} {e : Eq2}
    (hR : Rl n j k (ℓ d) c e) : Rel p l d (c.1.1, c.2.1) :=
  ⟨fun z => (ext0_eq _ z.2).symm.trans ((rl_unique h hv hl hs hk hR).1 z z.2),
    Rat.denseRange_cast.equalizer c.2.1.1.continuous h.two.lo.cont (funext fun s => (hR.lineA s).trans (hv.1 s).symm),
    Rat.denseRange_cast.equalizer c.2.1.2.continuous h.two.up.cont (funext fun s => (hR.lineB s).trans (hv.2 s).symm)⟩

/-- **From one lens to all lenses.** -/
theorem code_back (hp : p.sector K) (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {W : Type} [MeasurableSpace W]
    [StandardBorelSpace W] {B : Set ((C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × W)} (hB : MeasurableSet B)
    (h : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ q w, Rel p l d q →
      (q, l.field p 0 y, w) ∉ B) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ q w, Rel p l (walls p x) q →
      (q, l.field p 0 (sectorField p x), w) ∉ B := by
  have := prob_wp hp
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  let R : ℕ → ℕ → ℤ → Set ((Walls × PlaneField) × ((Cd × Eq2) × W)) := fun n j k => {q | Rl n j k (ℓ q.1.1) q.2.1.1 q.2.1.2 ∧
    ((q.2.1.1.1.1, q.2.1.1.2.1), fld0 p 0 (q.1.2, q.2.1.1), q.2.2) ∈ B}
  have hRm : ∀ n j k, MeasurableSet (R n j k) := fun n j k => by
    have h1 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × W) => (ℓ q.1.1, q.2.1) :=
      (hℓ.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
    have h0 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × W) => q.2.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × W) => (q.2.1.1.1.1, q.2.1.1.2.1) :=
      (measurable_fst.comp (measurable_fst.comp h0)).prodMk (measurable_fst.comp (measurable_snd.comp h0))
    have h3 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × W) => fld0 p 0 (q.1.2, q.2.1.1) :=
      (measurable_fld0 p 0).comp ((measurable_snd.comp measurable_fst).prodMk h0)
    have h5 : Measurable fun q : (Walls × PlaneField) × ((Cd × Eq2) × W) => q.2.2 := measurable_snd.comp measurable_snd
    exact (measurableSet_setOfPred.2 ((meas_rl n j k).comp h1)).inter ((h2.prodMk (h3.prodMk h5)) hB)
  have hN := fun n j k => N27_1Fin.proj_null (std_pair hp) (hRm n j k)
  have key : ∀ {d : Walls} {y : PlaneField} {l : Lens} {n j : ℕ} {k : ℤ}, Gd p d → Vl p ℓ d → l.occupied p d → l.scaled → Key l n j k →
      ((∃ q, ((d, y), q) ∈ R n j k) ↔ ∃ q w, Rel p l d q ∧ (q, l.field p 0 y, w) ∈ B) := by
    intro d y l n j k hd hv hl hs hk
    have hf : ∀ {c e}, Rl n j k (ℓ d) c e → fld0 p 0 (y, c) = l.field p 0 y := fun {c e} h1 =>
      (fld0_eq p 0 (show c ∈ Conf from ⟨h1.chart.diff, h1.chart.inj⟩) y).trans ((rl_unique hd hv hl hs hk h1).2 y)
    constructor
    · rintro ⟨⟨⟨c, e⟩, w⟩, h1, h2⟩
      refine ⟨(c.1.1, c.2.1), w, rel_code hd hv hl hs hk h1, ?_⟩
      rw [← hf h1]; exact h2
    · rintro ⟨q, w, hq, h2⟩
      obtain ⟨c, e, h1⟩ := rl_exists hd hv hl hs hk
      refine ⟨((c, e), w), h1, ?_⟩
      show ((c.1.1, c.2.1), fld0 p 0 (y, c), w) ∈ B
      rw [hf h1, (rel_code hd hv hl hs hk h1).uniq hq]; exact h2
  have hgood : ∀ᵐ d ∂(wpField p.r).map (walls p), Gd p d ∧ Vl p ℓ d ∧
      ∀ l : Lens, l.occupied p d → l.scaled → ∀ᵐ y ∂J d, ∀ q w, Rel p l d q → (q, l.field p 0 y, w) ∉ B := by
    filter_upwards [ae_gd hp, hv, h] with d a1 a2 a4 using ⟨a1, a2, a4⟩
  have hb : ∀ᵐ x ∂wpField p.r, ∀ n j k, J (walls p x) {y | (walls p x, y) ∈ {x | ∃ q, (x, q) ∈ R n j k}} = 0 →
      (walls p x, sectorField p x) ∉ {x | ∃ q, (x, q) ∈ R n j k} :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => back2 hp hJ (hN n j k)
  filter_upwards [ae_of_ae_map (aem_walls hp) hgood, hb] with x ⟨a1, a2, a4⟩ a5 l hl hs q w hq hwB
  obtain ⟨n, j, k, hk⟩ := exists_key2 (a1.lift hl) hs
  refine a5 n j k (measure_eq_zero_iff_ae_notMem.2 ?_) ((key a1 a2 hl hs hk).2 ⟨q, w, hq, hwB⟩)
  filter_upwards [a4 l hl hs] with y b2 b3
  obtain ⟨q', w', hq', b4⟩ := (key a1 a2 hl hs hk).1 b3
  exact b2 q' w' hq' b4

end IGBlueprint.Lib.N55_1Fin
