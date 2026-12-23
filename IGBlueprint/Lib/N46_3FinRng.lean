import IGBlueprint.Lib.N46_3FinOne
import IGBlueprint.Lib.N46_3FinDefs

/-!
# Node 46.3: the clauses about the ranges

`One K p g`: what is used about the walls of one field. `one_ae`: it holds at the stored section. `rangeStep`: the trace of the chord is
the closed strip, its boundary is the two walls, and by 42.4 it is the closure of the strict lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str Shf line_iff occ_shf shape_shf)
open IGBlueprint.Lib.N29_5Fin (Adm)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl expPacked_dk)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N42_4Fin (gchord ChordOK expPacked_cont)

variable {K : ℝ} {p : Seed} {g : PlaneField}

/-- The walls of one field and the chord of its strip. -/
structure One (K : ℝ) (p : Seed) (g : PlaneField) : Prop where
  shape : sectorShape K p (sectorWalls p g)
  str : Str (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2
  chord : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → ChordOK K (gchord K (l.field p 0 g))

/-- The lens of the strip. -/
theorem One.lens (h : One K p g) : (occupiedStrip p (sectorWalls p g)).occupied p (sectorWalls p g) ∧
    (occupiedStrip p (sectorWalls p g)).scaled := by
  obtain ⟨-, -, ⟨z, hz⟩, -, h5, -, -⟩ := h.shape
  obtain ⟨l, h1, h2, -⟩ := h5 _ ⟨z, hz, rfl⟩
  exact Classical.epsilon_spec (p := fun l : Lens => l.occupied p (sectorWalls p g) ∧ l.scaled) ⟨l, h1, h2⟩

/-- **The trace of the chord.** -/
theorem One.trace (h : One K p g) (hK : 8 ≤ K) : (highStrip K p g).trace =
    pt '' Adm (wallLines p (sectorWalls p g)).1.pos (wallLines p (sectorWalls p g)).2.pos := by
  obtain ⟨h1, h2⟩ := h.lens
  obtain ⟨hZ, hG⟩ := h.shape.2.2.2.2.2.1 hK
  exact full_trace h.str hZ hG h1.1 hK (h.chord _ h1 h2)

/-- **Almost every field.** -/
theorem one_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, One K p x.rep := by
  have hK4 : 4 < K := hp.1
  have hq : ∀ᵐ f ∂(gapHeights p.q).law, ChordOK K (gchord K f) := by
    rw [show p.q = dual K from hp.2.1]
    exact N42_4Fin.chordStep K hK4
  filter_upwards [N48_6Fin.str_ae hp, N48_6Fin.shf_ae hp, N40_4Fin.shapeStep K p hp, N42_4Fin.lawStep K p _ hp hq] with x a1 a2 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw] at a3 a4
  rw [hm] at a4
  have hS := shape_shf a3 b1.symm b2.symm
  refine ⟨hS, a1, fun l h1 h2 => ?_⟩
  have h3 := a4 _ (occ_shf hS b1 b2 h1) ((scaled_dl (j := m)).2 h2)
  have la := a1.la
  have lc := a1.lc
  have hok := (N36_2Fin.incident_dl la (b1.line la) lc (b2.line lc) b1.pos b2.pos h1.1).1
  rwa [N48_6Fin.field_dl h1.1.1 hok (N40_4Fin.project_conf h1.1 hS.2.2.2.1).2.1 p m x.rep] at h3

/-- The physical image of a curve in the closed strip. -/
theorem map_exp {c : Curve} {f k : ℝ → ℂ} (h : c.trace = pt '' Adm f k) : (c.map expPacked).trace = expPacked '' c.trace := by
  have hE : ContinuousOn expPacked (pt '' Adm f k) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Adm f k) w := (expPacked_cont.mono fun w hw => hw.1) w hw
    show Tendsto expPacked (𝓝[pt '' Adm f k] (pt w)) _
    rw [show 𝓝[pt '' Adm f k] (pt w) = map pt (𝓝[Adm f k] w) from (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
    exact h1
  have h2 : ContinuousOn (expPacked ∘ c.run) unitInterval := hE.comp (N1_2.continuousOn_run c) fun t ht => h ▸ ⟨t, ht, rfl⟩
  show (Curve.ofFun (expPacked ∘ c.run)).trace = _
  rw [N5_2.trace_ofFun h2, image_comp]
  rfl

/-- **The clauses about the ranges.** -/
theorem rangeStep : RangeStep := by
  intro h42 K p hK hp D hD
  have hcount := N42_4Fin.countable_offers D N42_4Fin.countable_rational
  have hw : ∀ᵐ x ∂wpField p.r, ∀ u, D.offers rationalAngles u → ∀ m : ℤ,
      (line u p (shift x.rep (m * p.r))).packedLine.trace = dk m '' (line u p x.rep).packedLine.trace ∧
      (run u p (shift x.rep (m * p.r))).e.path.trace = (run u p x.rep).e.path.trace :=
    (ae_ball_iff hcount).2 fun u hu => N48_6Fin.words_ae hp (N42_4Fin.offers_valid hD hu)
  filter_upwards [one_ae hp, N48_6Fin.shf_ae hp, h42 K p D hp hD, hw] with x a1 a2 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2, b3⟩ := a3
  have b3 := b3 hK
  rw [hm] at b1 b2 b3
  obtain ⟨s1, s2⟩ := a2 m
  have la := a1.str.la
  have lc := a1.str.lc
  have hT := a1.trace hK
  have hP : packedSector p (sectorWalls p x.rep) = pt '' Adm _ _ := packed_adm la lc
  have hP' : packedSector p (sectorWalls p (shift x.rep (m * p.r))) = dk m '' packedSector p (sectorWalls p x.rep) := by
    rw [hP, ← adm_shf s1 s2 la lc]
    exact packed_adm (s1.line la) (s2.line lc)
  have c2 : N42_4Fin.strictRanges D p (shift x.rep (m * p.r)) = dk m '' N42_4Fin.strictRanges D p x.rep := by
    unfold N42_4Fin.strictRanges
    rw [(dk m).image_closure]
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, hz⟩
      rw [(a4 u hu m).1] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨y, ⟨u, hu, hy⟩, rfl⟩
    · rintro ⟨y, ⟨u, hu, hy⟩, rfl⟩
      exact ⟨u, hu, by rw [(a4 u hu m).1]; exact mem_image_of_mem _ hy⟩
  have c3 : N42_4Fin.strictPhysical D p (shift x.rep (m * p.r)) = N42_4Fin.strictPhysical D p x.rep := by
    unfold N42_4Fin.strictPhysical
    congr 1
    ext z
    exact ⟨fun ⟨u, hu, hz⟩ => ⟨u, hu, (a4 u hu m).2 ▸ hz⟩, fun ⟨u, hu, hz⟩ => ⟨u, hu, (a4 u hu m).2.symm ▸ hz⟩⟩
  rw [b3, hP', c2] at b1
  rw [b3, hP', c3, image_image] at b2
  refine ⟨hT.trans hP.symm, ?_, ?_, ?_⟩
  · show frontier (highStrip K p x.rep).trace = _
    rw [hT]
    exact frontier_adm la lc a1.str.h1
  · show (highStrip K p x.rep).trace = _
    rw [hT, ← hP]
    exact ((dk m).injective.image_injective b1).symm
  · show ((highStrip K p x.rep).map expPacked).trace = _
    rw [map_exp hT, hT, ← hP, b2]
    exact image_congr fun t _ => (expPacked_dk m _).symm

end IGBlueprint.Lib.N46_3Fin
