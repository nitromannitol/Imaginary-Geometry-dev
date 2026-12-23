import IGBlueprint.Lib.N53_1FinArm
import IGBlueprint.Lib.N46_2Fin
import IGBlueprint.Lib.N56_9FinMap

/-!
# Node 53.1: the assembly

`ReadStep`: the domain at zero is read from the marked pair. `adm`, `tst_vis`: the visits are
admissible and tested in the sense of node 46.2. `at_ae`: the clauses at almost every field. `filled_of_steps`: the statement from the steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N42_4Fin (r_pos prob_wp)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N46_2Fin (markSigma pairSigma)

/-- **The component of zero off the two arms is read from the marked pair**, by one function for all sections. -/
def ReadStep : Prop := ∀ (K : ℝ) (p : Seed) (v : ℂ), narrow K → p.sector K → v ≠ 0 →
  ∃ read : RegularPair → Window, Measurable read ∧ ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
    let c : ThinCut := ⟨K, p, shift h.rep (n * p.r), deck j v.log⟩
    c.arms.1.toInfinity → c.arms.2.toInfinity → read (regularPair p c.h c.u) = win (pt ⁻¹' zeroComponent (armSet c))

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {v : ℂ}

/-! ### The labels at one field -/

/-- What is used of a label at a field. -/
structure Labl (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) (k : ℤ) (v : ℂ) : Prop where
  ne : v ≠ 0
  off : ∀ n : ℤ, Off p v (sectorWalls p (shift g (n * p.r)))
  lift : pt v ∈ expPacked '' packedSector p (sectorWalls p g) → ∀ n j : ℤ,
    deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r))) ↔ j = k + n

theorem labl_ae (hL : LiftStep) (hK : narrow K) (hp : p.sector K) (hv : v ≠ 0) :
    ∀ᵐ h ∂wpField p.r, Labl K G p h.rep (cellLift p h.rep v) v := by
  filter_upwards [(hL K p v hK hp hv).2, off_ae hK hp hv, N48_6Fin.realStep K p hK hp] with x a1 a2 a3
  exact ⟨hv, fun n => a2.1.shf (a3.shf n).1 (a3.shf n).2, a1⟩

namespace Labl

variable {g : PlaneField} {k : ℤ} {S : ℝ → ℂ} (h : Labl K G p g k v) (H : Lay K G p g S)
include H

/-- A label on the path is in the closed sector. -/
theorem _root_.IGBlueprint.Lib.N53_1Fin.Lay.mem (hv : pt v ∈ (Curve.ofFun (estp S)).trace) : pt v ∈ expPacked '' packedSector p (sectorWalls p g) := by
  rw [N5_2.trace_ofFun H.cE] at hv
  obtain ⟨t, ht, e⟩ := hv
  have h1 := (H.low 0).1.2.2.1
  rw [N48_6Fin.strip_trace (H.sheet 0).1 (H.sheet 0).2.1 (H.sheet 0).2.2, Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1
  exact ⟨_, h1 ▸ ⟨t, ht, rfl⟩, (estp_deck S 0 ht).trans e⟩

include h in
/-- **A label is on the path exactly if a logarithm is in the band, and which one.** -/
theorem iff (n j : ℤ) : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r))) ↔
    pt v ∈ (Curve.ofFun (estp S)).trace ∧ j = k + n := by
  refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => (h.lift (H.mem h1) n j).2 h2⟩
  obtain ⟨t, ht, e⟩ := H.on_path h.ne (h.off n) h1
  have h2 : pt v ∈ (Curve.ofFun (estp S)).trace := by rw [N5_2.trace_ofFun H.cE]; exact ⟨t, ht, e⟩
  exact ⟨h2, (h.lift (H.mem h2) n j).1 h1⟩

end Labl

theorem lay_path {h : WPField p.r} {S : ℝ → ℂ} (H : Lay K G p h.rep S) : (lowVisits K G p z).path h = Curve.ofFun (estp S) := by
  have h1 := H.map_eq 0
  rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1

/-! ### The hypotheses of node 46.2 -/

/-- **The visits are admissible.** -/
theorem adm (hP : PathStep) (hM : MeasStep) (hL : LiftStep) (hF : FillStep) (H : Inp K G) (hp : p.sector K) (hz : Labels z) :
    (lowVisits K G p z).admissible (wpField p.r) := by
  refine ⟨prob_wp hp, ⟨aemeasurable_id, Measure.map_id⟩, ?_, ?_, hz.1, hz.2, hF K G p z H hp hz⟩
  · refine N56_9Fin.aem_map N36_2Fin.meas_exp (hM K G p H hp) ?_
    filter_upwards [hP K G p H hp] with x ⟨S, a1⟩
    have h1 := (a1.spec 0).2.2.1
    rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h1
    rw [h1]; exact exp_cont.mono (sector_sub p _)
  · exact aemeasurable_pi_iff.2 fun i => (hL K p (z i) H.narrow hp (hz.2 i)).1

/-- **The visits are tested.** -/
theorem tst_vis (hP : PathStep) (hL : LiftStep) (hA : ArmStep) (hH : HitStep) (hO : OrderStep) (hR : ReadStep)
    (H : Inp K G) (hp : p.sector K) (hz : Labels z) : (lowVisits K G p z).tested (wpField p.r) := by
  choose hit h1 h2 using fun i => hH K p (z i) H.narrow hp (hz.2 i)
  choose read r1 r2 using fun i => hR K p (z i) H.narrow hp (hz.2 i)
  choose le l1 l2 using fun i j => hO K G p (z i) (z j) H hp (hz.2 i) (hz.2 j)
  refine ⟨hit, read, le, h1, r1, l1, fun i n j => (N46_2Fin.measStep p hp.2.2.1 (sector_q_lt hp) _ n).1, ?_⟩
  filter_upwards [hP K G p H hp, ae_all_iff.2 h2, ae_all_iff.2 r2, ae_all_iff.2 fun i => ae_all_iff.2 (l2 i),
    ae_all_iff.2 fun i => hA K G p (z i) H hp (hz.2 i), ae_all_iff.2 fun i => labl_ae (G := G) hL H.narrow hp (hz.2 i),
    ae_all_iff.2 fun i => arms_ae hp (z i)] with x ⟨S, a1⟩ a2 a3 a4 a5 a6 a7 i n
  have hpath := lay_path (z := z) a1
  have hin := fun i n j => (a6 i).iff a1 n j
  refine ⟨fun j => ?_, fun hv => ?_⟩
  · refine (a2 i n j).trans ((hin i n j).trans ?_)
    rw [← hpath]; rfl
  have hv' : pt (z i) ∈ (Curve.ofFun (estp S)).trace := hpath ▸ hv
  have hi := (hin i n _).2 ⟨hv', rfl⟩
  obtain ⟨⟨-, b1, b2⟩, b3, b4⟩ := a5 i n _ hi
  have hpast := a1.past (hz.2 i) ((a6 i).off n) hi
  have hpast' : (lowVisits K G p z).past x i = passed G ⟨K, p, shift x.rep (n * p.r), deck (cellLift p x.rep (z i) + n) (z i).log⟩ := by
    show ((lowVisits K G p z).path x).through _ = _
    rw [hpath]; exact hpast.symm
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · show _ ⊆ pt ⁻¹' ((lowVisits K G p z).past x i).trace
    rw [hpast']
    exact (union_subset (((a7 i n _).1.sub b3).trans (preimage_mono subset_union_left))
      (((a7 i n _).2.sub b4).trans (preimage_mono subset_union_right))).trans (preimage_mono b1)
  · refine (a3 i n _ b3 b4).trans ?_
    unfold ConeVisits.target
    rw [b2, hpast']
    refine TopologicalSpace.Opens.ext ?_
    show interior (pt ⁻¹' (pt '' _)) = _
    rw [show pt ⁻¹' (pt '' points (dom G _)) = _ from preimage_image_eq _ OnePoint.coe_injective]
    exact (dom G _).isOpen.interior_eq
  · have hj' : pt (z j) ∈ (Curve.ofFun (estp S)).trace := hpath ▸ hj
    have hi' := (hin j n _).2 ⟨hj', rfl⟩
    refine (a4 j i n _ _ hi' hi).trans ((a1.order (hz.2 j) (hz.2 i) ((a6 j).off n) ((a6 i).off n) hi' hi).trans ?_)
    unfold ConeVisits.time
    rw [hpath]; rfl

/-! ### The clauses at a field -/

/-- **Almost every field.** -/
theorem at_ae (hP : PathStep) (hL : LiftStep) (hE : EraseStep) (hC : CutStep) (hA : ArmStep) (hB : BoundStep)
    (H : Inp K G) (hp : p.sector K) (hz : Labels z) (har : ∀ᵐ x ∂wpField p.r, ((lowVisits K G p z).path x).areaRegular) :
    ∀ᵐ h ∂wpField p.r, atField K G p z h := by
  filter_upwards [har, hP K G p H hp, hE K G p H hp, ae_all_iff.2 fun i => hC K G p (z i) H hp (hz.2 i),
    ae_all_iff.2 fun i => hA K G p (z i) H hp (hz.2 i), ae_all_iff.2 fun i => hB K G p (z i) H hp (hz.2 i),
    ae_all_iff.2 fun i => labl_ae (G := G) hL H.narrow hp (hz.2 i), N48_6Fin.realStep K p H.narrow hp]
    with x a0 ⟨S, a1⟩ a2 a3 a4 a5 a6 a7
  have hpath := lay_path (z := z) a1
  refine ⟨a0, fun n => ⟨a1.spec n, (a1.map_eq n).trans hpath.symm, ?_, fun i hv => ?_⟩⟩
  · obtain ⟨S', hS'⟩ := N48_6Fin.secStep K p x.rep H.narrow hp a7
    obtain ⟨T, hT⟩ := a2
    refine ⟨T, ?_⟩
    show Curve.collapse _ univ (pt 0) ((lowStrip K p (shift x.rep (n * p.r))).map expPacked) T
    rw [hS'.phys n]; exact hT
  have hv' : pt (z i) ∈ (Curve.ofFun (estp S)).trace := hpath ▸ hv
  have hin := fun j => (a6 i).iff a1 n j
  have hi := (hin _).2 ⟨hv', rfl⟩
  obtain ⟨b1, b2⟩ := a3 i n _ hi
  have hpast : passed G ⟨K, p, shift x.rep (n * p.r), deck (cellLift p x.rep (z i) + n) (z i).log⟩ = (lowVisits K G p z).past x i := by
    show _ = ((lowVisits K G p z).path x).through _
    rw [hpath]; exact a1.past (hz.2 i) ((a6 i).off n) hi
  refine ⟨valid_of G b1 b2 (a4 i n _ hi).1 (a5 i n _ hi), hpast, ?_, fun j => (hin j).trans ⟨fun h => h.2, fun h => ⟨hv', h⟩⟩⟩
  unfold ConeVisits.target dom
  rw [← hpast]; rfl

/-- **The statement from the steps**, for a filling `G`. -/
theorem fix_of_steps (hs : N46_2Fin.Split) (hP : PathStep) (hM : MeasStep) (hL : LiftStep) (hF : FillStep) (hE : EraseStep) (hC : CutStep)
    (hA : ArmStep) (hB : BoundStep) (hH : HitStep) (hO : OrderStep) (hR : ReadStep) (H : Inp K G) (hp : p.sector K) (hz : Labels z) :
    filledFix K G p z ∧ filledVer K G p z := by
  have h1 := adm hP hM hL hF H hp hz
  have h2 := tst_vis hP hL hA hH hO hR H hp hz
  obtain ⟨c1, c2⟩ := N46_2Fin.n46_2_corrected_of hs K p (wpField p.r) (lowVisits K G p z) hp h1 h2
  obtain ⟨-, d2⟩ := N46_2Fin.n46_2_versioned_of hs K p (wpField p.r) (lowVisits K G p z) hp h1 h2
  have h3 := at_ae hP hL hE hC hA hB H hp hz c1
  exact ⟨⟨h1, h2, c2, h3⟩, h1, h2, d2, h3⟩

end IGBlueprint.Lib.N53_1Fin
