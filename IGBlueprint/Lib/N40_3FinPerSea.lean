import IGBlueprint.Lib.N40_3FinPerFbr
import IGBlueprint.Lib.N40_3FinPerTal
import IGBlueprint.Lib.N40_3FinPerFib
import IGBlueprint.Lib.N28_2P3HlpPhys
import IGBlueprint.Lib.N40_2RepTheta
import IGBlueprint.Lib.N40_3FinRecCnt

/-!
# Node 40.3: the reading after a landing, for a run

`At`: a ray with its field is the continuation of a state by a disk pair. `Dat`: a random such ray whose triple avoids all
sets that are null at every good state. `run_seat`: then almost surely the ray after the state is read from its field in
all inlays with a given base point, if the other marks are not seen in the region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open IGBlueprint.Lib.N28_2P3 IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast Adm StdAe Good)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N28_1Fin (GoodPlane)
open IGBlueprint.Lib.N21_3 (puncDisc)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K v : ℝ} {E : Side} {V : Window} {l : Sheet} {D : Set ℂ}

/-- The ray `b` with the field `h` is the continuation of the state `z.1` by the pair `z.2`, and leaves `V` later. -/
structure At (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (V : Window) (z : St × DiskPair) (b : PlaneRay) (h : PlaneField) :
    Prop where
  held : Held S j z.1 b
  cset : z.2.1 ∈ N21_3.Cset
  cnt : ∀ e, Held S j z.1 e → Cnt p e z.1.2.2.1 z.2 b h
  good : GoodPlane b
  lv : Leaves V b
  adm : Adm p V (b.exitRay V)
  lt : z.1.2.2.1 < b.exitTime V

variable {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair} {b : Ω → PlaneRay}
  {h : Ω → PlaneField}

structure Dat (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (V : Window) (J : Measure Ω) (Φ : Ω → St × DiskPair)
    (b : Ω → PlaneRay) (h : Ω → PlaneField) : Prop where
  std : StdAe J
  mΦ : Measurable Φ
  mb : AEMeasurable b J
  mh : AEMeasurable h J
  nul : ∀ M, Nul3 p S j M → ∀ᵐ x ∂J, Φ x ∉ M
  ae : ∀ᵐ x ∂J, At p S j V (Φ x) (b x) (h x)

/-- The region is reached from the base point `u` in all inlays. -/
def Bas (p : Seed) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (r : ℝ) (e : PlaneRay) (τ : ℝ) : Prop :=
  ∀ (z : ℂ) (B : ℂ → ℂ) (β : ℂ → ℝ), Inlay N (seen D (e.trace τ) (opn p.ρ r E e τ)) z B β →
    phys (e.trace τ) (opn p.ρ r E e τ) z = u → ∀ w ∈ Hb N.outer, B w ≠ seat r ∧
      phys (e.trace τ) (opn p.ρ r E e τ) (B w) ∈ D

/-- Two rays of one state have the same past. -/
theorem held_two {y : St} {e e' : PlaneRay} (h1 : Held S j y e) (h2 : Held S j y e') (ρ r : ℝ) (E : Side) :
    e'.trace y.2.2.1 = e.trace y.2.2.1 ∧ opn ρ r E e' y.2.2.1 = opn ρ r E e y.2.2.1 := by
  have h3 := N40_3Fin.Held.same h1 h2
  exact ⟨h3.trace le_rfl, opn_past (absolute_congr h3) _ _ _⟩

/-- The chart of the opening at one state. -/
theorem chart_state {y : St} {e : PlaneRay} (h : Held S j y e) {ψ : St × ℂ → ℂ}
    (hψ : ∀ w ∈ (puncDisc : Set ℂ), ψ (y, w) = localCoord (e.inv y.2.2.1) w) (ρ r : ℝ) (E : Side) {z : ℂ}
    (hz : z ∈ Hp (opn ρ r E e y.2.2.1)) :
    ψ (y, dsc r (-y.2.2.2.2.w) z) = phys (e.trace y.2.2.1) (opn ρ r E e y.2.2.1) z := by
  set o := opn ρ r E e y.2.2.1 with ho
  have hzi : 0 < o.z.im := one_pos
  have hf : dsc r (-y.2.2.2.2.w) z = o.f z := by rw [h.w, neg_neg]; rfl
  have h0 : o.f z ≠ 0 := fun h0 => hz.2 (by
    rw [← N24_1Fin.f_center (o := o)] at h0
    have h3 := congrArg o.inv h0
    rwa [N24_1Fin.inv_f hzi (show 0 < z.im from hz.1).le, N24_1Fin.inv_f hzi hzi.le] at h3)
  rw [hf, hψ _ (N24_3Fin.mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hzi hz.1), h0⟩)]
  exact N27_3Fin.inv_eq (T := y.2.2.1) (h.gen _) le_rfl _

/-- The chart of the exterior as a function of the state. -/
def chartR : St × ℂ → ℂ := exists_chartR.choose

theorem measurable_chartR : Measurable chartR := exists_chartR.choose_spec.1

theorem chartR_eq {y : St} {e : PlaneRay} (h : Held S j y e) (ρ r : ℝ) (E : Side) {z : ℂ}
    (hz : z ∈ Hp (opn ρ r E e y.2.2.1)) :
    chartR (y, dsc r (-y.2.2.2.2.w) z) = phys (e.trace y.2.2.1) (opn ρ r E e y.2.2.1) z :=
  chart_state h (exists_chartR.choose_spec.2 S j y e h) ρ r E hz

/-- **The chart of the opening, read from the state.** -/
theorem exists_physS (ρ : ℝ) {r : ℝ} (E : Side) {D : Set ℂ} (hD : IsOpen D) {T : Type} [MeasurableSpace T]
    {y : T → St} (hy : Measurable y) {e : T → PlaneRay} (h : ∀ t, Held S j (y t) (e t)) :
    ∃ f : T × ℂ → ℂ, Measurable f ∧
      (∀ t : T, ∀ z ∈ Hp (opn ρ r E (e t) (y t).2.2.1),
        f (t, z) = phys ((e t).trace (y t).2.2.1) (opn ρ r E (e t) (y t).2.2.1) z) ∧
      MeasurableSet {q : T × ℂ | q.2 ∈ seen D ((e q.1).trace (y q.1).2.2.1) (opn ρ r E (e q.1) (y q.1).2.2.1)} := by
  have m0 : Measurable fun q : T × ℂ => y q.1 := hy.comp measurable_fst
  have mw : Measurable fun q : T × ℂ => -(y q.1).2.2.2.2.w := (RMk.measurable_cw.comp m0.snd.snd.snd.snd).neg
  obtain ⟨f, hf⟩ : ∃ f : T × ℂ → ℂ, ∀ q, f q = chartR (y q.1, dsc r (-(y q.1).2.2.2.2.w) q.2) := ⟨_, fun _ => rfl⟩
  have m1 : Measurable fun q : T × ℂ => dsc r (-(y q.1).2.2.2.2.w) q.2 :=
    Measurable.comp (g := fun p : ℝ × ℂ => dsc r p.1 p.2) (f := fun q : T × ℂ => (-(y q.1).2.2.2.2.w, q.2))
      (meas_dsc r) (mw.prodMk measurable_snd)
  have hm : Measurable f := by
    rw [show f = fun q => chartR (y q.1, dsc r (-(y q.1).2.2.2.2.w) q.2) from funext hf]
    exact measurable_chartR.comp (m0.prodMk m1)
  have he : ∀ t : T, ∀ z ∈ Hp (opn ρ r E (e t) (y t).2.2.1), f (t, z) =
      phys ((e t).trace (y t).2.2.1) (opn ρ r E (e t) (y t).2.2.1) z := fun t z hz => by
    rw [hf]
    exact chartR_eq (h t) ρ r E hz
  refine ⟨f, hm, he, ?_⟩
  have h1 : {q : T × ℂ | q.2 ∈ seen D ((e q.1).trace (y q.1).2.2.1) (opn ρ r E (e q.1) (y q.1).2.2.1)} =
      Prod.snd ⁻¹' (H \ {seat r}) ∩ f ⁻¹' D := by
    ext q
    refine and_congr_right fun hq => ?_
    rw [mem_preimage, show f q = f (q.1, q.2) from rfl, he q.1 q.2 hq]
  rw [h1]
  exact ((N27_1Fin.isOpen_H.sdiff isClosed_singleton).measurableSet.preimage measurable_snd).inter
    (hm hD.measurableSet)

end IGBlueprint.Lib.N40_3Fin
