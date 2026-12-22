/-
Root file, not part of the library: it derives `bandNoise` from the pieces below; the open ones carry `sorry`.

Open: `mark_lens`, `mark_measurable`, `mark_pocket`, `mark_event`, `noise_split`, `full_measurable`, `selection_law` (not refereed).
`center`, `pocket_noise`, `sides_dom` are proved: `N34_4NoiseCenter`, `N34_4PocketNoise`, `N34_4SidesDom`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_3_NoiseDefs`, `N34_3_NoiseGlue`, `N34_3_PlainShift`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.S29Cones
import IGBlueprint.S29Banks
import IGBlueprint.S28Graph
import IGBlueprint.S32Contour
import IGBlueprint.S04Path
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_NoiseGlue
import IGBlueprint.Lib.N34_3_PlainShift
import IGBlueprint.Lib.N34_4SideRead

/-! Sub-root of `bandNoise` (node 34.4), for `2 < k < 4`, with the lens of the first
ray at the mark `w`, the pocket of the second ray at `w`, and the whole walls as
condition.

Route. The unsigned field of the right disk at `w` is the field of the left pocket
at `w`, raised by a quarter period (`mark_pocket`); the pocket field is independent
of the first ray, the chord and any finite list of other pockets, with fixed heights
(`pocket_noise`: `n29_8`, then `n4_5` given the chord); the event that `w` is on the
right is read from the first ray and the chord (`mark_event`). Hence the law of the
disk field on the event is the plain dual one. `noise_split` then gives the
independence from the walls and the field off the disk: given the walls the field is
Gaussian with the Green covariance of both open sides (`wallSplit`), so the disk
field is Gaussian with a mean depending on the walls, and it is uncorrelated with
the field off the disk; since its unconditional law is the plain one, the mean is
the plain mean almost surely. No step needs the walls to be read from the chord.

`pocket_noise` is the common form: `full_pocket_noise` derives from it the piece
`pocket_noise` of `roots/34.3/NoiseGivenRoot.lean` (`k ≤ 2`) word for word.
`plain_shift` is proved (`Lib/N34_3_PlainShift`, every `k > 0`).

The hypotheses on the lens family, the reading and the pockets are stated on laws
(of the first ray, of the three data `triple`, of ray and chord), not on the sample:
a sample may be a set of full outer measure of the law space, and then an almost
sure statement on it says nothing off it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp fullLens chordT fieldG rayA rayB fieldS Selection pocketV
  leftPocketSteps Sample rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## Objects -/

/-- The scaled lens of the first ray which contains the point `m`. -/
def markLens (k : ℝ) (m : ℂ) (a : Ray) : Lens :=
  Classical.epsilon fun f : Lens => f.based (fp k) (π/2) a ∧ f.scaled ∧ m ∈ f.physical

/-- The second ray and the field read in the lens `l a` of the first ray `a`. -/
def lensRead (k : ℝ) (l : Ray → Lens) (y : Ray × Ray × PlaneField) : Curve × HField :=
  ((l y.1).transit (fp k) (3*π/2) y.2.1, (l y.1).field (fp k) (3*π/2) y.2.2)

/-- The three data: the first ray, the second ray and the field. -/
def triple (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) :
    Ray × Ray × PlaneField :=
  (rayA γ x, rayB γ x, fieldS k γ H x)

/-- A measurable version of `lensRead`, for the law of the three data. -/
def Read (P : Measure Ω) (k : ℝ) (l : Ray → Lens) (γ : Ω → Fin 2 → Ray)
    (H : Ω → PlaneField) (Φ : Ray × Ray × PlaneField → Curve × HField) : Prop :=
  Measurable Φ ∧ ∀ᵐ t ∂P.map (triple k γ H), Φ t = lensRead k l t

def chordP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (x : Ω) : Curve :=
  (Φ (rayA γ x, rayB γ x, fieldS k γ H x)).1

def fieldP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (x : Ω) : HField :=
  (Φ (rayA γ x, rayB γ x, fieldS k γ H x)).2

/-- The law of the first ray and the chord. -/
def rayChordLaw (P : Measure Ω) (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) : Measure (Ray × Curve) :=
  P.map fun x => (rayA γ x, chordP k γ H Φ x)

def pocketP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (q : Ray × Curve → Pocket) (x : Ω) :
    HField :=
  (q (rayA γ x, chordP k γ H Φ x)).inPocket k (fieldP k γ H Φ x)

/-- The sample of the marked form. -/
structure Marked (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) : Prop where
  hk : flowing k
  hp : IsProbabilityMeasure P
  hl : ordinarySample P (.plane (period k)) k z (π/2) h L
  hr : ordinarySample P (.plane (period k)) k z (-π/2) h R
  hc : conicPair (fp k) P ![π/2,3*π/2] H γ
  hae : ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
    (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
    (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x)
  hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e

/-! ## The pieces -/

/-- The two marked rays as one conic pair: `N34_3.Center` with `k < 4` instead of
`k ≤ 2` (its proof uses only `flowing k`, `0 < chi k` and `r = period k`). -/
theorem center (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∃ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      conicPair (fp k) P ![π/2,3*π/2] H γ ∧
      ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
        (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
        (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x) := by
  sorry

/-- The first ray has a scaled lens at the mark. -/
theorem mark_lens (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (w : ℂ) (hw : w ≠ z) :
    ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ w-z ∈ f.physical := by
  sorry

/-- The reading in the lens at the mark has a measurable version. -/
theorem mark_measurable (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    ∃ Φ, Read P k (markLens k (w-z)) γ H Φ := by
  sorry

/-- The common form of the pocket independence (`n29_8`, then `n4_5` given the chord):
a left pocket field is independent of the first ray, the chord and the fields of any
finite list of other pockets. -/
theorem pocket_noise (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (l : Ray → Lens)
    (hl : ∀ᵐ a ∂P.map (rayA γ), (l a).based (fp k) (π/2) a ∧ (l a).scaled)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k l γ H Φ)
    (n : ℕ) (q : Fin (n+1) → Ray × Curve → Pocket) (hq : ∀ i, Measurable (q i))
    (hof : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ i, (q i y).ofChord y.2)
    (hside : ∀ᵐ y ∂rayChordLaw P k γ H Φ, (q 0 y).side = .left)
    (hdom : ∀ᵐ y ∂rayChordLaw P k γ H Φ, Function.Injective fun i => (q i y).dom) :
    Given P (fun x => (rayA γ x, chordP k γ H Φ x,
        fun i : Fin n => pocketP k γ H Φ (q i.succ) x))
      (pocketP k γ H Φ (q 0)) (fun _ => (leftPocketSteps k).law) := by
  sorry

/-- The pocket of the second ray at the mark reads the right disk. -/
theorem mark_pocket (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k (markLens k (w-z)) γ H Φ) :
    ∃ q : Ray × Curve → Pocket, Measurable q ∧
      (∀ᵐ y ∂rayChordLaw P k γ H Φ, (q y).ofChord y.2 ∧ (q y).side = .left) ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
          shift (pocketP k γ H Φ q x) (π*chi k/2) := by
  sorry

/-- That the mark is on the right is read from the first ray and the chord. -/
theorem mark_event (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k (markLens k (w-z)) γ H Φ) :
    ∃ E : Set (Ray × Curve), MeasurableSet E ∧
      {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} =ᵐ[P]
        (fun x => (rayA γ x, chordP k γ H Φ x)) ⁻¹' E := by
  sorry

/-- Given the walls the disk field is Gaussian, uncorrelated with the field off the
disk; if its law is already the plain one, it is independent of both. -/
theorem noise_split (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : Recovers (rightEvent k P z h w) (wallData L R)
      (fun x => (rightLens k z w L R x).chartCode))
    (hF : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (rightEvent k P z h w))
    (hlaw : (rightEvent k P z h w).map
        (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x)) =
      (rightEvent k P z h w) univ • (plainHeights (dual k)).law) :
    Given (rightEvent k P z h w)
      (fun x => (wallData L R x,
        offDisk (rightLens k z w L R x) z (wallSection k L h x)))
      (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
      (fun _ => (plainHeights (dual k)).law) := by
  sorry

/-! ## The common form gives the `k ≤ 2` piece -/

/-- A disintegration may be changed on a null set of the observed variable. -/
theorem given_congrF {Y V : Type} [MeasurableSpace Y] [MeasurableSpace V] {P : Measure Ω}
    {X : Ω → Y} {U U' : Ω → V} {K : Y → Measure V} (h : Given P X U K) (hU : U =ᵐ[P] U') :
    Given P X U' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2.congr hU, h3, h4, fun A C hA hC => ?_⟩
  have hs : {ω | X ω ∈ A ∧ U' ω ∈ C} =ᵐ[P] {ω | X ω ∈ A ∧ U ω ∈ C} := by
    filter_upwards [hU] with ω e
    show (X ω ∈ A ∧ U' ω ∈ C) = (X ω ∈ A ∧ U ω ∈ C)
    rw [e]
  rw [measure_congr hs, h5 A C hA hC]

/-- The three data are measurable on the sample. -/
theorem triple_aemeasurable (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField)
    (γ : Ω → Fin 2 → Ray) (hc : conicPair (fp k) P ![π/2,3*π/2] H γ) :
    AEMeasurable (triple k γ H) P := by
  sorry

theorem triple_fst_aemeasurable {k : ℝ} {P : Measure Ω} {H : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} (h : AEMeasurable (triple k γ H) P) : AEMeasurable (rayA γ) P :=
  measurable_fst.comp_aemeasurable h

/-- Pockets on opposite sides of one chord are different components. -/
theorem sides_dom (c : Curve) (p p' : Pocket) (h : p.ofChord c) (h' : p'.ofChord c)
    (hs : p.side = .left) (hs' : p'.side = .right) : p.dom ≠ p'.dom := by
  sorry

/-- The reading in the full slit lens has a measurable version. -/
theorem full_measurable (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) :
    (∀ᵐ a ∂P.map (rayA γ), (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) ∧
      ∃ Φ, Read P k (fullLens k) γ H Φ := by
  sorry

/-- A measurable selection which is good on the sample is good for the law of ray and
chord (`ofChord` is universally measurable). -/
theorem selection_law (k : ℝ) (P : Measure Ω) (γ : Ω → Fin 2 → Ray)
    (hp : IsProbabilityMeasure P) (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q)
    (hm : AEMeasurable (fun x => (rayA γ x, chordT k γ x)) P) :
    ∀ᵐ y ∂P.map (fun x => (rayA γ x, chordT k γ x)), ∀ e,
      (q e y).ofChord y.2 ∧ (q e y).side = e := by
  sorry

/-- The piece `pocket_noise` of `roots/34.3/NoiseGivenRoot.lean`, from the common form. -/
theorem full_pocket_noise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    Given P (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x))
      (pocketV k γ H q .left) (fun _ => (leftPocketSteps k).law) := by
  have hp : IsProbabilityMeasure P := S.hp
  obtain ⟨hl, Φ, hΦ⟩ := full_measurable k P z h L R H γ S h29_7 h29_8 hfull
  have hT : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hc
  have hC : ∀ᵐ x ∂P, chordP k γ H Φ x = chordT k γ x ∧ fieldP k γ H Φ x = fieldG k γ H x := by
    filter_upwards [ae_of_ae_map hT hΦ.2] with x hx
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  have heq : (fun x => (rayA γ x, chordP k γ H Φ x)) =ᵐ[P]
      fun x => (rayA γ x, chordT k γ x) := by
    filter_upwards [hC] with x hx
    rw [hx.1]
  have hm : AEMeasurable (fun x => (rayA γ x, chordT k γ x)) P :=
    ((triple_fst_aemeasurable hT).prodMk
      ((measurable_fst.comp hΦ.1).comp_aemeasurable hT)).congr heq
  have hlaw : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ e, (q e y).ofChord y.2 ∧ (q e y).side = e := by
    rw [rayChordLaw, Measure.map_congr heq]
    exact selection_law k P γ hp q hq hm
  have hof : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ i : Fin 2,
      (![q .left, q .right] i y).ofChord y.2 := by
    filter_upwards [hlaw] with y hs i
    fin_cases i
    exacts [(hs .left).1, (hs .right).1]
  have hdom : ∀ᵐ y ∂rayChordLaw P k γ H Φ, Function.Injective
      fun i : Fin 2 => (![q .left, q .right] i y).dom := by
    filter_upwards [hlaw] with y hs
    have hne := sides_dom y.2 _ _ (hs .left).1 (hs .right).1 (hs .left).2 (hs .right).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hne hij).elim
      | exact (hne hij.symm).elim
  have hside : ∀ᵐ y ∂rayChordLaw P k γ H Φ, (![q .left, q .right] 0 y).side = .left := by
    filter_upwards [hlaw] with y hs
    exact (hs .left).2
  have hN := pocket_noise k P H γ ⟨S.hk, by linarith [S.hu]⟩ hp S.hc h29_8 (fullLens k) hl Φ hΦ 1
    ![q .left, q .right] (by intro i; fin_cases i; exacts [hq.1 .left, hq.1 .right]) hof hside hdom
  have hG : (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x)) =ᵐ[P]
      (fun y : Ray × Curve × (Fin 1 → HField) => (y.1, y.2.1, y.2.2 0)) ∘
        fun x => (rayA γ x, chordP k γ H Φ x,
          fun i : Fin 1 => pocketP k γ H Φ (![q .left, q .right] i.succ) x) := by
    filter_upwards [hC] with x hx
    change _ = (rayA γ x, chordP k γ H Φ x, pocketP k γ H Φ (q .right) x)
    rw [pocketP, hx.1, hx.2]
    rfl
  have h1 := IGBlueprint.Lib.N34_3.given_const_comp hN
    (g := fun y : Ray × Curve × (Fin 1 → HField) => (y.1, y.2.1, y.2.2 0))
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))) hG
  refine given_congrF h1 ?_
  filter_upwards [hC] with x hx
  change pocketP k γ H Φ (q .left) x = _
  rw [pocketP, hx.1, hx.2]
  rfl

/-! ## The assembly -/

/-- The disk field is independent of the walls and the field off the disk. -/
theorem noise_given (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x, offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  by_cases hJ : J = 0
  · rw [hJ]
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, aemeasurable_const, ?_,
      fun A B _ _ => by simp⟩
    simp
  have hflow : flowing k := ⟨by linarith, hu⟩
  have hw : w ≠ z := by
    intro hwz
    refine hJ (Measure.restrict_eq_zero.2 ?_)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hg] with x hx hm
    have hm' : w ∈ points ((ordinaryContour k (h x)).openSide z .right) := hm
    obtain ⟨u, _, hu'⟩ := (hx .right).1.surjOn hm'
    apply Complex.exp_ne_zero u
    have : Complex.exp u + z = z := hu'.trans hwz
    simpa using this
  obtain ⟨H, γ, hc, hae⟩ := center k P z h L R h28_3 (by linarith) hu hp hl hr
  have S : Marked k P z h L R H γ := ⟨hflow, hp, hl, hr, hc, hae, hg⟩
  have hm := mark_lens k P z h L R H γ S h29_7 w hw
  obtain ⟨Φ, hΦ⟩ := mark_measurable k P z h L R H γ S h29_7 h29_8 w hw hm
  have hlens : ∀ᵐ a ∂P.map (rayA γ), (markLens k (w-z) a).based (fp k) (π/2) a ∧
      (markLens k (w-z) a).scaled := by
    filter_upwards [hm] with x hx
    have := Classical.epsilon_spec hx
    exact ⟨this.1, this.2.1⟩
  obtain ⟨q, hq, hof, hF⟩ := mark_pocket k P z h L R H γ S h29_7 h29_8 w hw hm Φ hΦ
  obtain ⟨E, hE, hev⟩ := mark_event k P z h L R H γ S h29_7 h29_8 w hw hm Φ hΦ
  have hN := pocket_noise k P H γ hflow hp hc h29_8 (markLens k (w-z)) hlens Φ hΦ 0
    (fun _ => q) (fun _ => hq) (by filter_upwards [hof] with y hy _; exact hy.1)
    (by filter_upwards [hof] with y hy; exact hy.2)
    (ae_of_all _ fun y i j _ => Subsingleton.elim (α := Fin 1) i j)
  obtain ⟨hΨ, hlaw⟩ := IGBlueprint.Lib.N34_3.pocket_plain_shift k hflow.1
  have h1 := IGBlueprint.Lib.N34_3.given_glue hN
    (s := {x | w ∈ points ((c x).openSide z .right)})
    (E := (fun y : Ray × Curve × (Fin 0 → HField) => (y.1, y.2.1)) ⁻¹' E)
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hE) hev
    (Φ := fun _ => ()) measurable_const (Ψ := fun g => shift g (π*chi k/2)) hΨ
    (G₁ := fun _ => ()) (ae_of_all _ fun _ => rfl) (F₁ := F) hF
  have hlaw' : (leftPocketSteps k).law.map (fun g => shift g (π*chi k/2)) =
      (plainHeights (dual k)).law := hlaw
  rw [hlaw'] at h1
  have hFm : AEMeasurable F J := h1.2.1
  refine noise_split k P z h L R hflow hp hl hr hg hs w hb hFm ?_
  refine Measure.ext fun B hB => ?_
  have h2 := h1.2.2.2.2 univ B .univ hB
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]
  change J.map F B = (plainHeights (dual k)).law B * J univ
  rw [Measure.map_apply_of_aemeasurable hFm hB, show J univ =
    P {x | w ∈ points ((c x).openSide z .right)} from Measure.restrict_apply_univ _]
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, setLIntegral_const,
    Measure.restrict_apply_univ] at h2
  exact h2

/-- `bandNoise` of the root, from the open piece. -/
theorem bandNoise_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_2 : type_of% @IGBlueprint.n32_2)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  have h1 := noise_given k P z h L R h28_3 h29_7 h29_8 hk hu hp hl hr hg hs w hb
  have hflow : flowing k := ⟨by linarith, hu⟩
  have harea := ae_atArea k hflow P z h L (π/2) h32_2 hl
  have hsep := right_disk_sep k P z h L R harea hg (hs.1 .right) w
  obtain ⟨f, hf, hae⟩ := side_off k P z h L R hs J
    Measure.restrict_le_self.absolutelyContinuous l hsep
  refine IGBlueprint.Lib.N34_3.given_const_comp h1 (g := fun q => (q.1, f q, q.2))
    (measurable_fst.prodMk (hf.prodMk measurable_snd)) ?_
  filter_upwards [hae] with x hx
  change (d x, (c x).side z .left, _) = (d x, f _, _)
  exact congrArg (fun a => (d x, a, offDisk (l x) z (wallSection k L h x))) hx

end IGBlueprint.Lib.N34_4

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N34_4.bandNoise_of
#leftovers IGBlueprint.Lib.N34_4.full_pocket_noise

end
