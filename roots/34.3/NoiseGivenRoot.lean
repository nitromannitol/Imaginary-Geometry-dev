/-
Root file, not part of the library: it derives `noise_given` from the pieces below; the open ones carry `sorry`.

Open: `disk_reading`, `pocket_noise` (not refereed).
Open: `off_reading` (not refereed; derived in OffRoot.lean).
`full_slit`, `walls_of_chord`, `plain_shift` are proved: `N34_3_NoiseFullSlit`, `N34_3_WallsChord`, `N34_3_PlainShift`; the common form of `pocket_noise` is in `N34_4PocketNoise`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.S29Cones
import IGBlueprint.S29Banks
import IGBlueprint.S28Graph
import IGBlueprint.S04Path
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.N2_3Obs

/-! Sub-root of `noise_given` (node 34.3, card 14, steps 1 to 7).

`Center` puts the two walls into one conic pair (`H`, `γ`): `rayA` is the grounded
first ray, `rayB` its companion, `fieldS` the field read at the first ray. The full
slit lens of `rayA` turns the companion into the chord `chordT` and the field into
`fieldG` on the upper half plane. The two pockets of the chord carry `pocketV`.
The right disk of the contour is read from the left pocket (card steps 4, 5) and
everything off the disk from the walls and the right pocket (step 7).

Pieces (each for one lane): `full_slit` (step 1), `walls_of_chord` (step 3),
`disk_reading` (steps 2, 4, 5), `off_reading` (step 7), `pocket_noise` (step 3,
`n4_5`), `plain_shift` (step 6). `noise_given_of` is derived from them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-! ## The objects -/

/-- The seed of the ordinary flow. -/
def fp (k : ℝ) := Seed.flow k 0 0

/-- The scaled lens of the whole complement of the grounded ray `a`. -/
def fullLens (k : ℝ) (a : Ray) : Lens :=
  Classical.epsilon fun f : Lens => f.based (fp k) (π/2) a ∧ f.scaled

/-- The second ray read in the full slit lens of the first. -/
def chordOf (k : ℝ) (a b : Ray) : Curve := (fullLens k a).transit (fp k) (3*π/2) b

/-- The field read in the full slit lens of the first ray. -/
def fullField (k : ℝ) (a : Ray) (s : PlaneField) : HField :=
  (fullLens k a).field (fp k) (3*π/2) s

variable {Ω : Type} [MeasurableSpace Ω]

def rayA (γ : Ω → Fin 2 → Ray) (x : Ω) : Ray := (γ x 0).ground

def rayB (γ : Ω → Fin 2 → Ray) (x : Ω) : Ray := (γ x 0).companion (γ x 1)

def fieldS (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) : PlaneField :=
  (γ x 0).groundField (fp k) (H x)

def chordT (k : ℝ) (γ : Ω → Fin 2 → Ray) (x : Ω) : Curve := chordOf k (rayA γ x) (rayB γ x)

def fieldG (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) : HField :=
  fullField k (rayA γ x) (fieldS k γ H x)

/-- A measurable choice of the two pockets of the chord. The normalisation of the
chart may depend on the first ray. -/
def Selection (P : Measure Ω) (k : ℝ) (γ : Ω → Fin 2 → Ray)
    (q : Side → Ray × Curve → Pocket) : Prop :=
  (∀ e, Measurable (q e)) ∧ ∀ᵐ x ∂P, ∀ e,
    (q e (rayA γ x, chordT k γ x)).ofChord (chordT k γ x) ∧
      (q e (rayA γ x, chordT k γ x)).side = e

def pocketV (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (q : Side → Ray × Curve → Pocket) (e : Side) (x : Ω) : HField :=
  (q e (rayA γ x, chordT k γ x)).inPocket k (fieldG k γ H x)

/-- The boundary heights of the left pocket: the negative real bank of the slit
chart, then the left flank of the chord. -/
def leftPocketSteps (k : ℝ) : Steps :=
  ⟨fun x => if x < 0 then -lam k*(1-k/2) else -lam k, {0}⟩

/-- The sample: the two marked rays and their conic pair from `Center`. -/
structure Sample (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) : Prop where
  hk : 0 < k
  hu : k ≤ 2
  hp : IsProbabilityMeasure P
  hl : ordinarySample P (.plane (period k)) k z (π/2) h L
  hr : ordinarySample P (.plane (period k)) k z (-π/2) h R
  hc : conicPair (fp k) P ![π/2,3*π/2] H γ
  hae : ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
    (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
    (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x)
  hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z

/-- The event that `w` lies in the right open side. -/
def rightEvent (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (w : ℂ) : Measure Ω :=
  P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)}

/-- The disk lens of the walls at `w`. -/
def rightLens (k : ℝ) (z w : ℂ) (L R : Ω → Ray) (x : Ω) : Lens :=
  diskAt k (wallData L R x) .right (w-z)

/-! ## The pieces -/

/-- Step 1: the complement of the grounded ray carries a scaled lens. -/
theorem full_slit (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) :
    ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := by
  sorry

/-- Step 3: the walls are read from the grounded ray and the chord (bank coordinates). -/
theorem walls_of_chord (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) :
    ∃ δ : Ray × Curve → Walls, Measurable δ ∧
      ∀ᵐ x ∂P, wallData L R x = δ (rayA γ x, chordT k γ x) := by
  sorry

/-- Steps 2, 4 and 5: the lens field of the right disk is the field of the left
pocket, raised by a quarter period. -/
theorem disk_reading (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ) :
    ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
          shift (pocketV k γ H q .left x) (π*chi k/2) := by
  sorry

/-- Step 7: the field off the right disk is read from the grounded ray, the chord
and the field of the right pocket. -/
theorem off_reading (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        offDisk (rightLens k z w L R x) z (wallSection k L h x) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  sorry

/-- Step 3: the left pocket field is independent of the grounded ray, the chord and
the right pocket field (`n29_8`, then `n4_5` given the chord). -/
theorem pocket_noise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    Given P (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x))
      (pocketV k γ H q .left) (fun _ => (leftPocketSteps k).law) := by
  sorry

/-- Step 6: raised by a quarter period the pocket heights are the plain dual ones. -/
theorem plain_shift (k : ℝ) (hk : 0 < k) (hu : k ≤ 2) :
    Measurable (fun g : HField => shift g (π*chi k/2)) ∧
      ((leftPocketSteps k).law).map (fun g => shift g (π*chi k/2)) =
        (plainHeights (dual k)).law := by
  sorry

/-! ## The assembly -/

/-- A fixed conditional law passes to a measurable event of the condition, a
function of the condition and a function of the observed variable. -/
theorem given_glue {Y V G' F' : Type} [MeasurableSpace Y] [MeasurableSpace V]
    [MeasurableSpace G'] [MeasurableSpace F'] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Y} {U : Ω → V} {ν : Measure V} (hN : Given P X U (fun _ => ν))
    {s : Set Ω} {E : Set Y} (hE : MeasurableSet E) (hs : s =ᵐ[P] X ⁻¹' E)
    {Φ : Y → G'} (hΦ : Measurable Φ) {Ψ : V → F'} (hΨ : Measurable Ψ)
    {G₁ : Ω → G'} (hG : G₁ =ᵐ[P.restrict s] Φ ∘ X)
    {F₁ : Ω → F'} (hF : F₁ =ᵐ[P.restrict s] Ψ ∘ U) :
    Given (P.restrict s) G₁ F₁ (fun _ => ν.map Ψ) := by
  obtain ⟨hX, hU, _, hpr, hrect⟩ := hN
  have hXs : AEMeasurable X (P.restrict s) := hX.restrict
  have hUs : AEMeasurable U (P.restrict s) := hU.restrict
  have hGm : AEMeasurable G₁ (P.restrict s) := (hΦ.comp_aemeasurable hXs).congr hG.symm
  have hFm : AEMeasurable F₁ (P.restrict s) := (hΨ.comp_aemeasurable hUs).congr hF.symm
  have hν : IsProbabilityMeasure ν := by
    have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    obtain ⟨_, h1⟩ := hpr.exists
    exact h1
  refine ⟨hGm, hFm, aemeasurable_const, ae_of_all _ fun _ =>
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν, fun A B hA hB => ?_⟩
  have hXE : ∀ C : Set Y, MeasurableSet C →
      P (X ⁻¹' C ∩ s) = P (X ⁻¹' (C ∩ E)) := by
    intro C _
    apply measure_congr
    rw [preimage_inter]
    exact ae_eq_set_inter (ae_eq_refl _) hs
  have h1 : (P.restrict s) {x | G₁ x ∈ A ∧ F₁ x ∈ B} =
      P {x | X x ∈ Φ ⁻¹' A ∩ E ∧ U x ∈ Ψ ⁻¹' B} := by
    have e1 : {x | G₁ x ∈ A ∧ F₁ x ∈ B} =ᵐ[P.restrict s]
        {x | X x ∈ Φ ⁻¹' A ∧ U x ∈ Ψ ⁻¹' B} := by
      filter_upwards [hG, hF] with x hx hy
      change (G₁ x ∈ A ∧ F₁ x ∈ B) = (Φ (X x) ∈ A ∧ Ψ (U x) ∈ B)
      rw [hx, hy]
      rfl
    rw [measure_congr e1, Measure.restrict_apply₀' (NullMeasurableSet.congr
      (hX.nullMeasurable hE) hs.symm)]
    apply measure_congr
    filter_upwards [hs] with x hx
    have hx' : (x ∈ s) = (X x ∈ E) := hx
    change ((X x ∈ Φ ⁻¹' A ∧ U x ∈ Ψ ⁻¹' B) ∧ x ∈ s) =
      ((X x ∈ Φ ⁻¹' A ∧ X x ∈ E) ∧ U x ∈ Ψ ⁻¹' B)
    rw [hx']
    exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h2 : (P.restrict s) (G₁ ⁻¹' A) = P (X ⁻¹' (Φ ⁻¹' A ∩ E)) := by
    have e2 : G₁ ⁻¹' A =ᵐ[P.restrict s] X ⁻¹' (Φ ⁻¹' A) := by
      filter_upwards [hG] with x hx
      change (G₁ x ∈ A) = (Φ (X x) ∈ A)
      rw [hx]
      rfl
    rw [measure_congr e2, Measure.restrict_apply₀' (NullMeasurableSet.congr
      (hX.nullMeasurable hE) hs.symm)]
    exact hXE _ (hΦ hA)
  rw [h1, hrect _ _ ((hΦ hA).inter hE) (hΨ hB), setLIntegral_const, setLIntegral_const,
    h2, Measure.map_apply hΨ hB]

/-- `noise_given` of the sub-root of `wideNoise`, with `wallSplit` added to its
hypotheses (the root has it), from the six pieces. -/
theorem noise_given_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x, offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  obtain ⟨H, γ, hc, hae⟩ := Center k P z h L R h28_3 hk hu hp hl hr
  have S : Sample k P z h L R H γ := ⟨hk, hu, hp, hl, hr, hc, hae, hg⟩
  have hfull := full_slit k P z h L R H γ S h29_7
  obtain ⟨q, hq, hF⟩ := disk_reading k P z h L R H γ S h29_7 h29_8 hfull w
  obtain ⟨Φ, hΦ, hoff⟩ := off_reading k P z h L R H γ S h29_7 h29_8 hfull w q hq
  have hN := pocket_noise k P z h L R H γ S h29_8 hfull q hq
  obtain ⟨δ, hδ, hd⟩ := walls_of_chord k P z h L R H γ S h29_7 h29_8 hfull
  obtain ⟨hΨ, hlaw⟩ := plain_shift k hk hu
  obtain ⟨_, fo, hfo, hfoe⟩ := hs.1 .right
  have hW : MeasurableSet {V : Window | w ∈ points V} := by
    have := N2_3.measurableSet_subset_window (K := {w}) isCompact_singleton
    simpa only [singleton_subset_iff] using this
  set E : Set (Ray × Curve × HField) := {y | w ∈ points (fo (δ (y.1, y.2.1)))} with hEdef
  have hE : MeasurableSet E :=
    (hfo.comp (hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) hW
  have hev : {x | w ∈ points ((c x).openSide z .right)} =ᵐ[P]
      (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x)) ⁻¹' E := by
    filter_upwards [hfoe, hd] with x h1 h2
    change (w ∈ points ((c x).openSide z .right)) =
      (w ∈ points (fo (δ (rayA γ x, chordT k γ x))))
    rw [← h2, h1]
  have hJ : J ≪ P := Measure.restrict_le_self.absolutelyContinuous
  rw [← hlaw]
  refine given_glue hN hE hev (Φ := fun y => (δ (y.1, y.2.1), Φ y))
    ((hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk hΦ)
    hΨ ?_ hF
  filter_upwards [hJ.ae_le hd, hoff] with x h1 h2
  exact Prod.ext h1 h2

end IGBlueprint.Lib.N34_3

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

#leftovers IGBlueprint.Lib.N34_3.noise_given_of

end
