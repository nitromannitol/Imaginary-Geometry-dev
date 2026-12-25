import IGBlueprint.Lib.PrintedP4BdryTipAsm
import IGBlueprint.Lib.PrintedP4BdryTipTime
import IGBlueprint.Lib.N22_1FinMeas

/-!
# The first rational stop of a line, read from its record

The record of the two stops carries the second time and the past of the line at that time. A test
of a past and of an observation then has a first rational time, which is measurable. This file
also says when that time is the first hitting time of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal NNRat

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint IGBlueprint.Lib
open LineLocal (dyad dyad_le tendsto_dyad)

/-! ### The record of the second stop -/

/-- The second stop in a record. -/
def recT (z : Fin 2 → StopValue) : ℝ≥0∞ := Sum.elim (fun p => p.1) (fun _ => 0) (z 1)

/-- The past of the line at the second stop in a record. -/
def recY (z : Fin 2 → StopValue) : Past := Sum.elim (fun p => p.2) (fun _ => default) (z 1)

theorem measurable_recT : Measurable recT :=
  (measurable_fst.sumElim measurable_const).comp (measurable_pi_apply 1)

theorem measurable_recY : Measurable recY :=
  (measurable_snd.sumElim measurable_const).comp (measurable_pi_apply 1)

/-- A past cut at a rational time. -/
def pastOf (y : Past) (u : ℚ≥0) : Past :=
  (if y.1 ≤ ((u : ℝ≥0) : ℝ≥0∞) then y.1 else ⊤, fun q => y.2 (min q u))

theorem measurable_pastOf (u : ℚ≥0) : Measurable fun y : Past => pastOf y u :=
  (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_fst
    measurable_const).prodMk
    (measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp measurable_snd)

theorem cast_min_rat (q u : ℚ≥0) : ((min q u : ℚ≥0) : ℝ≥0) = min (q : ℝ≥0) (u : ℝ≥0) :=
  (NNRat.cast_mono (K := ℝ≥0)).map_min

section Sample

variable {Ω : Type} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {ω : Ω}

theorem pastOf_linePast {u : ℚ≥0} {T : ℝ≥0∞} (hu : ((u : ℝ≥0) : ℝ≥0∞) ≤ T) :
    pastOf (linePast η ζ T ω) u = linePast η ζ ((u : ℝ≥0) : ℝ≥0∞) ω := by
  refine Prod.ext ?_ (funext fun q => ?_)
  · show (if (if ζ ω ≤ T then ζ ω else ⊤) ≤ ((u : ℝ≥0) : ℝ≥0∞) then
        (if ζ ω ≤ T then ζ ω else ⊤) else ⊤) =
      if ζ ω ≤ ((u : ℝ≥0) : ℝ≥0∞) then ζ ω else ⊤
    by_cases h : ζ ω ≤ ((u : ℝ≥0) : ℝ≥0∞)
    · rw [if_pos (h.trans hu), if_pos h]
    · rw [if_neg h]
      by_cases h' : ζ ω ≤ T
      · rw [if_pos h', if_neg h]
      · rw [if_neg h', ite_self]
  · have e : min ((((min q u : ℚ≥0)) : ℝ≥0) : ℝ≥0∞) T =
        min ((((min q u : ℚ≥0)) : ℝ≥0) : ℝ≥0∞) ((u : ℝ≥0) : ℝ≥0∞) := by
      have h1 : ((((min q u : ℚ≥0)) : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) := by
        rw [cast_min_rat]
        exact ENNReal.coe_le_coe.2 (min_le_right _ _)
      rw [min_eq_left h1, min_eq_left (h1.trans hu)]
    have e' : min ((((min q u : ℚ≥0)) : ℝ≥0) : ℝ≥0∞) ((u : ℝ≥0) : ℝ≥0∞) =
        min ((q : ℝ≥0) : ℝ≥0∞) ((u : ℝ≥0) : ℝ≥0∞) := by
      rw [cast_min_rat, ENNReal.coe_min, min_assoc, min_self]
    show η ω (min (min ((((min q u : ℚ≥0)) : ℝ≥0) : ℝ≥0∞) T) (ζ ω)).toNNReal =
      η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) ((u : ℝ≥0) : ℝ≥0∞)) (ζ ω)).toNNReal
    rw [e, e']

theorem linePast_lt {u : ℝ≥0} (hu : (u : ℝ≥0∞) < ζ ω) :
    linePast η ζ (u : ℝ≥0∞) ω = (⊤, fun q : ℚ≥0 => η ω (min (q : ℝ≥0) u)) := by
  refine Prod.ext (if_neg (not_le.2 hu)) (funext fun q => ?_)
  show η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) (u : ℝ≥0∞)) (ζ ω)).toNNReal = η ω (min (q : ℝ≥0) u)
  rw [← ENNReal.coe_min,
    min_eq_left ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans hu.le), ENNReal.toNNReal_coe]

end Sample

/-! ### The first rational time which passes a test -/

/-- The first rational time before `T` which passes the test `p`, and `T` if there is none. -/
def firstSat (p : ℚ≥0 → Prop) (T : ℝ≥0∞) : ℝ≥0∞ :=
  min (⨅ u : ℚ≥0, if ((u : ℝ≥0) : ℝ≥0∞) ≤ T ∧ p u then ((u : ℝ≥0) : ℝ≥0∞) else ⊤) T

/-- The first rational hit of a line is the first rational time which passes the test. -/
theorem hitTime_eq_firstSat (E : ℚ≥0 → Set (ℚ≥0 → ℂ)) (a : Stage) (p : ℚ≥0 → Prop) {q0 : ℚ≥0}
    {T : ℝ≥0∞} (hT : T ≤ a.life)
    (hE : ∀ u : ℚ≥0, (fun q : ℚ≥0 => a.η (min (q : ℝ≥0) (u : ℝ≥0))) ∈ E u → q0 ≤ u)
    (hkey : ∀ u : ℚ≥0, q0 ≤ u → ((u : ℝ≥0) : ℝ≥0∞) < T →
      ((fun q : ℚ≥0 => a.η (min (q : ℝ≥0) (u : ℝ≥0))) ∈ E u ↔ p u))
    (hq : ((q0 : ℝ≥0) : ℝ≥0∞) < firstSat p T) (hlt : firstSat p T < T) :
    hitTime E a = firstSat p T := by
  have hI : firstSat p T =
      ⨅ u : ℚ≥0, if ((u : ℝ≥0) : ℝ≥0∞) ≤ T ∧ p u then ((u : ℝ≥0) : ℝ≥0∞) else ⊤ :=
    min_eq_left (le_of_lt ((min_lt_iff.1 hlt).resolve_right (lt_irrefl _)))
  have hlow : ∀ u : ℚ≥0, ((u : ℝ≥0) : ℝ≥0∞) ≤ T → p u →
      firstSat p T ≤ ((u : ℝ≥0) : ℝ≥0∞) :=
    fun u hu hp => hI.le.trans ((iInf_le _ u).trans_eq (if_pos ⟨hu, hp⟩))
  refine le_antisymm ?_ ?_
  · by_contra h
    have h1 : firstSat p T < min (hitTime E a) T := lt_min (not_le.1 h) hlt
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 (hI.symm.trans_lt h1)
    split_ifs at hu with hS
    · have hqu : q0 ≤ u :=
        NNRat.cast_le.1 (ENNReal.coe_le_coe.1 (hq.le.trans (hlow u hS.1 hS.2)))
      have huT : ((u : ℝ≥0) : ℝ≥0∞) < T := hu.trans_le (min_le_right _ _)
      have hQ := (hkey u hqu huT).2 hS.2
      have h2 : hitTime E a ≤ ((u : ℝ≥0) : ℝ≥0∞) :=
        (iInf_le _ u).trans_eq (if_pos ⟨huT.trans_le hT, hQ⟩)
      exact absurd (hu.trans_le (min_le_left _ _)) (not_lt.2 h2)
    · exact absurd hu not_top_lt
  · refine le_iInf fun u => ?_
    split_ifs with h
    · by_cases huT : ((u : ℝ≥0) : ℝ≥0∞) < T
      · exact hlow u huT.le ((hkey u (hE u h.2) huT).1 h.2)
      · exact (min_le_right _ _).trans (not_lt.1 huT)
    · exact le_top

/-- The first rational time before the second stop at which the past of the line and the
observation pass the test `F`. -/
def stopAt {Z : Type} (F : ℝ≥0∞ → Set (Z × Past)) (z : Fin 2 → StopValue) (o : Z) : ℝ≥0∞ :=
  firstSat (fun u => (o, pastOf (recY z) u) ∈ F ((u : ℝ≥0) : ℝ≥0∞)) (recT z)

theorem measurable_stopAt {Z : Type} [MeasurableSpace Z] {F : ℝ≥0∞ → Set (Z × Past)}
    (hF : ∀ u, MeasurableSet (F u)) :
    Measurable fun p : (Fin 2 → StopValue) × Z => stopAt F p.1 p.2 := by
  unfold stopAt firstSat
  refine (Measurable.iInf fun u => ?_).min (measurable_recT.comp measurable_fst)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const (measurable_recT.comp measurable_fst)).inter
    ((measurable_snd.prodMk ((measurable_pastOf u).comp (measurable_recY.comp measurable_fst)))
      (hF _))

/-! ### The bad event -/

theorem measurable_recEta_at (x : ℝ) :
    Measurable fun q : ℝ≥0 × ((ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0) => recEta x q.2.1.2 q.2.2 q.1 :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ≥0) (q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0) => recEta x q.1.2 q.2 s)
    (fun q => continuous_recEta x q.1.2 q.2)
    fun s => (measurable_pi_apply s).comp (measurable_recEta x)

/-- The event that the first stop of the test comes after the fixed time and before the second
stop, at a point above the line, while the germ set does not hold. -/
def badSet (q0 : ℚ≥0) (x : ℝ) {Z B : Type} (F : ℝ≥0∞ → Set (Z × Past))
    (G : Set (((ℝ≥0∞ × Past) × ℝ≥0) × B)) : Set ((Fin 2 → StopValue) × B × Z) :=
  {p | ((q0 : ℝ≥0) : ℝ≥0∞) < stopAt F p.1 p.2.2 ∧ stopAt F p.1 p.2.2 < recT p.1 ∧
    0 < (recEta x (recY p.1).2 (recT p.1).toNNReal (stopAt F p.1 p.2.2).toNNReal).im ∧
    (((recT p.1, recY p.1), (stopAt F p.1 p.2.2).toNNReal), p.2.1) ∉ G}

attribute [local irreducible] recEta stopAt in
theorem measurableSet_badSet (q0 : ℚ≥0) (x : ℝ) {Z B : Type} [MeasurableSpace Z]
    [MeasurableSpace B] {F : ℝ≥0∞ → Set (Z × Past)} (hF : ∀ u, MeasurableSet (F u))
    {G : Set (((ℝ≥0∞ × Past) × ℝ≥0) × B)} (hG : MeasurableSet G) :
    MeasurableSet (badSet q0 x F G) := by
  have hT : Measurable fun p : (Fin 2 → StopValue) × B × Z => stopAt F p.1 p.2.2 :=
    (measurable_stopAt hF).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hZ : Measurable fun p : (Fin 2 → StopValue) × B × Z => recT p.1 :=
    measurable_recT.comp measurable_fst
  have hY : Measurable fun p : (Fin 2 → StopValue) × B × Z => recY p.1 :=
    measurable_recY.comp measurable_fst
  have hs : Measurable fun p : (Fin 2 → StopValue) × B × Z =>
      (stopAt F p.1 p.2.2).toNNReal := ENNReal.measurable_toNNReal.comp hT
  have him : Measurable fun p : (Fin 2 → StopValue) × B × Z =>
      (recEta x (recY p.1).2 (recT p.1).toNNReal (stopAt F p.1 p.2.2).toNNReal).im :=
    Complex.measurable_im.comp ((measurable_recEta_at x).comp
      (hs.prodMk (hY.prodMk (ENNReal.measurable_toNNReal.comp hZ))))
  refine (measurableSet_lt measurable_const hT).inter ((measurableSet_lt hT hZ).inter
    ((measurableSet_lt measurable_const him).inter ?_))
  exact (hG.preimage (((hZ.prodMk hY).prodMk hs).prodMk
    (measurable_fst.comp measurable_snd))).compl

/-! ### Records of a fixed kind -/

/-- A record of stopped pasts from its values. -/
def decRec {n : ℕ} (s : Fin n → ℝ≥0∞ × Past) : Fin n → StopValue := fun l => .inl (s l)

/-- The values of a record of stopped pasts. -/
def encRec {n : ℕ} (z : Fin n → StopValue) : Fin n → ℝ≥0∞ × Past :=
  fun l => Sum.elim id (fun _ => default) (z l)

theorem measurable_decRec {n : ℕ} : Measurable (decRec (n := n)) :=
  measurable_pi_iff.2 fun l => measurable_inl.comp (measurable_pi_apply l)

theorem measurable_encRec {n : ℕ} : Measurable (encRec (n := n)) :=
  measurable_pi_iff.2 fun l =>
    (measurable_id.sumElim measurable_const).comp (measurable_pi_apply l)

theorem dec_enc {n : ℕ} {z : Fin n → StopValue} (h : ∀ l, z l ∈ range Sum.inl) :
    decRec (encRec z) = z := by
  funext l
  obtain ⟨s, hs⟩ := h l
  show Sum.inl (Sum.elim id (fun _ => default) (z l)) = z l
  rw [← hs]
  rfl

theorem measurableSet_records {n : ℕ} :
    MeasurableSet {z : Fin n → StopValue | ∀ l, z l ∈ range Sum.inl} := by
  rw [setOf_forall]
  exact MeasurableSet.iInter fun l => (measurable_pi_apply l) measurableSet_range_inl

/-- A law carried by a measurable retract of a standard Borel space. -/
theorem stdAe_of_retract {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace S] [StandardBorelSpace S] {P : Measure Ω} {R : Ω → X} (hR : Measurable R)
    {e : X → S} {d : S → X} (he : Measurable e) (hd : Measurable d) {A : Set X}
    (hA : MeasurableSet A) (h : ∀ z ∈ A, d (e z) = z) (hae : ∀ᵐ ω ∂P, R ω ∈ A) :
    IGBlueprint.Lib.N22_1Fin.StdAe (P.map R) :=
  ⟨S, inferInstance, inferInstance, e, d, he, hd,
    ((ae_map_iff hR.aemeasurable hA).2 hae).mono h⟩

end IGBlueprint.PrintedIV.BdryTip
