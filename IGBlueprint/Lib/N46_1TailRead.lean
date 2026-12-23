import IGBlueprint.Lib.N46_1SidedLift
import IGBlueprint.Lib.N46_1SlitMeas
import IGBlueprint.Lib.N46_1MarkMeas
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N19_2Geo

/-! # The measurable reading of the far tail of an arm from countably many samples

`tailRead` reads, from a mark `m` (curves at rational sizes) and a rational rectangle
`(q₁, q₂, y, r)`, the number `σ (L(-r/2, r/2) - lim (arg (gN 1) - argChange gN))`. It is
measurable in the mark. Nothing here says what it equals. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Real Complex Metric MeasureTheory

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)

local notation "I" => unitInterval

/-! ## Elementary measurability -/

/-- The value of an optional curve, `g` where there is none. -/
def orElse' (g : Curve) (o : Option Curve) : Curve := o.getD g

theorem measurable_orElse' (g : Curve) : Measurable (orElse' g) := by
  classical
  intro B hB
  have h : orElse' g ⁻¹' B = some '' B ∪ (if g ∈ B then {none} else ∅) := by
    ext o
    cases o with
    | none =>
      by_cases hg : g ∈ B <;> simp [orElse', hg]
    | some c =>
      by_cases hg : g ∈ B <;> simp [orElse', hg]
  rw [h]
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨B, hB, rfl⟩)
  · split
    · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · exact MeasurableSet.empty

/-- The curve of the second sample, cut at the ratio of the two sizes. -/
def cutCurve (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) (m : ℚ → Option Curve) : Curve :=
  (orElse' g (m i.2.1)).part ((i.1 / i.2.1 : ℚ) : ℝ) 1

theorem measurable_cutCurve (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) : Measurable (cutCurve g i) :=
  CurveMeas.measurable_part.comp
    (((measurable_orElse' g).comp (measurable_pi_apply i.2.1)).prodMk
      (measurable_const.prodMk measurable_const))

theorem measurableSet_simple_pole :
    MeasurableSet {c : Curve | c.Simple ∧ pole ∉ c.trace} := by
  refine N15_6P.measurableSet_simple.inter (MeasurableSet.compl ?_)
  let _ : MeasurableSpace RawCurve := borel RawCurve
  have : BorelSpace RawCurve := ⟨rfl⟩
  have hcl : IsClosed {f : RawCurve | ∃ t, f t = pole} := by
    have h := isClosedMap_snd_of_compactSpace (X := unitInterval) (Y := RawCurve)
      {q : unitInterval × RawCurve | q.2 q.1 = pole}
      (isClosed_eq (by fun_prop) continuous_const)
    convert h using 1
    ext f; simp
  have e : {c : Curve | pole ∈ c.trace} = Curve.rep ⁻¹' {f : RawCurve | ∃ t, f t = pole} := by
    ext c
    simp only [mem_setOf_eq, mem_preimage]
    rw [N19_2.trace_eq_range]; rfl
  change MeasurableSet {c : Curve | pole ∈ c.trace}
  rw [e]
  exact hcl.measurableSet.preimage CurveRepMeasurable.measurable_rep

/-! ## The hit time of a point on a curve -/

/-- The first parameter at which the representative of `c` is at `z`. -/
def hitTime (c : Curve) (z : Sph) : ℝ := sInf {τ : ℝ | ∃ u : unitInterval, (u : ℝ) = τ ∧ c.rep u = z}

theorem measurable_rep_eval : Measurable fun p : Curve × unitInterval => p.1.rep p.2 := by
  let _ : MeasurableSpace RawCurve := borel RawCurve
  have : BorelSpace RawCurve := ⟨rfl⟩
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have : BorelSpace Sph := ⟨rfl⟩
  exact continuous_eval.measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_hitTime {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Curve} {z : Ω → Sph}
    (hc : Measurable c) (hz : Measurable z) : Measurable fun ω => hitTime (c ω) (z ω) := by
  classical
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have : BorelSpace Sph := ⟨rfl⟩
  set A : Ω → Set ℝ := fun ω => {τ : ℝ | ∃ u : unitInterval, (u : ℝ) = τ ∧ (c ω).rep u = z ω}
    with hA
  have hAcl : ∀ ω, IsCompact (A ω) := by
    intro ω
    have e : A ω = Subtype.val '' {u : unitInterval | (c ω).rep u = z ω} := by
      ext τ; simp [hA, and_comm]
    rw [e]
    exact ((isClosed_eq (c ω).rep.continuous continuous_const).isCompact).image
      continuous_subtype_val
  have hev : ∀ u : unitInterval, Measurable fun ω => dist ((c ω).rep u) (z ω) := fun u =>
    (measurable_rep_eval.comp (hc.prodMk measurable_const)).dist hz
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have hne : MeasurableSet {ω | (A ω).Nonempty} ∧ ∀ s : ℝ, MeasurableSet {ω | ∃ τ ∈ A ω, τ ≤ s} := by
    have key : ∀ s : ℝ, MeasurableSet {ω | ∃ τ ∈ A ω, τ ≤ s} := by
      intro s
      by_cases hs0 : s < 0
      · have : {ω | ∃ τ ∈ A ω, τ ≤ s} = ∅ := by
          ext ω
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_and, hA]
          rintro τ ⟨u, rfl, -⟩ h
          exact absurd (u.2.1.trans h) (not_le.2 hs0)
        rw [this]; exact MeasurableSet.empty
      rw [not_lt] at hs0
      -- the part of the parameter interval below `s`
      set v : unitInterval := projIcc 0 1 zero_le_one s with hv
      have hmem : ∀ u : unitInterval, (u : ℝ) ≤ s ↔ u ≤ v := by
        intro u
        constructor
        · intro h
          have := monotone_projIcc (zero_le_one (α := ℝ)) h
          rwa [projIcc_val] at this
        · intro h
          rcases le_total s 1 with h1 | h1
          · have : (v : ℝ) = s := by rw [hv, projIcc_of_mem zero_le_one ⟨hs0, h1⟩]
            exact le_trans h this.le
          · exact u.2.2.trans h1
      set E : Set unitInterval := insert v (D ∩ Iio v) with hE
      have hEc : E.Countable := (hDc.mono inter_subset_left).insert v
      have hdense : Iic v ⊆ closure E := by
        intro u hu
        rcases eq_or_lt_of_le (show u ≤ v from hu) with h | h
        · exact subset_closure (h ▸ mem_insert _ _)
        · have : u ∈ closure (Iio v ∩ D) := hDd.open_subset_closure_inter isOpen_Iio h
          rw [inter_comm] at this
          exact closure_mono (subset_insert _ _) this
      have hEv : E ⊆ Iic v := by
        rintro u (rfl | ⟨-, h⟩)
        · exact self_mem_Iic
        · exact (show u < v from h).le
      have e : {ω | ∃ τ ∈ A ω, τ ≤ s}
          = ⋂ n : ℕ, ⋃ u ∈ E, {ω | dist ((c ω).rep u) (z ω) < 1 / ((n : ℝ) + 1)} := by
        ext ω
        simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
        have hf : Continuous fun u : unitInterval => dist ((c ω).rep u) (z ω) :=
          (c ω).rep.continuous.dist continuous_const
        constructor
        · rintro ⟨τ, ⟨u, rfl, hu⟩, hus⟩ n
          have hopen : IsOpen {w : unitInterval | dist ((c ω).rep w) (z ω) < 1 / ((n : ℝ) + 1)} :=
            isOpen_lt hf continuous_const
          have hum : u ∈ {w : unitInterval | dist ((c ω).rep w) (z ω) < 1 / ((n : ℝ) + 1)} := by
            simp only [mem_setOf_eq, hu, dist_self]; positivity
          obtain ⟨w, hw, hwE⟩ := mem_closure_iff.1 (hdense ((hmem u).1 hus)) _ hopen hum
          exact ⟨w, hwE, hw⟩
        · intro h
          have hK : IsCompact (Iic v) := isClosed_Iic.isCompact
          obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨v, self_mem_Iic⟩ hf.continuousOn
          have h0 : dist ((c ω).rep u) (z ω) = 0 := by
            refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            obtain ⟨w, hwE, hw⟩ := h n
            have h2 : dist ((c ω).rep u) (z ω) ≤ dist ((c ω).rep w) (z ω) := hmin (hEv hwE)
            rw [zero_add]
            exact lt_of_le_of_lt h2 (hw.trans hn)
          exact ⟨u, ⟨u, rfl, dist_eq_zero.1 h0⟩, (hmem u).2 hu⟩
      rw [e]
      exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hEc fun u _ =>
        measurableSet_lt (hev u) measurable_const
    refine ⟨?_, key⟩
    have e : {ω | (A ω).Nonempty} = {ω | ∃ τ ∈ A ω, τ ≤ 1} := by
      ext ω
      constructor
      · rintro ⟨τ, u, rfl, hu⟩; exact ⟨_, ⟨u, rfl, hu⟩, u.2.2⟩
      · rintro ⟨τ, h, -⟩; exact ⟨τ, h⟩
    rw [e]; exact key 1
  refine measurable_of_Iic fun s => ?_
  have e : (fun ω => hitTime (c ω) (z ω)) ⁻¹' Iic s
      = {ω | ∃ τ ∈ A ω, τ ≤ s} ∪ ({ω | (A ω).Nonempty}ᶜ ∩ {_ω | (0 : ℝ) ≤ s}) := by
    ext ω
    change sInf (A ω) ≤ s ↔ _
    rcases (A ω).eq_empty_or_nonempty with h | h
    · simp [h, Real.sInf_empty]
    · have hm := (hAcl ω).sInf_mem h
      have hbdd := (hAcl ω).bddBelow
      simp only [mem_union, mem_setOf_eq, mem_inter_iff, mem_compl_iff, h, not_true_eq_false,
        false_and, or_false]
      exact ⟨fun hs => ⟨_, hm, hs⟩, fun ⟨τ, hτ, hs⟩ => (csInf_le hbdd hτ).trans hs⟩
  rw [e]
  exact (hne.2 s).union (hne.1.compl.inter (MeasurableSet.const _))

/-! ## The samples near the end -/

/-- The supremum of the sizes at which the mark holds a curve. -/
def sizeSup (m : ℚ → Option Curve) : ℝ := ⨆ q : ℚ, if m q ≠ none then (q : ℝ) else 0

theorem measurableSet_ne_none (q : ℚ) : MeasurableSet {m : ℚ → Option Curve | m q ≠ none} := by
  have h : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  exact (h.preimage (measurable_pi_apply q)).compl

theorem measurable_sizeSup : Measurable sizeSup :=
  Measurable.iSup fun q =>
    Measurable.ite (measurableSet_ne_none q) measurable_const measurable_const

/-- An enumeration of the rationals. -/
def ratEnum (n : ℕ) : ℚ := (Denumerable.eqv ℚ).symm n

/-- The sample at the first enumerated rational within `1/(N+1)` of the top size. -/
def nearEnd (g : Curve) (N : ℕ) (m : ℚ → Option Curve) : Curve := by
  classical
  exact if h : ∃ j : ℕ, (m (ratEnum j) ≠ none ∧ sizeSup m - 1 / ((N : ℝ) + 1) < (ratEnum j : ℝ))
      ∨ ∀ k : ℕ, ¬(m (ratEnum k) ≠ none ∧ sizeSup m - 1 / ((N : ℝ) + 1) < (ratEnum k : ℝ))
    then orElse' g (m (ratEnum (Nat.find h))) else g

theorem measurable_nearEnd (g : Curve) (N : ℕ) : Measurable (nearEnd g N) := by
  classical
  set P : ℕ → (ℚ → Option Curve) → Prop := fun j m =>
    m (ratEnum j) ≠ none ∧ sizeSup m - 1 / ((N : ℝ) + 1) < (ratEnum j : ℝ) with hP
  have hPm : ∀ j, MeasurableSet {m | P j m} := fun j =>
    (measurableSet_ne_none _).inter
      (measurableSet_lt (measurable_sizeSup.sub measurable_const) measurable_const)
  have hQm : ∀ j, MeasurableSet {m | P j m ∨ ∀ k, ¬P k m} := by
    intro j
    refine (hPm j).union ?_
    have : {m | ∀ k, ¬P k m} = ⋂ k, {m | P k m}ᶜ := by ext m; simp
    change MeasurableSet {m | ∀ k, ¬P k m}
    rw [this]
    exact MeasurableSet.iInter fun k => (hPm k).compl
  have hex : ∀ m, ∃ j, P j m ∨ ∀ k, ¬P k m := by
    intro m
    by_cases h : ∃ j, P j m
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr fun k hk => h ⟨k, hk⟩⟩
  have e : nearEnd g N = fun m => orElse' g (m (ratEnum (Nat.find (hex m)))) := by
    funext m
    simp only [nearEnd]
    rw [dif_pos (hex m)]
  rw [e]
  have h1 : ∀ j : ℕ, Measurable fun m : ℚ → Option Curve => orElse' g (m (ratEnum j)) := fun j =>
    (measurable_orElse' g).comp (measurable_pi_apply _)
  have h2 : Measurable fun m => Nat.find (hex m) := measurable_find hex hQm
  have h3 : Measurable fun p : ℕ × (ℚ → Option Curve) => orElse' g (p.2 (ratEnum p.1)) :=
    measurable_from_prod_countable_right h1
  exact h3.comp (h2.prodMk measurable_id)

/-! ## The change of argument only reads `[0,1]` -/

theorem argChange_congr {g g' : ℝ → ℂ} (h : EqOn g g' (Icc 0 1)) : argChange g = argChange g' := by
  unfold argChange
  congr 1
  funext n
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.1 hi
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hin
  have h1 : ((i : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt hin)⟩
  have h2 : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hin.le)⟩
  rw [h h1, h h2]

/-! ## The reading -/

/-- The slit chart of `c` in the local coordinate at `y`. -/
def tailChart (c : Curve) (y : ℚ) (z : ℂ) : ℂ := value (c.slitChart (pt (z + ((y : ℝ) : ℂ))))

/-- The derivative of the chart at the centre of the half disk, as a limit of slopes. -/
def tailDeriv (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  limUnder atTop fun n : ℕ =>
    slope f ((r : ℂ) / 2 * Complex.I) ((r : ℂ) / 2 * Complex.I + ((r / 4 / ((n : ℝ) + 1) : ℝ) : ℂ))

/-- The secants from the centre to the two ends of the diameter. -/
def tailPath (f : ℂ → ℂ) (r : ℝ) (d : ℂ) (t : ℝ) : ℂ :=
  if t = 0 then d else
    (f (homPt ((r : ℂ) / 2 * Complex.I) ((r : ℂ) / 2) (max 0 (min t 1)))
        - f (homPt ((r : ℂ) / 2 * Complex.I) (-(r : ℂ) / 2) (max 0 (min t 1))))
      / (homPt ((r : ℂ) / 2 * Complex.I) ((r : ℂ) / 2) (max 0 (min t 1))
        - homPt ((r : ℂ) / 2 * Complex.I) (-(r : ℂ) / 2) (max 0 (min t 1)))

/-- The secant from the earlier of the two marked points to the curve `e`, after the later one. -/
def farPath (e : Curve) (sm sp : Sph) (t : ℝ) : ℂ :=
  value (e.rep (projIcc (0 : ℝ) 1 zero_le_one
      ((if hitTime e sm ≤ hitTime e sp then hitTime e sp else hitTime e sm)
        + t * (1 - (if hitTime e sm ≤ hitTime e sp then hitTime e sp else hitTime e sm)))))
    - (if hitTime e sm ≤ hitTime e sp then value sm else value sp)

def farArg (e : Curve) (sm sp : Sph) : ℝ :=
  (farPath e sm sp 1).arg - argChange (farPath e sm sp)

/-- The left end of the diameter, on the sphere. -/
def leftEnd (c : Curve) (y r : ℚ) : Sph :=
  c.slitChart (pt (-((r : ℝ) : ℂ) / 2 + ((y : ℝ) : ℂ)))

/-- The right end of the diameter, on the sphere. -/
def rightEnd (c : Curve) (y r : ℚ) : Sph :=
  c.slitChart (pt (((r : ℝ) : ℂ) / 2 + ((y : ℝ) : ℂ)))

/-- The number read from the rectangle `i` and the mark `m`. -/
def tailVal (σ : ℝ) (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) (m : ℚ → Option Curve) : ℝ :=
  σ * ((tailDeriv (tailChart (cutCurve g i m) i.2.2.1) (i.2.2.2 : ℝ)).arg
    + argChange (tailPath (tailChart (cutCurve g i m) i.2.2.1) (i.2.2.2 : ℝ)
        (tailDeriv (tailChart (cutCurve g i m) i.2.2.1) (i.2.2.2 : ℝ)))
    - limUnder atTop fun N : ℕ => farArg (nearEnd g N m)
        (leftEnd (cutCurve g i m) i.2.2.1 i.2.2.2) (rightEnd (cutCurve g i m) i.2.2.1 i.2.2.2))

/-- The rectangle and mark at which the reading is meaningful. -/
def tailOK (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) (m : ℚ → Option Curve) : Prop :=
  (0 : ℝ) < i.2.2.2 ∧ (cutCurve g i m).Simple ∧ pole ∉ (cutCurve g i m).trace

def tailRead (σ : ℝ) (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) (m : ℚ → Option Curve) : ℝ := by
  classical
  exact if tailOK g i m then tailVal σ g i m else 0

theorem measurable_tailRead (σ : ℝ) (g : Curve) (i : ℚ × ℚ × ℚ × ℚ) :
    Measurable (tailRead σ g i) := by
  classical
  have hD : MeasurableSet {m | tailOK g i m} :=
    (MeasurableSet.const _).inter (measurableSet_simple_pole.preimage (measurable_cutCurve g i))
  by_cases hr : (0 : ℝ) < i.2.2.2
  swap
  · have : tailRead σ g i = fun _ => 0 := by
      funext m
      simp only [tailRead]
      rw [if_neg fun h => hr h.1]
    rw [this]; exact measurable_const
  set r : ℝ := (i.2.2.2 : ℝ) with hrdef
  set y : ℚ := i.2.2.1 with hy
  suffices h : Measurable fun m : {m | tailOK g i m} => tailVal σ g i m.1 by
    have e : tailRead σ g i = fun m => if h : m ∈ {m | tailOK g i m}
        then (fun m : {m | tailOK g i m} => tailVal σ g i m.1) ⟨m, h⟩ else 0 := by
      funext m
      simp only [tailRead, mem_setOf_eq, dite_eq_ite]
    rw [e]
    exact Measurable.dite h measurable_const hD
  set c : {m | tailOK g i m} → Curve := fun m => cutCurve g i m.1 with hc
  have hcm : Measurable c := (measurable_cutCurve g i).comp measurable_subtype_coe
  have hs : ∀ m, (c m).Simple := fun m => m.2.2.1
  have hp : ∀ m, pole ∉ (c m).trace := fun m => m.2.2.2
  have hpt : ∀ z : ℂ, 0 ≤ z.im → Measurable fun m => (c m).slitChart (pt (z + ((y : ℝ) : ℂ))) :=
    fun z hz => measurable_slitChart hcm hs hp (by simpa using hz)
  have hf : ∀ z : ℂ, 0 ≤ z.im → Measurable fun m => tailChart (c m) y z := fun z hz =>
    N1_1.measurable_value.comp (hpt z hz)
  have ha : (0 : ℝ) ≤ ((r : ℂ) / 2 * Complex.I).im := by
    simp; linarith
  have hd : Measurable fun m => tailDeriv (tailChart (c m) y) r := by
    refine (StronglyMeasurable.limUnder fun n : ℕ => Measurable.stronglyMeasurable ?_).measurable
    simp only [slope_def_field]
    refine ((hf _ ?_).sub (hf _ ha)).div_const _
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact ha
  have hhom : ∀ w : ℂ, w.im = 0 → ∀ t : ℝ,
      0 ≤ (homPt ((r : ℂ) / 2 * Complex.I) w (max 0 (min t 1))).im := by
    intro w hw t
    have h1 : max 0 (min t 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
    have h2 : (homPt ((r : ℂ) / 2 * Complex.I) w (max 0 (min t 1))).im
        = r / 2 * (1 - max 0 (min t 1)) := by
      simp [homPt, hw]; ring
    rw [h2]; exact mul_nonneg (by linarith) (by linarith)
  have hpath : ∀ t, Measurable fun m =>
      tailPath (tailChart (c m) y) r (tailDeriv (tailChart (c m) y) r) t := by
    intro t
    unfold tailPath
    by_cases ht : t = 0
    · simp only [if_pos ht]; exact hd
    simp only [if_neg ht]
    exact ((hf _ (hhom _ (by simp) t)).sub (hf _ (hhom _ (by simp) t))).div_const _
  have hsm : Measurable fun m => leftEnd (c m) y i.2.2.2 := hpt _ (by simp)
  have hsp : Measurable fun m => rightEnd (c m) y i.2.2.2 := hpt _ (by simp)
  have hfar : ∀ N : ℕ, Measurable fun m : {m | tailOK g i m} =>
      farArg (nearEnd g N m.1) (leftEnd (c m) y i.2.2.2) (rightEnd (c m) y i.2.2.2) := by
    intro N
    have he : Measurable fun m : {m | tailOK g i m} => nearEnd g N m.1 :=
      (measurable_nearEnd g N).comp measurable_subtype_coe
    have h1 := measurable_hitTime he hsm
    have h2 := measurable_hitTime he hsp
    have hle := measurableSet_le h1 h2
    have hτ : Measurable fun m : {m | tailOK g i m} =>
        if hitTime (nearEnd g N m.1) (leftEnd (c m) y i.2.2.2)
            ≤ hitTime (nearEnd g N m.1) (rightEnd (c m) y i.2.2.2)
        then hitTime (nearEnd g N m.1) (rightEnd (c m) y i.2.2.2)
        else hitTime (nearEnd g N m.1) (leftEnd (c m) y i.2.2.2) := Measurable.ite hle h2 h1
    have hP : Measurable fun m : {m | tailOK g i m} =>
        if hitTime (nearEnd g N m.1) (leftEnd (c m) y i.2.2.2)
            ≤ hitTime (nearEnd g N m.1) (rightEnd (c m) y i.2.2.2)
        then value (leftEnd (c m) y i.2.2.2) else value (rightEnd (c m) y i.2.2.2) :=
      Measurable.ite hle (N1_1.measurable_value.comp hsm) (N1_1.measurable_value.comp hsp)
    have hfp : ∀ t, Measurable fun m : {m | tailOK g i m} =>
        farPath (nearEnd g N m.1) (leftEnd (c m) y i.2.2.2) (rightEnd (c m) y i.2.2.2) t := by
      intro t
      refine (N1_1.measurable_value.comp (measurable_rep_eval.comp (he.prodMk ?_))).sub hP
      exact (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).measurable.comp
        (hτ.add ((measurable_const.sub hτ).const_mul t))
    exact (Complex.measurable_arg.comp (hfp 1)).sub (measurable_argChange hfp)
  unfold tailVal
  refine measurable_const.mul (((Complex.measurable_arg.comp hd).add
    (measurable_argChange hpath)).sub ?_)
  exact (StronglyMeasurable.limUnder fun N => (hfar N).stronglyMeasurable).measurable

end IGBlueprint.Lib.N46_1
