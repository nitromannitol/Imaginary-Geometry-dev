import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N46_2FinMeaF

/-!
# IG IV, Theorem 1.7, last part: a stopping time of a line passes to the space of the field

A stopping time of the line read from a field with the right law agrees almost surely with a measurable
function `T` of the field, and `T` is again a stopping time of the line, now on the space of the field.

The record of the line is in general not a measurable function of the field. It agrees, on the rays which
are local arcs at every positive time, with a measurable record built from the continuous path of the
ray, and almost every ray of the graph is such a ray. The function `T` is the infimum of the rational
times at which the measurable record lies in the event which describes the stopping time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.PassStop

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Arcy rayOf pathOf Good measurable_pathOf pathOf_ray measurable_sample
  measurable_size measurable_arcy size_lt arcy_of_cont)
open IGBlueprint.Lib.N29_12Fin (Pt)

attribute [-instance] IGBlueprint.curveTopology

/-- The sample of size `q` read from the continuous path of a ray; nothing if that path is not a local
arc at every positive time. -/
def sampleOf (q : ℚ) (a : OffRay) : Option Curve :=
  if hy : pathOf a ∈ Good then (rayOf (⟨pathOf a, hy⟩ : Good).1).sample q else none

theorem measurable_sampleOf (q : ℚ) : Measurable (sampleOf q) := by
  have hm : Measurable pathOf := measurable_pathOf
  exact Measurable.dite (s := pathOf ⁻¹' Good)
    (f := fun a : pathOf ⁻¹' Good => (rayOf (⟨pathOf a.1, a.2⟩ : Good).1).sample q) (g := fun _ => none)
    ((measurable_sample q).comp (hm.comp measurable_subtype_coe).subtype_mk) measurable_const
    (hm measurable_arcy)

theorem sampleOf_eq {a : OffRay} (ha : Arcy a) (q : ℚ) : sampleOf q a = a.sample q := by
  have h1 : rayOf (pathOf a) = a := pathOf_ray ha.1
  have h2 : pathOf a ∈ Good := by
    show Arcy (rayOf (pathOf a))
    rw [h1]; exact ha
  unfold sampleOf
  rw [dite_eq_left h2]
  show (rayOf (pathOf a)).sample q = _
  rw [h1]

/-- The record of a ray up to size `s`, read from its continuous path. -/
def pastOf (a : OffRay) (s : ℝ) : ℚ → Option Curve :=
  fun q => if (q : ℝ) ≤ s then sampleOf q a else none

theorem measurable_pastOf (s : ℝ) : Measurable fun a : OffRay => pastOf a s := by
  refine measurable_pi_iff.2 fun q => ?_
  by_cases hq : (q : ℝ) ≤ s
  · simp only [pastOf, hq, ↓reduceIte]; exact measurable_sampleOf q
  · simp only [pastOf, hq, ↓reduceIte]; exact measurable_const

theorem pastOf_eq {a : OffRay} (ha : Arcy a) (s : ℝ) : pastOf a s = offPast a s := by
  funext q
  simp only [pastOf, offPast, sampleOf_eq ha]

/-- A nonnegative real number is the infimum of the rationals above it, in the extended half line. -/
theorem iInf_rat (r : ℝ) : (⨅ q : ℚ, if r ≤ q then ENNReal.ofReal q else ⊤) = ENNReal.ofReal r := by
  refine le_antisymm (le_of_not_gt fun hc => ?_) (le_iInf fun q => ?_)
  · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    have h1' : ENNReal.ofReal r < ENNReal.ofReal q := h1
    have hrq : r ≤ q := (ENNReal.ofReal_lt_ofReal_iff'.1 h1').1.le
    have h3 : (⨅ q : ℚ, if r ≤ q then ENNReal.ofReal q else ⊤) ≤ ENNReal.ofReal q :=
      iInf_le_of_le q (by rw [ite_eq_left hrq])
    exact absurd (h3.trans_lt h2) (lt_irrefl _)
  · split_ifs with hq
    · exact ENNReal.ofReal_le_ofReal hq
    · exact le_top

/-- The infimum of the rational times `q` at which the record `G q` lies in the event `C q`. -/
def stopOf {α H : Type} (G : ℝ → α → H) (C : ℝ → Set H) (f : α) : ℝ :=
  (⨅ q : ℚ, if G (q : ℝ) f ∈ C (q : ℝ) then ENNReal.ofReal q else ⊤).toReal

theorem measurable_stopOf {α H : Type} [MeasurableSpace α] [MeasurableSpace H] {G : ℝ → α → H}
    {C : ℝ → Set H} (hG : ∀ s, Measurable (G s)) (hC : ∀ s, MeasurableSet (C s)) :
    Measurable (stopOf G C) :=
  ENNReal.measurable_toReal.comp
    (Measurable.iInf fun _ => Measurable.ite (hG _ (hC _)) measurable_const measurable_const)

/-- If the events say exactly that `r ≤ q`, then the infimum is `r`. -/
theorem stopOf_eq {α H : Type} {G : ℝ → α → H} {C : ℝ → Set H} {f : α} {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ q : ℚ, G (q : ℝ) f ∈ C (q : ℝ) ↔ r ≤ q) : stopOf G C f = r := by
  unfold stopOf
  have e : ∀ q : ℚ, (if G (q : ℝ) f ∈ C (q : ℝ) then ENNReal.ofReal q else ⊤) =
      if r ≤ q then ENNReal.ofReal q else ⊤ := fun q => by
    by_cases h : r ≤ (q : ℝ)
    · rw [ite_eq_left h, ite_eq_left ((hq q).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun hc => h ((hq q).1 hc)]
  rw [iInf_congr e, iInf_rat, ENNReal.toReal_ofReal hr]

/-- The pairs of a path and a size which the size of the ray of the path attains at a nonnegative time. -/
def reach : Set (Pt × ℝ) :=
  {z | ∃ t : ℝ, Arcy (rayOf z.1) ∧ 0 ≤ t ∧ (rayOf z.1).size t = z.2}

/-- The triples of a path, a size and a nonnegative time at which the ray of the path is a local arc
everywhere and has that size. -/
def reachGraph : Set ((Pt × ℝ) × ℝ) :=
  {z | Arcy (rayOf z.1.1) ∧ 0 ≤ z.2 ∧ (rayOf z.1.1).size z.2 = z.1.2}

theorem measurable_path3 : Measurable fun z : (Pt × ℝ) × ℝ => z.1.1 :=
  measurable_fst.comp measurable_fst

theorem measurable_size3 : Measurable fun z : (Pt × ℝ) × ℝ => (rayOf z.1.1).size z.2 := by
  have h := measurable_size.comp (measurable_path3.prodMk measurable_snd)
  exact h

theorem measurableSet_reach1 : MeasurableSet {z : (Pt × ℝ) × ℝ | Arcy (rayOf z.1.1)} :=
  measurable_path3 measurable_arcy

theorem measurableSet_reach2 : MeasurableSet {z : (Pt × ℝ) × ℝ | 0 ≤ z.2} :=
  measurableSet_le measurable_const measurable_snd

theorem measurableSet_reach3 : MeasurableSet {z : (Pt × ℝ) × ℝ | (rayOf z.1.1).size z.2 = z.1.2} :=
  measurableSet_eq_fun measurable_size3 (measurable_snd.comp measurable_fst)

theorem reachGraph_eq : reachGraph = {z : (Pt × ℝ) × ℝ | Arcy (rayOf z.1.1)} ∩
    ({z : (Pt × ℝ) × ℝ | 0 ≤ z.2} ∩ {z : (Pt × ℝ) × ℝ | (rayOf z.1.1).size z.2 = z.1.2}) := by
  ext z
  exact Iff.rfl

theorem measurableSet_reachGraph : MeasurableSet reachGraph := by
  rw [reachGraph_eq]
  exact measurableSet_reach1.inter (measurableSet_reach2.inter measurableSet_reach3)

/-- The time at which a size is attained is unique, since the size grows strictly. -/
theorem injOn_reachGraph : InjOn Prod.fst reachGraph := by
  rintro ⟨y, t⟩ ⟨h1, h2, h3⟩ ⟨y', t'⟩ ⟨-, h5, h6⟩ (rfl : y = y')
  have h7 : (rayOf y.1).size t = (rayOf y.1).size t' := h3.trans h6.symm
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd h7 (size_lt h1 h2 h).ne
  · rw [h]
  · exact absurd h7 (size_lt h1 h5 h).ne'

theorem reach_eq : reach = Prod.fst '' reachGraph := by
  ext z
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨(z, t), ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨w.2, h1, h2, h3⟩

/-- The set of attained sizes is measurable, as the injective image of a measurable set. -/
theorem measurableSet_reach : MeasurableSet reach := by
  rw [reach_eq]
  exact measurableSet_reachGraph.image_of_measurable_injOn measurable_fst injOn_reachGraph

end IGBlueprint.PrintedP5.PassStop

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.PrintedP5.PassStop
open IGBlueprint.Lib.N46_2Fin (Arcy rayOf pathOf measurable_pathOf pathOf_ray arcy_of_cont)

/-- **A1, first part.** A stopping time of the line is a function of the field, up to a null set. -/
theorem offStop_on_field {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld b.U}
    (hh : HasLawOn P h b.law) {τ : Ω → ℝ} (hτ : RecordStop P (fun x => offPast (F (h x))) τ)
    (hpos : ∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (F (h x)).size t = τ x) :
    ∃ T : Fld b.U → ℝ, Measurable T ∧ RecordStop b.law (fun f => offPast (F f)) T ∧
      (∀ᵐ f ∂b.law, 0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) ∧
      ∀ᵐ x ∂P, T (h x) = τ x := by
  -- Almost every ray of the graph is a local arc at every positive time.
  have hA : ∀ᵐ f ∂b.law, Arcy (F f) := hF.2.mono fun f hf => arcy_of_cont hf.1
  have hAP : ∀ᵐ x ∂P, Arcy (F (h x)) := ae_of_ae_map hh.1 (by rw [hh.2]; exact hA)
  -- Measurable events pass from the sample space to the space of the field.
  have htr : ∀ S : Set (Fld b.U), MeasurableSet S → (∀ᵐ x ∂P, h x ∈ S) → ∀ᵐ f ∂b.law, f ∈ S :=
    fun S hS hP => by rw [← hh.2]; exact (ae_map_iff hh.1 hS).2 hP
  -- The events of the record which describe the stopping time.
  have hC : ∀ t : ℝ, ∃ C : Set (ℚ → Option Curve), MeasurableSet C ∧
      ∀ᵐ x ∂P, (τ x ≤ t ↔ offPast (F (h x)) t ∈ C) := fun t => by
    obtain ⟨B, hBm, hB⟩ := hτ.2 t
    obtain ⟨C, hCm, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hBm
    exact ⟨C, hCm, hB⟩
  choose C hCm hCe using hC
  have hGm : ∀ s, Measurable fun f : Fld b.U => pastOf (F f) s := fun s =>
    (measurable_pastOf s).comp hF.1
  set T : Fld b.U → ℝ := stopOf (fun s f => pastOf (F f) s) C with hTdef
  have hTm : Measurable T := measurable_stopOf hGm hCm
  have hTe : ∀ᵐ x ∂P, T (h x) = τ x := by
    have hall : ∀ᵐ x ∂P, ∀ q : ℚ, (τ x ≤ q ↔ offPast (F (h x)) q ∈ C q) := ae_all_iff.2 fun q => hCe q
    filter_upwards [hall, hAP, hpos] with x h1 h2 h3
    refine stopOf_eq h3.1.le fun q => ?_
    show pastOf (F (h x)) q ∈ C q ↔ _
    rw [pastOf_eq h2]
    exact (h1 q).symm
  refine ⟨T, hTm, ⟨hTm.aemeasurable, fun t => ?_⟩, ?_, hTe⟩
  · refine ⟨(fun f => offPast (F f) t) ⁻¹' C t, MeasurableSpace.measurableSet_comap.2 ⟨C t, hCm t, rfl⟩, ?_⟩
    have hS : MeasurableSet {f | T f ≤ t ↔ pastOf (F f) t ∈ C t} :=
      measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (measurableSet_le hTm measurable_const)).iff
        (measurableSet_setOfPred.1 (hGm t (hCm t))))
    have h1 := htr _ hS (by
      filter_upwards [hTe, hCe t, hAP] with x h1 h2 h3
      show T (h x) ≤ t ↔ pastOf (F (h x)) t ∈ C t
      rw [h1, pastOf_eq h3]
      exact h2)
    filter_upwards [h1, hA] with f h1 h2
    show T f ≤ t ↔ offPast (F f) t ∈ C t
    rw [← pastOf_eq h2]
    exact h1
  · have hS : MeasurableSet ({f | 0 < T f} ∩ (fun f => (pathOf (F f), T f)) ⁻¹' reach) :=
      (measurableSet_lt measurable_const hTm).inter
        (((measurable_pathOf.comp hF.1).prodMk hTm) measurableSet_reach)
    have h1 := htr _ hS (by
      filter_upwards [hTe, hpos, hAP] with x h1 h2 h3
      obtain ⟨t, ht, hts⟩ := h2.2
      refine ⟨show 0 < T (h x) by rw [h1]; exact h2.1, t, ?_, ht, ?_⟩
      · show Arcy (rayOf (pathOf (F (h x))))
        rw [pathOf_ray h3.1]; exact h3
      · show (rayOf (pathOf (F (h x)))).size t = T (h x)
        rw [pathOf_ray h3.1, h1, hts])
    filter_upwards [h1, hA] with f hf h2
    obtain ⟨h1, t, -, ht, hts⟩ := hf
    refine ⟨h1, t, ht, ?_⟩
    rw [pathOf_ray h2.1] at hts
    exact hts

end IGBlueprint.PrintedP5

