import IGBlueprint.Lib.N11_4SriTop
import IGBlueprint.Lib.N11_4SriWrd
import IGBlueprint.Lib.N11_4SdmDefs

/-! # Node 11.4, `CodeStep`: the readings of a chord are a Borel condition

`meas_off`, `meas_at`, `meas_both`: a condition on the word and on the picture of a point, at all points of a ray, is Borel if the word enters by countably many values
and the picture by Gδ sets. `rdg_rng`, `rdg_gd`: this is so for the readings `rdg` of the flank. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N7_3Fin (measurableSet_forall_mem measurable_atSide measurable_cum)
open IGBlueprint.Lib.N11_4Sdm (rdg)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

section
variable {Q : Type} [MeasurableSpace Q] {d : Q → Dat} {w : Q → Word} {R : Set ℝ} {G : ℝ → Set Tst} {C : Set Tst}

/-- The condition at a point with the value `κ` of the word. -/
def Ok (R : Set ℝ) (G : ℝ → Set Tst) (x : Dat) (κ v : ℝ) : Prop := ∀ c ∈ R, κ = c ∨ tst x v ∈ G c

theorem meas_ok (hd : Measurable d) (hw : Measurable w) (hR : R.Countable) (hG : ∀ c, IsGδ (G c)) (t : Side) (p q : ℝ) :
    MeasurableSet {x : Q | ∀ r ∈ Ioo p q, Ok R G (d x) ((w x).cum t q) (t.sign * r)} := by
  have e : {x : Q | ∀ r ∈ Ioo p q, Ok R G (d x) ((w x).cum t q) (t.sign * r)} =
      ⋂ c ∈ R, {x | (w x).cum t q = c} ∪ {x | ∀ r ∈ Ioo p q, tst (d x) (t.sign * r) ∈ G c} := by
    ext x
    simp only [mem_iInter, mem_union, mem_ofPred_eq]
    constructor
    · intro h c hc
      by_cases h1 : (w x).cum t q = c
      · exact Or.inl h1
      · exact Or.inr fun r hr => (h r hr c hc).resolve_left h1
    · intro h r hr c hc
      exact (h c hc).imp id fun h => h r hr
  rw [e]
  exact MeasurableSet.biInter hR fun c _ => (measurableSet_eq_fun ((measurable_cum t).comp (hw.prodMk measurable_const)) measurable_const).union
    (hd (all_ray (hG c) t p q))

/-- **Off the marks**, on the intervals where a further condition holds. -/
theorem meas_both (hd : Measurable d) (hw : Measurable w) (hR : R.Countable) (hG : ∀ c, IsGδ (G c)) (hC : IsGδ C) (t : Side) :
    MeasurableSet {x : Q | ∀ p q : ℚ, (0 : ℝ) < p → NoM t (w x) p q → (∀ r ∈ Ioo (p : ℝ) q, tst (d x) (t.sign * r) ∈ C) →
      ∀ r ∈ Ioo (p : ℝ) q, Ok R G (d x) ((w x).cum t q) (t.sign * r)} := by
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
  have h := (MeasurableSet.const (α := Q) ((0 : ℝ) < p)).imp ((hw (meas_noM t p q)).imp ((hd (all_ray hC t p q)).imp (meas_ok hd hw hR hG t p q)))
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h
  simp only [mem_iInter, mem_ofPred_eq]

theorem meas_off (hd : Measurable d) (hw : Measurable w) (hR : R.Countable) (hG : ∀ c, IsGδ (G c)) (t : Side) :
    MeasurableSet {x : Q | ∀ p q : ℚ, (0 : ℝ) < p → NoM t (w x) p q → ∀ r ∈ Ioo (p : ℝ) q, Ok R G (d x) ((w x).cum t q) (t.sign * r)} := by
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp (meas_both hd hw hR hG (C := univ) isOpen_univ.isGδ t)
  exact ⟨fun h p q h0 hN => h p q h0 hN fun _ _ => trivial, fun h p q h0 hN _ => h p q h0 hN⟩

theorem meas_tst : Measurable fun x : Dat × ℝ => tst x.1 x.2 :=
  (CurveRepMeasurable.measurable_rep.comp measurable_fst.fst).prodMk ((CurveRepMeasurable.measurable_rep.comp measurable_fst.snd.fst).prodMk
    (N11_4Rgd.meas_fill.comp (measurable_fst.snd.snd.prodMk (N4_5ZE.continuous_realPt.measurable.comp measurable_snd))))

/-- **At the marks.** -/
theorem meas_at (hd : Measurable d) (hw : Measurable w) (hR : R.Countable) (hG : ∀ c, IsGδ (G c)) (t : Side) :
    MeasurableSet {x : Q | ∀ m ∈ (w x).atSide t, 0 < |m.1| → Ok R G (d x) ((w x).cum t |m.1|) m.1} := by
  have m1 : Measurable fun y : Q × (ℝ × ℝ) => |y.2.1| := measurable_snd.fst.abs
  refine measurableSet_forall_mem ((measurable_atSide t).comp hw) (P := {y : Q × (ℝ × ℝ) | 0 < |y.2.1| → Ok R G (d y.1) ((w y.1).cum t |y.2.1|) y.2.1}) ?_
  refine (measurableSet_lt measurable_const m1).imp ?_
  have e : {y : Q × (ℝ × ℝ) | Ok R G (d y.1) ((w y.1).cum t |y.2.1|) y.2.1} =
      ⋂ c ∈ R, {y | (w y.1).cum t |y.2.1| = c} ∪ {y | tst (d y.1) y.2.1 ∈ G c} := by
    ext y; simp only [mem_iInter, mem_union, mem_ofPred_eq]; rfl
  rw [e]
  exact MeasurableSet.biInter hR fun c _ => (measurableSet_eq_fun ((measurable_cum t).comp ((hw.comp measurable_fst).prodMk m1)) measurable_const).union
    ((meas_tst.comp ((hd.comp measurable_fst).prodMk measurable_snd.fst)) (hG c).measurableSet)

/-- A condition at each mark. -/
theorem meas_marks (hw : Measurable w) {P : Set (Q × ℝ)} (hP : MeasurableSet P) : MeasurableSet {x : Q | ∀ v ∈ (w x).marks, v ≠ 0 → (x, v) ∈ P} := by
  have h := fun t => measurableSet_forall_mem ((measurable_atSide t).comp hw) (P := {y : Q × (ℝ × ℝ) | y.2.1 ≠ 0 → (y.1, y.2.1) ∈ P})
    ((measurableSet_eq_fun measurable_snd.fst measurable_const).compl.imp ((measurable_fst.prodMk measurable_snd.fst) hP))
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp ((h .left).inter (h .right))
  constructor
  · rintro ⟨h1, h2⟩ v hv h0
    rcases N10_6.marks_cases hv with h3 | ⟨b, h3⟩ | ⟨b, h3⟩
    · exact absurd h3 h0
    · exact h1 _ h3 h0
    · exact h2 _ h3 h0
  · exact fun h => ⟨fun m hm => h _ (N10_6.mark_of_mem hm), fun m hm => h _ (N10_6.mark_of_mem hm)⟩

end

/-! ### The readings of the flank -/

theorem val_fin (u : Wall) : (range u.val).Finite := by
  refine (Set.toFinite (range fun T : Finset u.Idx => u.bottom + ∑ i ∈ T, u.diff i)).subset ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨Finset.univ.filter fun i => u.pos i ≤ r, by
    show u.bottom + ∑ i ∈ Finset.univ.filter (fun i => u.pos i ≤ r), u.diff i = u.val r
    rw [Finset.sum_filter]; rfl⟩

variable {A : Scheme} (Φ : Strand A)

/-- The values of the readings. -/
def rng : Set ℝ := range (rdg Φ)

theorem rng_ct : (rng Φ).Countable := by
  have h := val_fin Φ.u
  refine (((h.image fun c => -2 + c).union (h.image fun c => -2 + max 0 (-c))).union (finite_singleton (-2))).countable.mono ?_
  rintro _ ⟨q, rfl⟩
  unfold rdg
  split_ifs
  · exact Or.inl (Or.inl ⟨_, mem_range_self _, rfl⟩)
  · exact Or.inl (Or.inr ⟨_, mem_range_self _, rfl⟩)
  · exact Or.inr rfl

theorem rdg_gd (c : ℝ) : IsGδ {q : Sph | rdg Φ q ≠ c} := by
  unfold rdg
  by_cases hi : Φ.i = true
  · simp only [hi, ite_true]; exact N11_4Shk.gd_sph Φ.u fun r => -2 + r ≠ c
  · have e : {q : Sph | (if Φ.i then -2 + Φ.u.val ‖value q‖ else if q ∈ closure Φ.s.physicalRay then -2 + max 0 (-Φ.u.val ‖value q‖) else -2) ≠ c} =
        (closure Φ.s.physicalRay ∩ {q | -2 + max 0 (-Φ.u.val ‖value q‖) ≠ c}) ∪ ((closure Φ.s.physicalRay)ᶜ ∩ {_q | (-2 : ℝ) ≠ c}) := by
      ext q
      by_cases hq : q ∈ closure Φ.s.physicalRay <;> simp [hi, hq]
    rw [e]
    refine (isClosed_closure.isGδ.inter (N11_4Shk.gd_sph Φ.u fun r => -2 + max 0 (-r) ≠ c)).union (isClosed_closure.isOpen_compl.isGδ.inter ?_)
    by_cases h : (-2 : ℝ) ≠ c
    · exact (Set.ext fun _ => ⟨fun _ => h, fun _ => trivial⟩ : (univ : Set Sph) = _) ▸ isOpen_univ.isGδ
    · exact (Set.ext fun _ => ⟨fun h1 => h1.elim, fun h1 => h h1⟩ : (∅ : Set Sph) = _) ▸ isOpen_empty.isGδ

/-- The value of the word is the reading. -/
theorem rdg_ok {κ : ℝ} {q : Sph} : κ = rdg Φ q ↔ ∀ c ∈ rng Φ, κ = c ∨ rdg Φ q ≠ c :=
  ⟨fun h c _ => by by_cases h1 : κ = c; exacts [Or.inl h1, Or.inr fun e => h1 (h.trans e)], fun h => (h _ (mem_range_self q)).resolve_right fun h => h rfl⟩

end IGBlueprint.Lib.N11_4Sri
