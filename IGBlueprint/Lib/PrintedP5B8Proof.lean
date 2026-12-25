import IGBlueprint.Lib.PrintedP5B7
import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5B6b
import IGBlueprint.Lib.PrintedP5P8dCommon
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.PrintedP5StopsLib
import IGBlueprint.Lib.PrintedP5B7c
import IGBlueprint.Lib.PrintedP5B8Steps
import IGBlueprint.Lib.PrintedP5B8Var

/-!
# IG IV, Theorem 1.7, part B, from fixed sizes of line 1 to a stopping time

`nor_stopped_of_whole`: the law of every test off line 2 and line 1 up to the stopping time `T`, on the event `q ≤ T`,
from the law with a fixed size of line 1.

The time `T` lies in a dyadic cell. The law with the fixed sizes at the two ends of the cell gives the variances there,
which squeeze the variance at `T`. The record at a smaller size is read from the record at a larger one, the record
at a size below `T` from the stopped record, and the stopped record from the record at a size above `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

namespace PrintedP5B8Proof

open IGBlueprint.PrintedP5.PassStop (stopOf measurable_stopOf)

/-! ### Events of a record which is known almost everywhere -/

section Events

variable {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H'] {P : Measure Ω}
  {Z : Ω → H} {Z' : Ω → H'} {A : Set Ω}

/-- An event of `readSigma` is measurable, and almost everywhere an event of the record. -/
theorem of_readSigma (h : MeasurableSet[readSigma P Z] A) :
    MeasurableSet A ∧ ∃ S : Set H, MeasurableSet S ∧ ∀ᵐ x ∂P, (x ∈ A ↔ Z x ∈ S) := by
  unfold readSigma at h
  induction A, h using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨hm, B, ⟨S, hS, rfl⟩, hae⟩ := ht
    exact ⟨hm, S, hS, hae⟩
  | empty => exact ⟨MeasurableSet.empty, ∅, MeasurableSet.empty, ae_of_all _ fun _ => Iff.rfl⟩
  | compl t _ ih =>
    obtain ⟨hm, S, hS, hae⟩ := ih
    exact ⟨hm.compl, Sᶜ, hS.compl, hae.mono fun x hx => not_congr hx⟩
  | iUnion s _ ih =>
    choose hm S hS hae using ih
    refine ⟨MeasurableSet.iUnion hm, ⋃ n, S n, MeasurableSet.iUnion hS, ?_⟩
    filter_upwards [ae_all_iff.2 hae] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

theorem to_readSigma (hA : MeasurableSet A) {S : Set H} (hS : MeasurableSet S)
    (h : ∀ᵐ x ∂P, (x ∈ A ↔ Z x ∈ S)) : MeasurableSet[readSigma P Z] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨hA, Z ⁻¹' S, ⟨S, hS, rfl⟩, h⟩

theorem readSigma_le_ambient : readSigma P Z ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

/-- On an event on which one record is a function of another, events of the first are events of the second. -/
theorem move {Φ : H' → H} (hΦ : Measurable Φ) {W : Set Ω} (hW : MeasurableSet W) {S' : Set H'}
    (hS' : MeasurableSet S') (hW' : ∀ᵐ x ∂P, (x ∈ W ↔ Z' x ∈ S')) (h : ∀ᵐ x ∂P, x ∈ W → Z x = Φ (Z' x))
    (hA : MeasurableSet[readSigma P Z] A) : MeasurableSet[readSigma P Z'] (A ∩ W) := by
  obtain ⟨hm, S, hS, hae⟩ := of_readSigma hA
  refine to_readSigma (hm.inter hW) ((hS.preimage hΦ).inter hS') ?_
  filter_upwards [hae, hW', h] with x h1 h2 h3
  constructor
  · rintro ⟨hx, hw⟩
    exact ⟨show Φ (Z' x) ∈ S from h3 hw ▸ h1.1 hx, h2.1 hw⟩
  · rintro ⟨hx, hs⟩
    have hw := h2.2 hs
    exact ⟨h1.2 ((h3 hw).symm ▸ hx), hw⟩

end Events

/-! ### The reference size and the change of the height, read from a record -/

/-- The size `1 / (j + 1)`, as a rational number. -/
def unit (j : ℕ) : ℚ := 1 / (j + 1)

theorem cast_unit (j : ℕ) : (unit j : ℝ) = 1 / ((j : ℝ) + 1) := by
  unfold unit
  push_cast
  ring

/-- The index of the reference size for `s`, read from a record. -/
def idx (s : ℝ) (X : ℚ → Option Curve) : ℕ := sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ s ∧ (X (unit j)).isSome}

theorem isSome_past (a : OffRay) {s : ℝ} {q : ℚ} (h : (q : ℝ) ≤ s) : (offPast a s q).isSome ↔ Stops.Hit a q := by
  have e : offPast a s q = a.sample q := ite_eq_left h
  rw [e]
  by_cases hq : Stops.Hit a q
  · rw [Stops.sample_some hq]
    exact iff_of_true rfl hq
  · rw [Stops.sample_none hq]
    exact iff_of_false Bool.false_ne_true hq

theorem set_past (a : OffRay) {r s : ℝ} (h : r ≤ s) :
    {j : ℕ | 1 / ((j : ℝ) + 1) ≤ r ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1)} =
      {j : ℕ | 1 / ((j : ℝ) + 1) ≤ r ∧ (offPast a s (unit j)).isSome} := by
  ext j
  refine and_congr_right fun hj => ?_
  have h1 : (unit j : ℝ) ≤ s := (cast_unit j).trans_le (hj.trans h)
  rw [isSome_past a h1, Stops.Hit, cast_unit]

theorem refSize_past (a : OffRay) {r s : ℝ} (h : r ≤ s) :
    refSize a r = 1 / ((idx r (offPast a s) : ℝ) + 1) := by
  unfold refSize idx
  rw [set_past a h]

theorem measurable_idx (s : ℝ) : Measurable (idx s) := by
  have h0 : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_insert _ _)
  set S : ℕ → Set (ℚ → Option Curve) := fun j => {X | 1 / ((j : ℝ) + 1) ≤ s ∧ (X (unit j)).isSome} with hS
  have hp : ∀ j : ℕ, MeasurableSet (S j) := fun j => by
    refine (MeasurableSet.const _).inter ?_
    have e : {X : ℚ → Option Curve | (X (unit j)).isSome} = (fun X => X (unit j)) ⁻¹' {none}ᶜ := by
      ext X
      simp [Option.isSome_iff_ne_none]
    have h2 : MeasurableSet ((fun X : ℚ → Option Curve => X (unit j)) ⁻¹' {none}ᶜ) :=
      measurable_pi_apply _ h0.compl
    exact (congrArg MeasurableSet e).mpr h2
  refine measurable_to_countable' fun n => ?_
  have e : idx s ⁻¹' {n} =
      (S n ∩ ⋂ m : ℕ, ⋂ _ : m < n, (S m)ᶜ) ∪ ({_X | n = 0} ∩ ⋂ m : ℕ, (S m)ᶜ) := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff]
    have hi : idx s X = sInf {j | X ∈ S j} := rfl
    rw [hi]
    by_cases h : {j | X ∈ S j}.Nonempty
    · constructor
      · intro hn
        left
        rw [← hn]
        exact ⟨Nat.sInf_mem h, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · rintro (⟨h1, h2⟩ | ⟨-, h'⟩)
        · exact le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun hlt => h2 _ hlt (Nat.sInf_mem h))
        · obtain ⟨j, hj⟩ := h
          exact absurd hj (h' j)
    · rw [not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]
      constructor
      · intro hn
        exact Or.inr ⟨hn.symm, fun m hm => h ⟨m, hm⟩⟩
      · rintro (⟨h', -⟩ | ⟨hn, -⟩)
        · exact absurd ⟨n, h'⟩ h
        · exact hn.symm
  rw [e]
  exact ((hp n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hp m).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hp m).compl))

/-- The change of the height between the reference sizes for `r` and `s`, read from a record. -/
def delta (D : ℕ → ℕ → Curve → ℤ) (r s : ℝ) (X : ℚ → Option Curve) : ℤ :=
  if idx r X = idx s X then 0 else D (idx r X) (idx s X) ((X (unit (idx s X))).getD default)

theorem measurable_delta {D : ℕ → ℕ → Curve → ℤ} (hD : ∀ i j, Measurable (D i j)) (r s : ℝ) :
    Measurable (delta D r s) := by
  have h1 : Measurable fun z : (ℚ → Option Curve) × ℚ => z.1 z.2 :=
    measurable_from_prod_countable_left fun x => measurable_pi_apply x
  have h2 : Measurable fun X : ℚ → Option Curve => (X (unit (idx s X))).getD default :=
    (N46_2Fin.measurable_get default).comp (h1.comp (measurable_id.prodMk
      ((Measurable.of_discrete (f := unit)).comp (measurable_idx s))))
  have h3 : Measurable fun z : Curve × (ℕ × ℕ) => D z.2.1 z.2.2 z.1 :=
    measurable_from_prod_countable_left fun k => hD k.1 k.2
  exact Measurable.ite (measurableSet_eq_fun (measurable_idx r) (measurable_idx s)) measurable_const
    (h3.comp (h2.prodMk ((measurable_idx r).prodMk (measurable_idx s))))

/-- The heights at the two reference sizes differ by `delta`, when `D i j` is the change from size `1 / (j + 1)` to
size `1 / (i + 1)`. -/
theorem height_past {a : OffRay} (ha : Continuous a.u) {N : ℝ → ℤ} {D : ℕ → ℕ → Curve → ℤ}
    (hD : ∀ i j : ℕ, j ≤ i → Stops.Hit a (1 / ((j : ℝ) + 1)) →
      N (1 / ((i : ℝ) + 1)) = N (1 / ((j : ℝ) + 1)) + D i j (offStopped a (1 / ((j : ℝ) + 1))))
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    N (refSize a r) = N (refSize a s) + delta D r s (offPast a s) := by
  rw [refSize_past a hrs, refSize_past a le_rfl]
  unfold delta
  by_cases hij : idx r (offPast a s) = idx s (offPast a s)
  · rw [ite_eq_left hij, hij, add_zero]
  rw [ite_eq_right hij]
  have hsets : ∀ x : ℝ, x ≤ s → idx x (offPast a s) =
      sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ x ∧ Stops.Hit a (1 / ((j : ℝ) + 1))} := fun x hx => by
    unfold idx
    rw [← set_past a hx]
    rfl
  set Sr := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ r ∧ Stops.Hit a (1 / ((j : ℝ) + 1))} with hSr
  set Ss := {j : ℕ | 1 / ((j : ℝ) + 1) ≤ s ∧ Stops.Hit a (1 / ((j : ℝ) + 1))} with hSs
  have hsub : Sr ⊆ Ss := fun j hj => ⟨hj.1.trans hrs, hj.2⟩
  have hi : idx r (offPast a s) = sInf Sr := hsets r hrs
  have hj : idx s (offPast a s) = sInf Ss := hsets s le_rfl
  have hne : Ss.Nonempty := by
    by_contra h
    have h1 : Ss = ∅ := not_nonempty_iff_eq_empty.1 h
    have h2 : Sr = ∅ := subset_eq_empty hsub h1
    exact hij (by rw [hi, hj, h1, h2])
  have hjmem : sInf Ss ∈ Ss := Nat.sInf_mem hne
  have hner : Sr.Nonempty := by
    have hpos : (0 : ℝ) < 1 / (((sInf Ss : ℕ) : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hr hpos)
    refine ⟨k, (hk.trans_le (min_le_left _ _)).le, ?_⟩
    exact Stops.hit_below ha hjmem.2 ⟨by positivity, (hk.trans_le (min_le_right _ _)).le⟩
  have hle : sInf Ss ≤ sInf Sr := Nat.sInf_le (hsub (Nat.sInf_mem hner))
  rw [hi, hj]
  have hget : (offPast a s (unit (sInf Ss))).getD default = offStopped a (1 / (((sInf Ss : ℕ) : ℝ) + 1)) := by
    have h1 : (unit (sInf Ss) : ℝ) ≤ s := (cast_unit _).trans_le hjmem.1
    have e : offPast a s (unit (sInf Ss)) = a.sample (unit (sInf Ss)) := ite_eq_left h1
    have h2 : Stops.Hit a (unit (sInf Ss)) := by
      rw [cast_unit]
      exact hjmem.2
    rw [e, Stops.sample_some h2, cast_unit]
    rfl
  rw [hget]
  exact hD _ _ hle hjmem.2

theorem seen_add (b : Background) (n₁ n₂ d : ℤ) :
    seenHeights b (n₁ + d) n₂ = ((seenHeights b n₁ n₂).1 + d, (seenHeights b n₁ n₂).2) := by
  unfold seenHeights
  split_ifs
  · exact Prod.ext (by ring) rfl
  · rfl

/-! ### The stopped line read from the record above the time -/

/-- The line stopped at the time which the events of the two records describe, read from the record up to `u`. -/
def jointLine (B : ℝ → Set ((ℚ → Option Curve) × (ℚ → Option Curve))) (u : ℝ)
    (z : (ℚ → Option Curve) × (ℚ → Option Curve)) : Curve :=
  Stops.lineOf (fun t => Prod.mk z.1 ⁻¹' B t) u z.2

theorem measurable_jointLine {B : ℝ → Set ((ℚ → Option Curve) × (ℚ → Option Curve))}
    (hB : ∀ t, MeasurableSet (B t)) (u : ℝ) : Measurable (jointLine B u) := by
  have ht : Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) =>
      Stops.timeOf (fun t => Prod.mk z.1 ⁻¹' B t) u z.2 := by
    have h : Measurable (stopOf (fun _ z => z) fun t : ℝ =>
        {_z : (ℚ → Option Curve) × (ℚ → Option Curve) | u ≤ t} ∪
          (fun z => (z.1, Stops.keep t z.2)) ⁻¹' B t) :=
      measurable_stopOf (fun _ => measurable_id) fun t => (MeasurableSet.const _).union
        ((measurable_fst.prodMk ((Stops.measurable_keep t).comp measurable_snd)) (hB t))
    exact h
  have h1 : Measurable fun z : (ℚ → Option Curve) × ℚ => z.1 z.2 :=
    measurable_from_prod_countable_left fun x => measurable_pi_apply x
  have h2 : ∀ n : ℕ, Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) =>
      (z.2 (Stops.below n (Stops.timeOf (fun t => Prod.mk z.1 ⁻¹' B t) u z.2))).getD default := fun n =>
    (N46_2Fin.measurable_get default).comp
      (h1.comp (measurable_snd.prodMk ((Stops.measurable_below n).comp ht)))
  exact (StronglyMeasurable.limUnder fun n => (h2 n).stronglyMeasurable).measurable

/-- What is known at the stopping time: line 2, line 1 up to `T`, and the integers `J`. -/
@[instance_reducible] def stopSigma (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ)
    (J : Fld b.U → ℤ × ℤ) : MeasurableSpace (Fld b.U) :=
  readSigma b.law (stoppedRecord b F₁ F₂ T J)

end PrintedP5B8Proof

open PrintedP5B8Proof

/-- From fixed sizes of line 1 to the stopping time `T`. The law with a fixed size is the hypothesis `hw`. -/
theorem nor_stopped_of_whole {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    (hw : ∀ s : ℝ, 0 < s → ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      AEStronglyMeasurable[readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ s)]
          (fun f => greenCov (wholeDomain b F₁ F₂ s f) φ φ) b.law ∧
        NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ s)) univ (fun f => f φ)
          (fun f => greenCov (wholeDomain b F₁ F₂ s f) φ φ))
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (hq : 0 < q) : NorStopped b p F₁ F₂ T N₁ N₂ q := by
  have _ := h0
  have _ := hu₁
  have _ := hu₂
  have hB : PrintedP5.Bgd b p := hb.imp_left And.left
  have : IsProbabilityMeasure b.law := PrintedP5.Bgd.isProb hB hp ⟨hp.1, hk⟩
  have hD : Greenian b.U ∨ b.U = ⊤ := by
    rcases hb with hb | rfl
    · rcases hb.1.1 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · exact Or.inr rfl
  intro φ hφ
  set J := stoppedHeights b F₁ F₂ N₁ N₂ q with hJ
  obtain ⟨hTG, hcovG⟩ := b8_steps_measurable hF₁ hF₂ hTm hTr J
  refine ⟨hcovG φ, ?_⟩
  set Rs : ℝ → Fld b.U → (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ :=
    fun s => wholeRecord b F₁ F₂ N₁ N₂ s with hRs
  -- the changes of the height of line 1
  have hchange : ∀ i j : ℕ, ∃ D : Curve → ℤ, Measurable D ∧ (j ≤ i → ∀ᵐ f ∂b.law,
      Stops.Hit (F₁ f) (1 / ((j : ℝ) + 1)) → N₁ (1 / ((i : ℝ) + 1)) f =
        N₁ (1 / ((j : ℝ) + 1)) f + D (offStopped (F₁ f) (1 / ((j : ℝ) + 1)))) := by
    intro i j
    by_cases hij : j ≤ i
    · obtain ⟨D, hDm, h⟩ := hN.fst.change (1 / ((i : ℝ) + 1)) (1 / ((j : ℝ) + 1)) (by positivity)
        (Nat.one_div_le_one_div hij)
      exact ⟨D, hDm, fun _ => h⟩
    · exact ⟨0, measurable_const, fun h => absurd h hij⟩
  choose D hDm hDae using hchange
  have hDall : ∀ᵐ f ∂b.law, ∀ i j : ℕ, j ≤ i → Stops.Hit (F₁ f) (1 / ((j : ℝ) + 1)) →
      N₁ (1 / ((i : ℝ) + 1)) f = N₁ (1 / ((j : ℝ) + 1)) f + D i j (offStopped (F₁ f) (1 / ((j : ℝ) + 1))) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : j ≤ i
    · exact (hDae i j hij).mono fun f hf _ => hf
    · exact ae_of_all _ fun _ h => absurd h hij
  have hheight : ∀ᵐ f ∂b.law, Continuous (F₁ f).u ∧ ∀ r s : ℝ, 0 < r → r ≤ s →
      N₁ (refSize (F₁ f) r) f = N₁ (refSize (F₁ f) s) f + delta D r s (offPast (F₁ f) s) := by
    filter_upwards [hDall, hF₁.2] with f hf hf₁
    have ha := (Lib.N46_2Fin.arcy_of_cont hf₁.1).1
    exact ⟨ha, fun r s hr hrs => height_past ha (N := fun x => N₁ x f) hf hr hrs⟩
  -- the record at a smaller size is read from the record at a larger one
  have hmono : ∀ r s : ℝ, 0 < r → r ≤ s → readSigma b.law (Rs r) ≤ readSigma b.law (Rs s) := by
    intro r s hr hrs A hA
    have hΦ : Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ =>
        (z.1, Stops.keep r z.2.1, (z.2.2.1 + delta D r s z.2.1, z.2.2.2)) :=
      measurable_fst.prodMk (((Stops.measurable_keep r).comp measurable_snd.fst).prodMk
        ((measurable_snd.snd.fst.add ((measurable_delta hDm r s).comp measurable_snd.fst)).prodMk
          measurable_snd.snd.snd))
    have h := move (P := b.law) (Z := Rs r) (Z' := Rs s) (A := A) hΦ (W := univ) MeasurableSet.univ
      (S' := univ) MeasurableSet.univ (ae_of_all _ fun _ => Iff.rfl) (by
        filter_upwards [hheight] with f hf _
        refine Prod.ext rfl (Prod.ext (Stops.keep_past hrs).symm ?_)
        show seenHeights b (N₁ (refSize (F₁ f) r) f) (N₂ (refSize (F₂ f) 1) f) = _
        rw [hf.2 r s hr hrs, seen_add]
        rfl) hA
    rwa [inter_univ] at h
  -- the record at a size below the time is read from the stopped record
  have hlow : ∀ s : ℝ, q ≤ s → ∀ A, MeasurableSet[readSigma b.law (Rs s)] A →
      MeasurableSet[stopSigma b F₁ F₂ T J] (A ∩ {f | s ≤ T f}) := by
    intro s hqs A hA
    have hrec : Measurable fun w : ((ℚ → Option Curve) × Curve) × ℤ × ℤ => Stops.keep s (Stops.recOf w.1.2) :=
      (Stops.measurable_keep s).comp ((measurable_pi_iff.2 Stops.measurable_recOf).comp measurable_fst.snd)
    have hΦ : Measurable fun w : ((ℚ → Option Curve) × Curve) × ℤ × ℤ =>
        (w.1.1, Stops.keep s (Stops.recOf w.1.2),
          (w.2.1 - delta D q s (Stops.keep s (Stops.recOf w.1.2)), w.2.2)) :=
      measurable_fst.fst.prodMk (hrec.prodMk
        ((measurable_snd.fst.sub ((measurable_delta hDm q s).comp hrec)).prodMk measurable_snd.snd))
    refine move (P := b.law) (Z := Rs s) (Z' := stoppedRecord b F₁ F₂ T J) (A := A) hΦ
      (measurableSet_le measurable_const hTm)
      (S' := {w | s ≤ Stops.len w.1.2})
      (measurableSet_le measurable_const (Stops.measurable_len.comp measurable_fst.snd)) ?_ ?_ hA
    · filter_upwards [PrintedP5B8Steps.ae_eq_len hF₁ hTr] with f hf
      show s ≤ T f ↔ s ≤ Stops.len (stoppedLines b F₁ F₂ T f).2
      rw [← hf]
    · filter_upwards [hheight, hTr] with f hf ht hs
      have e : Stops.keep s (Stops.recOf (offStopped (F₁ f) (T f))) = offPast (F₁ f) s :=
        Stops.recTo_stopped hf.1 ht hs
      have e1 : Stops.keep s (Stops.recOf (stoppedRecord b F₁ F₂ T J f).1.2) = offPast (F₁ f) s := e
      refine Prod.ext rfl (Prod.ext e1.symm ?_)
      show seenHeights b (N₁ (refSize (F₁ f) s) f) (N₂ (refSize (F₂ f) 1) f) = _
      have h1 : N₁ (refSize (F₁ f) s) f = N₁ (refSize (F₁ f) q) f + -delta D q s (offPast (F₁ f) s) := by
        rw [hf.2 q s hq hqs]
        ring
      rw [h1, seen_add, e1]
      rfl
  -- the stopped record is read from the record at a size above the time
  have hTime : ∀ t : ℝ, ∃ S : Set ((ℚ → Option Curve) × (ℚ → Option Curve)), MeasurableSet S ∧
      ∀ᵐ f ∂b.law, (T f ≤ t ↔ ((F₂ f).sample, offPast (F₁ f) t) ∈ S) := by
    intro t
    obtain ⟨B', ⟨S, hS, rfl⟩, h⟩ := hT.2 t
    exact ⟨S, hS, h⟩
  choose B hBm hBae using hTime
  have hup : ∀ u : ℝ, q ≤ u → ∀ A, MeasurableSet[stopSigma b F₁ F₂ T J] A →
      MeasurableSet[readSigma b.law (Rs u)] (A ∩ {f | q ≤ T f ∧ T f ≤ u}) := by
    intro u hqu A hA
    have hline : Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ =>
        jointLine B u (z.1, z.2.1) :=
      (measurable_jointLine hBm u).comp (measurable_fst.prodMk measurable_snd.fst)
    have hΦ : Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ =>
        ((z.1, jointLine B u (z.1, z.2.1)), (z.2.2.1 + delta D q u z.2.1, z.2.2.2)) :=
      (measurable_fst.prodMk hline).prodMk
        ((measurable_snd.snd.fst.add ((measurable_delta hDm q u).comp measurable_snd.fst)).prodMk
          measurable_snd.snd.snd)
    set S' : Set ((ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ) :=
      (fun z => (z.1, z.2.1)) ⁻¹' B u ∩
        (⋃ r : ℚ, ⋃ _ : (r : ℝ) < q, (fun z => (z.1, Stops.keep r z.2.1)) ⁻¹' B r)ᶜ with hS'
    have hS'm : MeasurableSet S' := by
      refine MeasurableSet.inter ((measurable_fst.prodMk measurable_snd.fst) (hBm u))
        (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_).compl
      exact (measurable_fst.prodMk ((Stops.measurable_keep r).comp measurable_snd.fst)) (hBm r)
    refine move (P := b.law) (Z := stoppedRecord b F₁ F₂ T J) (Z' := Rs u) (A := A) hΦ
      ((measurableSet_le measurable_const hTm).inter (measurableSet_le hTm measurable_const))
      (S' := S') hS'm ?_ ?_ hA
    · filter_upwards [hBae u, ae_all_iff.2 fun r : ℚ => hBae r] with f hu hr
      have hmem : Rs u f ∈ S' ↔ ((F₂ f).sample, offPast (F₁ f) u) ∈ B u ∧
          ¬ ∃ r : ℚ, (r : ℝ) < q ∧ ((F₂ f).sample, Stops.keep r (offPast (F₁ f) u)) ∈ B r := by
        simp only [hS', mem_inter_iff, mem_compl_iff, mem_iUnion, mem_preimage, exists_prop]
        rfl
      have hk : ∀ r : ℚ, (r : ℝ) < q → (((F₂ f).sample, Stops.keep r (offPast (F₁ f) u)) ∈ B r ↔ T f ≤ r) := by
        intro r hrq
        rw [Stops.keep_past (hrq.le.trans hqu), hr r]
      show q ≤ T f ∧ T f ≤ u ↔ Rs u f ∈ S'
      rw [hmem, ← hu, and_comm]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro h ⟨r, hrq, hrB⟩
        exact absurd (((hk r hrq).1 hrB).trans_lt hrq) (not_lt.2 h)
      · intro h
        by_contra hlt
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn (not_le.1 hlt)
        exact h ⟨r, h2, (hk r h2).2 h1.le⟩
    · filter_upwards [hheight, hTr, ae_all_iff.2 fun r : ℚ => hBae r] with f hf ht hr hW
      obtain ⟨hqT, hTu⟩ := hW
      have hTells : Stops.Tells (fun t => Prod.mk (F₂ f).sample ⁻¹' B t) (F₁ f) (T f) := fun r => hr r
      have e : jointLine B u ((F₂ f).sample, offPast (F₁ f) u) = offStopped (F₁ f) (T f) :=
        Stops.lineOf_past hf.1 ht (hq.trans_le hqT) hTells hTu
      have e1 : jointLine B u ((Rs u f).1, (Rs u f).2.1) = offStopped (F₁ f) (T f) := e
      refine Prod.ext (Prod.ext rfl e1.symm) ?_
      show seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f) = _
      rw [hf.2 q u hq hqu, seen_add]
      rfl
  -- the variances
  set V : ℝ → Fld b.U → ℝ := fun s f => greenCov (wholeDomain b F₁ F₂ s f) φ φ with hV
  set Vst : Fld b.U → ℝ := fun f => greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ with hVst
  have hVG : AEStronglyMeasurable[stopSigma b F₁ F₂ T J] Vst b.law := hcovG φ
  set Vm := hVG.mk Vst with hVm
  have hVmm : Measurable[stopSigma b F₁ F₂ T J] Vm := hVG.stronglyMeasurable_mk.measurable
  have hVme : Vst =ᵐ[b.law] Vm := hVG.ae_eq_mk
  have hfix : ∀ s : ℝ, 0 < s → ∃ W : Fld b.U → ℝ, Measurable[readSigma b.law (Rs s)] W ∧ V s =ᵐ[b.law] W ∧
      NorZ b.law (readSigma b.law (Rs s)) univ (fun f => f φ) (V s) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hw s hs φ hφ
    exact ⟨h1.mk _, h1.stronglyMeasurable_mk.measurable, h1.ae_eq_mk, h2⟩
  choose Wv hWm hWe hWn using hfix
  set a : ℕ → ℕ → ℝ := fun n k => max q (((k : ℝ) - 1) / 2 ^ n) with ha
  have haq : ∀ n k, q ≤ a n k := fun n k => le_max_left _ _
  have hapos : ∀ n k, 0 < a n k := fun n k => hq.trans_le (haq n k)
  have hasucc : ∀ n k, a n (k + 1) = max q ((k : ℝ) / 2 ^ n) := fun n k => by
    simp only [ha, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hamono : ∀ n k, a n k ≤ a n (k + 1) := fun n k => by
    rw [hasucc]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- the value of the variance at the stopping time
  have hmain : ∀ᵐ f ∂b.law, (∀ s, 0 ≤ V s f) ∧ Antitone (fun s => V s f) ∧ ContinuousOn (fun s => V s f) (Ioi 0) ∧
      (q ≤ T f → Vm f = V (T f) f) := by
    filter_upwards [b8_variance_limit hD hF₁ hF₂ φ, hVme, hTr] with f hf hm ht
    refine ⟨fun s => (hf.1 s).1, hf.2.1, hf.2.2.1, fun hqT => ?_⟩
    have h := hf.2.2.2.2 (T f) (hq.trans_le hqT) ht
    rw [← hm]
    show greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ = greenCov (wholeDomain b F₁ F₂ (T f) f) φ φ
    rw [h]
    rfl
  have hWall : ∀ᵐ f ∂b.law, V q f = Wv q hq f ∧ ∀ n k, V (a n k) f = Wv (a n k) (hapos n k) f := by
    filter_upwards [hWe q hq, ae_all_iff.2 fun n => ae_all_iff.2 fun k => hWe (a n k) (hapos n k)] with f h1 h2
    exact ⟨h1, h2⟩
  -- one bound for the variance at the size `q`
  have hbound : ∀ m : ℕ, MeasurableSet[stopSigma b F₁ F₂ T J] ({f | Wv q hq f ≤ m} ∩ {f | q ≤ T f}) ∧
      NorZ b.law (stopSigma b F₁ F₂ T J) ({f | q ≤ T f ∧ T f ≤ 1} ∩ {f | Wv q hq f ≤ m}) (fun f => f φ) Vm := by
    intro m
    set C : Set (Fld b.U) := {f | Wv q hq f ≤ m} with hC
    set E : Set (Fld b.U) := {f | q ≤ T f ∧ T f ≤ 1} ∩ C with hE
    set Bc : ℕ → ℕ → Set (Fld b.U) := fun n k => E ∩ {f | ⌈T f * 2 ^ n⌉ = (k : ℤ)} with hBc
    have hCq : MeasurableSet[readSigma b.law (Rs q)] C := hWm q hq (measurableSet_Iic (a := (m : ℝ)))
    have hCG : MeasurableSet[stopSigma b F₁ F₂ T J] (C ∩ {f | q ≤ T f}) := hlow q le_rfl C hCq
    have hEG : MeasurableSet[stopSigma b F₁ F₂ T J] E := by
      have e : E = (C ∩ {f | q ≤ T f}) ∩ {f | T f ≤ 1} := by
        ext f
        simp only [hE, mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [e]
      exact hCG.inter (hTG (measurableSet_Iic (a := (1 : ℝ))))
    have hBG : ∀ n k, MeasurableSet[stopSigma b F₁ F₂ T J] (Bc n k) := fun n k =>
      hEG.inter (hTG ((Int.measurable_ceil.comp (measurable_id.mul_const ((2 : ℝ) ^ n)))
        (measurableSet_singleton (k : ℤ))))
    have hcell : ∀ n k, ∀ f ∈ Bc n k, a n k ≤ T f ∧ T f ≤ a n (k + 1) := by
      intro n k f hf
      obtain ⟨⟨⟨hqT, -⟩, -⟩, hc⟩ := hf
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      rw [mem_ofPred_eq, Int.ceil_eq_iff] at hc
      push_cast at hc
      refine ⟨max_le hqT ?_, ?_⟩
      · rw [div_le_iff₀ h2]
        exact hc.1.le
      · rw [hasucc]
        refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ h2]
        exact hc.2
    have hunion : ∀ n, E = ⋃ k ∈ Finset.range (2 ^ n + 1), Bc n k := by
      intro n
      ext f
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · intro hf
        have h2 : (0 : ℝ) < 2 ^ n := by positivity
        have h0' : (0 : ℤ) ≤ ⌈T f * 2 ^ n⌉ := Int.ceil_nonneg (mul_nonneg (hq.le.trans hf.1.1) h2.le)
        have h1' : ⌈T f * 2 ^ n⌉ ≤ ((2 ^ n : ℕ) : ℤ) := by
          rw [Int.ceil_le]
          push_cast
          exact mul_le_of_le_one_left h2.le hf.1.2
        refine ⟨⌈T f * 2 ^ n⌉.toNat, ?_, hf, ?_⟩
        · exact Nat.lt_succ_of_le (Int.toNat_le.2 h1')
        · exact (Int.toNat_of_nonneg h0').symm
      · rintro ⟨k, -, hk⟩
        exact hk.1
    have hdisj : ∀ n k k', k ≠ k' → Disjoint (Bc n k) (Bc n k') := by
      intro n k k' hkk
      refine Set.disjoint_left.2 fun f hf hf' => hkk ?_
      have h1 : ⌈T f * 2 ^ n⌉ = (k : ℤ) := hf.2
      have h2 : ⌈T f * 2 ^ n⌉ = (k' : ℤ) := hf'.2
      exact_mod_cast h1.symm.trans h2
    have hnor : ∀ s : ℝ, ∀ hs : 0 < s, NorZ b.law (readSigma b.law (Rs s)) C (fun f => f φ) (Wv s hs) := by
      intro s hs
      obtain ⟨c, hc, h⟩ := hWn s hs
      refine ⟨c, hc, fun t => ?_⟩
      filter_upwards [h t, hWe s hs] with f hf he _
      rw [← he]
      exact hf (mem_univ _)
    have hY : AEMeasurable (fun f : Fld b.U => f φ) b.law :=
      ((measurable_pi_apply φ).comp
        (comap_measurable fun (h : Fld b.U) (ψ : Test b.U) => h ψ)).aemeasurable
    have hbds : ∀ n k, ∀ᵐ f ∂b.law, f ∈ C → 0 ≤ Wv (a n (k + 1)) (hapos n (k + 1)) f ∧
        Wv (a n (k + 1)) (hapos n (k + 1)) f ≤ Wv (a n k) (hapos n k) f ∧ Wv (a n k) (hapos n k) f ≤ m := by
      intro n k
      filter_upwards [hmain, hWall] with f hf he hfC
      rw [← he.2, ← he.2]
      refine ⟨hf.1 _, hf.2.1 (hamono n k), (hf.2.1 (haq n k)).trans ?_⟩
      show V q f ≤ m
      rw [he.1]
      exact hfC
    have hsqueeze : ∀ n k, ∀ᵐ f ∂b.law, f ∈ Bc n k →
        Wv (a n (k + 1)) (hapos n (k + 1)) f ≤ Vm f ∧ Vm f ≤ Wv (a n k) (hapos n k) f := by
      intro n k
      filter_upwards [hmain, hWall] with f hf he hfB
      have hc := hcell n k f hfB
      rw [← he.2, ← he.2, hf.2.2.2 ((haq n k).trans hc.1)]
      exact ⟨hf.2.1 hc.2, hf.2.1 hc.1⟩
    have htel : ∀ n f, ∑ k ∈ Finset.range (2 ^ n + 1), (V (a n k) f - V (a n (k + 1)) f) =
        V (a n 0) f - V (a n (2 ^ n + 1)) f := fun n f =>
      Finset.sum_range_sub' (fun k => V (a n k) f) _
    have ha0 : ∀ n, a n 0 = q := fun n => by
      refine max_eq_left (le_trans ?_ hq.le)
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    have hsq : ∀ᵐ f ∂b.law, f ∈ C → ∀ (n : ℕ) (ε : ℝ),
        (∀ k ∈ Finset.range (2 ^ n + 1), V (a n k) f - V (a n (k + 1)) f ≤ ε) → 0 ≤ ε →
        ∑ k ∈ Finset.range (2 ^ n + 1),
          (Wv (a n k) (hapos n k) f - Wv (a n (k + 1)) (hapos n (k + 1)) f) ^ 2 ≤ ε * m := by
      filter_upwards [hmain, hWall] with f hf he hfC n ε hε hε0
      have e : ∀ k, Wv (a n k) (hapos n k) f - Wv (a n (k + 1)) (hapos n (k + 1)) f =
          V (a n k) f - V (a n (k + 1)) f := fun k => by rw [he.2, he.2]
      simp only [e]
      have hd : ∀ k, 0 ≤ V (a n k) f - V (a n (k + 1)) f := fun k => sub_nonneg.2 (hf.2.1 (hamono n k))
      have hsum : ∑ k ∈ Finset.range (2 ^ n + 1), (V (a n k) f - V (a n (k + 1)) f) ≤ m := by
        rw [htel, ha0]
        have h1 : V q f ≤ m := by
          rw [he.1]
          exact hfC
        exact (sub_le_self _ (hf.1 _)).trans h1
      calc ∑ k ∈ Finset.range (2 ^ n + 1), (V (a n k) f - V (a n (k + 1)) f) ^ 2
          ≤ ∑ k ∈ Finset.range (2 ^ n + 1), ε * (V (a n k) f - V (a n (k + 1)) f) :=
            Finset.sum_le_sum fun k hk => by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hε k hk) (hd k)
        _ = ε * ∑ k ∈ Finset.range (2 ^ n + 1), (V (a n k) f - V (a n (k + 1)) f) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ε * m := mul_le_mul_of_nonneg_left hsum hε0
    have hsqm : ∀ n, ∀ᵐ f ∂b.law, f ∈ C → ∑ k ∈ Finset.range (2 ^ n + 1),
        (Wv (a n k) (hapos n k) f - Wv (a n (k + 1)) (hapos n (k + 1)) f) ^ 2 ≤ (m : ℝ) ^ 2 := by
      intro n
      filter_upwards [hsq, hmain, hWall] with f hf hg he hfC
      rw [sq (m : ℝ)]
      refine hf hfC n m (fun k _ => ?_) (Nat.cast_nonneg _)
      have h1 : V (a n k) f ≤ m := (hg.2.1 (haq n k)).trans (by
        show V q f ≤ m
        rw [he.1]
        exact hfC)
      exact (sub_le_self _ (hg.1 _)).trans h1
    have hlim : ∀ᵐ f ∂b.law, f ∈ C → Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n + 1),
        (Wv (a n k) (hapos n k) f - Wv (a n (k + 1)) (hapos n (k + 1)) f) ^ 2) atTop (𝓝 0) := by
      filter_upwards [hsq, hmain] with f hf hg hfC
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      have hsub : Icc q (max q 1) ⊆ Ioi (0 : ℝ) := fun x hx => hq.trans_le hx.1
      have huc : UniformContinuousOn (fun s => V s f) (Icc q (max q 1)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hg.2.2.1.mono hsub)
      obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (m + 1)) (div_pos hε hm1)
      obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hd (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨n₀, fun n hn => ?_⟩
      have hmesh : (1 : ℝ) / 2 ^ n < d := by
        rw [← one_div_pow]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hn₀
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hstep : ∀ k ∈ Finset.range (2 ^ n + 1), V (a n k) f - V (a n (k + 1)) f ≤ ε / (m + 1) := by
        intro k hk
        have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        have hmem1 : a n (k + 1) ∈ Icc q (max q 1) := by
          refine ⟨haq _ _, ?_⟩
          rw [hasucc]
          exact max_le_max le_rfl ((div_le_one h2).2 hk')
        have hmem0 : a n k ∈ Icc q (max q 1) := ⟨haq _ _, (hamono n k).trans hmem1.2⟩
        have hdist : dist (a n k) (a n (k + 1)) < d := by
          rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hamono n k))]
          refine lt_of_le_of_lt ?_ hmesh
          rw [hasucc]
          have h3 : (k : ℝ) / 2 ^ n = ((k : ℝ) - 1) / 2 ^ n + 1 / 2 ^ n := by ring
          have h4 : max q ((k : ℝ) / 2 ^ n) ≤ a n k + 1 / 2 ^ n := by
            refine max_le ?_ ?_
            · exact (haq n k).trans (le_add_of_nonneg_right (by positivity))
            · rw [h3]
              exact add_le_add (le_max_right _ _) le_rfl
          linarith
        have h5 := huc (a n k) hmem0 (a n (k + 1)) hmem1 hdist
        rw [Real.dist_eq] at h5
        exact (le_abs_self _).trans h5.le
      have h6 := hf hfC n _ hstep (div_pos hε hm1).le
      have h7 : ε / (m + 1) * m < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm1]
        exact mul_lt_mul_of_pos_left (lt_add_one _) hε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      exact h6.trans_lt h7
    refine ⟨hCG, ?_⟩
    refine meshNorZ (stopSigma b F₁ F₂ T J) b.law (fun n => 2 ^ n + 1) (fun n k => readSigma b.law (Rs (a n k)))
      (fun n k => readSigma b.law (Rs (a n (k + 1)))) E C Bc (fun f => f φ) Vm (fun _ _ f => f φ)
      (fun n k => Wv (a n k) (hapos n k)) (fun n k => Wv (a n (k + 1)) (hapos n (k + 1))) m
      readSigma_le_ambient (fun n k => hmono _ _ (hapos n k) (hamono n k)) (fun _ _ => readSigma_le_ambient)
      hEG (fun n k => hmono _ _ hq (haq n k) _ hCq) hBG hunion hdisj (fun _ _ _ hf => hf.1.2) ?_ ?_ hY
      (fun _ _ => hY) (fun _ _ => ⟨0, measurable_const, ae_of_all _ fun _ _ => (add_zero _).symm⟩)
      (fun n k => hnor _ (hapos n k)) (fun n k => hnor _ (hapos n (k + 1))) hVmm (fun n k => hWm _ (hapos n k))
      (fun n k => hWm _ (hapos n (k + 1))) hbds hsqueeze hsqm hlim
    · intro n k S hS
      have h := hup (a n (k + 1)) (haq n (k + 1)) _ (hS.inter (hBG n k))
      have e : S ∩ Bc n k ∩ {f | q ≤ T f ∧ T f ≤ a n (k + 1)} = S ∩ Bc n k :=
        inter_eq_left.2 fun f hf => ⟨hf.2.1.1.1, (hcell n k f hf.2).2⟩
      rwa [e] at h
    · intro n k S hS
      have h := (hlow (a n k) (haq n k) S hS).inter (hBG n k)
      have e : S ∩ {f | a n k ≤ T f} ∩ Bc n k = S ∩ Bc n k := by
        ext f
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, (hcell n k f h2).1⟩, h2⟩
      rwa [e] at h
  -- glue the bounds
  set M : ℕ → Set (Fld b.U) := fun m => {f | q ≤ T f}ᶜ ∪ ({f | Wv q hq f ≤ m} ∩ {f | q ≤ T f}) with hM
  have hqTG : MeasurableSet[stopSigma b F₁ F₂ T J] {f | q ≤ T f} := hTG (measurableSet_Ici (a := q))
  have hMG : ∀ m, MeasurableSet[stopSigma b F₁ F₂ T J] (M m) := fun m => hqTG.compl.union (hbound m).1
  have hMex : ∀ f, ∃ m, f ∈ M m := fun f => by
    by_cases h : q ≤ T f
    · exact ⟨⌈Wv q hq f⌉₊, Or.inr ⟨Nat.le_ceil (Wv q hq f), h⟩⟩
    · exact ⟨0, Or.inl h⟩
  choose c hcm hc using fun m => (hbound m).2
  refine ⟨fun f => c (Nat.find (hMex f)) f, ?_, fun t => ?_⟩
  · intro U hU
    have e : (fun f => c (Nat.find (hMex f)) f) ⁻¹' U =
        ⋃ m, (M m ∩ ⋂ k, ⋂ _ : k < m, (M k)ᶜ) ∩ c m ⁻¹' U := by
      ext f
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff]
      constructor
      · intro h
        exact ⟨Nat.find (hMex f), ⟨Nat.find_spec (hMex f), fun k hk => Nat.find_min (hMex f) hk⟩, h⟩
      · rintro ⟨m, ⟨h1, h2⟩, h3⟩
        have hm : Nat.find (hMex f) = m := le_antisymm (Nat.find_min' (hMex f) h1)
          (le_of_not_gt fun hlt => h2 _ hlt (Nat.find_spec (hMex f)))
        rwa [hm]
    rw [e]
    exact MeasurableSet.iUnion fun m => ((hMG m).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hMG k).compl)).inter (hcm m hU)
  have hT1 : ∀ᵐ f ∂b.law, T f ≤ 1 := by
    filter_upwards [hTr] with f hf
    exact Stops.hit_le_one hf
  filter_upwards [ae_all_iff.2 fun m => hc m t, hT1, hVme] with f hf h1 hm hfq
  have hmem := Nat.find_spec (hMex f)
  have hC : Wv q hq f ≤ (Nat.find (hMex f) : ℝ) := by
    rcases hmem with h | h
    · exact absurd hfq h
    · exact h.1
  have h2 := hf (Nat.find (hMex f)) ⟨⟨hfq, h1⟩, hC⟩
  rw [← hm] at h2
  exact h2

end IGBlueprint.PrintedP5
