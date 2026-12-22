import IGBlueprint.Lib.N10_7FinSci
import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N9_3Fin

/-!
# Node 10.7: the plan of a comparison

`outF`: the outer chart of a pass as a Borel function of what was seen before the pass. `plan`: the stops and
the scales, as functions of the past of each piece. `fam_of`: both passes with these charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk bk_congr arcH measurable_arcH)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange cht_congr dnMap
  measurable_dnMap Two)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont wallChart wallChart_spec)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### Options -/

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem measurableSet_none : MeasurableSet ({none} : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)

theorem measurableSet_some {A : Set α} (hA : MeasurableSet A) : MeasurableSet (some '' A) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)

theorem embed_some : MeasurableEmbedding (some : α → Option α) where
  injective := Option.some_injective α
  measurable := by
    refine measurable_generateFrom fun S hS => ?_
    rcases hS with rfl | ⟨A, hA, rfl⟩
    · rw [show some ⁻¹' ({none} : Set (Option α)) = ∅ from
        eq_empty_of_forall_notMem fun a ha => Option.some_ne_none a ha]
      exact MeasurableSet.empty
    · rwa [preimage_image_eq _ (Option.some_injective α)]
  measurableSet_image' := fun _ hA => measurableSet_some hA

theorem embed_none : MeasurableEmbedding (fun _ : Unit => (none : Option α)) where
  injective := fun _ _ _ => rfl
  measurable := measurable_const
  measurableSet_image' := fun A _ => by
    rcases A.eq_empty_or_nonempty with rfl | h
    · rw [image_empty]; exact MeasurableSet.empty
    · rw [h.image_const]; exact measurableSet_none

theorem measurable_elim {f : α → β} (hf : Measurable f) (b : β) :
    Measurable fun o : Option α => o.elim b f := by
  intro S hS
  have e : (fun o : Option α => o.elim b f) ⁻¹' S =
      (if b ∈ S then {none} else ∅) ∪ some '' (f ⁻¹' S) := by
    ext o
    cases o with
    | none =>
      by_cases h : b ∈ S <;> simp [h]
    | some a => by_cases h : b ∈ S <;> simp [h]
  rw [e]
  refine MeasurableSet.union ?_ (measurableSet_some (hf hS))
  split_ifs
  · exact measurableSet_none
  · exact MeasurableSet.empty

/-- A conditional law with an embedded observation. -/
theorem given_embed {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → α} {G : Ω → Y}
    {K : β → Measure Y} {g : α → β} (hg : MeasurableEmbedding g) (h : Given P F G (K ∘ g)) :
    Given P (g ∘ F) G K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : P.map (g ∘ F) = (P.map F).map g :=
    (AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable h1).symm
  refine ⟨hg.measurable.comp_aemeasurable h1, h2, ?_, ?_, fun A B hA hB => h5 _ B (hg.measurable hA) hB⟩
  · rw [e, hg.aemeasurable_map_iff]; exact h3
  · rw [e, hg.ae_map_iff]; exact h4

theorem fresh_embed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {prior : Ω → α} {F : Ω → Pass}
    (h : Pass.fresh P k prior F) {g : α → β} (hg : MeasurableEmbedding g) :
    Pass.fresh P k (g ∘ prior) F := by
  refine ⟨fun n => ?_, ?_⟩
  · exact given_embed (g := Prod.map g id) (F := fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (K := fun z : β × (ℕ → Curve × Word × Bool × SphereMap) × Word => z.2.2.field k)
      (hg.prodMap .id) (h.1 n)
  exact given_embed (g := Prod.map g id) (F := fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))
    (K := fun z : β × (ℕ → Curve × Word × Bool × SphereMap) × Side × Wall =>
      (passWord k z.2.2.1 z.2.2.2).field k) (hg.prodMap .id) h.2
end

theorem given_zero {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (F : Ω → X)
    (G : Ω → Y) (K : X → Measure Y) : Given (0 : Measure Ω) F G K := by
  refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, ?_, ?_, fun A B _ _ => ?_⟩
  · rw [Measure.map_zero]; exact aemeasurable_zero_measure
  · rw [Measure.map_zero]; exact ae_zero.symm ▸ Filter.eventually_bot
  · simp

/-! ### Outer charts of what was seen before -/

abbrev Rc := Curve × Word × Bool × SphereMap

/-- The outer chart of a pass, from what was seen before it. -/
def outF (s : Side) (f : BankMap) (o : Option (ℕ → Rc)) : BankMap := o.elim f fun H => dnMap s f (arcH H)

theorem measurable_outF (s : Side) (f : BankMap) : Measurable (outF s f) :=
  measurable_elim ((measurable_dnMap s f).comp measurable_arcH) f

/-- What was seen before a pass. -/
def prr (r : SideRun) (b : Bool) (h : HField) : Option (ℕ → Rc) := (r.pre (b, 0) h).1

/-- The chart of the side disk, turned. -/
def f0 (r : SideRun) (e : End) : BankMap := bk (e.turn ∘ r.disk.chart)

theorem fill_f0 {r : SideRun} (hM : Side1 r.s.opp r.M r.disk) (e : End) :
    EqOn (fillChart (f0 r e)) (e.turn ∘ r.disk.chart) (closure half) :=
  fill_bk ((turn_cht e).comp hM.emb.cht).cont

/-- **The outer chart is a function of what was seen before.** -/
theorem outF_eq {r : SideRun} {h : HField} {g : SphereMap} {f : BankMap} (hg : Cht g)
    (hf : EqOn (fillChart f) g (closure half)) (hup : Side1 r.s (r.up h).arc (r.up h).retained) (b : Bool) :
    EqOn (fillChart (outF r.s f (prr r b h)))
      (if b then g ∘ (r.up h).retained.chart ∘ exchange else g) (closure half) := by
  cases b
  · exact hf
  · show EqOn (fillChart (dnMap r.s f (r.up h).arc)) (g ∘ (r.up h).retained.chart ∘ exchange) _
    have h3 := side1_incident hup.walk hup.simple hup.fin
    have h5 : EqOn (fillChart (wallChart r.s.opp (r.up h).arc)) (r.up h).retained.chart (closure half) :=
      wallChart_spec h3.1
    have h6 := hup.emb
    have h7 : EqOn (fillChart f ∘ fillChart (wallChart r.s.opp (r.up h).arc) ∘ exchange)
        (g ∘ (r.up h).retained.chart ∘ exchange) (closure half) := by
      intro q hq
      have h8 := N17_2Raw.mapsTo_exchange hq
      show fillChart f (fillChart _ (exchange q)) = g ((r.up h).retained.chart (exchange q))
      rw [h5 h8]
      exact hf (h6.maps h8)
    have h8 : ContinuousOn (g ∘ (r.up h).retained.chart ∘ exchange) (closure half) :=
      ((hg.comp h6.cht).comp cht_exchange).cont
    exact (fill_bk (h8.congr h7)).trans h7

theorem outF_out {r : SideRun} {e : End} {h : HField} (H : RunOK r e h) (b : Bool) :
    EqOn (fillChart (outF r.s (f0 r e) (prr r b h))) (outc r e h b) (closure half) := by
  have := outF_eq ((turn_cht e).comp H.mid.emb.cht) (fill_f0 H.mid e) H.up_end b
  cases b <;> exact this

theorem outF_frame {r : SideRun} {e : End} {h : HField} (H : RunOK r e h) (b : Bool) :
    EqOn (fillChart (outF r.s (bk r.disk.chart) (prr r b h))) (r.frame h (b, 0)) (closure half) := by
  have := outF_eq H.mid.emb.cht (fill_bk H.mid.emb.cont) H.up_end b
  cases b <;> exact this

/-! ### The plan -/

/-- The stop that never stops. -/
def triv : PrefixStop := ⟨∅, id⟩

theorem triv_valid : triv.Valid := ⟨MeasurableSet.empty, measurable_id, fun _ h => absurd h (notMem_empty _)⟩

/-- A scale beyond all marks. -/
def fb (w : Word) : ℝ := Classical.epsilon fun b => 0 < b ∧ ∀ x ∈ w.marks, |x| ≤ b

theorem fb_spec (w : Word) : 0 < fb w ∧ ∀ x ∈ w.marks, |x| ≤ fb w := by
  refine Classical.epsilon_spec (p := fun b : ℝ => 0 < b ∧ ∀ x ∈ w.marks, |x| ≤ b) ?_
  have hf : ∀ σ, ∃ B : ℝ, ∀ x ∈ w.sites σ, |x| ≤ B := fun σ => by
    obtain ⟨B, hB⟩ := ((sites_finite w σ).image fun x => |x|).bddAbove
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  obtain ⟨B₁, h1⟩ := hf .left
  obtain ⟨B₂, h2⟩ := hf .right
  refine ⟨max 1 (max B₁ B₂), by positivity, marks_le (by positivity) fun σ x hx => ?_⟩
  cases σ
  · exact (h1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

abbrev Pr := Option (ℕ → Rc) × (ℕ → Rc)

/-- The chart of a piece, from its past. -/
def pch (s : Side) (f : BankMap) (n : ℕ) (z : Pr) : SphereMap := fillChart (outF s f z.1) ∘ (z.2 n).2.2.2

/-- The parameters of a plan. -/
structure Par where
  on : Prop
  e : End
  s : Side
  f : BankMap
  R : ℝ
  ε : ℝ
  rr : ℕ → ℝ
  j : ℕ

namespace Par

variable (q : Par)

/-- The side of the bank of a leg. -/
def sd (i : Leg) : Side := if i.1 then q.s.opp else q.s

/-- A cut is planned. -/
def go (i : Leg) (z : Pr) : Prop := q.on ∧ ¬ i.away q.e ∧
  ∃ n, Gate (q.sd i) q.R (q.rr i.2) (pch q.s q.f i.2 z) (z.2 i.2).2.1 (bs n)

/-- The scale. -/
def sc (i : Leg) (z : Pr) : ℝ :=
  if q.go i z then bsel (q.sd i) q.R (q.rr i.2) (pch q.s q.f i.2 z) (z.2 i.2).2.1 else fb (z.2 i.2).2.1

/-- The stop. -/
def ct (i : Leg) (z : Pr) : PrefixStop := if q.go i z then gst (q.sc i z) q.ε q.R q.j else triv

/-- The plan. -/
def plan (r : SideRun) : TailPlan := ⟨fun i h => q.ct i (r.pre i h), fun i h => q.sc i (r.pre i h)⟩

theorem sc_pos (i : Leg) (z : Pr) : 0 < q.sc i z ∧ ∀ x ∈ (z.2 i.2).2.1.marks, |x| ≤ q.sc i z := by
  unfold sc
  split_ifs with h
  · refine ⟨bsel_pos _ _ _ _ _, marks_le (bsel_pos _ _ _ _ _).le ?_⟩
    obtain ⟨h1, h2⟩ := first_find h.2.2
    rw [h2]; exact h1.1.1
  · exact fb_spec _

theorem ct_valid (i : Leg) (z : Pr) : (q.ct i z).Valid := by
  unfold ct
  split_ifs
  · exact gst_valid _ _ _ _
  · exact triv_valid

theorem plan_allowed (r : SideRun) : (q.plan r).allowed r := by
  intro i
  refine ⟨fun h => q.ct_valid i _, fun h h' he => ?_, fun h _ => ?_⟩
  · show q.ct i (r.pre i h) = q.ct i (r.pre i h') ∧ q.sc i (r.pre i h) = q.sc i (r.pre i h')
    rw [he]; exact ⟨rfl, rfl⟩
  · have h1 := q.sc_pos i (r.pre i h)
    have h2 : ((r.pre i h).2 i.2).2.1 = (r.here h i).w := by
      show (((r.pass h i).cursor (min i.2 i.2)).record).2.1 = _
      rw [min_self]; rfl
    rw [h2] at h1
    exact h1

end Par

end IGBlueprint.Lib.N10_7Fin
