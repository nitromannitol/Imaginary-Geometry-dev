import IGBlueprint.Lib.N53_4FinTwn
import IGBlueprint.Lib.N34_5FinReaL
import IGBlueprint.Lib.N34_5FinAsmO
import IGBlueprint.Lib.N34_5FinReaR

/-!
# Node 53.4: what is read from the record of a visit

`Sur`: the hypotheses of the survey step. `nu i j`: the law on the event that the label `j` is visited before the label `i`.
`Sur.read1`: a variable which is the same for two fields with the same record. `Sur.read_two`: the capacity time and the two marks at a visit.
`Sur.read_rec`: the record of an earlier visit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_none)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N46_3Fin (cod meas_cod cod_eq std_wp)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i j l : ℕ}

/-- The hypotheses of the survey step. -/
structure Sur (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) : Prop where
  env : Env K G p z
  geo : ∀ᵐ h ∂wpField p.r, Geo K p h
  mbl : Mbl K p

/-- The law at a visit, and on the event that `j` is visited before `i`. -/
abbrev Qi (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) : Measure (WPField p.r) := (lowVisits K G p z).event (wpField p.r) i

/-- The record. -/
abbrev rc (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) : Rec := record' (lowVisits K G p z) i h

def Er (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i j : ℕ) : Set (WPField p.r) :=
  {h | h ∈ (lowVisits K G p z).visited i ∧ (lowVisits K G p z).prior h j i}

def nu (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i j : ℕ) : Measure (WPField p.r) := (wpField p.r).restrict (Er K G p z i j)

/-- The capacity time and the two marks at a visit, in the section of the pin. -/
def two (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j : ℕ) (h : WPField p.r) : ℝ × ℝ × ℝ :=
  let s := clk K G p z h (tm K G p z j h)
  (s, drv (strp K p h) s + (lowVisits K G p z).pin h j * fullTurn, sep (strp K p h) s + (lowVisits K G p z).pin h j * fullTurn)

theorem nu_self (i : ℕ) : nu K G p z i i = Qi K G p z i := by
  show (wpField p.r).restrict _ = (wpField p.r).restrict _
  congr 1; ext g; exact ⟨fun h => h.1, fun h => ⟨h, h, le_rfl⟩⟩

theorem nu_le (i j : ℕ) : nu K G p z i j ≪ Qi K G p z i ∧ nu K G p z i j ≪ Qi K G p z j :=
  ⟨(Measure.restrict_mono_set _ fun _ h => h.1).absolutelyContinuous, (Measure.restrict_mono_set _ fun _ h => h.2.1).absolutelyContinuous⟩

theorem kept_iff (i j : ℕ) (h : WPField p.r) : (rc K G p z i h).2.2.1 j ≠ none ↔ (lowVisits K G p z).prior h j i := by
  show (lowVisits K G p z).kept i h j ≠ none ↔ _
  unfold ConeVisits.kept
  by_cases h1 : (lowVisits K G p z).prior h j i
  · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => Option.some_ne_none _⟩
  · rw [ite_eq_right h1]; exact ⟨fun h2 => absurd rfl h2, fun h2 => absurd h2 h1⟩

theorem meas_kept (j : ℕ) : Measurable fun q : Rec => q.2.2.1 j :=
  (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))

namespace Sur
variable (S : Sur K G p z)
include S

theorem hr : 0 < p.r := N46_3Fin.r_pos S.env.sector

theorem prob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField S.hr).1

theorem fin (i j : ℕ) : IsFiniteMeasure (nu K G p z i j) := by
  have := S.prob
  unfold nu; infer_instance

theorem fil : ∀ᵐ h ∂wpField p.r, Fil K G p z h := by
  filter_upwards [S.env.fld, S.geo] with h a b using a.fil S.env.narrow S.env.lab b

theorem at_ae (i : ℕ) : ∀ᵐ h ∂Qi K G p z i, At K G p z i h := by
  have h1 : ∀ᵐ h ∂Qi K G p z i, Fil K G p z h := ae_restrict_of_ae S.fil
  have h2 : ∀ᵐ h ∂Qi K G p z i, h ∈ (lowVisits K G p z).visited i := ae_restrict_mem₀ (S.env.vis i)
  filter_upwards [h1, h2] with h a b using ⟨a, b⟩

theorem ext (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i) ((lowVisits K G p z).exteriorRecord i) := (S.env.dom i).2.1

theorem rec_aem (i : ℕ) : AEMeasurable (rc K G p z i) (Qi K G p z i) := (S.ext i).1

theorem tm_aem (i : ℕ) : AEMeasurable (tm K G p z i) (Qi K G p z i) :=
  ((Real.measurable_log.comp measurable_fst).comp_aemeasurable (S.rec_aem i)).congr ((S.at_ae i).mono fun h A => by
    show Real.log (rc K G p z i h).1 = _
    rw [A.len, Real.log_exp])

theorem er_null (i j : ℕ) : NullMeasurableSet (Er K G p z i j) (wpField p.r) := by
  have h1 := (S.rec_aem i).nullMeasurableSet_preimage ((meas_kept j) meas_none).compl
  have h2 := (nullMeasurableSet_restrict (S.env.vis i)).1 h1
  refine h2.congr (ae_of_all _ fun g => propext ?_)
  show ((rc K G p z i g).2.2.1 j ≠ none ∧ g ∈ (lowVisits K G p z).visited i) ↔ _
  rw [kept_iff]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem at2 (i j : ℕ) : ∀ᵐ h ∂nu K G p z i j, At K G p z i h ∧ At K G p z j h ∧ tm K G p z j h ≤ tm K G p z i h := by
  have h1 : ∀ᵐ h ∂nu K G p z i j, h ∈ Er K G p z i j := ae_restrict_mem₀ (S.er_null i j)
  filter_upwards [(nu_le i j).1.ae_le (S.at_ae i), (nu_le i j).2.ae_le (S.at_ae j), h1] with g a b c
    using ⟨a, b, (a.fil.prior_iff a.act b.act).2 c.2⟩

/-- **Reading a variable.** `C` is the space of the codes. -/
theorem read1 {Y C : Type} [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace C] [StandardBorelSpace C] {a : Y → C} {b : C → Y}
    (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) {F : WPField p.r → Y} (hF : AEMeasurable F (nu K G p z i j))
    (H : ∀ h h', At K G p z i h → At K G p z i h' → h ∈ (lowVisits K G p z).visited j → tm K G p z j h ≤ tm K G p z i h → Tw K G p z i h h' →
      (rc K G p z i h).2.2.2 = (rc K G p z i h').2.2.2 → F h = F h') : Recovers (nu K G p z i j) (rc K G p z i) F := by
  have := S.fin i j
  have h0 := (S.rec_aem i).mono_ac (nu_le i j).1
  refine Recovers.trans (rec_map h0 meas_cod) (N32_3Fin.recovers_inj ha hb hba (std_wp S.hr _) (meas_cod.comp_aemeasurable h0) hF (S.at2 i j) ?_)
  rintro g ⟨a1, a2, a3⟩ g' ⟨b1, -, -⟩ e
  obtain ⟨e1, e2, e3⟩ := cod_eq e
  exact H g g' a1 b1 a2.act a3 (tw_of a1 b1 e1 e2) e3

/-- **The capacity time and the two marks at a visit.** -/
theorem read_self (V : ViewStep) (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i) (two K G p z i) := by
  obtain ⟨o, M, h1, -, h2, -⟩ := S.env.rea i
  have h3 : Recovers (Qi K G p z i) (rc K G p z i) fun h => ((o h).time, (o h).w, (o h).v) :=
    rec_comp (G := OuterView.data ∘ o) (f := fun q : ℝ × ℝ × ℝ × (Sph → Sph) => (q.1, q.2.1, q.2.2.1)) h1 (by fun_prop)
  refine rec_congr h3 (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [S.at_ae i, h2] with h A h4
  obtain ⟨hw, hv⟩ := A.fil.geo.marks
  obtain ⟨a1, a2, -, a4⟩ := V K G p z h S.env.narrow S.env.sector S.env.lab A.fil.fld A.fil.geo.valid _ hw i A.act (o h) h4.1 h4.2.1
  have e := A.fil.view_clk A.act a1
  unfold two
  refine Prod.ext e (Prod.ext ?_ ?_)
  · show (o h).w = drv (strp K p h) _ + _
    rw [← e]; exact a2
  · show (o h).v = sep (strp K p h) _ + _
    rw [← e]; exact a4 _ hv

theorem read_tm (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (tm K G p z j) :=
  S.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) ((S.tm_aem j).mono_ac (nu_le i j).2)
    fun _ _ A B C hj T _ => ((T.past A B).2 C hj).symm

/-- A label is visited before the visit to `j`. -/
def bef (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j l : ℕ) (h : WPField p.r) : Bool := decide ((lowVisits K G p z).prior h l j)

theorem read_bef (i j l : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (bef K G p z j l) := by
  have h1 : Measurable fun q : Rec => (if q.2.2.1 l = none then false else true : Bool) :=
    Measurable.ite (meas_kept l meas_none) measurable_const measurable_const
  have h2 : AEMeasurable (bef K G p z j l) (nu K G p z i j) := by
    refine (h1.comp_aemeasurable ((S.rec_aem j).mono_ac (nu_le i j).2)).congr (ae_of_all _ fun g => ?_)
    show (if (rc K G p z j g).2.2.1 l = none then false else true) = _
    unfold bef
    by_cases h : (lowVisits K G p z).prior g l j
    · rw [ite_eq_right ((kept_iff j l g).2 h), decide_eq_true h]
    · rw [ite_eq_left (not_not.1 fun h3 => h ((kept_iff j l g).1 h3)), decide_eq_false h]
  refine S.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) h2 ?_
  intro g g' A B C hj T ho
  have e1 := (T.past A B).2 C hj
  have C' := (T.past_sub A B C hj).1
  have h3 := T.past (j := l) A B
  refine decide_eq_decide.2 ⟨fun b0 => ?_, fun b0 => ?_⟩
  · have b1 : g ∈ (lowVisits K G p z).visited l := b0.1
    have b2 := (A.fil.prior_iff C b1).2 b0
    have b3 := b2.trans hj
    have c1 := (h3.1.1 ⟨b1, b3⟩).1
    exact (B.fil.prior_iff C' c1).1 (by rw [h3.2 b1 b3, e1]; exact b2)
  · have b1 : g' ∈ (lowVisits K G p z).visited l := b0.1
    have b2 := (B.fil.prior_iff C' b1).2 b0
    have b3 : tm K G p z l g' ≤ tm K G p z i g' := by rw [T.time]; rw [e1] at b2; exact b2.trans hj
    obtain ⟨c1, c2⟩ := h3.1.2 ⟨b1, b3⟩
    exact (A.fil.prior_iff C c1).1 (by rw [← h3.2 c1 c2, ← e1]; exact b2)

/-- **The record of an earlier visit.** -/
theorem read_rec (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (rc K G p z j) := by
  have h0 := (S.rec_aem i).mono_ac (nu_le i j).1
  have r0 : Recovers (nu K G p z i j) (rc K G p z i) (rc K G p z i) := ⟨h0, id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have r1 : Recovers (nu K G p z i j) (rc K G p z i) fun h => (rc K G p z j h).1 :=
    rec_congr (rec_comp (S.read_tm i j) Real.measurable_exp) (ae_of_all _ fun _ => rfl) ((S.at2 i j).mono fun h A => A.2.1.len.symm)
  have r2 : Recovers (nu K G p z i j) (rc K G p z i) fun h => (rc K G p z j h).2.1 := by
    have m : Measurable fun q : ℝ × Rec => fun x : ℝ => N46_2Fin.evl q.2.2.1 (min x q.1 * 1) := measurable_pi_iff.2 fun x =>
      (N46_2Fin.meas_evl 1).comp ((measurable_const.min measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    refine rec_congr (rec_comp (Recovers.pair r1 r0) m) (ae_of_all _ fun _ => rfl) ((S.at2 i j).mono fun h A => funext fun x => ?_)
    show N46_2Fin.evl (rc K G p z i h).2.1 (min x (rc K G p z j h).1 * 1) = _
    rw [N46_2Fin.evl_eq A.1.path_cont, mul_one, A.1.path, A.2.1.path, A.2.1.len, min_assoc, min_eq_left (Real.exp_le_exp.2 A.2.2)]
  have r3 : Recovers (nu K G p z i j) (rc K G p z i) fun h => (rc K G p z j h).2.2.1 := by
    choose hm f hf hfe using fun l => S.read_bef i j l
    refine ⟨h0, fun q l => if f l q then q.2.2.1 l else none, measurable_pi_iff.2 fun l =>
      Measurable.ite (hf l (measurableSet_singleton true)) (meas_kept l) measurable_const, ?_⟩
    filter_upwards [ae_all_iff.2 hfe, S.at2 i j] with g h1 h2
    funext l
    rw [h1 l]
    show (if bef K G p z j l g = true then (lowVisits K G p z).kept i g l else none) = (lowVisits K G p z).kept j g l
    unfold bef ConeVisits.kept
    by_cases h3 : (lowVisits K G p z).prior g l j
    · have h4 : (lowVisits K G p z).prior g l i := ⟨h3.1, h3.2.trans ((h2.1.fil.prior_iff h2.1.act h2.2.1.act).1 h2.2.2).2⟩
      rw [decide_eq_true h3, ite_eq_left rfl, ite_eq_left h3, ite_eq_left h4]
    · rw [decide_eq_false h3, ite_eq_right Bool.false_ne_true, ite_eq_right h3]
  have r4 : Recovers (nu K G p z i j) (rc K G p z i) fun h => (rc K G p z j h).2.2.2 :=
    S.read1 N2_3.measurable_pcode N2_3.measurable_pdec N2_3.pdec_pcode
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable ((S.rec_aem j).mono_ac (nu_le i j).2))
      fun _ _ A B C hj T ho => (T.outer S.hr A B ho C hj).symm
  exact Recovers.pair r1 (Recovers.pair r2 (Recovers.pair r3 r4))

theorem read_two (V : ViewStep) (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (two K G p z j) :=
  Recovers.trans (S.read_rec i j) (rec_ac (S.read_self V j) (nu_le i j).2)

/-- The change of the pin. -/
theorem read_diff (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) fun h => (lowVisits K G p z).pin h j - (lowVisits K G p z).pin h i := by
  have m : Measurable fun q : Curve × Window × (ℕ → Option ℤ) × Patch => (q.2.2.1 j).getD 0 :=
    (N34_5Fin.meas_opt (f := fun o : Option ℤ => o.getD 0) measurable_id).comp ((measurable_pi_apply j).comp (by fun_prop))
  refine rec_congr (rec_comp (rec_ac (S.ext i) (nu_le i j).1) m) (ae_of_all _ fun _ => rfl) ?_
  have h1 : ∀ᵐ h ∂nu K G p z i j, h ∈ Er K G p z i j := ae_restrict_mem₀ (S.er_null i j)
  filter_upwards [h1] with h h2
  show ((lowVisits K G p z).changes i h j).getD 0 = _
  unfold ConeVisits.changes
  rw [ite_eq_left h2.2]; rfl

end Sur

end IGBlueprint.Lib.N53_4Fin
