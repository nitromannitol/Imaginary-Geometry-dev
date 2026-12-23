import IGBlueprint.Lib.N30_5FinCodEv
import IGBlueprint.Lib.N30_5FinFldM

/-!
# Node 30.5: `CodeFull`

**The code of all continuations is read from the record and the field**, also with complete requests. The labels and the cuts are
read from the record, the stages of the rays from the field up to its period (28.3). The contact with the other observed pieces is
the projection of a Borel set of codes and times, so it is measurable for the completed law (Lusin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinCod
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin N30_4FinCod

variable {n m : ℕ} (U : Window) (z : Fin n → ℂ)

theorem meas_hit (i : Fin n) (q : ℝ) : MeasurableSet {y : Cd n m × (ℝ × ℝ) | hit U z y.1 i q y.2} := by
  have hw : Measurable fun y : Cd n m × (ℝ × ℝ) => y.1 := measurable_fst
  have h1 : Measurable fun y : Cd n m × (ℝ × ℝ) => y.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun y : Cd n m × (ℝ × ℝ) => y.2.2 := measurable_snd.comp measurable_snd
  refine (measurableSet_le h1 measurable_const).inter ((meas_adv hw h1 i).inter (meas_ex fun a =>
    (meas_ok U z hw h1 i a).inter (meas_ex fun j => meas_ex fun l =>
      (meas_label hw j l).inter ((MeasurableSet.const _).inter ?_))))
  have h3 := (meas_eval hw h1 i a).add_const (z i)
  have h4 : ∀ b, MeasurableSet {y : Cd n m × (ℝ × ℝ) | y.1.2 i a y.2.1 + z i = y.1.2 l b y.2.2 + z l} := fun b =>
    measurableSet_eq_fun h3 ((meas_eval hw h2 l b).add_const (z l))
  refine (measurableSet_eq_fun h3 measurable_const).union (((meas_kind hw j 1).inter
    ((measurableSet_le h2 (meas_time hw j)).inter (meas_ex fun b =>
      (meas_ok U z hw (meas_time hw j) l b).inter (h4 b)))).union ((meas_kind hw j 2).inter (meas_ex fun b =>
      (meas_ok U z hw h2 l b).inter (h4 b))))

/-- `resumeCode` on codes. -/
def resume (w : Cd n m) (i : Fin n) (q : ℚ) : Option Curve :=
  if (∃ a, ok U z w i a q) ∧ adv w i q ∧ ¬∃ y, hit U z w i q y then
    some (frontOf z i q (Nat.find (exists_level U z i q w)) w) else none

theorem aemeasurable_resume (μ : Measure (Cd n m)) [IsFiniteMeasure μ] : AEMeasurable (resume (m := m) U z) μ := by
  refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun q => ?_
  have hid : Measurable fun w : Cd n m => w := measurable_id
  have hq : Measurable fun _ : Cd n m => (q : ℝ) := measurable_const
  have hex : MeasurableSet {w : Cd n m | ∃ a, ok U z w i a q} := meas_ex fun a => meas_ok U z hid hq i a
  have hstd : StdAe μ := ⟨Cd n m, inferInstance, std_cd n m, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hN : NullMeasurableSet {w : Cd n m | ∃ y, hit U z w i q y} μ := N27_1Fin.proj_null hstd (meas_hit U z i q)
  obtain ⟨S, hS, hSe⟩ := (hex.nullMeasurableSet.inter ((meas_adv hid hq i).nullMeasurableSet.inter hN.compl))
  have hf : Measurable fun w : Cd n m => frontOf z i q (Nat.find (exists_level U z i q w)) w :=
    Measurable.find (p := fun a w => ok U z w i a q ∨ ¬∃ b, ok U z w i b q) (measurable_frontOf z i q)
      (fun a => (meas_ok U z hid hq i a).union hex.compl) _
  have : Inhabited Curve := ⟨Curve.const pole⟩
  refine ⟨fun w => if w ∈ S then some (frontOf z i q (Nat.find (exists_level U z i q w)) w) else none,
    Measurable.ite hS (N30_2Rec.measurable_some'.comp hf) measurable_const, ?_⟩
  filter_upwards [hSe] with w hw
  exact if_congr (iff_of_eq hw) rfl rfl

variable {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

theorem resume_eq (H : Rl r x) : resume d.b.U d.z (cd r x) = r.resumeCode x := by
  funext i q
  unfold resume SurveyRun.resumeCode
  refine (if_congr (precontact_iff H i q).symm rfl rfl).trans ?_
  by_cases h : r.precontact x i q
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := (Nat.find_spec (exists_level d.b.U d.z i q (cd r x))).resolve_right
      (not_not.2 ((live_iff' H i q).1 h.1))
    generalize Nat.find (exists_level d.b.U d.z i q (cd r x)) = a at h1
    have hA := (H.rg i).adm a
    have e : (rayDecode (0, 0, (cd r x).2 i a)).η = (r.γ x i a).η := funext fun t => cη_apply hA.good t
    have h2 : rayDecode (0, 0, (cd r x).2 i a) ∈ N22_1Fin.Starts :=
      starts_of (rayDecode_good _) (by rw [e]; exact hA.tendsto)
    rw [front_eq (H.rg i) ((ok_iff' H i a q).1 h1)]
    unfold frontOf
    rw [N26_1Fin.prefCurve_eq _ h2, N29_6Fin.prefixTo_congr (fun u _ => congrFun e u) le_rfl]
  · rw [ite_eq_right h, ite_eq_right h]

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem recovers_stages (ho : d.ordinary) (hs : d.samples P r.h r.γ) (hsm : AEMeasurable r.s P) :
    Recovers P r.field fun x => (cd r x).2 := by
  have hF : AEMeasurable r.field P := N30_5Fin.aemeasurable_field hs hsm
  have hk : flowing d.p.q := ⟨hs.1.1, hs.2.1⟩
  obtain ⟨-, -, -, hfit, hP, hh, hray, -⟩ := hs
  obtain ⟨k, hk', hp⟩ : ∃ k, flowing k ∧ d.p = N28_4Fin.sd k := ⟨_, hk, ho⟩
  rw [hp] at hfit hray
  have hsh : ∀ x, ∃ N : ℤ, r.field x = shift (r.h x) (N * (N28_4Fin.sd k).r) ∧ (d.b.U ≠ ⊤ → N = 0) := fun x =>
    ⟨-r.origin x, by rw [← hp]; exact field_shift r x, fun hU => by
      have : r.origin x = 0 := ite_eq_right hU
      rw [this, neg_zero]⟩
  choose f hf hfe using fun i => (recovers_paths hk' hfit hP hh (hray i) hF hsh).2
  exact ⟨hF, fun g i => f i g, measurable_pi_iff.2 hf, (ae_all_iff.2 hfe).mono fun x hx => funext hx⟩

/-- **The code of all continuations is read from the record and the field**, for every schedule which is adapted to the full
records. No ray has to escape. -/
theorem code_all (ho : d.ordinary) (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) :
    Recovers P (fun x => (r.R x, r.field x)) r.resumeCode := by
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  have h2 := recovers_stages ho hs ha.1
  have hX : AEMeasurable (fun x => (r.R x, r.field x)) P := hR.prodMk h2.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨hX, fun _ i => i.elim0, measurable_const, ae_of_all _ fun x => funext fun i => i.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨-, f, hf, hfe⟩ := recovers_cuts hR
  obtain ⟨-, g, hg, hge⟩ := h2
  have hcd : Recovers P (fun x => (r.R x, r.field x)) (cd r) :=
    ⟨hX, fun y => (f y.1, g y.2), (hf.comp measurable_fst).prodMk (hg.comp measurable_snd), by
      filter_upwards [hfe, hge] with x h3 h4 using Prod.ext h3 h4⟩
  have hm : AEMeasurable (cd r) P :=
    (hcd.2.choose_spec.1.comp_aemeasurable hX).congr hcd.2.choose_spec.2
  obtain ⟨G, hG, hGe⟩ := aemeasurable_resume (m := m) d.b.U d.z (P.map (cd r))
  refine Recovers.trans hcd ⟨hm, G, hG, ?_⟩
  filter_upwards [ae_of_ae_map hm hGe, ae_rl hs ha] with x h3 h4
  rw [← h3, resume_eq h4]

end IGBlueprint.Lib.N30_5FinCod

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

/-- **The code of all continuations is read from the record and the field.** -/
theorem codeFull {n : ℕ} (d : Survey n) (m : ℕ) : CodeFull d m :=
  fun ho _ _ _ _ h => N30_5FinCod.code_all ho h.1 h.2.1

end IGBlueprint.Lib.N30_5Fin
