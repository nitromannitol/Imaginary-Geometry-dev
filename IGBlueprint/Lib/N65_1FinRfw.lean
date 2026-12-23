import IGBlueprint.Lib.N65_1FinPrj
import IGBlueprint.Lib.N65_1FinRf2
import IGBlueprint.Lib.N65_1FinTst
import IGBlueprint.Lib.N65_1FinTip
import IGBlueprint.Lib.N65_1FinWld
import IGBlueprint.Lib.N61_1L

/-!
# Node 65.1: the reference world at a stage (`refOK`)

`worldSet`: the Borel set of the triples of a flat word, a log and a field whose sampled line is a `World`. `RefOK`: on every rational window which avoids the
rays with marks, the field of the state agrees with a field of the truncated word which lies in `worldSet`. This is an event (`ev_ref`) which holds for almost
every field of every word (`ae_ref`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.PathMeasurable (raw path_eq_raw measurable_path' good_of_generated)
open IGBlueprint.Lib.N62_8Fin (CoreSet measurableSet_coreSet core_facts ae_coreSet later later_rst)
open IGBlueprint.Lib.N62_4 (futureStage)
open IGBlueprint.Lib.N4_6Gen (Gen)
open IGBlueprint.Lib.N30_2Rec

/-! ### Measurability -/

theorem measurable_filter {α Ω : Type} [MeasurableSpace α] [Inhabited α] [MeasurableSpace Ω] {l : Ω → List α} (hl : Measurable l) {p : α → Bool}
    (hp : Measurable p) : Measurable fun ω => (l ω).filter p := by
  have key : ∀ n : ℕ, Measurable fun ω => ((l ω).take n).filter p := by
    intro n
    induction n with
    | zero => simpa using (measurable_const : Measurable fun _ : Ω => ([] : List α))
    | succ n ih =>
      have e : (fun ω => ((l ω).take (n+1)).filter p) = fun ω => ((l ω).take n).filter p ++
          if n < (l ω).length ∧ p (entry (l ω) n) = true then [entry (l ω) n] else [] := by
        funext ω
        rw [List.take_add_one, List.filter_append]
        congr 1
        by_cases h : n < (l ω).length
        · have h1 : (l ω)[n]? = some (entry (l ω) n) := by unfold entry; rw [List.getElem?_eq_getElem h]; rfl
          rw [h1]
          by_cases h2 : p (entry (l ω) n) = true <;> simp [h, h2]
        · rw [List.getElem?_eq_none (not_lt.1 h)]; simp [h]
      rw [e]
      have hen := N42_1Fin.measurable_getD hl n
      refine N42_1Fin.measurable_append ih (Measurable.ite ?_ (N42_1Fin.measurable_cons hen measurable_const) measurable_const)
      exact (measurableSet_lt measurable_const (N42_1Fin.measurable_length.comp hl)).inter ((hp.comp hen) (measurableSet_singleton true))
  have e : (fun ω => (l ω).filter p) = fun ω => (fun (n : ℕ) (ω : Ω) => ((l ω).take n).filter p) (l ω).length ω := by
    funext ω; simp
  rw [e]
  exact N42_1Fin.measurable_cases (N42_1Fin.measurable_length.comp hl) key

theorem measurable_cutw (σ : Side) (ρ : ℝ) : Measurable (cutw σ ρ) := by
  have hp : Measurable fun m : ℝ × ℝ => decide (|m.1| < ρ) :=
    measurable_to_bool (by
      convert (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_const : MeasurableSet {m : ℝ × ℝ | |m.1| < ρ}) using 1
      ext m; simp)
  have h1 : ∀ s : Side, Measurable fun w : Word => (w.atSide s).filter fun m => decide (|m.1| < ρ) := fun s =>
    measurable_filter (N42_1Fin.measurable_atSide measurable_id s) hp
  cases σ
  · exact N42_1Fin.measurable_word measurable_const (h1 .right)
  · exact N42_1Fin.measurable_word (h1 .left) measurable_const

section World

variable {ι : Type} (k : ℝ) (σ : Side) (U : Set (Word × (Curve × HField))) (T : ι → WordLog → Stage → ℝ≥0∞) (B : Set ℝ)

/-- The pairs with all gaps of `B`. -/
def pairs : Set (Word × (Curve × HField)) := {p | ∀ b ∈ B, p ∈ pairSet k σ b U}

/-- The word, the log and the field whose sampled line is a reference stage. -/
def worldSet : Set StateData := {x | (x.1.1, sampleStage (k, x.1.1, x.2)) ∈ CoreSet ∧ (sampleStage (k, x.1.1, x.2)).life = ⊤ ∧
  (x.1.1, (Curve.ofRaw (raw (sampleStage (k, x.1.1, x.2))), x.2)) ∈ U ∧ (x.1, (sampleStage (k, x.1.1, x.2), x.2)) ∈ testCarrier k T (pairs k σ U B)}

variable {k σ U T B}

theorem measurableSet_pairs (hU : MeasurableSet U) (hB : B.Countable) : MeasurableSet (pairs k σ U B) := by
  have e : pairs k σ U B = ⋂ b ∈ B, pairSet k σ b U := by ext p; simp [pairs]
  rw [e]; exact MeasurableSet.biInter hB fun b _ => measurableSet_pair k σ b hU

theorem measurableSet_worldSet [Countable ι] (hU : MeasurableSet U) (hB : B.Countable) (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    MeasurableSet (worldSet k σ U T B) := by
  have hs : Measurable fun x : StateData => sampleStage (k, x.1.1, x.2) :=
    sampler.1.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hw : Measurable fun x : StateData => x.1.1 := measurable_fst.comp measurable_fst
  refine ((hw.prodMk hs) measurableSet_coreSet).inter ((measurableSet_eq_fun (PathMeasurable.measurable_life.comp hs) measurable_const).inter
    (((hw.prodMk ((measurable_path'.comp hs).prodMk measurable_snd)) hU).inter
      ((measurable_fst.prodMk (hs.prodMk measurable_snd)) (measurableSet_testCarrier k hT (measurableSet_pairs hU hB)))))

/-- **The sampled line of a flat word is a reference stage.** -/
theorem ae_worldSet [Countable ι] (hk : flowing k) (hU : MarkSet k U) (hB : B.Countable) (hBb : ∀ b ∈ B, 0 < b ∧ b < 2 * lam k) {w : Word} (hw : Flat σ w)
    (l : WordLog) (hT : ∀ i, OwnT (T i l)) : ∀ᵐ g ∂w.field k, ((w, l), g) ∈ worldSet k σ U T B := by
  have hr := N5_2.ready_of_legal hw.1
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u, z) ∈ pairs k σ U B := fun u hu => by
    refine (ae_ball_iff hB).2 fun b hb => ?_
    by_cases hf : Flat σ u
    · filter_upwards [pair_full hk (hBb b hb).1 (hBb b hb).2 σ hU.car.2.2 hf] with z hz _ using hz
    · exact Eventually.of_forall fun z h => absurd h hf
  have h1 := N40_1Fin.ae_sample hk hr (ae_coreSet hk hr)
  have h2 := N40_1Fin.ae_sample hk hr (N61_1.ae_life_top hk.1 hw.1)
  have h3 : ∀ᵐ g ∂w.field k, (w, (Curve.ofRaw (raw (sampleStage (k, w, g))), g)) ∈ U := by
    have h4 : ∀ᵐ p ∂coupled k w, (w, (p.1.path, p.2)) ∈ U := ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (hU.car.2.2 w hr)
    rw [← N40_1Fin.sample_law hk hr] at h4
    filter_upwards [ae_of_ae_map hG.aemeasurable h4, h1] with g a1 a2
    rwa [path_eq_raw (good_of_generated (core_facts a2).2.1.gen)] at a1
  have h5 := ae_testCarrier (T := fun l i => T i l) hk hr l hT (measurableSet_pairs hU.car.1 hB) hfull
  rw [← N40_1Fin.sample_law hk hr] at h5
  filter_upwards [h1, h2, h3, ae_of_ae_map hG.aemeasurable h5] with g a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩

theorem world_of {w : Word} (hw : Flat σ w) {l : WordLog} {g : HField} (h : ((w, l), g) ∈ worldSet k σ U T B) :
    World k σ U (fun i a => T i l a) B w (sampleStage (k, w, g)) g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, hR, -, -⟩ := core_facts h1
  change (sampleStage (k, w, g)).life = ⊤ at h2
  refine ⟨hR, h2, ⟨w, ?_⟩, fun i t hi ht => ?_⟩
  · rw [path_eq_raw (good_of_generated hR.gen)]; exact h3
  · have hl := lt_top' h2 t
    have h5 := testCarrier_at h4 hi ht hl
    have hG : futureStage (sampleStage (k, w, g)) t ∈ Gen := by
      have h6 := (h4.2 i)
      simp only [hi, ENNReal.toNNReal_coe] at h6
      exact (h6 ht hl).1
    have hF := flat_reword hR hw hl
    have R := later_rst hR hG ht hl
    refine ⟨hG, hF.1.1, fun b hb => ⟨(sampleStage (k, w, g)).reword w t, ?_⟩⟩
    have h7 := h5 b hb hF
    rwa [N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift] at h7

end World

/-! ### The event -/

theorem cum_rat (w : Word) (s : Side) {r ρ : ℝ} (h0 : 0 ≤ r) (h : r < ρ) : ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) < ρ ∧ w.cum s q = w.cum s r := by
  have h1 : ∀ᶠ r' in 𝓝[>] r, ∀ m ∈ w.atSide s, (|m.1| ≤ r' ↔ |m.1| ≤ r) := by
    have hfin : {m | m ∈ w.atSide s}.Finite := (w.atSide s).finite_toSet
    refine (Filter.eventually_all_finite hfin).2 fun m _ => ?_
    by_cases hm : |m.1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with r' hr' using ⟨fun _ => hm, fun h => h.trans (le_of_lt hr')⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hm)] with r' hr' using ⟨fun h => absurd h (not_le.2 hr'.2), fun h => absurd h hm⟩
  obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and (Ioo_mem_nhdsGT h))
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show r < u from hu)
  obtain ⟨h5, h6⟩ := h2 ⟨h3, h4⟩
  refine ⟨q, h0.trans h3.le, h6.2, ?_⟩
  rw [N14_1.cum_list', N14_1.cum_list']
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  simp only [h5 m hm]

/-- **The reference worlds of a word, a log and a field.** -/
def RefOK {ι : Type} (k : ℝ) (U : Set (Word × (Curve × HField))) (T : ι → WordLog → Stage → ℝ≥0∞) (B : Set ℝ) (x : StateData) : Prop :=
  ∀ (σ : Side) (ρ₁ ρ₂ : ℚ) (n : ℕ), (0 < (ρ₁:ℝ) ∧ (ρ₁:ℝ) ≤ ρ₂ ∧ x.1.1.ordered ∧ (∀ r : ℚ, 0 ≤ (r:ℝ) ∧ (r:ℝ) < ρ₁ → x.1.1.cum σ r = 0) ∧
    ∀ r : ℚ, 0 ≤ (r:ℝ) ∧ (r:ℝ) < ρ₂ → -2 < x.1.1.cum σ.opp r) →
      ∃ h', Agr (Vr σ ρ₁ ρ₂ n) x.2 h' ∧ ((cutw σ ρ₂ x.1.1, x.1.2), h') ∈ worldSet k σ U T B

section Event

variable {ι : Type} [Countable ι] {k : ℝ} {U : Set (Word × (Curve × HField))} {T : ι → WordLog → Stage → ℝ≥0∞} {B : Set ℝ}

theorem ev_ref (hU : MeasurableSet U) (hB : B.Countable) (hT : ∀ i, Measurable (Function.uncurry (T i))) : Ev (RefOK k U T B) := by
  intro μ hμ
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hw : Measurable fun x : StateData => x.1.1 := measurable_fst.comp measurable_fst
  have e : {x | RefOK k U T B x} = ⋂ (σ : Side) (ρ₁ : ℚ) (ρ₂ : ℚ) (n : ℕ), ({x : StateData | 0 < (ρ₁:ℝ) ∧ (ρ₁:ℝ) ≤ ρ₂ ∧ x.1.1.ordered ∧
      (∀ r : ℚ, 0 ≤ (r:ℝ) ∧ (r:ℝ) < ρ₁ → x.1.1.cum σ r = 0) ∧ ∀ r : ℚ, 0 ≤ (r:ℝ) ∧ (r:ℝ) < ρ₂ → -2 < x.1.1.cum σ.opp r}ᶜ ∪
        {x | ∃ h', Agr (Vr σ ρ₁ ρ₂ n) x.2 h' ∧ ((cutw σ ρ₂ x.1.1, x.1.2), h') ∈ worldSet k σ U T B}) := by
    ext x
    simp only [mem_iInter]
    exact forall_congr' fun σ => forall_congr' fun ρ₁ => forall_congr' fun ρ₂ => forall_congr' fun n => imp_iff_not_or
  rw [e]
  refine NullMeasurableSet.iInter fun σ => NullMeasurableSet.iInter fun ρ₁ => NullMeasurableSet.iInter fun ρ₂ => NullMeasurableSet.iInter fun n => ?_
  by_cases hρ : 0 < (ρ₁:ℝ) ∧ (ρ₁:ℝ) ≤ ρ₂
  · refine (MeasurableSet.compl ?_).nullMeasurableSet.union ?_
    · refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((N42_1Fin.measurableSet_ordered hw).inter (MeasurableSet.inter ?_ ?_)))
      · exact measurableSet_setOfPred.2 (Measurable.forall fun r => Measurable.imp measurable_const
          (measurableSet_setOfPred.1 (measurableSet_eq_fun (N42_1Fin.measurable_cum hw σ measurable_const) measurable_const)))
      · exact measurableSet_setOfPred.2 (Measurable.forall fun r => Measurable.imp measurable_const
          (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (N42_1Fin.measurable_cum hw σ.opp measurable_const))))
    · obtain ⟨a1, a2, -⟩ := rays_spec σ hρ.1 (hρ.1.trans_le hρ.2)
      have hV := Vb_open a1 a2 n
      have hsb' : StandardBorelSpace (Fld (win (IGBlueprint.H ∩ Vr σ ρ₁ ρ₂ n))) := LQGMetric.standardBorelSpace_distOn _
      have hr : Measurable (restrictField (U := hWin) (win (IGBlueprint.H ∩ Vr σ ρ₁ ρ₂ n))) := N2_3R.measurable_restrictField (hv_le hV)
      refine proj_any (R := {p : StateData × HField | Agr (Vr σ ρ₁ ρ₂ n) p.1.2 p.2 ∧ ((cutw σ ρ₂ p.1.1.1, p.1.1.2), p.2) ∈ worldSet k σ U T B}) ?_ μ
      refine MeasurableSet.inter (measurableSet_eq_fun (hr.comp (measurable_snd.comp measurable_fst)) (hr.comp measurable_snd)) ?_
      exact ((((measurable_cutw σ ρ₂).comp (hw.comp measurable_fst)).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        measurable_snd) (measurableSet_worldSet hU hB hT)
  · refine (MeasurableSet.univ.nullMeasurableSet).congr (Eventually.of_forall fun x => propext ⟨fun _ => Or.inl fun h => hρ ⟨h.1, h.2.1⟩, fun _ => trivial⟩)

theorem ae_ref (hk : flowing k) (hU : MarkSet k U) (hB : B.Countable) (hBb : ∀ b ∈ B, 0 < b ∧ b < 2 * lam k) (hT : ∀ l i, OwnT (T i l)) (w : Word)
    (l : WordLog) (hw : w.ordered) : ∀ᵐ g ∂w.field k, RefOK k U T B ((w, l), g) := by
  refine ae_all_iff.2 fun σ => ae_all_iff.2 fun ρ₁ => ae_all_iff.2 fun ρ₂ => ae_all_iff.2 fun n => ?_
  by_cases h : 0 < (ρ₁:ℝ) ∧ (ρ₁:ℝ) ≤ ρ₂ ∧ (∀ r ∈ Ico (0:ℝ) ρ₁, w.cum σ r = 0) ∧ ∀ r ∈ Ico (0:ℝ) ρ₂, -2 < w.cum σ.opp r
  · obtain ⟨h1, h2, h3, h4⟩ := h
    filter_upwards [ref_two hk hw h1 h2 h3 n (ae_worldSet (T := T) hk hU hB hBb (cutw_flat hw (h1.trans_le h2) h4) l (hT l))] with g hg _ using hg
  · refine Eventually.of_forall fun g hc => absurd ?_ h
    obtain ⟨h1, h2, -, h3, h4⟩ := hc
    refine ⟨h1, h2, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨q, a1, a2, a3⟩ := cum_rat w σ hr.1 hr.2
      rw [← a3]; exact h3 q ⟨a1, a2⟩
    · obtain ⟨q, a1, a2, a3⟩ := cum_rat w σ.opp hr.1 hr.2
      rw [← a3]; exact h4 q ⟨a1, a2⟩

end Event

end IGBlueprint.Lib.N65_1Fin
