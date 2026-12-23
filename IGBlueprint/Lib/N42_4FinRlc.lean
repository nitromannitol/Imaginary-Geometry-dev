import IGBlueprint.Lib.N42_4FinRlb

/-!
# Node 42.4: the lowered plan almost surely has the same states

`ae_low`: along the run of a valid plan the strand sampled for the word with the changed weights is the strand of the run.
`ae_rb`: hence almost surely every state which is reached by regular pieces is also a state of the lowered plan.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N30_2Rec
open IGBlueprint.Lib.PathMeasurable (measurable_life measurable_eta_at)

theorem measurable_gm (c : ℝ) : Measurable (Gm c) := by
  refine measurable_list_of fun i => ?_
  have e : (fun l : Marks => (Gm c l)[i]?) = fun l =>
      (fun (n : ℕ) (l : Marks) => (l[i]?).map fun m : ℝ × ℝ => (m.1, m.2 + dw c n i)) l.length l := by
    funext l; unfold Gm; rw [List.getElem?_mapIdx]
  rw [e]
  refine measurable_cases (F := fun (n : ℕ) (l : Marks) => (l[i]?).map fun m : ℝ × ℝ => (m.1, m.2 + dw c n i))
    measurable_length fun n => ?_
  exact (measurable_omap (measurable_fst.prodMk (measurable_snd.add_const _))).comp (measurable_getElem?' i)

theorem measurable_gw (c : ℝ) : Measurable (Gw c) :=
  measurable_word ((measurable_gm c).comp (measurable_atSide measurable_id .left))
    ((measurable_gm (-c)).comp (measurable_atSide measurable_id .right))

theorem meas_tie : MeasurableSet {l : Marks | Tie l} := by
  have h1 : ∀ j : ℕ, Measurable fun l : Marks => (entry l (l.length - j)).1 := fun j =>
    measurable_fst.comp (measurable_cases (F := fun (n : ℕ) (l : Marks) => entry l (n - j)) measurable_length
      fun n => measurable_getD measurable_id _)
  convert (measurableSet_le (measurable_const (a := 2)) measurable_length).inter (measurableSet_eq_fun (h1 2) (h1 1)) using 1
  ext l
  have h2 : ∀ (i : ℕ) (hi : i < l.length), entry l i = l[i] := fun i hi => by
    unfold entry; rw [List.getElem?_eq_getElem hi]; rfl
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := h.get
    refine ⟨h3, ?_⟩
    show (entry l (l.length - 2)).1 = (entry l (l.length - 1)).1
    rwa [h2 _ (by omega), h2 _ (by omega)]
  · rintro ⟨h3, h4⟩
    have h3' : 2 ≤ l.length := h3
    have h4' : (entry l (l.length - 2)).1 = (entry l (l.length - 1)).1 := h4
    rw [h2 _ (by omega), h2 _ (by omega)] at h4'
    exact Tie.of_get h3' h4'

theorem meas_tieW : MeasurableSet {w : Word | TieW w} :=
  ((measurable_atSide measurable_id .left) meas_tie).inter ((measurable_atSide measurable_id .right) meas_tie)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan}

/-- The strand sampled for the word with the changed weights. -/
def lowS (k : ℝ) (c : Outward) (θ : ℝ) : Stage :=
  sampleStage (k, Gw (cw k) (c.state.turn k θ), shift c.state.h (θ * chi k))

/-- The two stages agree at countably many times. -/
def Near (a b : Stage) : Prop :=
  a.life = b.life ∧ ∀ q : ℚ, a.η (q : ℝ).toNNReal = b.η (q : ℝ).toNNReal ∧ a.W (q : ℝ).toNNReal = b.W (q : ℝ).toNNReal

theorem near_same {a b : Stage} (h : Near a b) (h1 : Continuous a.η) (h2 : Continuous b.η) (h3 : Continuous a.W)
    (h4 : Continuous b.W) : N8_3Fin.Same a b := by
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal := by
    have h5 : DenseRange Real.toNNReal := fun x => subset_closure ⟨(x : ℝ), Real.toNNReal_coe⟩
    exact h5.comp Rat.denseRange_cast continuous_real_toNNReal
  exact ⟨h.1, hd.equalizer h1 h2 (funext fun q => (h.2 q).1), hd.equalizer h3 h4 (funext fun q => (h.2 q).2)⟩

theorem near_set {A : Type} [MeasurableSpace A] {f g : A → Stage} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | Near (f x) (g x)} := by
  have e : {x | Near (f x) (g x)} = {x | (f x).life = (g x).life} ∩ ⋂ q : ℚ,
      ({x | (f x).η (q : ℝ).toNNReal = (g x).η (q : ℝ).toNNReal} ∩ {x | (f x).W (q : ℝ).toNNReal = (g x).W (q : ℝ).toNNReal}) := by
    ext x; simp only [Near, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (measurableSet_eq_fun (measurable_life.comp hf) (measurable_life.comp hg)).inter (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_eq_fun ((measurable_eta_at _).comp hf) ((measurable_eta_at _).comp hg)).inter
    (measurableSet_eq_fun ((N8_3Fin.measurable_W_at _).comp hf) ((N8_3Fin.measurable_W_at _).comp hg))

/-- Every launched strand is, at countably many times, the strand of the changed word, which is good. -/
def Low (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ → TieW (c.state.turn k i.θ) →
    ((Gw (cw k) (c.state.turn k i.θ)).ordered ∧ Good k (Gw (cw k) (c.state.turn k i.θ)) (lowS k c i.θ)) ∧
      Near (lowS k c i.θ) (c.state.strand k i.θ)

/-- The strands are equal. -/
theorem Low.eq {c : Outward} {i : BoundaryTurn} (h : Low k u c) (hi : u[c.index]? = some i) (hr : c.state.runs k i.θ)
    (ht : TieW (c.state.turn k i.θ)) (hg : Good k (c.state.turn k i.θ) (c.state.strand k i.θ)) : lowS k c i.θ = c.state.strand k i.θ := by
  obtain ⟨⟨-, h1⟩, h2⟩ := h i hi hr ht
  have h3 := near_same h2 h1.ok.reg.cont hg.ok.reg.cont h1.ok.reg.fr.1 hg.ok.reg.fr.1
  exact (stage_eq hg.ok.reg h1.ok.reg ⟨h3.1.symm, h3.2.1.symm, h3.2.2.symm⟩ hg.ok.pos).symm

variable {c : HField → Outward} {P : Measure HField} [IsProbabilityMeasure P]

theorem null_low (h : MO c P) : NullMeasurableSet {ω | Low k u (c ω)} P := by
  have key : AEMeasurable (fun ω => decide (Low k u (c ω))) P := by
    refine aem_turns (k := k) (u := u) (x := true) h (Eventually.of_forall fun ω h1 => ?_) fun i hi Q' hQ h1 => ?_
    · refine decide_eq_true fun i hidx hr => ?_
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [hr.1] at h1
          exact absurd h1 Bool.false_ne_true
        · rw [List.getElem?_eq_none h1] at hidx
          exact absurd hidx (by simp)
      · exact absurd hr.2 (h1 i hidx)
    · have h2 := h.mono hQ.absolutelyContinuous
      have hd := h1.mono fun ω h => h.1
      have ha := aem_strand (k := k) h2 hd i
      have hb : AEMeasurable (fun ω => lowS k (c ω) i.θ) Q' :=
        sampler.1.comp_aemeasurable (aemeasurable_const.prodMk (((measurable_gw _).comp_aemeasurable (aem_turn h2 i)).prodMk
          ((measurable_shift (i.θ * chi k)).comp_aemeasurable (aem_field h2 hd))))
      have hv := (measurable_gw (cw k)).comp_aemeasurable (aem_turn (k := k) h2 i)
      have : IsFiniteMeasure Q' := isFiniteMeasure_of_le P hQ
      have ht := aem_turn (k := k) h2 i
      refine (aem_decide ((ht.measurable_mk meas_tieW).nullMeasurableSet.compl.union
        ((nullMeasurableSet_good Q' k hv.measurable_mk hb.measurable_mk).inter
        (near_set hb.measurable_mk ha.measurable_mk).nullMeasurableSet))).congr ?_
      filter_upwards [h1, hv.ae_eq_mk, hb.ae_eq_mk, ha.ae_eq_mk, ht.ae_eq_mk] with ω h3 h4 h5 h6 h8
      refine decide_eq_decide.2 ?_
      show ¬ TieW (ht.mk _ ω) ∨ ((hv.mk _ ω).ordered ∧ Good k (hv.mk _ ω) (hb.mk _ ω)) ∧ Near (hb.mk _ ω) (ha.mk _ ω) ↔ _
      rw [← h4, ← h5, ← h6, ← h8, ← imp_iff_not_or]
      refine ⟨fun h7 j hj hr => ?_, fun h7 => h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
      rw [h3.2.2.1] at hj
      obtain rfl := Option.some_injective _ hj
      exact h7
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (Low k u (c ω))) ⁻¹' {true} = {ω | Low k u (c ω)} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
  rwa [h2] at h1

theorem Same.low {c c' : Outward} (e : Same c c') (h : Low k u c') : Low k u c := fun i hi hr ht => by
  have hr' : c'.state.runs k i.θ := ⟨by rw [← e.done]; exact hr.1, by rw [← e.turn]; exact hr.2⟩
  have h1 := h i (by rw [← e.idx]; exact hi) hr' (by rw [← e.turn]; exact ht)
  have h2 : lowS k c i.θ = lowS k c' i.θ := by unfold lowS; rw [e.turn, e.h hr.1]
  rw [e.strand hr.1, h2, e.turn]
  exact h1

variable {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **The strands of the changed words are the strands of the run.** -/
theorem ae_low (hk : flowing k) (ha : b.permits k u) (h : Inv P k b u c n d Φ γ) :
    ∀ᵐ ω ∂P, Low k u (c ω) := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_low h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  set S := Φ (d ω₀)
  suffices hS : ∀ᵐ ω ∂fib P d ω₀, Low k u (S.out ω) by
    filter_upwards [a1.2.1, hS] with ω e1 e2
    exact Same.low e1 e2
  by_cases hex : ∃ i, u[S.idx]? = some i ∧ S.done = false ∧ (S.turn k i).ready ∧ TieW (S.turn k i)
  swap
  · exact Eventually.of_forall fun ω i hi hr ht => absurd ⟨i, hi, hr.1, hr.2, ht⟩ hex
  obtain ⟨i, hi, hd, hr, hT⟩ := hex
  have hmem : i ∈ u := List.mem_of_getElem? hi
  have hr' : (Gw (cw k) (S.turn k i)).ready := hT.ready.2 hr
  have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit k < (S.turn k i).cum s |x| := fun s x hx =>
    (a1.2.2.sst.conf hd).1.crit hk.1 ha hmem hx
  have hg := ae_good_strand hk ha a1.2.2 hd hmem hr
  have hsrc : (fib P d ω₀).map (S.src k i) = (S.turn k i).field k := by
    have h1 := congrArg (Measure.map Prod.snd) (strand_law hk a1.2.2 hd hr)
    rwa [Measure.map_map measurable_snd ((a1.2.2.sst.meas_strand hd i).prodMk (a1.2.2.sst.meas_src hd i)),
      N37_3.coupled_snd hk.1 hr.1] at h1
  have hF : (Gw (cw k) (S.turn k i)).field k = (S.turn k i).field k := by
    rw [← N37_3.paired_snd hk.1 hr'.1, ← N37_3.paired_snd hk.1 hr.1,
      N33_1FinBd.paired_eq_of_heights hk.1 hr'.1 hr.1 (S := ∅) finite_empty fun y _ => by rw [hT.heights]]
  have hm : AEMeasurable (S.src k i) (fib P d ω₀) := (a1.2.2.sst.meas_src hd i).aemeasurable
  have h4 : ∀ᵐ ω ∂fib P d ω₀, N8_3Fin.Same (sampleStage (k, S.turn k i, S.src k i ω))
      (sampleStage (k, Gw (cw k) (S.turn k i), S.src k i ω)) := by
    have h5 := N47_2FinTip.sample_congr hk hr hr' (hT.heights k).symm
    rw [← hsrc] at h5
    exact ae_of_ae_map hm h5
  have h6 : ∀ᵐ ω ∂fib P d ω₀, Good k (Gw (cw k) (S.turn k i)) (sampleStage (k, Gw (cw k) (S.turn k i), S.src k i ω)) := by
    have h5 := ae_good hk hr' fun s x hx => by rw [hT.cum]; exact hcr s x hx
    have h7 : (fib P d ω₀).map (fun ω => sampleStage (k, Gw (cw k) (S.turn k i), S.src k i ω)) =
        stageLaw k (Gw (cw k) (S.turn k i)) := by
      have hG : Measurable fun g : HField => sampleStage (k, Gw (cw k) (S.turn k i), g) :=
        sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [show (fun ω => sampleStage (k, Gw (cw k) (S.turn k i), S.src k i ω)) = (fun g : HField =>
        sampleStage (k, Gw (cw k) (S.turn k i), g)) ∘ S.src k i from rfl, ← Measure.map_map hG (a1.2.2.sst.meas_src hd i), hsrc,
        ← hF, ← N37_3.coupled_snd hk.1 hr'.1, Measure.map_map hG measurable_snd, ← N15_6.coupled_fst hk.1 hr'.1]
      exact Measure.map_congr (sampler.2 k ⟨hk.1, hk.2.le⟩ _ hr')
    rw [← h7] at h5
    refine ae_of_ae_map ?_ h5
    exact (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk (a1.2.2.sst.meas_src hd i)))).aemeasurable
  filter_upwards [hg, h4, h6] with ω e1 e2 e3 j hj hjr hjt
  have hj' : u[S.idx]? = some j := hj
  rw [hi] at hj'
  obtain rfl := Option.some_injective _ hj'
  have e4 : lowS k (S.out ω) i.θ = S.strand k i ω := (stage_eq e1.ok.reg e3.ok.reg e2 e1.ok.pos).symm
  refine ⟨⟨hr'.1, e3⟩, ?_⟩
  rw [e4]
  exact ⟨rfl, fun q => ⟨rfl, rfl⟩⟩

/-- The state launches a strand which is cut at a finite time. -/
def Goes (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∃ i, u[c.index]? = some i ∧ c.state.runs k i.θ ∧ ftime c k i < ⊤

theorem Goes.not_ended {c : Outward} (h : Goes k u c) : ¬ c.ended u := by
  obtain ⟨i, h1, h2, -⟩ := h
  rintro (h3 | h3)
  · rw [h2.1] at h3; exact Bool.false_ne_true h3
  · rw [List.getElem?_eq_none h3] at h1; exact absurd h1 (by simp)

/-- **One step keeps the relation.** -/
theorem Rb.step {c c' : Outward} (h : Rb k c c') (hg : Goes k u c) (hl : Low k u c) (hL : N42_1Fin.Launch k u c) :
    Rb k (c.step k u) (c'.step k (lower u)) := by
  have h0 := hg.not_ended
  obtain ⟨i, h1, h2, h3⟩ := hg
  have h4 := hL i h1 h2
  have h5 : c'.state.strand k (i.θ - π) = c.state.strand k i.θ :=
    (h.strand h2.1 i.θ).trans (hl.eq h1 h2 (h.tie _) h4)
  have h6 : (lower u)[c'.index]? = some (lowT i) := by
    unfold lower; rw [h.idx, List.getElem?_map, h1]; rfl
  rw [step_flow h0 h1 h2, step_flow (fun h7 => h0 (h.ended.1 h7)) h6 ((h.runs i.θ).2 h2)]
  exact h.flow h4.ok.reg h4.ok.pos h2.1 h5 h3

/-- **The run of the lowered plan almost surely has the same states**, as long as all pieces are regular. -/
theorem ae_rb {b' : Steps} (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u)
    (h0 : ∀ g, Rb k (Outward.atStage k b u g 0) (Outward.atStage k b' (lower u) (shift g (π * chi k)) 0)) :
    ∀ᵐ g ∂b.law, ∀ n, (∀ m < n, Goes k u (Outward.atStage k b u g m)) →
      Rb k (Outward.atStage k b u g n) (Outward.atStage k b' (lower u) (shift g (π * chi k)) n) := by
  have := prob_law hk hb
  have h1 : ∀ᵐ g ∂b.law, ∀ n, Low k u (Outward.atStage k b u g n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
    exact ae_low hk ha h
  filter_upwards [h1, ae_path hk hb hu ha] with g a1 a2 n
  induction n with
  | zero => exact fun _ => h0 g
  | succ n ih =>
    intro hn
    rw [atStage_succ, atStage_succ]
    exact (ih fun m hm => hn m (hm.trans n.lt_succ_self)).step (hn n n.lt_succ_self) (a1 n) (a2.2 n)

end IGBlueprint.Lib.N42_4Fin
