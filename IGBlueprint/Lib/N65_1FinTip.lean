import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_3FinRun

/-!
# Node 65.1: almost sure facts about the states of a program behind a slit

`Ev q`: the set of `q` is null-measurable for every finite law. `state_ae`: a property which holds for the word of the state, every log and almost every field
with the law of the word holds at every live stage of a program. `runL`: the program which starts at the tip of a slit and reads the log of the
slit first. `slit_state`: the same for its stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Skel Same Inv FibOK fib gfld gfld_live MO St st_initial step_ended aem_Yf Yf prob_law ae_path inv_all measurable_shiftU atStage_succ)
open IGBlueprint.Lib.N47_2Fin (tipSteps tipSteps_valid stepMean_eq runOf_mo_zero runOf inv_live slit_inv slit_ae slit_permits slitField permits_mono dual_flowing moved_valid mild_launch mo_step Mild mild_of plan_angles profile_valid profile_permits)
open IGBlueprint.Lib.N47_3Fin (after shiftT after_valid after_permits pre pre_step pre_launch)

/-- What an almost sure property of a state may read: the word, the log and the field. -/
abbrev StateData := (Word × WordLog) × HField

/-- The property is null-measurable for every finite law. -/
def Ev (q : StateData → Prop) : Prop := ∀ μ : Measure StateData, IsFiniteMeasure μ → NullMeasurableSet {x | q x} μ

variable {q : StateData → Prop}

/-- The data of a state. -/
def dat (k : ℝ) (c : Outward) : StateData := ((c.state.w, c.log), shift c.state.h (c.state.last * chi k))

section Inv

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- The event of a property of the live states is null-measurable. -/
theorem null_state {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q] {c : Ω → Outward} (h : MO c Q) (hq : Ev q) :
    NullMeasurableSet {ω | (c ω).state.done = false → q (dat k (c ω))} Q := by
  have h1 : AEMeasurable (fun ω => (((c ω).state.w, (c ω).log), shift (gfld (c ω)) ((c ω).state.last * chi k))) Q :=
    (h.w.prodMk h.log).prodMk (measurable_shiftU.comp_aemeasurable (h.fld.prodMk (h.last.mul_const (chi k))))
  have h2 : NullMeasurableSet {ω | q (((c ω).state.w, (c ω).log), shift (gfld (c ω)) ((c ω).state.last * chi k))} Q :=
    (hq _ (Measure.isFiniteMeasure_map Q _)).preimage ⟨h1.measurable_mk, by rw [Measure.map_congr h1.ae_eq_mk]⟩ |>.congr
      (h1.ae_eq_mk.mono fun ω e => propext (by
        show q (h1.mk _ ω) ↔ q _
        rw [← e]))
  have h3 : NullMeasurableSet {ω | (c ω).state.done = false} Q := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  refine (h3.compl.union h2).congr (Eventually.of_forall fun ω => propext ?_)
  show (¬ _ ∨ q _) ↔ (_ → q (dat k (c ω)))
  by_cases hd : (c ω).state.done = false
  · have e : dat k (c ω) = (((c ω).state.w, (c ω).log), shift (gfld (c ω)) ((c ω).state.last * chi k)) := by
      unfold dat; rw [gfld_live hd]
    rw [e]
    exact ⟨fun h _ => h.resolve_left fun h' => h' hd, fun h => Or.inr (h hd)⟩
  · exact ⟨fun _ h => absurd h hd, fun _ => Or.inl hd⟩

/-- **A property of words, logs and fields holds at a live stage.** -/
theorem state_ae (h : Inv P k b u c n d Φ γ) (hq : Ev q) (hf : ∀ w l, w.ordered → ∀ᵐ g ∂w.field k, q ((w,l),g)) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → q (dat k (c ω)) := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_state h.mo hq).compl ?_
  filter_upwards [h.fibers] with ω₀ ⟨_, a1, a2⟩
  by_cases hd : (Φ (d ω₀)).done = false
  · have hm := a2.sst.meas_fld hd
    have h1 := hf (Φ (d ω₀)).w (Φ (d ω₀)).log ((a2.sst.st.live hd).1.ord)
    rw [← a2.field hd] at h1
    filter_upwards [a1, ae_of_ae_map ((N42_1Fin.measurable_shift _).comp hm).aemeasurable h1] with ω e1 e2 e3
    unfold dat
    rw [e1.w, e1.log, e1.l, e1.h e3]
    exact e2
  · filter_upwards [a1] with ω e1 e2
    exact absurd (e1.done.symm.trans e2) hd

/-- The stage `m` of the program `v` behind the slit `c`, which reads the log of `c` first. -/
def runL (k : ℝ) (v : BoundaryPlan) (c : Outward) (m : ℕ) : Outward :=
  (fun x : Outward => x.step k v)^[m] ⟨(Outward.initial k (c.stepMean k) c.state.h).state, c.log, 0⟩

theorem runL_eq (c : Outward) (m : ℕ) : runL k v c m = pre c.log (Outward.atStage k (c.stepMean k) (after v c.log) c.state.h m) := by
  induction m with
  | zero => unfold runL pre; simp [Outward.atStage, Outward.initial]
  | succ m ih =>
    rw [atStage_succ, ← pre_step, ← ih]
    unfold runL
    rw [Function.iterate_succ_apply']

theorem runL_succ (c : Outward) (m : ℕ) : runL k v c (m + 1) = (runL k v c m).step k v := by
  unfold runL; rw [Function.iterate_succ_apply']

/-- Almost sure properties of fixed data and a fixed log hold at the tip. -/
theorem inv_transferL (hk : 0 < k) (h : Inv P k b u c n d Φ γ) {G : Steps → Prop} {q : WordLog → Steps → HField → Prop}
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → G ((c ω).stepMean k))
    (hq : ∀ (l : WordLog) (b' : Steps), b'.valid → G b' → ∀ᵐ g ∂b'.law, q l b' g)
    (hN : NullMeasurableSet {ω | (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h} P) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [N47_2Fin.inv_fiber hk h, hG, h.fibers, h.same] with ω₀ a1 a2 a3 a4
  by_cases hd : (c ω₀).state.done = false
  · obtain ⟨b1, b2, b3, b4⟩ := a1 hd
    have h1 := hq (c ω₀).log _ (tipSteps_valid _ _) (a2 hd)
    rw [← stepMean_eq, ← b4] at h1
    filter_upwards [b1, ae_of_ae_map b3.aemeasurable h1] with ω e1 e2 e3
    have e4 : (c ω).stepMean k = (c ω₀).stepMean k := by
      rw [stepMean_eq, stepMean_eq, e1.w, e1.l, b2.w, b2.l]; rfl
    have e5 : (c ω).log = (c ω₀).log := by rw [e1.log, b2.log]; rfl
    rw [e4, e5, e1.h e3]
    exact e2
  · filter_upwards [a3.2.1] with ω e1 e2
    exact absurd (a4.done.trans (e1.done.symm.trans e2)) hd

/-- The stages behind the slit are measurable, and the launched strands are good. -/
theorem inv_runL (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    MO (fun ω => runL k v (c ω) m) (P.restrict {ω | (c ω).state.done = false}) ∧
      ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log)
        (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h m) ∧ N42_1Fin.Launch k v (runL k v (c ω) m) := by
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hE := inv_live h
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  have hmild : ∀ {ω m}, St k ((c ω).stepMean k) (after v (c ω).log)
      (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h m) → Mild (runL k v (c ω) m) := fun {ω m} e => by
    have h1 := mild_of e
    rw [runL_eq]; exact h1
  have key : ∀ m, MO (fun ω => runL k v (c ω) m) Q →
      (∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log)
        (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h m)) →
      ∀ᵐ ω ∂P, (c ω).state.done = false → N42_1Fin.Launch k v (runL k v (c ω) m) := by
    intro m hm hs
    have h1 : NullMeasurableSet {ω | N42_1Fin.Launch k v (runL k v (c ω) m)} Q := by
      refine mild_launch hm ?_
      filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le hs, hlive] with ω e1 e2
      exact hmild (e1 e2)
    have h5 := inv_transferL (q := fun l b' g => N42_1Fin.Launch k v (pre l (Outward.atStage k b' (after v l) g m))) hk.1 h hG
      (fun l b' hb' hp => (ae_path hk hb' (after_valid hv l) (after_permits hp l)).mono fun g hg => pre_launch.2 (hg.launch m)) ?_
    · filter_upwards [h5] with ω e1 e2
      rw [runL_eq]; exact e1 e2
    obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ N42_1Fin.Launch k v (runL k v (c ω) m)) := by
      have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
      exact this
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    rw [← runL_eq]
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
  induction m with
  | zero =>
    have h0 := runOf_mo_zero hk.1 v (h.mo.mono Measure.restrict_le_self.absolutelyContinuous) hlive
    have h1 : MO (fun ω => runL k v (c ω) 0) Q :=
      ⟨h.mo.log.mono_ac Measure.restrict_le_self.absolutelyContinuous, h0.idx, h0.last, h0.done, h0.w, h0.past, h0.chart, h0.fld⟩
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log)
        (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h 0) :=
      Eventually.of_forall fun ω _ => st_initial hk (tipSteps_valid _ _)
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key 0 h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩
  | succ m ih =>
    have he : (fun ω => runL k v (c ω) (m + 1)) = fun ω => (runL k v (c ω) m).step k v := funext fun ω => runL_succ _ m
    have h1 : MO (fun ω => runL k v (c ω) (m + 1)) Q := by
      rw [he]
      have h3 : ∀ᵐ ω ∂Q, St k ((c ω).stepMean k) (after v (c ω).log)
          (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h m) ∧ N42_1Fin.Launch k v (runL k v (c ω) m) := by
        filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le ih.2, hlive] with ω e1 e2
        exact e1 e2
      exact mo_step hk hv.2.1 ih.1 (h3.mono fun ω e => hmild e.1) (h3.mono fun ω e => e.2)
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log)
        (Outward.atStage k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h (m + 1)) := by
      filter_upwards [ih.2] with ω e1 e2
      obtain ⟨e3, e4⟩ := e1 e2
      rw [runL_eq] at e4
      rw [atStage_succ m]
      exact e3.step hk (after_valid hv _).2.2 fun i hi hr => (pre_launch.1 e4 i hi hr).ok
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key _ h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩

/-- **A property of words, logs and fields holds at the stages behind the slit.** -/
theorem runL_state (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (hq : Ev q)
    (hf : ∀ w l, w.ordered → ∀ᵐ g ∂w.field k, q ((w,l),g)) (m : ℕ) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → (runL k v (c ω) m).state.done = false → q (dat k (runL k v (c ω) m)) := by
  have hE := inv_live h
  have h5 := inv_transferL (q := fun l b' g => (pre l (Outward.atStage k b' (after v l) g m)).state.done = false →
      q (dat k (pre l (Outward.atStage k b' (after v l) g m)))) (G := fun b' => b'.permits k v) hk.1 h hG (fun l b' hb' hp => ?_) ?_
  · filter_upwards [h5] with ω e1 e2
    rw [runL_eq]; exact e1 e2
  · have := prob_law hk hb'
    obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb' (after_valid hv l) (after_permits hp l) m
    refine state_ae (q := fun x => q ((x.1.1, l ++ x.1.2), x.2)) hI (fun μ hμ => ?_) fun w r hw => hf w (l ++ r) hw
    have hm : Measurable fun x : StateData => (((x.1.1, l ++ x.1.2), x.2) : StateData) :=
      ((measurable_fst.comp measurable_fst).prodMk (N42_1Fin.measurable_append measurable_const (measurable_snd.comp measurable_fst))).prodMk measurable_snd
    exact (hq (μ.map _) (Measure.isFiniteMeasure_map μ _)).preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩
  · have h1 := null_state (k := k) (inv_runL hk hv h hG m).1 hq
    obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ ((runL k v (c ω) m).state.done = false → q (dat k (runL k v (c ω) m)))) := by
      have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
      exact this
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    rw [← runL_eq]
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩

end Inv

/-! ### The slit of a candidate -/

variable {K : ℝ} {w : Word} {d : Candidate}

/-- **At every live stage behind the slit of a candidate.** -/
theorem slit_state (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {v : BoundaryPlan} (hv : v.valid)
    (hp : ∀ i ∈ v, ∃ s : Side, i.θ = s.θ) (hq : Ev q) (hf : ∀ w l, w.ordered → ∀ᵐ g ∂w.field (dual K), q ((w,l),g)) (m : ℕ) :
    ∀ᵐ g ∂w.field K, (d.slit K w g).state.done = false → (runL (dual K) v (d.slit K w g) m).state.done = false →
      q (dat (dual K) (runL (dual K) v (d.slit K w g) m)) := by
  have hk := dual_flowing hK
  have := prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  refine slit_ae hK hw hd (runL_state hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => ?_) hq hf m)
  obtain ⟨s, hs⟩ := hp i hi
  have h1 := a hl (foreverTurn s.θ s) (N47_2Fin.side_mem s)
  rw [hs]; exact h1

theorem slit_launch (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {v : BoundaryPlan} (hv : v.valid) (hp : ∀ i ∈ v, ∃ s : Side, i.θ = s.θ) (m : ℕ) :
    ∀ᵐ g ∂w.field K, (d.slit K w g).state.done = false → St (dual K) ((d.slit K w g).stepMean (dual K)) (after v (d.slit K w g).log)
        (Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) (after v (d.slit K w g).log) (d.slit K w g).state.h m) ∧
          N42_1Fin.Launch (dual K) v (runL (dual K) v (d.slit K w g) m) := by
  have hk := dual_flowing hK
  have := prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  refine slit_ae hK hw hd (inv_runL hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => ?_) m).2
  obtain ⟨s, hs⟩ := hp i hi
  have h1 := a hl (foreverTurn s.θ s) (N47_2Fin.side_mem s)
  rw [hs]; exact h1

end IGBlueprint.Lib.N65_1Fin
