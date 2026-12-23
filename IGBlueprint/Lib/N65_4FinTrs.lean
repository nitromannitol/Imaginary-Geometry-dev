import IGBlueprint.Lib.N65_4FinTrn
import IGBlueprint.Lib.N47_3FinRun

/-!
# Node 65.4: the walks behind the slit of a candidate whose turns read the log of the slit

65.1 gives the walk to the cut as the program `after v L.log` behind the slit `L`, with `v` fixed before the sample. `inv_transferL`: a property which holds
almost surely for fixed data and each fixed log holds at the tip with the log of the tip. `inv_runL`: the stages are measurable and good.
`slit_launchAt`: behind such a walk a strand with any fixed angle lies in a given set of full measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_3Fin (after pre pre_step after_valid after_permits shiftT)

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **Almost sure properties of fixed data and a fixed log hold at the tip.** -/
theorem inv_transferL (hk : 0 < k) (h : Inv P k b u c n d Φ γ) {G : Steps → Prop} {q : WordLog → Steps → HField → Prop}
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → G ((c ω).stepMean k))
    (hq : ∀ l, ∀ b' : Steps, b'.valid → G b' → ∀ᵐ g ∂b'.law, q l b' g)
    (hN : NullMeasurableSet {ω | (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h} P) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [inv_fiber hk h, hG, h.fibers, h.same] with ω₀ a1 a2 a3 a4
  by_cases hd : (c ω₀).state.done = false
  · obtain ⟨b1, b2, b3, b4⟩ := a1 hd
    have h1 := hq (c ω₀).log _ (tipSteps_valid _ _) (a2 hd)
    rw [← stepMean_eq, ← b4] at h1
    filter_upwards [b1, ae_of_ae_map b3.aemeasurable h1] with ω e1 e2 e3
    have e4 : (c ω).stepMean k = (c ω₀).stepMean k := by
      rw [stepMean_eq, stepMean_eq, e1.w, e1.l, b2.w, b2.l]; rfl
    rw [e4, e1.h e3, show (c ω).log = (c ω₀).log from e1.log.trans b2.log.symm]
    exact e2
  · filter_upwards [a3.2.1] with ω e1 e2
    exact absurd (a4.done.trans (e1.done.symm.trans e2)) hd

/-- The stage `m` behind the tip, with the log of the tip in front. -/
def runL (k : ℝ) (v : BoundaryPlan) (c : Outward) (m : ℕ) : Outward := pre c.log (runOf k (after v c.log) c m)

theorem runL_succ (m : ℕ) (x : Outward) : runL k v x (m + 1) = (runL k v x m).step k v := by
  unfold runL
  rw [pre_step, show runOf k (after v x.log) x (m + 1) = (runOf k (after v x.log) x m).step k (after v x.log) from atStage_succ m]

omit [IsProbabilityMeasure P] [StandardBorelSpace C] in
/-- A null-measurable set of the live samples. -/
theorem null_live {p : HField → Prop} (h : Inv P k b u c n d Φ γ)
    (h1 : NullMeasurableSet {ω | p ω} (P.restrict {ω | (c ω).state.done = false})) :
    NullMeasurableSet {ω | (c ω).state.done = false → p ω} P := by
  have hE := inv_live h
  obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
  have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ p ω) := by
    have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
    exact this
  refine (hE.compl.union ht.nullMeasurableSet).congr ?_
  filter_upwards [h2] with ω e1
  refine propext ?_
  show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
  by_cases e : (c ω).state.done = false
  · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
  · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩

/-- **The stages behind the tip are measurable and good.** -/
theorem inv_runL (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    MO (fun ω => runL k v (c ω) m) (P.restrict {ω | (c ω).state.done = false}) ∧
      ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) ∧
        N42_1Fin.Launch k v (runL k v (c ω) m) := by
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ (inv_live h)
  have hmild : ∀ {m}, (∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m)) →
      ∀ᵐ ω ∂Q, Mild (runL k v (c ω) m) := fun hs => by
    filter_upwards [hac.ae_le hs, hlive] with ω e1 e2
    exact (mild_of (e1 e2) : Mild (runOf k (after v (c ω).log) (c ω) _))
  have key : ∀ m, MO (fun ω => runL k v (c ω) m) Q →
      (∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m)) →
      ∀ᵐ ω ∂P, (c ω).state.done = false → N42_1Fin.Launch k v (runL k v (c ω) m) := by
    intro m hm hs
    have h1 : NullMeasurableSet {ω | N42_1Fin.Launch k v (runL k v (c ω) m)} Q := mild_launch hm (hmild hs)
    refine inv_transferL (q := fun l b' g => N42_1Fin.Launch k v (pre l (Outward.atStage k b' (after v l) g m))) hk.1 h hG
      (fun l b' hb' hp => (ae_path hk hb' (after_valid hv l) (after_permits hp l)).mono fun g hg =>
        N47_3Fin.pre_launch.2 (hg.launch m)) (null_live h h1)
  induction m with
  | zero =>
    have h0 := runOf_mo_zero hk.1 v (h.mo.mono hac) hlive
    have h1 : MO (fun ω => runL k v (c ω) 0) Q :=
      ⟨(h.mo.log.mono_ac hac).congr (Eventually.of_forall fun ω => (List.append_nil _).symm), h0.idx, h0.last, h0.done, h0.w, h0.past, h0.chart, h0.fld⟩
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) 0) :=
      Eventually.of_forall fun ω _ => st_initial hk (tipSteps_valid _ _)
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key 0 h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩
  | succ m ih =>
    have he : (fun ω => runL k v (c ω) (m + 1)) = fun ω => (runL k v (c ω) m).step k v := funext fun ω => runL_succ m _
    have h1 : MO (fun ω => runL k v (c ω) (m + 1)) Q := by
      rw [he]
      refine mo_step hk hv.2.1 ih.1 (hmild (ih.2.mono fun ω e1 e2 => (e1 e2).1)) ?_
      filter_upwards [hac.ae_le ih.2, hlive] with ω e1 e2
      exact (e1 e2).2
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) (m + 1)) := by
      filter_upwards [ih.2] with ω e1 e2
      rw [show runOf k (after v (c ω).log) (c ω) (m + 1) = (runOf k (after v (c ω).log) (c ω) m).step k (after v (c ω).log) from atStage_succ m]
      exact (e1 e2).1.step hk (after_valid hv _).2.2 fun i hi hr => ((N47_3Fin.pre_launch.1 (e1 e2).2) i hi hr).ok
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key _ h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩

/-- **A strand with any fixed angle behind the tip.** -/
theorem inv_launchAt {φ : ℝ} {E : Set (Word × (Stage × HField))} (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → ∀ m, LaunchAt k φ E (runOf k (after v (c ω).log) (c ω) m) := by
  have key : ∀ m, ∀ᵐ ω ∂P, (c ω).state.done = false → LaunchAt k φ E (runL k v (c ω) m) := fun m =>
    inv_transferL (q := fun l b' g => LaunchAt k φ E (pre l (Outward.atStage k b' (after v l) g m))) hk.1 h hG
      (fun l b' hb' hp => (ae_launchAt hk hb' (after_valid hv l) (after_permits hp l) hE hf).mono fun g hg => hg m)
      (null_live h (null_launchAt hE (inv_runL hk hv h hG m).1))
  filter_upwards [ae_all_iff.2 key] with ω e1 e2 m
  exact e1 m e2

/-- **The strands behind the cut of 65.1.** `s` is the side of the cut `τ`, `φ` is any fixed angle. -/
theorem slit_launchAt {K : ℝ} {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {τ : BoundaryTurn} {s : Side}
    (hτ : τ.valid) (hs : τ.θ = s.θ) (φ : ℝ) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ m, LaunchAt (dual K) φ E (runOf (dual K) [shiftT (d.slit K w g).log τ] (d.slit K w g) m) := by
  have hk := dual_flowing hK
  have hv : BoundaryPlan.valid [τ] := ⟨by simp, fun i hi => by rw [List.mem_singleton.1 hi]; exact hτ, fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le⟩
  have := prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 := inv_launchAt (φ := φ) hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => by
    rw [List.mem_singleton.1 hi]
    intro σ x hx hm
    have h2 := a hl _ (side_mem s) σ x hx hm
    unfold Steps.reading at h2 ⊢
    rw [hs]; exact h2) hE hf
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha
  exact a1 (live_of_available (K := K) (w := w) a2 ha)

end IGBlueprint.Lib.N65_4Fin
