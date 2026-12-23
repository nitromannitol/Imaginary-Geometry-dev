import IGBlueprint.Lib.N47_2FinSliPer

/-!
# Node 47.2: the slit

**`slitStep : SlitStep`**. The outward program of the candidate runs in a field with boundary data (`slit_law`) for which its turns and
the two turns `∓π/2` of the boundary walks are permitted (`profile_permits`). So node 42.1 gives the chart and the slit, and the two
walks at the tip run on exposed boundary only (`run_off`).
`slit_transfer`: a property which holds for the field of every fixed step data that permit the two walks holds at the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k K : ℝ} {b : Steps} {u v : BoundaryPlan} {w : Word}

/-! ### Plans -/

/-- The turns of the two walks at the tip. -/
def tipPlan : BoundaryPlan := [foreverTurn (Side.θ .left) .left, foreverTurn (Side.θ .right) .right]

theorem forever_valid (θ : ℝ) (s : Side) : (foreverTurn θ s).valid :=
  ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

theorem abs_θ (s : Side) : |s.θ| ≤ π / 2 := by
  cases s <;> simp only [Side.θ, Side.sign] <;> rw [abs_le] <;> constructor <;> linarith [Real.pi_pos]

theorem mem_tipPlan {i : BoundaryTurn} (hi : i ∈ tipPlan) : ∃ s : Side, i = foreverTurn s.θ s := by
  unfold tipPlan at hi
  rw [List.mem_cons, List.mem_singleton] at hi
  exact hi.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

theorem side_mem (s : Side) : foreverTurn s.θ s ∈ tipPlan := by
  cases s <;> simp [tipPlan]

theorem plan_valid (hu : u ≠ []) (h1 : ∀ i ∈ u, i.valid) (h2 : ∀ i ∈ u, |i.θ| ≤ π / 2) : u.valid :=
  ⟨hu, h1, fun i hi j hj => by
    have a1 := abs_le.1 (h2 i hi)
    have a2 := abs_le.1 (h2 j hj)
    rw [abs_le]; constructor <;> linarith⟩

theorem tipPlan_valid : tipPlan.valid :=
  plan_valid (by simp [tipPlan]) (fun i hi => by obtain ⟨s, rfl⟩ := mem_tipPlan hi; exact forever_valid _ _)
    fun i hi => by obtain ⟨s, rfl⟩ := mem_tipPlan hi; exact abs_θ s

theorem side_valid (s : Side) : BoundaryPlan.valid [foreverTurn s.θ s] :=
  plan_valid (by simp) (fun i hi => by rw [List.mem_singleton.1 hi]; exact forever_valid _ _)
    fun i hi => by rw [List.mem_singleton.1 hi]; exact abs_θ s

/-- Up to its end a program runs as any longer one. -/
theorem atStage_append (h : HField) (n : ℕ) (hn : ∀ m < n, ¬ (Outward.atStage k b u h m).ended u) :
    Outward.atStage k b (u ++ v) h n = Outward.atStage k b u h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := hn n (Nat.lt_succ_self n)
    rw [atStage_succ, atStage_succ, ih fun m hm => hn m (hm.trans (Nat.lt_succ_self n))]
    set c := Outward.atStage k b u h n
    have h2 : c.index < u.length := by
      unfold Outward.ended at h1; push Not at h1; exact h1.2
    have h3 : ¬ c.ended (u ++ v) := by
      unfold Outward.ended at h1 ⊢
      push Not at h1 ⊢
      exact ⟨h1.1, h1.2.trans_le (by simp)⟩
    unfold Outward.step
    rw [ite_eq_right h1, ite_eq_right h3, List.getElem?_append_left h2]

theorem result_append (h : HField) : ∃ n, Outward.atStage k b (u ++ v) h n = Outward.result k b u h :=
  ⟨Outward.count k b u h, atStage_append h _ fun _ hm => Nat.notMem_of_lt_sInf hm⟩

theorem fit_mono {f : SphereMap} {q : Curve} {l : ℝ} (h : Fit k b u f q w l) (huv : ∀ i ∈ v, i ∈ u) : Fit k b v f q w l :=
  ⟨h.geo, h.ord, h.vis, h.flank.imp fun _ hS => ⟨hS.1, fun s x hx hn hq i hi => hS.2 s x hx hn hq i (huv i hi)⟩, h.mrk⟩

/-- **Permitted turns stay permitted at the tip.** -/
theorem tip_permits (hk : 0 < k) {c : Outward} (h : Fit k b u c.state.chart c.state.past c.state.w c.state.last)
    (ha : b.permits k u) : (c.stepMean k).permits k u := by
  intro i hi s x hx hm
  have h1 := h.crit hk ha hi hx
  have h2 : x ∉ c.state.w.marks := by
    rw [stepMean_eq, ← Finset.mem_coe, tipSteps_changes] at hm; exact hm
  rw [cum_heights hk (turnW_ordered h.ord _) hx (by rw [turnW_marks]; exact h2), turnW_heights hk _ _ (ray_ne hx)] at h1
  unfold Steps.reading
  rw [stepMean_eq, tipSteps_value]
  have h3 : c.state.w.heights k x - c.state.last * chi k + i.θ * chi k =
    c.state.w.heights k x + (i.θ - c.state.last) * chi k := by ring
  rw [h3]
  refine lt_of_eq_of_lt ?_ h1
  unfold avoid IGBlueprint.crit; ring

/-! ### The slit of a candidate -/

variable {d : Candidate}

theorem slit_eq (d : Candidate) (K : ℝ) (w : Word) (g : HField) :
    d.slit K w g = Outward.result (dual K) ((d.profile K w).moved d.x) d.plan (slitField d K g) := rfl

theorem plan_angles (hd : d.valid K w) : ∀ i ∈ d.plan, |i.θ| ≤ π / 2 := fun i hi =>
  abs_le.2 ⟨(hd.2.2.1.2 i hi).1.le, (hd.2.2.1.2 i hi).2.le⟩

theorem long_angles (hd : d.valid K w) : ∀ i ∈ d.plan ++ tipPlan, |i.θ| ≤ π / 2 := fun i hi => by
  rcases List.mem_append.1 hi with h | h
  · exact plan_angles hd i h
  · obtain ⟨s, rfl⟩ := mem_tipPlan h; exact abs_θ s

theorem long_valid (hd : d.valid K w) : (d.plan ++ tipPlan).valid :=
  plan_valid (by simp [tipPlan]) (fun i hi => (List.mem_append.1 hi).elim (hd.2.2.1.1.2.1 i) (tipPlan_valid.2.1 i)) (long_angles hd)

/-- The outward state at the tip, for the longer plan. -/
theorem slit_state (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, St (dual K) ((d.profile K w).moved d.x) (d.plan ++ tipPlan)
      (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h) := by
  filter_upwards [ae_path (dual_flowing hK) (moved_valid (profile_valid d K w) _) (long_valid hd)
    (profile_permits hK hw hd (long_angles hd))] with h hh
  obtain ⟨n, hn⟩ := result_append (k := dual K) (b := (d.profile K w).moved d.x) (u := d.plan) (v := tipPlan) h
  rw [← hn]
  exact hh.st n

/-- The invariant of node 42.1 at the end of the program. -/
theorem slit_inv (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (e : HField → C) (Φ : C → Skel) (γ : WordLog → C) (n : ℕ),
      Inv ((d.profile K w).moved d.x).law (dual K) ((d.profile K w).moved d.x) d.plan
        (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan) n e Φ γ := by
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have hu := hd.2.2.1.1
  have ha := profile_permits hK hw hd (plan_angles hd)
  obtain ⟨C, m1, m2, e, Φ, γ, h⟩ := inv_all hk hb hu ha (bound ((d.profile K w).moved d.x) d.plan)
  exact ⟨C, m1, m2, e, Φ, γ, _, h.congr ((ae_path hk hb hu ha).mono fun h e => (result_eq hk hu.2.2 e).symm)⟩

/-- Statements about the field of the slit, back in the field of the word. -/
theorem slit_ae (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {p : HField → Prop}
    (h : ∀ᵐ h ∂((d.profile K w).moved d.x).law, p h) : ∀ᵐ g ∂w.field K, p (slitField d K g) := by
  obtain ⟨h1, h2⟩ := slit_law (K := K) (by linarith) hw.1.1 d hd.1 hd.2.1
  rw [← h2] at h
  exact ae_of_ae_map h1.aemeasurable h

theorem live_of_available {g : HField} (hs : St k b u (d.slit K w g)) (h : d.available K w g) :
    (d.slit K w g).state.done = false := by
  by_contra hn
  rw [Bool.not_eq_false] at hn
  have h1 := hs.dead hn
  have h2 : (d.slit K w g).state.past.finish ∈ half := h.1
  rw [h1] at h2
  obtain ⟨z, -, h2⟩ := h2
  exact OnePoint.coe_ne_infty z h2

theorem slit_permits (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, let c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h
      c.state.done = false → (c.stepMean (dual K)).permits (dual K) tipPlan := by
  filter_upwards [slit_state hK hw hd] with h hs c hl i hi
  exact tip_permits (dual_flowing hK).1 (hs.live hl).1 (profile_permits hK hw hd (long_angles hd)) i
    (List.mem_append_right _ hi)

/-- **Transfer to the tip** of a property of the fields of fixed step data. -/
theorem slit_transfer (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {q : Steps → HField → Prop}
    (hq : ∀ b', b'.valid → b'.permits (dual K) tipPlan → ∀ᵐ g ∂b'.law, q b' g)
    (hN : NullMeasurableSet {h | (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.done = false →
      q ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).stepMean (dual K))
        (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.h} ((d.profile K w).moved d.x).law) :
    ∀ᵐ g ∂w.field K, d.available K w g → q ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h := by
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 := inv_transfer hk.1 hI (slit_permits hK hw hd) (fun b' hb' hp => hq b' hb' hp) hN
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha
  exact a1 (live_of_available (K := K) (w := w) a2 ha)

theorem permits_mono (h : b.permits k u) (huv : ∀ i ∈ v, i ∈ u) : b.permits k v := fun i hi => h i (huv i hi)

theorem side_sub (s : Side) : ∀ i ∈ [foreverTurn s.θ s], i ∈ tipPlan := fun i hi => by
  rw [List.mem_singleton.1 hi]; exact side_mem s

/-- The runs of the two walks at the tip are good. -/
theorem slit_path (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (s : Side) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, let c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h
      c.state.done = false → N42_1Fin.Path (dual K) (c.stepMean (dual K)) [foreverTurn s.θ s] c.state.h := by
  have hk := dual_flowing hK
  have := prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  exact inv_path hk (side_valid s) hI ((slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s))

/-- **SlitStep** of node 47.2. -/
theorem slitStep : SlitStep := by
  intro K w d hK hw hd
  have hk := dual_flowing hK
  filter_upwards [slit_ae hK hw hd (slit_state hK hw hd), slit_ae hK hw hd (slit_path hK hw hd .left),
    slit_ae hK hw hd (slit_path hK hw hd .right)] with g h1 h2 h3 ha
  have hl := live_of_available (K := K) (w := w) h1 ha
  obtain ⟨hF, hH⟩ := h1.live hl
  refine ⟨hF.geo, hH, ha.1, fun s x hx hm => ?_⟩
  have hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (d.slit K w g).state.h := by
    cases s
    · exact h2 hl
    · exact h3 hl
  exact (run_off hk (fit_mono hF fun i hi => List.mem_append_right _ (side_sub s i hi)) hP _).1 x hx hm

end IGBlueprint.Lib.N47_2Fin
