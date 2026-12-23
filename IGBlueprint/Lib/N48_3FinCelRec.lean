import IGBlueprint.Lib.N48_3FinCelEnv
import IGBlueprint.Lib.N48_2FinMrk

/-!
# Node 48.3, the last clause: the component and the rays

`Da`: the detached component in the plane on the event `EQ`. It is read from the four rays (`da_rec`), it is a union of components of the
complement of the rays (`da_side`), and the past, the future and the exterior of the disk are off its closure (`da_out`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr gfld Reads)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp Fit prj arl)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' bas fit_len Bw act_read comp_closed)
open IGBlueprint.Lib.N48_2Fin (Env Sc Dm lb lE gG cB EE AA Dw dw_points rc off4 cls points_cls PE)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The component in the plane. -/
def Da (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) : Window :=
  if h ∈ EQ K G b q L R i m a then (lQ K q L R m a h).window (q m) else ⊥

theorem meas_pt (z : ℂ) : MeasurableSet {V : Window | z ∈ points V} := by
  simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := z))

section Comp
variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}

theorem rec_map {f : Ω → X} {g : Ω → Y} (h : Recovers P f g) {φ : Y → Z} (hφ : Measurable φ) : Recovers P f fun ω => φ (g ω) := by
  obtain ⟨a, u, hu, hue⟩ := h
  exact ⟨a, φ ∘ u, hφ.comp hu, hue.mono fun ω h => congrArg φ h⟩

theorem rec_pre {f : Ω → X} {g : Ω → Y} (h : Recovers P f g) {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) : Recovers P (fun ω => f (τ ω)) fun ω => g (τ ω) := by
  obtain ⟨a, u, hu, hue⟩ := h
  exact ⟨a.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving, u, hu, hτ.quasiMeasurePreserving.ae hue⟩

theorem null_of {f : Ω → X} {E : Set Ω} (h : Recovers P f fun ω => decide (ω ∈ E)) : NullMeasurableSet E P := by
  obtain ⟨h1, u, hu, hue⟩ := h
  have h2 := ((hu.comp_aemeasurable h1).congr hue).nullMeasurableSet_preimage (measurableSet_singleton true)
  have : (fun ω => decide (ω ∈ E)) ⁻¹' {true} = E := by ext ω; simp
  rwa [this] at h2

end Comp

variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

theorem mp_swp : MeasurePreserving (swp (dual K)) (plaw (sd (dual K))) (plaw (sd (dual K))) := ⟨measurable_swp E.flow, law_swp E.flow⟩

/-- The walls of the mark `m` for the exchanged colors are read from the rays. -/
theorem wsw_rec (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q fun h => wal L R m (swp (dual K) h) := by
  obtain ⟨D, h1, h2⟩ := E.det_rec i i m
  have hm : AEMeasurable (wal L R m) (plaw (sd (dual K))) := (E.ee_read i m m).1
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  let de : N28_2Fin.RayStd × N28_2Fin.RayStd → Walls := fun w => (N28_2Fin.decR w.1, N28_2Fin.decR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hde : Measurable de := (N28_2Fin.measurable_decR.comp measurable_fst).prodMk (N28_2Fin.measurable_decR.comp measurable_snd)
  have : Nonempty (N28_2Fin.RayStd × N28_2Fin.RayStd) := ⟨en (wal L R m 0)⟩
  have h3 : Recovers (plaw (sd (dual K))) Q fun h => en (wal L R m (swp (dual K) h)) :=
    E.q_det hQ measurable_id measurable_id (fun _ => rfl) (hen.comp_aemeasurable (hm.comp_quasiMeasurePreserving (mp_swp E).quasiMeasurePreserving))
      h1 fun x hx y hy e => congrArg en (h2 x hx y hy e).1.2.2
  refine N32_3Fin.recovers_ae (rec_map h3 hde) (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [(mp_swp E).quasiMeasurePreserving.ae (E.wal_good m)] with h ⟨h3, h4⟩
  exact Prod.ext (N28_2Fin.decR_encR h3) (N28_2Fin.decR_encR h4)

/-- The disk of the mark `m` for the exchanged colors is read from the rays. -/
theorem act_swp (a : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    (Recovers (plaw (sd (dual K))) Q fun h => decide (swp (dual K) h ∈ act (dual K) (q a) q m)) ∧
    Recovers (plaw (sd (dual K))) Q fun h => Bw (dual K) (q a) q L R m (swp (dual K) h) := by
  obtain ⟨h1, h2, -⟩ := act_read (E.base a) E.ver (E.fine_ae a) m
  exact ⟨N30_4Fin.Recovers.trans (wsw_rec E hQ) (rec_pre h1 (mp_swp E)), N30_4Fin.Recovers.trans (wsw_rec E hQ) (rec_pre h2 (mp_swp E))⟩

/-- **The event is read from the rays.** -/
theorem eq_rec (b a : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q fun h => decide (h ∈ EQ K G b q L R i m a) := by
  have h1 := E.ee_rec b hQ
  have h2 := N30_4Fin.Recovers.trans (E.wal_i hQ) (E.ee_read b i a)
  have h3 := (act_swp E a hQ).1
  have h4 : Recovers (plaw (sd (dual K))) Q fun h => decide (q a ∉ points (Dw K G b q L R i m h)) :=
    rec_map (E.dw_rec b hQ) (φ := fun V => decide (q a ∉ points V)) (measurable_to_bool (by
      have : (fun V : Window => decide (q a ∉ points V)) ⁻¹' {true} = {V : Window | q a ∈ points V}ᶜ := by ext V; simp
      rw [this]; exact (meas_pt _).compl))
  have h5 := rec_map (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair h1 h2) (N30_4Fin.Recovers.pair h3 h4))
    (φ := fun p : (Bool × Bool) × Bool × Bool => (p.1.1 && p.1.2) && (p.2.1 && p.2.2)) (measurable_of_countable _)
  refine N32_3Fin.recovers_ae h5 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun h => ?_)
  show ((decide _ && decide _) && (decide _ && decide _)) = decide _
  rw [← Bool.decide_and, ← Bool.decide_and, ← Bool.decide_and]
  exact decide_eq_decide.2 ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

theorem eq_null (b i m a : ℕ) : NullMeasurableSet (EQ K G b q L R i m a) (plaw (sd (dual K))) := by
  obtain ⟨Y, _, Q, M, hQ, -, -⟩ := E.kern i m
  exact null_of (eq_rec E b a hQ)

/-- **The component is read from the rays.** -/
theorem da_rec (b a : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q (Da K G b q L R i m a) := by
  have h5 := rec_map (N30_4Fin.Recovers.pair (act_swp E a hQ).2 (eq_rec E b a hQ)) (φ := fun p : Window × Bool => if p.2 = true then p.1 else ⊥)
    (Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst measurable_const)
  refine N32_3Fin.recovers_ae h5 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun h => ?_)
  show (if decide (h ∈ EQ K G b q L R i m a) = true then Bw (dual K) (q a) q L R m (swp (dual K) h) else ⊥) = _
  unfold Da
  by_cases hE : h ∈ EQ K G b q L R i m a
  · rw [ite_eq_left (decide_eq_true hE), ite_eq_left hE]
    exact ite_eq_left hE.2.2.1
  · rw [ite_eq_right (by simpa using hE), ite_eq_right hE]

omit E in
theorem da_eq {b a : ℕ} {h : PlaneField} (hE : h ∈ EQ K G b q L R i m a) : Da K G b q L R i m a h = (lQ K q L R m a h).window (q m) := ite_eq_left hE

/-- The component is a component of the open past of the mark in the disk. -/
theorem da_comp (hP : Proj K G) (b : ℕ) (hi : q i = 0) (m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EQ K G b q L R i m a →
    points (Da K G b q L R i m a h) ⊆ points ((lE K b q L R i h).window (q i)) ∧
      IsComp (points ((ctr (dual K) h).openSide (q m) .left)) (points (Da K G b q L R i m a h)) := by
  filter_upwards [cel_ae E hP b i hi m a] with h h1 hE
  rw [da_eq hE]
  exact ⟨(h1 hE).sub, (h1 hE).comp⟩

/-- **The component and the rays.** -/
theorem da_side (hP : Proj K G) (b : ℕ) (hi : q i = 0) (m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Da K G b q L R i m a h ≤ off4 F (q i) (q m) h ∧
    ∀ p ∈ points (off4 F (q i) (q m) h), p ∈ closure (points (Da K G b q L R i m a h)) → p ∈ points (Da K G b q L R i m a h) := by
  filter_upwards [E.sc_all b i, E.off_sub i m, da_comp E hP b hi m a] with h h1 hO h2
  by_cases hE : h ∈ EQ K G b q L R i m a
  · have S := h1 m hE.1
    obtain ⟨hs, hc⟩ := h2 hE
    have hwin := S.geo.prj_comp i S.walls
    have hsub := SphereTopology.isComp_subset hc
    refine ⟨fun p hp => ?_, fun p hp hpc => ?_⟩
    · show p ∈ points _
      rw [hO]
      exact ⟨.inr (SphereTopology.isComp_subset hwin (hs hp)), .inl (hsub hp)⟩
    · rw [hO] at hp
      rcases hp.2 with h5 | h5
      · exact comp_closed hc h5 hpc
      · exfalso
        obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hpc _ ((ctr (dual K) h).openSide (q m) .right).isOpen h5
        exact disjoint_left.1 (S.geo.prj_disj S.sites m) (hsub h7) h6
  · have e : points (Da K G b q L R i m a h) = ∅ := by unfold Da; rw [ite_eq_right hE]; rfl
    refine ⟨fun p hp => ?_, fun p _ hpc => ?_⟩
    · have hp' : p ∈ points (Da K G b q L R i m a h) := hp
      rw [e] at hp'; exact absurd hp' (notMem_empty p)
    · rw [e, closure_empty] at hpc; exact absurd hpc (notMem_empty p)

/-- **The parts of the plane off the closure of the component.** -/
theorem da_out (hP : Proj K G) (b : ℕ) (hi : q i = 0) (m a : ℕ) : ∀ᵐ h ∂PE K b q L R i m, (ctr (dual K) h).openSide (q i) .left ≤ cls (Da K G b q L R i m a h) ∧
    (ctr (dual K) h).openSide (q m) .right ≤ cls (Da K G b q L R i m a h) ∧ cls ((lE K b q L R i h).window (q i)) ≤ cls (Da K G b q L R i m a h) := by
  filter_upwards [E.pe_sc b i m, ae_restrict_of_ae (da_comp E hP b hi m a)] with h S h2
  have hwin := S.geo.prj_comp i S.walls
  have key : ∀ V : Window, Disjoint (points V) (points (Da K G b q L R i m a h)) → V ≤ cls (Da K G b q L R i m a h) := fun V hV p hp => by
    show p ∈ points (cls _)
    rw [points_cls]
    intro hc
    obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hc _ V.isOpen hp
    exact disjoint_left.1 hV h6 h7
  by_cases hE : h ∈ EQ K G b q L R i m a
  · obtain ⟨hs, hc⟩ := h2 hE
    have hsub := SphereTopology.isComp_subset hc
    refine ⟨key _ (disjoint_left.2 fun p h1 h2 => ?_), key _ (disjoint_left.2 fun p h1 h2 => ?_), key _ (disjoint_left.2 fun p h1 h2 => ?_)⟩
    · exact disjoint_left.1 (S.geo.prj_disj S.sites i) h1 (SphereTopology.isComp_subset hwin (hs h2))
    · exact disjoint_left.1 (S.geo.prj_disj S.sites m) (hsub h2) h1
    · rw [points_cls] at h1
      exact h1 (subset_closure (hs h2))
  · have e : points (Da K G b q L R i m a h) = ∅ := by unfold Da; rw [ite_eq_right hE]; rfl
    exact ⟨key _ (by rw [e]; exact disjoint_empty _), key _ (by rw [e]; exact disjoint_empty _), key _ (by rw [e]; exact disjoint_empty _)⟩

end IGBlueprint.Lib.N48_3Fin
