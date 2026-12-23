import IGBlueprint.Lib.N48_2FinRrd
import IGBlueprint.Lib.N48_2FinLaw

/-!
# Node 48.2: what the rays give

`q_det`: a variable which is determined by the rays is read from the record `Q`. Hence the event, the walls, the domain (`dw_rec`) are read from `Q`.
`dw_side`: the domain is a union of components of the complement of the rays. `dw_out`: the parts of the plane which are off the closure of the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp codeStep good_ae Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas comp_closed)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

namespace Env
variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

/-- A variable which is determined by the rays. -/
theorem q_det (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) {T S : Type} [MeasurableSpace T] [Nonempty T] [MeasurableSpace S] [StandardBorelSpace S]
    {a : T → S} {b : S → T} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) {f : PlaneField → T}
    (hf : AEMeasurable f (plaw (sd (dual K)))) {D : Set PlaneField} (hD : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, rc K F q L R i m x = rc K F q L R i m y → f x = f y) : Recovers (plaw (sd (dual K))) Q f := by
  have := E.prob
  exact hQ.recovers ha hb hba (N32_3Fin.std_plaw _) hf hD h

/-- **The domain is read from the rays.** -/
theorem dw_rec (b : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q (Dw K G b q L R i m) := by
  obtain ⟨D, h1, h2⟩ := E.det_rec b i m
  exact E.q_det hQ N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (E.dw_meas b i m) h1 fun x hx y hy h => (h2 x hx y hy h).2.2.2.2.2

/-- **The event is read from the rays.** -/
theorem ee_rec (b : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers (plaw (sd (dual K))) Q fun h => decide (h ∈ EE K b q L R i m) := by
  have := E.prob
  obtain ⟨D, h1, h2⟩ := E.det_rec b i m
  exact E.q_det hQ measurable_id measurable_id (fun _ => rfl) (N32_3Fin.aem_decide (E.ee_null b i m)) h1 fun x hx y hy h =>
    decide_eq_decide.2 (h2 x hx y hy h).2.2.2.2.1

/-- The walls are read from the rays if they are determined. -/
theorem wal_det (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) (j : ℕ) {D : Set PlaneField} (hD : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, rc K F q L R i m x = rc K F q L R i m y → wal L R j x = wal L R j y) : Recovers (plaw (sd (dual K))) Q (wal L R j) := by
  have hm : AEMeasurable (wal L R j) (plaw (sd (dual K))) := (E.ee_read i j j).1
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  let de : N28_2Fin.RayStd × N28_2Fin.RayStd → Walls := fun w => (N28_2Fin.decR w.1, N28_2Fin.decR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hde : Measurable de := (N28_2Fin.measurable_decR.comp measurable_fst).prodMk (N28_2Fin.measurable_decR.comp measurable_snd)
  have h1 : Recovers (plaw (sd (dual K))) Q fun h => en (wal L R j h) := by
    have : Nonempty (N28_2Fin.RayStd × N28_2Fin.RayStd) := ⟨en (wal L R j 0)⟩
    exact E.q_det hQ measurable_id measurable_id (fun _ => rfl) (hen.comp_aemeasurable hm) hD fun x hx y hy e => congrArg en (h x hx y hy e)
  obtain ⟨a1, f, hf, hfe⟩ := h1
  refine ⟨a1, de ∘ f, hde.comp hf, ?_⟩
  filter_upwards [hfe, E.wal_good j] with h h2 ⟨h3, h4⟩
  show de (f (Q h)) = _
  rw [h2]
  exact Prod.ext (N28_2Fin.decR_encR h3) (N28_2Fin.decR_encR h4)

theorem wal_i (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q (wal L R i) := by
  obtain ⟨D, h1, h2⟩ := E.det_rec i i m
  exact E.wal_det hQ i h1 fun x hx y hy h => (h2 x hx y hy h).1.1

theorem wal_m (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q (wal L R m) := by
  obtain ⟨D, h1, h2⟩ := E.det_rec i i m
  exact E.wal_det hQ m h1 fun x hx y hy h => (h2 x hx y hy h).1.2.1

/-- The difference of the indices. -/
theorem gi_rec (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers (plaw (sd (dual K))) Q fun h => (L m h).groundIndex - (L i h).groundIndex := by
  obtain ⟨D, h1, h2⟩ := E.det_rec i i m
  have m1 : ∀ j, AEMeasurable (fun h => (L j h).groundIndex) (plaw (sd (dual K))) := fun j =>
    N48_1Fin.ground_aem ((E.base i).left j).1.aemeasurable ((E.good j).mono fun h g => ⟨_, g.left.choose, g.world.nL _ Good.mem_z, g.left.choose_spec⟩)
  exact E.q_det hQ measurable_id measurable_id (fun _ => rfl) ((m1 m).sub (m1 i)) h1 fun x hx y hy h => (h2 x hx y hy h).2.1.1

/-! ### The domain and the rays -/

/-- **The domain is a component of the complement of the rays.** -/
theorem dw_side (b i m : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Dw K G b q L R i m h ≤ off4 F (q i) (q m) h ∧
    ∀ p ∈ points (off4 F (q i) (q m) h), p ∈ closure (points (Dw K G b q L R i m h)) → p ∈ points (Dw K G b q L R i m h) := by
  filter_upwards [E.sc_all b i, E.off_sub i m] with h h1 hO
  by_cases hE : h ∈ EE K b q L R i m
  · have S := h1 m hE
    have hwin := S.geo.prj_comp i S.walls
    have hO' : ∀ x ∈ points ((lE K b q L R i h).window (q i)), x ∈ points (off4 F (q i) (q m) h) ↔
        x ∈ points ((ctr (dual K) h).openSide (q m) .left) ∨ x ∈ points ((ctr (dual K) h).openSide (q m) .right) := fun x hx => by
      have h3 := SphereTopology.isComp_subset hwin hx
      rw [hO]
      exact ⟨fun h4 => h4.2, fun h4 => ⟨.inr h3, h4⟩⟩
    have e := dw_points S hE
    have hc := S.comp_off hO'
    have hsub := SphereTopology.isComp_subset hc
    refine ⟨fun p hp => ?_, fun p hp hpc => ?_⟩
    · have hp' : p ∈ points (Dw K G b q L R i m h) := hp
      rw [e] at hp'
      exact (hsub hp').2
    · rw [e] at hpc ⊢
      refine comp_closed hc ⟨?_, hp⟩ hpc
      have hpw : p ∈ closure (points ((lE K b q L R i h).window (q i))) := closure_mono (hsub.trans inter_subset_left) hpc
      rw [hO] at hp
      rcases hp.1 with h5 | h5
      · exfalso
        obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hpw _ ((ctr (dual K) h).openSide (q i) .left).isOpen h5
        exact disjoint_left.1 (S.geo.prj_disj S.sites i) h6 (SphereTopology.isComp_subset hwin h7)
      · exact comp_closed hwin h5 hpw
  · have e : points (Dw K G b q L R i m h) = ∅ := by unfold Dw; rw [ite_eq_right hE]; rfl
    refine ⟨fun p hp => ?_, fun p _ hpc => ?_⟩
    · have hp' : p ∈ points (Dw K G b q L R i m h) := hp
      rw [e] at hp'; exact absurd hp' (notMem_empty p)
    · rw [e, closure_empty] at hpc; exact absurd hpc (notMem_empty p)

/-- **The parts of the plane off the closure of the domain.** -/
theorem dw_out (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, (ctr (dual K) h).openSide (q i) .left ≤ cls (Dw K G b q L R i m h) ∧
    (ctr (dual K) h).openSide (q m) .right ≤ cls (Dw K G b q L R i m h) ∧ cls ((lE K b q L R i h).window (q i)) ≤ cls (Dw K G b q L R i m h) := by
  filter_upwards [E.pe_sc b i m, E.pe_mem b i m] with h S hE
  have hwin := S.geo.prj_comp i S.walls
  have key : ∀ V : Window, Disjoint (points V) (points (Dw K G b q L R i m h)) → V ≤ cls (Dw K G b q L R i m h) := fun V hV p hp => by
    show p ∈ points (cls _)
    rw [points_cls]
    intro hc
    obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hc _ V.isOpen hp
    exact disjoint_left.1 hV h6 h7
  rw [dw_points S hE] at key
  refine ⟨key _ (disjoint_left.2 fun p h1 h2 => ?_), key _ (disjoint_left.2 fun p h1 h2 => ?_), key _ (disjoint_left.2 fun p h1 h2 => ?_)⟩
  · exact disjoint_left.1 (S.geo.prj_disj S.sites i) h1 (SphereTopology.isComp_subset hwin (S.dom_sub h2).1)
  · exact disjoint_left.1 (S.geo.prj_disj S.sites m) (S.dom_sub h2).2 h1
  · rw [points_cls] at h1
    exact h1 (subset_closure (S.dom_sub h2).1)

end Env
end IGBlueprint.Lib.N48_2Fin
