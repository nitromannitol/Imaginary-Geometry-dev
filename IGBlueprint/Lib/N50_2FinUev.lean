import IGBlueprint.Lib.N50_2FinUge

/-!
# Node 50.2, `LenStep`: the event of a lens in the upper disk

`EL`: the mark `q a` is in a lens of the mark `m` which is in the disk of the mark `i` at `q m`. `Dl` is this lens on the event, and empty off it. Both are
read from the four rays (`el_rec`, `dl_rec`), and `Dl` is a union of components of the complement of the rays (`dl_side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Reads)
open IGBlueprint.Lib.N34_5Fin (wls len sec act Geo Sites)
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp site)
open IGBlueprint.Lib.N36_2Fin.Fie (fit_len Bw act_read comp_closed)
open IGBlueprint.Lib.N48_2Fin (Env lE off4 rc)
open IGBlueprint.Lib.N48_3Fin (lQ rec_map act_swp null_of)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The order of two windows is measurable. -/
theorem meas_win_le : MeasurableSet {p : Window × Window | p.1 ≤ p.2} := by
  have h1 : Measurable fun p : Window × Window => N2_3.wcode (p.1 ⊓ p.2) := N2_3.measurable_wcode.comp N2_3.measurable_inf_window
  have h2 : Measurable fun p : Window × Window => N2_3.wcode p.1 := N2_3.measurable_wcode.comp measurable_fst
  refine (measurableSet_eq_fun h1 h2).congr (Set.ext fun p => ?_)
  show N2_3.wcode (p.1 ⊓ p.2) = N2_3.wcode p.1 ↔ p.1 ≤ p.2
  exact ⟨fun h => inf_eq_left.1 (by rw [← N2_3.wdec_wcode (p.1 ⊓ p.2), h, N2_3.wdec_wcode]), fun h => by rw [inf_eq_left.2 h]⟩

theorem meas_win_eq : MeasurableSet {p : Window × Window | p.1 = p.2} := by
  have h1 : Measurable fun p : Window × Window => N2_3.wcode p.1 := N2_3.measurable_wcode.comp measurable_fst
  have h2 : Measurable fun p : Window × Window => N2_3.wcode p.2 := N2_3.measurable_wcode.comp measurable_snd
  refine (measurableSet_eq_fun h1 h2).congr (Set.ext fun p => ?_)
  show N2_3.wcode p.1 = N2_3.wcode p.2 ↔ p.1 = p.2
  exact ⟨fun h => by rw [← N2_3.wdec_wcode p.1, h, N2_3.wdec_wcode], fun h => by rw [h]⟩

theorem meas_dec {X : Type} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) : Measurable fun x => decide (x ∈ A) :=
  measurable_to_bool (by
    have : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by ext x; simp
    rwa [this])

/-- **The event**: the mark `q a` is in a lens of `m` in the disk of the mark `i`. -/
def EL (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) : Set PlaneField :=
  {h | h ∈ act (dual K) (q m) q i ∧ Atp K q L R m a h ∧ points ((lp K q L R m a h).window (q m)) ⊆ points ((lE K m q L R i h).window (q i))}

/-- The lens on the event. -/
def Dl (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) : Window :=
  if h ∈ EL K q L R i m a then (lp K q L R m a h).window (q m) else ⊥

/-- The mark `q c` is in a lens of `m` other than the lens of `q a`. -/
def Oth (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m a c : ℕ) : Set PlaneField :=
  {h | Atp K q L R m c h ∧ (lp K q L R m c h).window (q m) ≠ (lp K q L R m a h).window (q m)}

variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

/-- **The event is read from the rays.** -/
theorem el_rec (a : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers (plaw (sd (dual K))) Q fun h => decide (h ∈ EL K q L R i m a) := by
  obtain ⟨h1, h2, -⟩ := act_read (E.base m) E.ver (E.fine_ae m) i
  obtain ⟨h3, h4⟩ := act_swp E a hQ
  have h5 := rec_map (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.trans (E.wal_i hQ) h1) h3)
    (N30_4Fin.Recovers.pair h4 (N30_4Fin.Recovers.trans (E.wal_i hQ) h2)))
    (φ := fun p : (Bool × Bool) × Window × Window => (p.1.1 && p.1.2) && decide (p.2 ∈ {p : Window × Window | p.1 ≤ p.2}))
    ((measurable_of_countable fun p : (Bool × Bool) × Bool => (p.1.1 && p.1.2) && p.2).comp (measurable_fst.prodMk ((meas_dec meas_win_le).comp measurable_snd)))
  refine N32_3Fin.recovers_ae h5 (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ugm_ae E i m] with h g
  show ((_ && _) && _) = _
  rw [← Bool.decide_and, ← Bool.decide_and]
  refine decide_eq_decide.2 ⟨fun ⟨⟨a1, a2⟩, a3⟩ => ?_, fun ⟨a1, a2, a3⟩ => ⟨⟨a1, (g.iff a).1 a2⟩, ?_⟩⟩
  · have b := (g.iff a).2 a2
    refine ⟨a1, b, ?_⟩
    have e : Bw (dual K) (q a) q L R m (swp (dual K) h) ≤ Bw (dual K) (q m) q L R i h := a3
    unfold Bw at e
    rw [ite_eq_left a1, ite_eq_left a2] at e
    rw [g.win a b]; exact e
  · show Bw (dual K) (q a) q L R m (swp (dual K) h) ≤ Bw (dual K) (q m) q L R i h
    unfold Bw
    rw [ite_eq_left a1, ite_eq_left ((g.iff a).1 a2)]
    rw [g.win a a2] at a3; exact a3

theorem el_null (i m a : ℕ) : NullMeasurableSet (EL K q L R i m a) (plaw (sd (dual K))) := by
  obtain ⟨Y, _, Q, M, hQ, -, -⟩ := E.kern i m
  exact null_of (el_rec E a hQ)

/-- **The other lenses are read from the rays.** -/
theorem oth_rec (a c : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) :
    Recovers ((plaw (sd (dual K))).restrict (EL K q L R i m a)) Q fun h => decide (h ∈ Oth K q L R m a c) := by
  obtain ⟨h1, h2⟩ := act_swp E c hQ
  obtain ⟨-, h4⟩ := act_swp E a hQ
  have h5 := rec_map (N30_4Fin.Recovers.pair h1 (N30_4Fin.Recovers.pair h2 h4))
    (φ := fun p : Bool × Window × Window => p.1 && !decide (p.2 ∈ {p : Window × Window | p.1 = p.2}))
    ((measurable_of_countable fun p : Bool × Bool => p.1 && !p.2).comp (measurable_fst.prodMk ((meas_dec meas_win_eq).comp measurable_snd)))
  refine N32_3Fin.recovers_ae (N48_2Fin.rec_ac h5 Measure.restrict_le_self.absolutelyContinuous) (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ae_restrict_of_ae (ugm_ae E i m), ae_restrict_mem₀ (el_null E i m a)] with h g hE
  show (_ && !_) = _
  rw [← decide_not, ← Bool.decide_and]
  have b := hE.2.1
  have hb : Bw (dual K) (q a) q L R m (swp (dual K) h) = (lp K q L R m a h).window (q m) := (ite_eq_left ((g.iff a).1 b)).trans (g.win a b).symm
  refine decide_eq_decide.2 ⟨fun ⟨a1, a2⟩ => ?_, fun ⟨a1, a2⟩ => ⟨(g.iff c).1 a1, ?_⟩⟩
  · have a1' := (g.iff c).2 a1
    refine ⟨a1', fun e => a2 ?_⟩
    show Bw (dual K) (q c) q L R m (swp (dual K) h) = Bw (dual K) (q a) q L R m (swp (dual K) h)
    rw [hb, ← e, g.win c a1']; exact ite_eq_left a1
  · intro e
    have e' : Bw (dual K) (q c) q L R m (swp (dual K) h) = Bw (dual K) (q a) q L R m (swp (dual K) h) := e
    rw [hb] at e'
    exact a2 ((g.win c a1).trans ((ite_eq_left ((g.iff c).1 a1)).symm.trans e'))

/-- **The lens is read from the rays.** -/
theorem dl_rec (a : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) : Recovers (plaw (sd (dual K))) Q (Dl K q L R i m a) := by
  have h5 := rec_map (N30_4Fin.Recovers.pair (act_swp E a hQ).2 (el_rec E a hQ)) (φ := fun p : Window × Bool => if p.2 = true then p.1 else ⊥)
    (Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst measurable_const)
  refine N32_3Fin.recovers_ae h5 (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ugm_ae E i m] with h g
  show (if decide (h ∈ EL K q L R i m a) = true then Bw (dual K) (q a) q L R m (swp (dual K) h) else ⊥) = _
  unfold Dl
  by_cases hE : h ∈ EL K q L R i m a
  · rw [ite_eq_left (decide_eq_true hE), ite_eq_left hE, g.win a hE.2.1]
    exact ite_eq_left ((g.iff a).1 hE.2.1)
  · rw [ite_eq_right (by simpa using hE), ite_eq_right hE]

/-- **The lens and the rays.** -/
theorem dl_side (i m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), Dl K q L R i m a h ≤ off4 F (q i) (q m) h ∧
    ∀ p ∈ points (off4 F (q i) (q m) h), p ∈ closure (points (Dl K q L R i m a h)) → p ∈ points (Dl K q L R i m a h) := by
  filter_upwards [ugm_ae E i m, E.off_sub i m] with h g hO
  by_cases hE : h ∈ EL K q L R i m a
  · rw [show Dl K q L R i m a h = (lp K q L R m a h).window (q m) from ite_eq_left hE]
    have hc := g.comp a hE.2.1
    have hsub := SphereTopology.isComp_subset hc
    refine ⟨fun p hp => ?_, fun p hp hpc => ?_⟩
    · show p ∈ points _
      rw [hO]
      exact ⟨.inr (SphereTopology.isComp_subset (g.upp hE.1) (hE.2.2 hp)), .inl (hsub hp)⟩
    · rw [hO] at hp
      rcases hp.2 with h5 | h5
      · exact comp_closed hc h5 hpc
      · exfalso
        obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hpc _ ((ctr (dual K) h).openSide (q m) .right).isOpen h5
        exact disjoint_left.1 g.disj (hsub h7) h6
  · rw [show Dl K q L R i m a h = ⊥ from ite_eq_right hE]
    refine ⟨bot_le, fun p _ hpc => ?_⟩
    have e : points (⊥ : Window) = ∅ := rfl
    rw [e, closure_empty] at hpc; exact absurd hpc (notMem_empty p)

end IGBlueprint.Lib.N50_2Fin
