import IGBlueprint.Lib.N64_6FinOld
import IGBlueprint.Lib.N47_2FinLawRstBas

/-!
# Node 64.6: points where a path is cut

`Piv A y`: `A` passes `y`, and its past and future there have only `y` in common. `um_piv`: a measurable condition. `wk_of_contact`: a contact of a band is
such a point of its path. `piv_of_contact`: so are the images of the contacts of the old band, for a beginning of the past.
`piv_arm`: conversely such a point lies on both arms of a comparison, and it is not an end of the arms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered run_mem mem0 mem1 first_run)
open IGBlueprint.Lib.N60_4Fin (Bk ft Good Lifted lifted Stops stopStep part_tr)
open IGBlueprint.Lib.N60_3Fin (Late)

local notation "I" => unitInterval

/-- Past and future of `A` at `y` have only `y` in common. -/
def Piv (A : Curve) (y : Sph) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, A.run s = y ∧ ∀ a ∈ Icc 0 s, ∀ b ∈ Icc s 1, A.run a = A.run b → A.run a = y

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The condition is measurable.** -/
theorem um_piv : UM {q : Curve × Sph | Piv q.1 q.2} := by
  have hb : BorelSpace RawCurve := inferInstance
  let G : (Curve × Sph) × I → (RawCurve × Sph) × I := fun q => ((q.1.1.rep, q.1.2), q.2)
  have hG : Measurable G := ((CurveRepMeasurable.measurable_rep.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  let E : ℕ → Set (((RawCurve × Sph) × I) × (I × I)) := fun n =>
    {q | q.2.1 ≤ q.1.2 ∧ q.1.2 ≤ q.2.2 ∧ q.1.1.1 q.2.1 = q.1.1.1 q.2.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist (q.1.1.1 q.2.1) q.1.1.2}
  have hE : ∀ n, IsClosed (E n) := fun n => by
    have c1 : Continuous fun q : ((RawCurve × Sph) × I) × (I × I) => q.1.1.1 q.2.1 := by fun_prop
    have c2 : Continuous fun q : ((RawCurve × Sph) × I) × (I × I) => q.1.1.1 q.2.2 := by fun_prop
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq c1 c2).inter (isClosed_le continuous_const (c1.dist (by fun_prop)))))
  have hP : ∀ n, IsClosed (Prod.fst '' E n) := fun n => isClosedMap_fst_of_compactSpace _ (hE n)
  let F : Set ((RawCurve × Sph) × I) := {q | (0 : ℝ) < q.2} ∩ {q | (q.2 : ℝ) < 1} ∩ {q | q.1.1 q.2 = q.1.2} ∩ ⋂ n, (Prod.fst '' E n)ᶜ
  have hF : MeasurableSet F := by
    have c1 : Continuous fun q : (RawCurve × Sph) × I => q.1.1 q.2 := by fun_prop
    exact ((((isOpen_lt continuous_const (by fun_prop)).measurableSet.inter (isOpen_lt (by fun_prop) continuous_const).measurableSet).inter
      (isClosed_eq c1 (by fun_prop)).measurableSet).inter (MeasurableSet.iInter fun n => (hP n).measurableSet.compl))
  have h1 := UM.ex (hG hF)
  convert h1 using 1
  ext ⟨A, y⟩
  have hr : ∀ (s : I), A.run s = A.rep s := fun s => N1_2.run_eq_rep A s
  constructor
  · rintro ⟨s, hs, he, h⟩
    refine ⟨⟨s, Ioo_subset_Icc_self hs⟩, ⟨⟨hs.1, hs.2⟩, (hr _).symm.trans he⟩, mem_iInter.2 fun n => ?_⟩
    rintro ⟨⟨_, a, b⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    have h5 := h a ⟨a.2.1, h1⟩ b ⟨h2, b.2.2⟩ (by rw [hr, hr]; exact h3)
    rw [hr] at h5
    have h4 : 1 / ((n : ℝ) + 1) ≤ dist (A.rep a) y := h4
    rw [h5, dist_self] at h4
    exact absurd h4 (not_le.2 (by positivity))
  · rintro ⟨s, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨s, ⟨h1, h2⟩, (hr s).trans h3, fun a ha b hb hab => ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    refine mem_iInter.1 h4 n ⟨(_, ⟨a, ha.1, ha.2.trans s.2.2⟩, ⟨b, s.2.1.trans hb.1, hb.2⟩), ⟨ha.2, hb.1, ?_, ?_⟩, rfl⟩
    · exact (hr ⟨a, ha.1, ha.2.trans s.2.2⟩).symm.trans (hab.trans (hr ⟨b, s.2.1.trans hb.1, hb.2⟩))
    · exact hn.le.trans_eq (congrArg (fun z => dist z y) (hr ⟨a, ha.1, ha.2.trans s.2.2⟩))

end Meas

/-! ### Contacts -/

variable {d : Fusion} {Z : BankPair} {X : Curve} {z y : Sph} {c : Candidate}

/-- **A contact of a band cuts its path.** -/
theorem wk_of_contact (h : Z.ordered X) (hz : z ∈ Z.contacts) {θ : ℝ} (hθ : θ ∈ I) (e : X.run θ = z) :
    ∀ a ∈ Icc 0 θ, ∀ b ∈ Icc θ 1, X.run a = X.run b → X.run a = z := by
  intro a ha b hb hab
  have hP := pre_of_ordered h
  have hB : Bk X Z := ⟨fun s => (h.1 s).1, hP.back⟩
  have haI : a ∈ I := ⟨ha.1, ha.2.trans hθ.2⟩
  have hbI : b ∈ I := ⟨hθ.1.trans hb.1, hb.2⟩
  have hone : ∀ w ∈ Z.contacts, ∀ p ∈ I, ∀ q ∈ I, X.run p = w → X.run q = w → p = q := fun w hw p hp q hq e1 e2 => by
    obtain ⟨u, hu⟩ := encard_eq_one.1 (hP.once w hw)
    have h1 : p ∈ X.times w := ⟨hp, e1⟩
    have h2 : q ∈ X.times w := ⟨hq, e2⟩
    rw [hu] at h1 h2; exact h1.trans h2.symm
  by_cases hw : X.run a ∈ Z.contacts
  · have h1 := hone _ hw a haI b hbI rfl hab.symm
    have h2 : a = θ := le_antisymm ha.2 (h1 ▸ hb.1)
    rw [h2, e]
  · obtain ⟨C, ⟨hC, -, hC'⟩, -⟩ := hP.inside _ ⟨run_mem _ haI, hw⟩
    have h1 : a ∈ Icc (ft X C.enter) (ft X C.leave) := hC' ⟨haI, rfl⟩
    have h2 : b ∈ Icc (ft X C.enter) (ft X C.leave) := hC' ⟨hbI, hab.symm⟩
    have hft : ft X z = θ := hone z hz _ (N60_4Fin.ft_mem _ _) _ hθ (first_run (e ▸ run_mem _ hθ)) e
    rcases lt_or_ge (ft X C.enter) θ with h3 | h3
    · have h4 := hB.free hC hz (by rw [hft]; exact h3)
      rw [hft] at h4
      rw [hab, show b = θ from le_antisymm (h2.2.trans h4) hb.1, e]
    · rw [show a = θ from le_antisymm ha.2 (h3.trans h1.1), e]

/-- **Such a point lies on both banks.** -/
theorem bank_wk (h : Z.ordered X) {θ : ℝ} (hθ : θ ∈ I) (hw : ∀ a ∈ Icc 0 θ, ∀ b ∈ Icc θ 1, X.run a = X.run b → X.run a = X.run θ) (s : Side) :
    X.run θ ∈ (Z s).trace := by
  have hP := pre_of_ordered h
  have hm : IsPreconnected (Z s).trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
  have hcl : ∀ {p q : ℝ}, IsClosed (X.run '' Icc p q) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hcov : (Z s).trace ⊆ X.run '' Icc 0 θ ∪ X.run '' Icc θ 1 := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hP.back s).1 hw
    rcases le_total u θ with h3 | h3
    · exact Or.inl ⟨u, ⟨hu.1, h3⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨h3, hu.2⟩, rfl⟩
  obtain ⟨w, hw', ⟨u, hu, e1⟩, v, hv, e2⟩ := isPreconnected_closed_iff.1 hm _ _ hcl hcl hcov
    ⟨X.start, (hP.walk s).2.2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, hθ.1⟩, rfl⟩
    ⟨X.finish, (hP.walk s).2.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, 1, ⟨hθ.2, le_rfl⟩, rfl⟩
  rw [← hw u hu v hv (e1.trans e2.symm), e1]; exact hw'

end IGBlueprint.Lib.N64_6Fin
