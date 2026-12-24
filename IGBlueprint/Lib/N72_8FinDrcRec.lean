import IGBlueprint.Lib.N72_4FinTrf
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N5_2FinH

/-!
# Node 72.8, `PastChart`: the record at the first full turn

`ft e`: the first full turn of the plane ray after zero. `hb`: the hull and the driver, as measurable functions of the record at a time. `cond_ft`: given the hull and the driver at the first full turn, the
restarted pair has the disk law of its word, for null sets. `ae_ext`: the restarted field is a field of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin (hs hs_nonneg hs_spec stop_hs ae_turn_hit inn_cont)

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The hull and the driver. -/
abbrev Xs := NonemptyCompacts ℂ × ℝ

/-- The records. -/
abbrev Rc := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

/-- The rational times. -/
def qt (i : ℕ) : ℝ := (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ)

/-- The hull and the driver in the record. -/
def hb (y : Rc) : Xs := (limUnder atTop fun n : ℕ => N21_3.finNC fun i : Fin (n + 1) => (y.2.1 (qt i)).2.2, y.2.2.w)

theorem meas_w : Measurable fun a : CircleWord => a.w := by
  have h : Measurable fun a : CircleWord => (a.w, a.data) := Measurable.of_comap_le le_rfl
  exact measurable_fst.comp h

theorem meas_hb : Measurable hb := by
  refine Measurable.prodMk ?_ (meas_w.comp measurable_snd.snd)
  exact (StronglyMeasurable.limUnder fun _ => ((N21_3.continuous_finNC _).measurable.comp
    (measurable_pi_iff.2 fun i => ((measurable_pi_apply (qt i)).comp measurable_snd.fst).snd.snd)).stronglyMeasurable).measurable

/-- The hull of the record is the trace. -/
theorem coe_hb {e : PlaneRay} (h : e ∈ N22_1Fin.Good) (hg : e.generated) (ρ t : ℝ) : ((hb (e.record ρ t)).1 : Set ℂ) = e.trace t := by
  have hgood : N21_3.GoodRay e := ⟨h.2.1, (hg t).1⟩
  have h1 : (hb (e.record ρ t)).1 = N21_3.hullNC e t := (N21_3.tendsto_gridNC hgood t).limUnder_eq
  rw [h1, N21_3.coe_hullNC hgood, (N24_3Fin.hull_trace (hg t) le_rfl).comp.isClosed.closure_eq]

/-- **The first full turn.** -/
def ft (e : PlaneRay) : ℝ := if h : ∃ N : ℕ, hs N e < N then hs (Nat.find h) e else 0

theorem first_uniq {e : PlaneRay} {t t' : ℝ} (h0 : 0 ≤ t) (h0' : 0 ≤ t') (h : e.X t = fullTurn ∧ ∀ s, 0 ≤ s → s < t → e.X s ≠ fullTurn)
    (h' : e.X t' = fullTurn ∧ ∀ s, 0 ≤ s → s < t' → e.X s ≠ fullTurn) : t = t' :=
  le_antisymm (not_lt.1 fun a => h.2 _ h0' a h'.1) (not_lt.1 fun a => h'.2 _ h0 a h.1)

theorem ft_eq {e : PlaneRay} (hc : Continuous (N28_1Fin.inn e 0).oneGap) {N : ℕ} (h : hs N e < N) : ft e = hs N e := by
  have hx : ∃ N : ℕ, hs N e < N := ⟨N, h⟩
  unfold ft
  rw [dite_eq_left hx]
  exact first_uniq (hs_nonneg _ _) (hs_nonneg _ _) (hs_spec hc (Nat.find_spec hx)) (hs_spec hc h)

variable {q : Seed}

/-- What holds for almost every pair. -/
theorem ae_turned (hq : q.good) (hav : q.ρ < avoid q.q) : ∀ᵐ x ∂entrance q, x.1 ∈ N22_1Fin.Good ∧ x.1.generated ∧ Continuous (N28_1Fin.inn x.1 0).oneGap ∧ ∃ N : ℕ, hs N x.1 < N := by
  obtain ⟨hcpl, -, -, -⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hfst : (entrance q).map Prod.fst = q.rayLaw := hcpl.1
  have h : ∀ᵐ e ∂q.rayLaw, e ∈ N22_1Fin.Good ∧ e.generated ∧ Continuous (N28_1Fin.inn e 0).oneGap ∧ ∃ N : ℕ, hs N e < N := by
    filter_upwards [N22_1Fin.ae_rayLaw_starts hq, N21_3.ae_passive q hq, ae_turn_hit hq hav] with e h1 h2 h3 using ⟨h1.1.1, h1.2.1, inn_cont (h2.2 0), h3⟩
  rw [← hfst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem prob_ent (hq : q.good) : IsProbabilityMeasure (entrance q) := by
  obtain ⟨hcpl, -, -, -⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hrp : IsProbabilityMeasure q.rayLaw := (N24_5.planeLaw_rayLaw hq).1
  constructor
  rw [← preimage_univ (f := (Prod.fst : PlanePair q → PlaneRay)), ← Measure.map_apply measurable_fst MeasurableSet.univ, hcpl.1]
  exact hrp.measure_univ

/-- The word at the first full turn. -/
def tw (q : Seed) (θ : ℝ) : CircleWord := .reciprocal θ (θ - fullTurn) q.ρ

theorem tw_legal (hq : q.good) (θ : ℝ) : (tw q θ).legal := N28_2P3.one_legal hq.2 (by
  show θ - 2 * π + 2 * π - θ ∈ _
  rw [sub_add_cancel, sub_self]; exact ⟨le_rfl, by positivity⟩)

/-- The restarted pair at the time `t`. -/
def rst (x : PlanePair q) (t : ℝ) : Radial × ModField punctured q.r := (x.1.inward t, x.1.rechart q t x.2)

/-- The conditional law at `hs N`. -/
theorem given_hs (hq : q.good) (N : ℕ) : ∃ K : Rc → Measure (Radial × ModField punctured q.r),
    Given (entrance q) (fun x => x.1.record q.ρ (hs N x.1)) (fun x => rst x (hs N x.1)) K ∧
      ∀ y : Rc, y.2.2 = tw q y.2.2.w → K y = (diskK q.q q.b q.C (tw q y.2.2.w)).map (diskReduction q.r) := by
  obtain ⟨hcpl, -, -, L, hL, hG⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  refine ⟨_, hG (hs N) (by rw [show (entrance q).map Prod.fst = q.rayLaw from hcpl.1]; exact stop_hs hq N), fun y hy => ?_⟩
  have hleg := tw_legal hq y.2.2.w
  have hk := N24_2Fin.not_killed_of_legal hleg
  have e2 : L (tw q y.2.2.w) = diskK q.q q.b q.C (tw q y.2.2.w) :=
    RepDisk.data_unique hq.1 hleg.1 hk (RepDisk.data_of_kernels hL hleg.1) (RepDisk.data_of_kernels (RepDisk.diskKernels_diskK hq.1) hleg.1)
  rw [← e2, ← hy]

theorem word_ft {e : PlaneRay} {t : ℝ} (h : e.X t = fullTurn) : (e.record q.ρ t).2.2 = tw q (e.record q.ρ t).2.2.w := by
  show CircleWord.reciprocal (e.w t) (e.v t) q.ρ = CircleWord.reciprocal (e.w t) (e.w t - fullTurn) q.ρ
  rw [PlaneRay.v, h]

/-- **The disk law given the hull and the driver**, for null sets. -/
theorem cond_ft (hq : q.good) (hav : q.ρ < avoid q.q) {S : Set (Xs × Radial × ModField punctured q.r)} (hS : MeasurableSet S) {A : Xs → Prop}
    (h : ∀ y : Xs, A y → ∀ᵐ u ∂diskK q.q q.b q.C (tw q y.2), (y, diskReduction q.r u) ∈ S) :
    ∀ᵐ x ∂entrance q, A (hb (x.1.record q.ρ (ft x.1))) → (hb (x.1.record q.ρ (ft x.1)), rst x (ft x.1)) ∈ S := by
  have := prob_ent hq
  have key : ∀ N : ℕ, ∀ᵐ x ∂entrance q, (A (hb (x.1.record q.ρ (hs N x.1))) ∧ (x.1.record q.ρ (hs N x.1)).2.2 = tw q (x.1.record q.ρ (hs N x.1)).2.2.w) →
      (hb (x.1.record q.ρ (hs N x.1)), rst x (hs N x.1)) ∈ S := fun N => by
    obtain ⟨K, hG, hK⟩ := given_hs hq N
    have mS : MeasurableSet {z : Rc × Radial × ModField punctured q.r | (hb z.1, z.2) ∈ S} := ((meas_hb.comp measurable_fst).prodMk measurable_snd) hS
    refine N5_2Fin.ae_of_given_on hG mS (A := fun y => A (hb y) ∧ y.2.2 = tw q y.2.2.w) (ae_of_all _ fun y hy => ?_)
    rw [hK y hy.2]
    exact (ae_map_iff (N25_6Fin.measurable_red q.r).aemeasurable (measurable_prodMk_left hS)).2 (h (hb y) hy.1)
  filter_upwards [ae_all_iff.2 key, ae_turned hq hav] with x h1 h2 hA
  obtain ⟨-, -, hc, N, hN⟩ := h2
  rw [ft_eq hc hN] at hA ⊢
  exact h1 N ⟨hA, word_ft (hs_spec hc hN).1⟩

/-- **The restarted field is a field of the disk.** -/
theorem ae_ext (hq : q.good) (hav : q.ρ < avoid q.q) : ∀ᵐ x ∂entrance q, ∃ g : DiskField, reduceField q.r (restrictField punctured g) = (rst x (ft x.1)).2 := by
  have := prob_ent hq
  have hr : 0 < q.r := N21_3Fin.r_pos hq
  have hD := RepDisk.diskKernels_diskK (q := q.q) (b := q.b) (C := q.C) hq.1
  obtain ⟨⟨L, mL, eL⟩, pL⟩ := hD.1
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have : StandardBorelSpace (Fld punctured) := LQGMetric.standardBorelSpace_distOn punctured
  have mr : Measurable fun g : DiskField => reduceField q.r (restrictField punctured g) :=
    (N21_2Fin.measurable_reduce q.r).comp (N2_3R.measurable_restrictField N21_2Fin.punctured_le)
  have key : ∀ N : ℕ, ∀ᵐ x ∂entrance q, hs N x.1 < N → ∃ g : DiskField, reduceField q.r (restrictField punctured g) = (rst x (hs N x.1)).2 := fun N => by
    obtain ⟨K, hG, hK⟩ := given_hs hq N
    set R : PlanePair q → Rc := fun x => x.1.record q.ρ (hs N x.1) with hR
    have mR : AEMeasurable R (entrance q) := hG.1
    have mG : AEMeasurable (fun x => rst x (hs N x.1)) (entrance q) := hG.2.1
    have mF : AEMeasurable (fun x => (rst x (hs N x.1)).2) (entrance q) := measurable_snd.comp_aemeasurable mG
    let A' : Set Rc := {z | z.1 < N}
    have hA' : MeasurableSet A' := measurableSet_lt measurable_fst measurable_const
    have nB : NullMeasurableSet (R ⁻¹' A') (entrance q) := mR.nullMeasurable hA'
    have hw : ∀ᵐ x ∂(entrance q).restrict (R ⁻¹' A'), (R x).2.2 = tw q (R x).2.2.w := by
      refine (ae_restrict_iff'₀ nB).2 ?_
      filter_upwards [ae_turned hq hav] with x hx hN using word_ft (hs_spec hx.2.2.1 hN).1
    -- the mixture of the disk laws
    let ν : Measure Rc := ((entrance q).restrict (R ⁻¹' A')).map R
    have mK : Measurable fun y : Rc => (L y.2.2).map Prod.snd := (Measure.measurable_map _ measurable_snd).comp (mL.comp measurable_snd.snd)
    let l : Measure DiskField := ν.bind fun y => (L y.2.2).map Prod.snd
    have hl : ∀ M : Set (ModField punctured q.r), MeasurableSet M → l.map (fun g => reduceField q.r (restrictField punctured g)) M =
        ((entrance q).restrict (R ⁻¹' A')).map (fun x => (rst x (hs N x.1)).2) M := fun M hM => by
      have h1 := hG.2.2.2.2 A' (univ ×ˢ M) hA' (MeasurableSet.univ.prod hM)
      have mI : Measurable fun y : Rc => ((L y.2.2).map Prod.snd) ((fun g : DiskField => reduceField q.r (restrictField punctured g)) ⁻¹' M) := (Measure.measurable_coe (mr hM)).comp mK
      rw [Measure.map_apply mr hM, Measure.bind_apply (mr hM) mK.aemeasurable, lintegral_map' mI.aemeasurable mR.restrict,
        Measure.map_apply_of_aemeasurable mF.restrict hM, Measure.restrict_apply₀' nB]
      refine Eq.trans ?_ (h1.symm.trans ?_)
      · refine lintegral_congr_ae ?_
        filter_upwards [hw] with x hx
        have hle := (tw_legal hq (R x).2.2.w).1
        rw [hK _ hx, Measure.map_apply (N25_6Fin.measurable_red q.r) (MeasurableSet.univ.prod hM), Measure.map_apply measurable_snd (mr hM)]
        have e3 : L (R x).2.2 = diskK q.q q.b q.C (tw q (R x).2.2.w) := by
          rw [← hx]; exact eL (by show (R x).2.2.ordered; rw [hx]; exact hle)
        rw [e3]
        congr 1; ext u; simp [diskReduction]
      · congr 1; ext x
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, mem_univ _, h.1⟩⟩
    have hl' : l.map (fun g => reduceField q.r (restrictField punctured g)) = ((entrance q).restrict (R ⁻¹' A')).map fun x => (rst x (hs N x.1)).2 := Measure.ext hl
    have fl : IsFiniteMeasure l := by
      constructor
      have h2 : l univ = l.map (fun g => reduceField q.r (restrictField punctured g)) univ := by rw [Measure.map_apply mr MeasurableSet.univ, preimage_univ]
      rw [h2, hl']; exact measure_lt_top _ _
    have sM : ∀ P : Measure (ModField punctured q.r), N22_1Fin.StdAe P := fun P =>
      ⟨Fld punctured, inferInstance, inferInstance, fun x => x.rep, reduceField q.r, N21_2Fin.measurable_rep hr, N21_2Fin.measurable_reduce q.r, ae_of_all _ fun h => (N25_2Pin.rep_spec Fact.out hr h).1⟩
    have h3 := N22_1Fin.ae_map_of_ae' (P := l) mr (N37_4Fin.stdAe_std l) (sM _) (p := fun m => ∃ g : DiskField, reduceField q.r (restrictField punctured g) = m) (ae_of_all _ fun g => ⟨g, rfl⟩)
    rw [hl'] at h3
    exact (ae_restrict_iff'₀ nB).1 (ae_of_ae_map mF.restrict h3)
  filter_upwards [ae_all_iff.2 key, ae_turned hq hav] with x h1 h2
  obtain ⟨-, -, hc, N, hN⟩ := h2
  rw [ft_eq hc hN]
  exact h1 N hN

end IGBlueprint.Lib.N72_8Fin.Drc
