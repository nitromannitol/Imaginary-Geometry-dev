import IGBlueprint.Lib.N48_3FinCelLaw
import IGBlueprint.Lib.N48_2FinPly

/-!
# Node 48.3, the last clause: the chart is read from the data of the disk and the piece

`read_all`: there are measurable functions of the data of the disk and of the piece which are, at almost every field of the event `EQ`, the chart `Tq` and
the argument `Aq` of its derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Reads gfld Ker)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin (prj arl swp)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' bas)
open IGBlueprint.Lib.N48_2Fin

/-- The code of the data of the disk. -/
abbrev SD := (N28_2Fin.RayStd × N28_2Fin.RayStd) × Curve × N2_3.PCode

def enD (y : Dat) : SD := ((N28_2Fin.encR y.1.1, N28_2Fin.encR y.1.2), y.2.1, N2_3.pcode y.2.2)

theorem enD_meas : Measurable enD :=
  ((N28_2Fin.measurable_encR.comp (measurable_fst.comp measurable_fst)).prodMk (N28_2Fin.measurable_encR.comp (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (N2_3.measurable_pcode.comp (measurable_snd.comp measurable_snd)))

theorem enD_inj {y y' : Dat} (h : (∀ n, y.1.1 n ∈ N22_1Fin.Good) ∧ ∀ n, y.1.2 n ∈ N22_1Fin.Good)
    (h' : (∀ n, y'.1.1 n ∈ N22_1Fin.Good) ∧ ∀ n, y'.1.2 n ∈ N22_1Fin.Good) (e : enD y = enD y') : y = y' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e3, e4⟩ := Prod.mk.inj e1
  obtain ⟨e5, e6⟩ := Prod.mk.inj e2
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext e5 ?_)
  · have := congrArg N28_2Fin.decR e3
    rwa [N28_2Fin.decR_encR h.1, N28_2Fin.decR_encR h'.1] at this
  · have := congrArg N28_2Fin.decR e4
    rwa [N28_2Fin.decR_encR h.2, N28_2Fin.decR_encR h'.2] at this
  · have := congrArg N2_3.pdec e6
    rwa [N2_3.pdec_pcode, N2_3.pdec_pcode] at this

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem Cel.at_pt {b i m a : ℕ} {h : PlaneField} (C : Cel K G b q L R i m a h) {w : ℂ} (hw : w ∈ H) :
    Tq K b q L R i m a h (pt w) = pt (localCoord (Tq K b q L R i m a h) w) := by
  have h1 : Tq K b q L R i m a h (pt w) ∈ half := (connectedComponentIn_subset _ _).trans sdiff_subset (C.chart.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
  refine (N14_2Fin.pt_value_eq fun e => ?_).symm
  obtain ⟨v, -, e'⟩ := h1
  rw [e] at e'
  exact OnePoint.coe_ne_infty _ e'

/-- The chart from the two disks. -/
theorem Cel.inv {b i m a : ℕ} {h : PlaneField} (C : Cel K G b q L R i m a h) {w : ℂ} (hw : w ∈ H) : localCoord (Tq K b q L R i m a h) w =
    -(invFunOn (localCoord ((lE K b q L R i h).chartAt (q i))) H (prj (lQ K q L R m a h) (q m) w))⁻¹ := by
  obtain ⟨h1, h2⟩ := C.rel w hw
  rw [← h2, ← prj_eq C.val (inv_H h1), C.conf.2.injOn.leftInvOn_invFunOn (inv_H h1), inv_neg, inv_inv, neg_neg]

theorem Tq_off {b i m a : ℕ} {h : PlaneField} {p : Sph} (hp : p ∉ closure half) :
    Tq K b q L R i m a h p = lim (⊥ : Filter Sph) := by
  unfold Tq Swc.Tm Tc extendFrom limUnder
  rw [show 𝓝[half] p = ⊥ from notMem_closure_iff_nhdsWithin_eq_bot.1 hp, Filter.map_bot]

variable (E : Env K G F q L R) (hP : Proj K G) {b i : ℕ} (hi : q i = 0) {m a : ℕ}
include E hP hi

theorem pq_good : ∀ᵐ h ∂PQ K G b q L R i m a, h ∈ EQ K G b q L R i m a ∧ Cel K G b q L R i m a h :=
  (pq_cel E hP hi).mono fun _ h => ⟨h.1, h.2.1⟩

theorem tq_meas {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun h => localCoord (Tq K b q L R i m a h) w) (PQ K G b q L R i m a) := by
  have hg := pq_good E hP (b := b) hi (m := m) (a := a)
  have h1 := prj_meas (lq_code (G := G) E b i m a) (hg.mono fun h h => h.2.val') (q m) hw
  have h2 := inv_meas ((E.pe_code b i m).mono_ac (pq_ac' (G := G) b i m a)) (hg.mono fun h h => h.2.val) (q i) (hg.mono fun h h => h.2.conf) h1
    (hg.mono fun h h => by
      have := h.2.conf.2.mapsTo (inv_H (h.2.rel w hw).1)
      rwa [prj_eq h.2.val (inv_H (h.2.rel w hw).1), (h.2.rel w hw).2] at this)
  exact h2.inv.neg.congr (hg.mono fun h h => (h.2.inv hw).symm)

omit hP hi in
theorem nq_meas (i m : ℕ) : AEMeasurable (fun h => (nq L R i m h : ℝ)) (plaw (sd (dual K))) := by
  have m1 : AEMeasurable (fun h => (R m h).groundIndex) (plaw (sd (dual K))) :=
    N48_1Fin.ground_aem ((E.base i).right m).1.aemeasurable ((E.good m).mono fun h g => ⟨_, g.right.choose, g.world.nR _ N32_3Fin.Good.mem_z, g.right.choose_spec⟩)
  have m2 : AEMeasurable (fun h => (L i h).groundIndex) (plaw (sd (dual K))) :=
    N48_1Fin.ground_aem ((E.base i).left i).1.aemeasurable ((E.good i).mono fun h g => ⟨_, g.left.choose, g.world.nL _ N32_3Fin.Good.mem_z, g.left.choose_spec⟩)
  exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp_aemeasurable ((m1.sub m2).sub_const 1)

theorem aq_meas {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun h => Aq K b q L R i m a h w) (PQ K G b q L R i m a) := by
  have hg := pq_good E hP (b := b) hi (m := m) (a := a)
  have h1 := tq_meas E hP (b := b) hi (m := m) (a := a) hw
  have h2 := arl_meas (lq_code (G := G) E b i m a) (hg.mono fun h h => h.2.val') hw
  have h3 : AEMeasurable (fun h => arl (lE K b q L R i h) (-(localCoord (Tq K b q L R i m a h) w)⁻¹)) (PQ K G b q L R i m a) :=
    rnd_val (F := fun h => arl (lE K b q L R i h)) (fun z hz => arl_meas ((E.pe_code b i m).mono_ac (pq_ac' (G := G) b i m a)) (hg.mono fun h h => h.2.val) hz)
      h1.inv.neg (hg.mono fun h h => inv_H (h.2.rel w hw).1) (hg.mono fun h h => (prj_lift (z := 0) h.2.val).1)
  have h4 := (nq_meas E i m).mono_ac (pq_ac (K := K) (G := G) (q := q) (L := L) (R := R) b i m a)
  refine (((h2.sub h3).add ((Complex.measurable_arg.comp_aemeasurable h1).const_mul 2)).sub ((h4.add_const 1).mul_const (2 * π))).congr (ae_of_all _ fun h => ?_)
  show _ = (if w ∈ H then _ else _)
  rw [ite_eq_left hw]; rfl

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
/-- **The chart and its argument are functions of the data of the disk and of the piece.** -/
theorem read_all (hq : ∀ a, q a ∈ dyadicSeeds ⊤) : ∃ (φ : SD × Curve → SphereMap) (ψ : SD × Curve → ℂ → ℝ), Measurable φ ∧ Measurable ψ ∧
    ∀ᵐ h ∂PQ K G b q L R i m a, φ (enD (bas (dual K) (q b) q L R i h), AA K G b q L R i m h) = Tq K b q L R i m a h ∧
      ψ (enD (bas (dual K) (q b) q L R i h), AA K G b q L R i m h) = Aq K b q L R i m a h := by
  have := E.prob
  have hac := pq_ac (K := K) (G := G) (q := q) (L := L) (R := R) b i m a
  have hac' := pq_ac' (K := K) (G := G) (q := q) (L := L) (R := R) b i m a
  have hg := pq_good E hP (b := b) hi (m := m) (a := a)
  have hstd : N22_1Fin.StdAe (PQ K G b q L R i m a) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  have hX : AEMeasurable (fun h => (enD (bas (dual K) (q b) q L R i h), AA K G b q L R i m h)) (PQ K G b q L R i m a) :=
    (enD_meas.comp_aemeasurable (((E.given_pe b i m).1).mono_ac hac')).prodMk ((E.aa_meas b i m).mono_ac hac')
  obtain ⟨D, d1, d2⟩ := E.det_fwd hq b i m
  let D' : Set PlaneField := {h | h ∈ D ∧ h ∈ EE K b q L R i m ∧ (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good}
  have hD' : ∀ᵐ h ∂PQ K G b q L R i m a, h ∈ D' := by
    filter_upwards [hac.ae_le d1, hg, hac.ae_le (E.wal_good i)] with h h1 h2 h3 using ⟨h1, h2.1.1, h3⟩
  have det : ∀ x ∈ D', ∀ y ∈ D', (enD (bas (dual K) (q b) q L R i x), AA K G b q L R i m x) = (enD (bas (dual K) (q b) q L R i y), AA K G b q L R i m y) →
      Tq K b q L R i m a x = Tq K b q L R i m a y ∧ Aq K b q L R i m a x = Aq K b q L R i m a y := by
    rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    have e3 := enD_inj x3 y3 e1
    obtain ⟨-, e4, -, e5⟩ := d2 x x1 y y1 x2 y2 e3 e2
    have e6 : lE K b q L R i x = lE K b q L R i y := lE_eq (Prod.mk.inj e3).1
    have e7 : lQ K q L R m a x = lQ K q L R m a y := by
      show diskAt _ (wal L R m _) _ _ = diskAt _ (wal L R m _) _ _
      rw [e4]
    have e8 : Tq K b q L R i m a x = Tq K b q L R i m a y := by unfold Tq; rw [e6, e7]
    refine ⟨e8, funext fun w => ?_⟩
    unfold Aq
    rw [e6, e7, e8, show nq L R i m x = nq L R i m y by unfold nq; rw [e5]]
  obtain ⟨Z, z1, z2, z3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace H).exists_countable_dense_subset
  have i2 : PolishSpace Sph := inferInstance
  have i3 : StandardBorelSpace Sph := inferInstance
  obtain ⟨φ, p1, p2, p3⟩ := rec_fun (P := PQ K G b q L R i m a) (ψ := Tq K b q L R i m a) (S := closure half) (D := pt '' Z)
    (f := fun h => (enD (bas (dual K) (q b) q L R i h), AA K G b q L R i m h))
    ((image_mono z1).trans subset_closure) (z2.image _) (closure_minimal (by
      rintro _ ⟨w, hw, rfl⟩
      exact map_mem_closure OnePoint.continuous_coe (z3 hw) fun v hv => ⟨v, hv, rfl⟩) isClosed_closure)
    (hg.mono fun h h => h.2.chart.1.2) (by
      rintro _ ⟨w, hw, rfl⟩
      exact N32_3Fin.recovers_std hstd hX ((OnePoint.continuous_coe.measurable.comp_aemeasurable (tq_meas E hP hi (z1 hw))).congr
        (hg.mono fun h h => (h.2.at_pt (z1 hw)).symm)) hD' fun x hx y hy h => by rw [(det x hx y hy h).1]) (lim (⊥ : Filter Sph))
  obtain ⟨ψ, s1, s2, s3⟩ := rec_fun (P := PQ K G b q L R i m a) (ψ := Aq K b q L R i m a) (S := H) (D := Z)
    (f := fun h => (enD (bas (dual K) (q b) q L R i h), AA K G b q L R i m h)) z1 z2 z3 (hg.mono fun h h => h.2.lift.1)
    (fun w hw => N32_3Fin.recovers_std hstd hX (aq_meas E hP hi (z1 hw)) hD' fun x hx y hy h => by rw [(det x hx y hy h).2]) 0
  refine ⟨φ, ψ, measurable_pi_iff.2 p1, measurable_pi_iff.2 s1, ?_⟩
  filter_upwards [p3, s3] with h h1 h2
  refine ⟨funext fun p => ?_, funext fun w => ?_⟩
  · by_cases hp : p ∈ closure half
    · exact h1 p hp
    · rw [p2 _ p hp, Tq_off hp]
  · by_cases hw : w ∈ H
    · exact h2 w hw
    · rw [s2 _ w hw]; exact (ite_eq_right hw).symm

end IGBlueprint.Lib.N48_3Fin
