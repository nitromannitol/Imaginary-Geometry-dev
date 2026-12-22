import IGBlueprint.Lib.N25_6FinTrn

/-!
# Node 25.6: the two readings of the middle cap modulo the period

The reduced field in the chart of the trace is read in the middle cap. If it comes from the plane
field, the result is the field of the frozen comparison up to a multiple of the period
(`PlRec.plane_rep`); if it comes from the disk pair, the result is the field of the disk window up to
a multiple of the period (`PlRec.disk_rep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_2Fin (IsPush exists_push fld_ext shift_apply)
open IGBlueprint.Lib.N22_1Fin (toW coe_toW)

theorem shift_shift' {V : Window} (g : Fld V) (a b : ℝ) : shift (shift g a) b = shift g (a + b) :=
  fld_ext fun φ => by rw [shift_apply, shift_apply, shift_apply]; ring

theorem rep_shift {V : Window} [Fact (points V).Nonempty] {r : ℝ} (hr : 0 < r) (K : Fld V) :
    ∃ j : ℤ, (reduceField r K).rep = shift K (j * r) :=
  N21_2Fin.reduce_eq_iff.1 (N21_2Fin.reduce_rep hr (reduceField r K)).symm

/-- The pullback only sees the restriction to a window which contains the image. -/
theorem pullAdd_restr {U W V : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points W)) (hWU : W ≤ U)
    (ha : ContinuousOn a (points V)) (h : Fld U) :
    pullAdd V f a (restrictField W h) = pullAdd V f a h := by
  refine fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := exists_push hd hi hm φ
  have e : (asTest U ψ : ℂ → ℝ) = ψ := N2_3.coe_asTest ψ (ψ.tsupport_subset.trans hWU)
  have hψ' : IsPush f V φ (asTest U ψ) := by rw [e]; exact hψ
  rw [hψ.apply hd hi hm ha, hψ'.apply hd hi (fun z hz => hWU (hm hz)) ha,
    N2_3R.restrictField_apply hWU]

namespace PlRec

variable {p : Seed} {e : PlaneRay} {s : ℝ} {U : Window} {o : Opening} {N : Nest}
  (h : PlRec p e s U o N)
include h

theorem cont_chart : ContinuousOn (fun z => -e.chartTerm p s (fx e s o z)) (points N.middle.inside) :=
  (N21_2Fin.contOn_chart_back h.gen p s).comp (opening_conf h.use).1.continuousOn (f_mid h.use)

theorem cont_term : ContinuousOn (o.windowTerm N p.q p.b) (points N.middle.inside) := by
  obtain ⟨-, -, -, htc, -⟩ := h.term_value
  refine (htc.sub h.cont_chart).congr fun z _ => ?_
  show _ = o.windowTerm N p.q p.b z - e.chartTerm p s (fx e s o z) - -e.chartTerm p s (fx e s o z)
  ring

/-- **The plane reading.** -/
theorem plane_rep {H : PlaneField} {g : Fld U} {l : ℤ}
    (hg : ∀ χ : TestC, tsupport (χ : ℂ → ℝ) ⊆ fx e s o '' points N.middle.inside →
      g (toW U χ) = H χ + p.r * l * mass χ) :
    ∃ j : ℤ, pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b)
        (reduceField p.r (pullAdd punctured (localCoord (e.inv s))
          (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H)).rep =
      shift (pullAdd N.middle.inside (fx e s o) (tm p e s o N) g) (j * p.r) := by
  have hr := N21_3Fin.r_pos h.hp
  obtain ⟨hd, hi, hmx⟩ := N21_2Fin.chart_conf h.gen s
  obtain ⟨hod, hoi⟩ := opening_conf h.use
  obtain ⟨hfd, hfi, -⟩ := fx_conf h.use h.gen (s := s)
  have hfm := f_mid h.use
  have htc := h.cont_term
  have hcc := N21_2Fin.contOn_chart_back h.gen p s
  obtain ⟨-, -, -, htm, -⟩ := h.term_value
  set K : Fld punctured := pullAdd punctured (localCoord (e.inv s))
    (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H with hK
  obtain ⟨j, hj⟩ := rep_shift hr K
  have h1 := N21_2Fin.pullAdd_shift hod hoi hfm htc (j * p.r) 0
    (g' := o.windowTerm N p.q p.b) (fun z _ => (sub_zero _).symm) K
  have h2 : pullAdd N.middle.inside (fx e s o) (tm p e s o N) g =
      shift (pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b) K) (l * p.r) := by
    refine fld_ext fun φ => ?_
    obtain ⟨ψ, hψ, hψs⟩ := exists_push hod hoi hfm φ
    have hmU : MapsTo (localCoord (e.inv s)) (points punctured) (points (⊤ : Window)) :=
      fun _ _ => trivial
    obtain ⟨χ, hχ, hχs⟩ := exists_push hd hi hmU ψ
    have hc : IsPush (fx e s o) N.middle.inside φ χ := hψ.comp hod hd hi hfm hχ
    have hs : tsupport (χ : ℂ → ℝ) ⊆ fx e s o '' points N.middle.inside := by
      refine hχs.trans ((image_mono (hψs.trans (image_mono φ.tsupport_subset))).trans ?_)
      rw [← image_comp]; exact le_rfl
    have hsU : tsupport (χ : ℂ → ℝ) ⊆ points U := hs.trans (image_subset_iff.2 h.maps)
    have hcU : IsPush (fx e s o) N.middle.inside φ (toW U χ) := by rw [coe_toW hsU]; exact hc
    have hmass : mass χ = mass φ := hc.mass hfd hfi (U := ⊤) fun _ _ => trivial
    rw [hcU.apply hfd hfi h.maps htm, hg χ hs, shift_apply, hψ.apply hod hoi hfm htc, hK,
      hχ.apply hd hi hmU hcc, hψ.integral hod hoi hfm, hmass]
    have i1 := N4_6FieldCompose.integrable_mul_test h.cont_chart φ
    have i2 := N4_6FieldCompose.integrable_mul_test htc φ
    have e1 : ∫ z, tm p e s o N z * φ z = (∫ z, -e.chartTerm p s (fx e s o z) * φ z) +
        ∫ z, o.windowTerm N p.q p.b z * φ z := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show (o.windowTerm N p.q p.b z - e.chartTerm p s (fx e s o z)) * φ z = _
      ring
    rw [e1]
    show _ = H χ + (∫ z, -e.chartTerm p s (fx e s o z) * φ z) + _ + _
    ring
  refine ⟨j - l, ?_⟩
  rw [hj, h1, h2, shift_shift', sub_zero]
  congr 1
  push_cast; ring

/-- **The disk reading.** -/
theorem disk_rep (k : DiskField) :
    ∃ j : ℤ, pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b)
        (reduceField p.r (restrictField punctured k)).rep =
      shift (pullAdd N.middle.inside (norm0 p e s o).f (fun z =>
        (norm0 p e s o).windowTerm N p.q p.b z - (norm0 p e s o).calibration p.q p.b p.C) k)
        (j * p.r) := by
  have hr := N21_3Fin.r_pos h.hp
  obtain ⟨hod, hoi⟩ := opening_conf h.use
  have hfm := f_mid h.use
  have htc := h.cont_term
  obtain ⟨hso, hc0, n, hn⟩ := h.turned
  have hpD : punctured ≤ dWin := interior_mono sdiff_subset
  have hfD : MapsTo o.f (points N.middle.inside) (points dWin) := fun z hz => hpD (hfm hz)
  obtain ⟨j, hj⟩ := rep_shift hr (restrictField punctured k)
  have h1 := N21_2Fin.pullAdd_shift hod hoi hfm htc (j * p.r) 0
    (g' := o.windowTerm N p.q p.b) (fun z _ => (sub_zero _).symm) (restrictField punctured k)
  have h2 := N21_2Fin.pullAdd_shift hod hoi hfD htc 0 (-(n * p.r))
    (g' := fun z => (norm0 p e s o).windowTerm N p.q p.b z - (norm0 p e s o).calibration p.q p.b p.C)
    (fun z hz => by
      show _ - _ = _ - _
      rw [hc0, hn z hz]; ring) k
  have h3 : shift k 0 = k := fld_ext fun φ => by rw [shift_apply]; ring
  rw [h3] at h2
  refine ⟨j - n, ?_⟩
  rw [hj, h1, pullAdd_restr hod hoi hfm hpD htc, ← hso.f, h2, shift_shift']
  congr 1
  push_cast; ring

end PlRec

end IGBlueprint.Lib.N25_6Fin
