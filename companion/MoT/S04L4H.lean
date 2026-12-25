import MoT.S04L4F

/-!
# L4, part H: the surfaces. A map `M` on fields which does not see the chart `z ↦ e^T z` has the same law on the field plus a constant, and on
the last-zero chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d : ℝ} {S : Type} [MeasurableSpace S]

theorem measurable_shift (c : ℝ) : Measurable fun h : Fld U => shift h c := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_apply]
  exact (Lib.N25_2.measurable_eval φ).add_const _

theorem shift_zero (h : Fld U) : shift h (-0) = h :=
  Lib.N25_2.fld_ext fun φ => by rw [shift_apply]; simp

/-- Adding a constant. -/
theorem shift_law (γ : ℝ) (hv : Lat U G v) (hd : 0 ≤ d) {M : Fld U → S} (hM : Measurable M)
    (hI : ∀ (T : ℝ) (h : Fld U), M (chg γ U (mulChart (Real.exp T)) h) = M h) (c : ℝ) :
    HasLawOn ((fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2) (fun h => M (shift h c))
      (((fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2).map M) := by
  have hv0 := pos_of_lat hv
  have hF := measurable_fieldOf (U := U) γ
  have hs := mp_skew hv (mp_rec hv0 hd (-c)) (measurable_tau (-c))
  have hm : Measurable fun h : Fld U => M (shift h c) := hM.comp (measurable_shift c)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [(firstHit_law γ hv d).2, Measure.map_map hm hF, Measure.map_map hM hF]
  conv_rhs => rw [← hs.map_eq, Measure.map_map (hM.comp hF) hs.measurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tme_F hv0.le d)] with q hq
  show M (shift (fieldOf γ q) c) = M (fieldOf γ (shR (tau (-c) q.1, -c, q.1), dil U (tau (-c) q.1) q.2))
  rw [← fieldOf_chart γ hv hq, hI, neg_neg]

/-- The last-zero chart. -/
theorem lastZero_surface (γ : ℝ) (hv : Lat U G v) (hd : 0 < d) {M : Fld U → S} (hM : Measurable M)
    (hI : ∀ (T : ℝ) (h : Fld U), M (chg γ U (mulChart (Real.exp T)) h) = M h) :
    HasLawOn (fieldSample U G) (fun p => M (radField γ (Anc.lastZero v d p.1) p.2))
      (((fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2).map M) := by
  have hv0 := pos_of_lat hv
  have hF := measurable_fieldOf (U := U) γ
  have hs := mp_skew hv (mp_recL hv0 hd) measurable_lz
  have hZ := lastZero_law γ U G v d
  refine ⟨hM.comp_aemeasurable hZ.1, ?_⟩
  have e : (fieldSample U G).map (fun p => M (radField γ (Anc.lastZero v d p.1) p.2)) =
      ((fieldSample U G).map fun p => radField γ (Anc.lastZero v d p.1) p.2).map M :=
    (AEMeasurable.map_map_of_aemeasurable hM.aemeasurable hZ.1).symm
  rw [e, hZ.2, (firstHit_law γ hv d).2, Measure.map_map hM hF, Measure.map_map hM hF, ← hs.map_eq,
    Measure.map_map (hM.comp hF) hs.measurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tme_F hv0.le d)] with q hq
  show M (fieldOf γ (shR (lz q.1, 0, q.1), dil U (lz q.1) q.2)) = M (fieldOf γ q)
  rw [← fieldOf_chart γ hv hq, hI, shift_zero]

theorem bead_chart (γ T : ℝ) (h : HField) : Bead.of γ (chg γ hWin (mulChart (Real.exp T)) h) = Bead.of γ h :=
  ((DBead.mk_eq_iff γ (h, (Fin.elim0 : Fin 0 → Curve)) (chg γ hWin (mulChart (Real.exp T)) h, Fin.elim0)).2 ⟨Real.exp T, Real.exp_pos T, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

theorem sphere_chart (γ T : ℝ) (h : PlaneField) :
    DSphere.mk γ (chg γ ⊤ (mulChart (Real.exp T)) h, (Fin.elim0 : Fin 0 → Curve)) = DSphere.mk γ (h, Fin.elim0) :=
  ((DSphere.mk_eq_iff γ (h, (Fin.elim0 : Fin 0 → Curve)) (chg γ ⊤ (mulChart (Real.exp T)) h, Fin.elim0)).2 ⟨(Real.exp T : ℝ), Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne',
    Prod.ext rfl (funext fun i => i.elim0)⟩).symm

theorem measurable_sphere (γ : ℝ) : Measurable fun h : PlaneField => DSphere.mk γ (h, (Fin.elim0 : Fin 0 → Curve)) :=
  (DSphere.measurable_mk γ 0).comp (measurable_id.prodMk measurable_const)

theorem coneDrift_pos {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : 0 < coneDrift γ W := div_pos hW (mul_pos two_pos hγ.1)

theorem thick_shift_aux {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) (c : ℝ) :
    HasLawOn (thickField γ W) (fun h => Bead.of γ (shift h c)) ((thickField γ W).map (Bead.of γ)) :=
  shift_law γ .strip (div_nonneg (sub_nonneg.2 hW) hγ.1.le) (Bead.measurable_of γ) (bead_chart γ) c

theorem cone_shift_aux {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ) :
    HasLawOn (coneField γ W) (fun h => DSphere.mk γ (shift h c, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) :=
  shift_law γ .cylinder (coneDrift_pos hγ hW).le (measurable_sphere γ) (sphere_chart γ) c

theorem thick_lastZero_aux {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) :
    HasLawOn (fieldSample hWin latH) (fun p => Bead.of γ (radField γ (Anc.lastZero 2 (wedgeDrift γ W) p.1) p.2))
      ((thickField γ W).map (Bead.of γ)) :=
  lastZero_surface γ .strip (div_pos (sub_pos.2 hW) hγ.1) (Bead.measurable_of γ) (bead_chart γ)

theorem cone_lastZero_aux {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (fieldSample ⊤ latC)
      (fun p => DSphere.mk γ (radField γ (Anc.lastZero 1 (coneDrift γ W) p.1) p.2, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) :=
  lastZero_surface γ .cylinder (coneDrift_pos hγ hW) (measurable_sphere γ) (sphere_chart γ)

end MoT.S04L4
