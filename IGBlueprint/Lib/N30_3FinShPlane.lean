import IGBlueprint.Lib.N30_3FinSh
import IGBlueprint.Lib.N30_3FinCI
import IGBlueprint.Lib.N30_2FinB2Sig

/-!
# Node 30.3, one ray under a translation: the plane

`transfer`: if the conditional law of `C` given `h` reads only a function `l h` of `h`, and `l` does not see
the translation `T`, then a formula for the law of `h` under `T` passes to the pair `(h, C)`. `one_plane`: this
applies to the ray turned by the integer of the field near the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_3FinSh

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_3Fin LQGMetric
  LQGMetric.MarkovHarm LQGMetric.MarkovZB

section Transfer

variable {Ω Y E Z : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Y} {C : Ω → E} {T : Y → Y} {L : Y → ℝ≥0∞} {l : Y → Z}

theorem transfer (hh : Measurable h) (hC : Measurable C) (hT : Measurable T) (hL : Measurable L)
    (hf : ∀ G : Y → ℝ≥0∞, Measurable G → ∫⁻ x, G (h x) ∂P = ∫⁻ x, L (h x) * G (T (h x)) ∂P)
    (hl : Measurable l) (hlT : ∀ g, l (T g) = l g)
    (hloc : ∀ D, MeasurableSet D →
      AEStronglyMeasurable[observed fun x => l (h x)] (cp (observed h) P (C ⁻¹' D)) P)
    {H : Y × E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H (h x, C x) ∂P = ∫⁻ x, L (h x) * H (T (h x), C x) ∂P := by
  have hLh : Measurable fun x => L (h x) := hL.comp hh
  -- one event of `C`
  have h1 : ∀ D, MeasurableSet D → ∀ G : Y → ℝ≥0∞, Measurable G →
      ∫⁻ x in C ⁻¹' D, G (h x) ∂P = ∫⁻ x in C ⁻¹' D, L (h x) * G (T (h x)) ∂P := by
    intro D hD G hG
    obtain ⟨f, hfm, hfe⟩ := hloc D hD
    obtain ⟨u, hu, rfl⟩ := hfm.measurable.exists_eq_measurable_comp
    rw [star hh (hC hD) hG, star hh (hC hD) (G := fun g => L g * G (T g)) (hL.mul (hG.comp hT))]
    have e1 : ∀ᵐ x ∂P, ENNReal.ofReal (cp (observed h) P (C ⁻¹' D) x) = ENNReal.ofReal (u (l (h x))) :=
      hfe.mono fun x hx => congrArg ENNReal.ofReal hx
    have hu' : Measurable fun g => ENNReal.ofReal (u (l g)) := (hu.comp hl).ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal (cp (observed h) P (C ⁻¹' D) x) * G (h x) ∂P
        = ∫⁻ x, ENNReal.ofReal (u (l (h x))) * G (h x) ∂P :=
          lintegral_congr_ae (e1.mono fun x hx => congrArg (· * G (h x)) hx)
      _ = ∫⁻ x, L (h x) * (ENNReal.ofReal (u (l (T (h x)))) * G (T (h x))) ∂P :=
          hf (fun g => ENNReal.ofReal (u (l g)) * G g) (hu'.mul hG)
      _ = ∫⁻ x, ENNReal.ofReal (cp (observed h) P (C ⁻¹' D) x) * (L (h x) * G (T (h x))) ∂P :=
          lintegral_congr_ae (e1.mono fun x hx => by
            show L (h x) * (ENNReal.ofReal (u (l (T (h x)))) * G (T (h x))) =
              ENNReal.ofReal (cp (observed h) P (C ⁻¹' D) x) * _
            rw [hx, hlT]; ring)
  have m1 : Measurable fun x => (h x, C x) := hh.prodMk hC
  have m2 : Measurable fun x => (T (h x), C x) := (hT.comp hh).prodMk hC
  have h2 : P.map (fun x => (h x, C x)) =
      (P.withDensity fun x => L (h x)).map fun x => (T (h x), C x) := by
    have : IsProbabilityMeasure (P.map fun x => (h x, C x)) :=
      (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A D} hA hD => ?_
    rw [Measure.map_apply m1 (hA.prod hD), Measure.map_apply m2 (hA.prod hD),
      withDensity_apply _ (m2 (hA.prod hD))]
    have h3 := h1 D hD (A.indicator fun _ => 1) (measurable_const.indicator hA)
    have e1 : ∫⁻ x in C ⁻¹' D, A.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P =
        P ((fun x => (h x, C x)) ⁻¹' A ×ˢ D) := by
      have : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (h x)) = (h ⁻¹' A).indicator fun _ => 1 := rfl
      rw [this, lintegral_indicator (hh hA), setLIntegral_const, one_mul,
        Measure.restrict_apply (hh hA)]
      rfl
    have e2 : ∫⁻ x in C ⁻¹' D, L (h x) * A.indicator (fun _ => (1 : ℝ≥0∞)) (T (h x)) ∂P =
        ∫⁻ x in (fun x => (T (h x), C x)) ⁻¹' A ×ˢ D, L (h x) ∂P := by
      have : (fun x => L (h x) * A.indicator (fun _ => (1 : ℝ≥0∞)) (T (h x))) =
          ((fun x => T (h x)) ⁻¹' A).indicator fun x => L (h x) := by
        funext x
        by_cases hx : T (h x) ∈ A
        · rw [indicator_of_mem hx, mul_one, indicator_of_mem (show x ∈ (fun x => T (h x)) ⁻¹' A from hx)]
        · rw [indicator_of_notMem hx, mul_zero,
            indicator_of_notMem (show x ∉ (fun x => T (h x)) ⁻¹' A from hx)]
      rw [this, lintegral_indicator (show MeasurableSet ((fun x => T (h x)) ⁻¹' A) from (hT.comp hh) hA),
        Measure.restrict_restrict (show MeasurableSet ((fun x => T (h x)) ⁻¹' A) from (hT.comp hh) hA)]
      rfl
    rw [← e1, h3, e2]
  rw [← lintegral_map hH m1, h2, lintegral_map hH m2]
  exact lint_dens hLh (hH.comp m2)

end Transfer

section Read

variable {b : Background} {p : Seed} {O : Window} {c : ℤ}

/-- The integer of the field on `O`. -/
def fl (r : ℝ) (O : Window) (g : Fld O) : ℤ := -⌊g (unitTest O) / r⌋

theorem measurable_fl (r : ℝ) : Measurable (fl r O) :=
  (Int.measurable_floor.comp ((LQGMetric.measurable_distOn_apply _).div_const _)).neg

theorem fl_shift (hO : (points O).Nonempty) {r : ℝ} (hr : 0 < r) (g : Fld O) (j : ℤ) :
    fl r O (shift g (j * r)) = fl r O g - j := by
  unfold fl
  rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hO, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne',
    Int.floor_add_intCast]
  ring

/-- Near the window the translation is a shift by turns. -/
theorem restrict_turnF (hO : O ≤ b.U) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (hv : ∀ y ∈ points O, v.1 y = c)
    (g : Fld b.U) :
    restrictField O (turnF b r v g) = shift (restrictField O g) ((c + turnN b r v g : ℤ) * r) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hO, turnF, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
    N2_3R.restrictField_apply hO, fld_add_apply, fld_smul_apply, N26_1Fin.regular_zs v.2.1.continuous]
  have e1 : mass (asTest b.U φ) = mass φ :=
    integral_congr_ae (Eventually.of_forall fun y => N4_7.asTest_apply hO φ y)
  have e2 : ∫ y, v.1 y * asTest b.U φ y = c * mass φ := by
    unfold mass
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show v.1 y * asTest b.U φ y = c * φ y
    rw [N4_7.asTest_apply hO φ y]
    by_cases hy : y ∈ points O
    · rw [hv y hy]
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hy (φ.tsupport_subset hh), mul_zero, mul_zero]
  rw [e1, e2]
  push_cast; ring

end Read

section Plane

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : Seed} {z : ℂ}
  {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {V O : Window}

/-- **Given the field, the law of the ray turned by the integer of the field on `O` reads only the pinned field
on `O`.** -/
theorem plane_local (hp : p.good) (hf : (Background.plane p.r).fits p) (hh : Measurable h)
    (hl : P.map h = (Background.plane p.r).law) (hs : RaySample (.plane p.r) p P z θ h γ)
    (hrg : ∀ᵐ x ∂P, Rg p ⊤ (γ x)) (hV : exitWindow V ⊤) (hVO : ∀ w ∈ closure (points V), w + z ∈ points O)
    {C : Ω → PlaneRay} (hC : Measurable C)
    (hCe : ∀ᵐ x ∂P, C x = (Ray.stop ⊤ V (γ x)).addIndex (fl p.r O (restrictField O (h x))))
    {D : Set PlaneRay} (hD : MeasurableSet D) :
    AEStronglyMeasurable[observed fun x => (Gauge.turns p.r).pin (restrictField O (h x))]
      (cp (observed h) P (C ⁻¹' D)) P := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have hz : z ∈ points O := by simpa using hVO 0 (subset_closure hV.1)
  have hne : (points O).Nonempty := ⟨z, hz⟩
  obtain ⟨W, hW⟩ := exists_wins hz
  obtain ⟨r, ⟨F⟩, hFr⟩ := exists_fd (b := .plane p.r) hp hf hh hl
  obtain rfl : r = p.r := hFr rfl
  obtain ⟨hz', hγ, hs⟩ := hs
  obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hE := entLaws_of N27_3K8.h21 hp
  obtain ⟨S, -, hS, -, hST⟩ := rayLoc_plane hp hE.pres hE.full hE.ray F hγ he hal hz hW
    (N := fun x => fl p.r O (restrictField O (h x))) (fun x => N25_2Pin.pin_turns hne hr _)
  have le2 : sees (.plane p.r) h O ≤ observed h := F.le O le_top
  obtain ⟨k, hk⟩ := hW.cover (closure (points V)) hV.2.2.1 hV.2.1.closure (subset_closure hV.1) hVO
  have hWk : insideCompactly (W k) ⊤ := ⟨hW.cpt k, subset_univ _⟩
  have hL := ((hS k).sup le2 hh.comap_le).cmp
  have hCm : Measurable[Com (S k ⊔ sees (.plane p.r) h O) P] C := by
    refine measurable_com_congr (g := fun x => cutRay V
      ((Ray.stop ⊤ (W k) (γ x)).addIndex (fl p.r O (restrictField O (h x))))) ?_ ?_
    · filter_upwards [hCe, hrg] with x x1 x2
      rw [x1, cutRay_eq (N26_1Fin.good_addIndex (x2.adm_stop (hW.zero k) hWk).good _),
        N22_1Fin.exitRay_addIndex, x2.stop_stop hV.1 hWk (subset_closure.trans hk)]
    · exact (measurable_cutRay V).comp (hST k)
  exact ((locS_iff le2 hh.comap_le).1 hL).2 _ ⟨hC hD, hCm hD⟩

/-- **The plane.** -/
theorem one_plane (hp : p.good) (hf : (Background.plane p.r).fits p) (hh : Measurable h)
    (hl : P.map h = (Background.plane p.r).law) (hs : RaySample (.plane p.r) p P z θ h γ)
    (v : zsSub ((Background.plane p.r).U : Set ℂ)) (c : ℤ) (hV : exitWindow V ⊤)
    (hVO : ∀ w ∈ closure (points V), w + z ∈ points O) (hv : ∀ y ∈ points O, v.1 y = c)
    {F : PlaneField × PlaneRay → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (h x, Ray.stop ⊤ V (γ x)) ∂P =
      ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens (Background.plane p.r).m v (-p.r) (h x)) *
        F (turnF (.plane p.r) p.r v (h x),
          (Ray.stop ⊤ V (γ x)).addIndex (c + turnN (.plane p.r) p.r v (h x))) ∂P := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have hz : z ∈ points O := by simpa using hVO 0 (subset_closure hV.1)
  have hne : (points O).Nonempty := ⟨z, hz⟩
  have hO : O ≤ (Background.plane p.r).U := le_top
  obtain ⟨e, I, hS⟩ := N30_2FinB2.exists_smp hp hh.aemeasurable hs
  have hrg : ∀ᵐ x ∂P, Rg p ⊤ (γ x) := hS.rg
  let n : PlaneField → ℤ := fun g => fl p.r O (restrictField O g)
  have hRm : Measurable (restrictField O : PlaneField → Fld O) := N25_2.measurable_restrictField le_top
  have hn : Measurable n := (measurable_fl p.r).comp hRm
  have hT := measurable_turnF hp hf v
  have hnT : ∀ g : PlaneField, n (turnF (.plane p.r) p.r v g) = n g - (c + turnN (.plane p.r) p.r v g) :=
    fun g => by
      show fl p.r O (restrictField O (turnF (.plane p.r) p.r v g)) = _
      rw [restrict_turnF hO p.r v hv g, fl_shift hne hr]; rfl
  -- a measurable copy of the turned ray
  obtain ⟨Q, hQ, hQe⟩ := aemeasurable_stop hrg hV.1 hV.2.2
  have hY : AEMeasurable (fun x => (Ray.stop ⊤ V (γ x)).addIndex (n (h x))) P := by
    have h1 : AEMeasurable (fun x => Ray.stop ⊤ V (γ x)) P :=
      (hQ.comp_aemeasurable hs.2.1).congr (hQe.mono fun x hx => hx.symm)
    exact measurable_addIndexP.comp_aemeasurable ((hn.comp hh).aemeasurable.prodMk h1)
  have hCe : ∀ᵐ x ∂P, hY.mk _ x = (Ray.stop ⊤ V (γ x)).addIndex (n (h x)) := hY.ae_eq_mk.symm
  have hl' : Measurable fun g : PlaneField => (Gauge.turns p.r).pin (restrictField O g) :=
    (N25_2Pin.measurable_pin_turns hne hr).comp hRm
  have key := transfer (P := P) (h := h) (C := hY.mk _) (T := turnF (.plane p.r) p.r v)
    (L := fun g => ENNReal.ofReal (N26_1Fin.dens (Background.plane p.r).m v (-p.r) g))
    (l := fun g : PlaneField => (Gauge.turns p.r).pin (restrictField O g))
    (H := fun y => F (y.1, y.2.addIndex (-n y.1))) hh hY.measurable_mk hT
    (measurable_densE _ v _) (fun G hG => field_shift hp hf hh hl v hG) hl'
    (fun g => by
      show (Gauge.turns p.r).pin (restrictField O (turnF (.plane p.r) p.r v g)) = _
      rw [restrict_turnF hO p.r v hv g, N25_2Pin.pin_turns_shift hne hr]; rfl)
    (fun D hD => plane_local hp hf hh hl hs hrg hV hVO hY.measurable_mk hCe hD)
    (hF.comp (measurable_fst.prodMk (measurable_addIndexP.comp
      ((hn.comp measurable_fst).neg.prodMk measurable_snd))))
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hCe] with x hx
    show _ = F (h x, (hY.mk _ x).addIndex (-n (h x)))
    rw [hx, N25_1Fin.addIndex_addIndex, add_neg_cancel, addIndex_zero']
  · filter_upwards [hCe] with x hx
    show _ * F (turnF (.plane p.r) p.r v (h x),
      (hY.mk _ x).addIndex (-n (turnF (.plane p.r) p.r v (h x)))) = _
    rw [hx, N25_1Fin.addIndex_addIndex, hnT]
    congr 4
    ring

end Plane

end IGBlueprint.Lib.N30_3FinSh
