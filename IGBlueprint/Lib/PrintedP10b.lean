import IGBlueprint.S72Cone
import IGBlueprint.S24Coordinate
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph
import IGBlueprint.Lib.PrintedP10bPush
import IGBlueprint.Lib.N24_3Proper
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N72_0FinSrc
import IGBlueprint.Lib.N4_1CorrA

/-! IG IV, Theorems 4.1 and 4.6: the sides of the cone are determined by the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint

/-- The two sides are a measurable function of the field alone. -/
theorem p10b_determined (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    Recovers p.markedLaw Prod.snd p.banks := by
  obtain ⟨-, F, hF, hFe⟩ := Lib.N72_8Fin.known_of_inputs Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 (p := p) hp hr
  exact ⟨measurable_snd.aemeasurable, fun h => F (p.circular.absolute p.K (-p.b) h),
    hF.comp (Lib.N25_2.measurable_add_fld _), hFe⟩

/-- The mean of the regular part in the new domain, for the singularity of the seed at `0`. -/
def chartMean (c : InteriorChart) (q : Seed) (m : ℂ → ℝ) (ℓ : ℂ → ℝ) (w : ℂ) : ℝ :=
  c.imageMean q.q m w - q.A * ℓ w - q.b * Real.log ‖dslope c.g 0 w‖

/-- The regular part of the field in the new domain. -/
def chartField (c : InteriorChart) (q : Seed) (ℓ : ℂ → ℝ) (h : Fld c.U) : Fld c.V :=
  pullAdd c.V c.g (fun w => -(chi q.q * c.a w) - q.A * ℓ w - q.b * Real.log ‖dslope c.g 0 w‖) h

/-- Moving a field by the zero translation adds only the constant. -/
theorem p10b_move (U : Window) (c : ℝ) (h : Fld U) : moveField U 0 c h = shift h c := by
  refine Lib.N21_2Fin.fld_ext fun φ => ?_
  have hVU : ∀ w ∈ points U, w + (0:ℂ) ∈ points U := fun w hw => by simpa using hw
  have h0 := Lib.N28_2Fin.moveField_apply (c := (0:ℝ)) hVU h φ
  rw [Lib.N27_5.moveField_zero_window, zero_mul, add_zero] at h0
  rw [Lib.N28_2Fin.moveField_apply (c := c) hVU h φ, Lib.N21_2Fin.shift_apply, ← h0]

theorem p10b_unshift (U : Window) (c : ℝ) (h : Fld U) : shift (shift h c) (-c) = h := by
  refine Lib.N21_2Fin.fld_ext fun φ => ?_
  rw [Lib.N21_2Fin.shift_apply, Lib.N21_2Fin.shift_apply]; ring

theorem p10b_addConst {U : Window} {m : ℂ → ℝ} (hm : properData U m) (c : ℝ) :
    properData U fun w => m w + c := by
  have h := Lib.N30_2Around.properData_around c hm.1 hm.2.2.2.1 hm.2.1 hm.2.2.2.2 hm.2.2.1
  rw [Lib.N27_5.around_zero] at h
  simpa only [add_zero] using h

/-- The law of the ray of a proper window seen from `0`. -/
theorem p10b_sample {q : Seed} {U : Window} {m : ℂ → ℝ} {θ : ℝ} {P : Measure (Fld U)}
    (hm : properData U m) {F : Fld U → Ray} (hF : RaySample (.proper U m) q P 0 θ id F) :
    HasLawOn P (fun h => (F h, shift h (θ * q.σ))) (maximal q U fun w => m w + θ * q.σ) := by
  have h1 : HasLawOn P (fun h => (F h, moveField (around U 0) 0 (θ * q.σ) h))
      (maximal q (around U 0) fun w => m (w + 0) + θ * q.σ) := by
    have h2 := hF.2.2
    exact (ite_eq_right hm.2.2.2.1 ▸ h2 : _)
  rw [Lib.N27_5.around_zero] at h1
  simp only [add_zero, p10b_move] at h1
  exact h1

/-- Change of chart for the lines from `0`, given the change of chart for the exit law. -/
theorem p10b_lines (q : Seed) (hq : q.good) {U V : Window} {f g : ℂ → ℂ} {a u : ℂ → ℝ} {m : ℂ → ℝ}
    (hc : (InteriorChart.mk U V f g a).good) (hm : properData U m) (hu : ContinuousOn u (points V))
    (hV : ∀ m0, properData U m0 → properData V fun w => m0 (g w) + u w)
    (hlaw : ∀ (C O : Set ℂ) (h : ℝ) (C' O' : Set ℂ) (h' : ℝ) (B : Window)
      (X : Lib.N24_3Fin.Ctx U V f g a C O h C' O' h' B) (m0 : ℂ → ℝ), properData U m0 →
      exitJoint q (fun w => m0 (g w) + u w) (win (f '' points B)) V
        = (exitJoint q m0 B U).map (fun x => (Lib.N24_3Fin.imgM X x.1, pullAdd V g u x.2)))
    (θ : ℝ) (F : Fld U → Ray) (hF : RaySample (.proper U m) q (gffLaw U m) 0 θ id F)
    (G : Fld V → Ray)
    (hG : RaySample (.proper V fun w => m (g w) + u w) q (gffLaw V fun w => m (g w) + u w) 0 θ id G) :
    HasLawOn (gffLaw U m) (pullAdd V g u) (gffLaw V fun w => m (g w) + u w) ∧
    ∀ B, exitWindow B U → ∀ᵐ h ∂gffLaw U m,
      (Ray.stop V (win (f '' points B)) (G (pullAdd V g u h))).exitPath (win (f '' points B)) =
        ((Ray.stop U B (F h)).exitPath B).map (atInfinity f) := by
  have hO : Lib.N24_3Fin.OneExit q := fun W n hW B hB => ((Lib.N22_1Fin.n22_1_of q W n hq hW).1 B hB).1
  have hch := Lib.N24_3Fin.ch_of_good hc hm.2.2.1
  obtain ⟨P, -, hP⟩ := Lib.N21_2Fin.pullAdd_formula (U := U) (V := V) (f := g) hch.gd hch.gbij.injOn
    hch.gbij.mapsTo
  have hT : Measurable fun h : Fld U => pullAdd V g u h := by
    refine Lib.N25_2.measurable_fld_iff.2 fun φ => ?_
    have e : (fun h : Fld U => pullAdd V g u h φ) = fun h => h (P φ) + ∫ z, u z * φ z :=
      funext fun h => hP u hu h φ
    rw [e]
    exact (Lib.N25_2.measurable_eval (P φ)).add_const _
  have hshift : ∀ (c : ℝ) (h : Fld U), pullAdd V g u (shift h c) = shift (pullAdd V g u h) c := by
    intro c h
    have := Lib.N21_2Fin.pullAdd_shift (U := U) (V := V) (f := g) hch.gd hch.gbij.injOn hch.gbij.mapsTo
      hu c 0 (g' := u) (fun z _ => by simp) h
    rwa [sub_zero] at this
  have ctx : ∀ B, exitWindow B U → ∃ C O h C' O' h', Lib.N24_3Fin.Ctx U V f g a C O h C' O' h' B := by
    intro B hB
    obtain ⟨C, O, h, C', O', h', S, h1, h2⟩ := Lib.N24_3Fin.exists_setup hch hB.2.2.1 hB.2.2.2
    exact ⟨C, O, h, C', O', h', S, hB, h1, h2⟩
  have hEU : ∀ m0, properData U m0 → Lib.N25_1Fin.ExitLaws q U m0 := fun m0 h0 =>
    Lib.N25_1Fin.exitLaws_of Lib.N22_1Fin.n22_1_of hq h0
  have field : ∀ m0, properData U m0 →
      (gffLaw U m0).map (fun h => pullAdd V g u h) = gffLaw V fun w => m0 (g w) + u w := by
    intro m0 h0
    have hB := ((hEU m0 h0).ex.1 0).1
    obtain ⟨C, O, h, C', O', h', X⟩ := ctx _ hB
    have e1 := (Lib.N24_3Fin.joint_spec hO h0 hB).1
    have e2 := (Lib.N24_3Fin.joint_spec hO (hV m0 h0) (Lib.N24_3Fin.img_exit hch hB)).1
    have s1 := Lib.N22_1Fin.gff_map_eq h0 e1.1
    have s2 := Lib.N22_1Fin.gff_map_eq (hV m0 h0) e2.1
    have hpush : Measurable fun x : ExitPair U => (Lib.N24_3Fin.imgM X x.1, pullAdd V g u x.2) :=
      ((Lib.N24_3Fin.imgM_meas X).comp measurable_fst).prodMk (hT.comp measurable_snd)
    rw [hlaw _ _ _ _ _ _ _ X m0 h0, Measure.map_map measurable_snd hpush] at s2
    rw [← s1, Measure.map_map hT measurable_snd]
    exact s2
  refine ⟨⟨hT.aemeasurable, field m hm⟩, fun B hB => ?_⟩
  set c := θ * q.σ
  set m' := fun w => m (g w) + u w with hm'
  have hm'd : properData V m' := hV m hm
  have hm1 := p10b_addConst hm c
  have hm1' := p10b_addConst hm'd c
  have hB' := Lib.N24_3Fin.img_exit hch hB
  set B' := win (f '' points B) with hB'def
  obtain ⟨C, O, h, C', O', h', X⟩ := ctx B hB
  have hpush : Measurable fun x : ExitPair U => (Lib.N24_3Fin.imgM X x.1, pullAdd V g u x.2) :=
    ((Lib.N24_3Fin.imgM_meas X).comp measurable_fst).prodMk (hT.comp measurable_snd)
  have FU := Lib.N25_1Fin.law_stop (hEU _ hm1) (p10b_sample hm hF) hB
  have GV := Lib.N25_1Fin.law_stop (Lib.N25_1Fin.exitLaws_of Lib.N22_1Fin.n22_1_of hq hm1')
    (p10b_sample hm'd hG) hB'
  have hJ : ∀ᵐ x ∂exitJoint q (fun w => m w + c) B U, Lib.N22_1Fin.Adm q B x.1 :=
    (Lib.N24_3Fin.joint_spec hO hm1 hB).1.2.1
  have hJ' : ∀ᵐ x ∂exitJoint q (fun w => m' w + c) B' V, Lib.N22_1Fin.Adm q B' x.1 :=
    (Lib.N24_3Fin.joint_spec hO hm1' hB').1.2.1
  have e : exitJoint q (fun w => m' w + c) B' V = (exitJoint q (fun w => m w + c) B U).map
      (fun x => (Lib.N24_3Fin.imgM X x.1, pullAdd V g u x.2)) := by
    have e0 : (fun w => m' w + c) = fun w => (fun z => m z + c) (g w) + u w :=
      funext fun w => by simp only [hm']; ring
    rw [e0]
    exact hlaw _ _ _ _ _ _ B X _ hm1
  have hcc : θ * q.σ = c := rfl
  have hS := GV.1.fst
  set S := hS.mk _ with hSdef
  set Φ : Fld V → Curve := fun z => Lib.N22_1Fin.exitCurve B' (S (shift z (-c))) with hΦdef
  have hΦ : Measurable Φ :=
    (Lib.N22_1Fin.measurable_exitCurve B').comp (hS.measurable_mk.comp (Lib.N25_2.measurable_add_fld _))
  have hset : MeasurableSet {y : ExitPair V | Lib.N22_1Fin.exitCurve B' y.1 = Φ y.2} :=
    measurableSet_eq_fun ((Lib.N22_1Fin.measurable_exitCurve B').comp measurable_fst)
      (hΦ.comp measurable_snd)
  have aJ' : ∀ᵐ y ∂exitJoint q (fun w => m' w + c) B' V, Lib.N22_1Fin.exitCurve B' y.1 = Φ y.2 := by
    rw [← GV.2]
    refine (ae_map_iff GV.1 hset).2 ?_
    filter_upwards [hS.ae_eq_mk] with k hk
    simp only [hcc, hΦdef, p10b_unshift]
    rw [hk]
  rw [e] at aJ'
  have aJ : ∀ᵐ x ∂exitJoint q (fun w => m w + c) B U,
      (Lib.N22_1Fin.exitCurve B x.1).map (atInfinity f) = Φ (pullAdd V g u x.2) := by
    filter_upwards [ae_of_ae_map hpush.aemeasurable aJ', hJ] with x h1 hA
    rw [← h1, Lib.N24_3Fin.imgM_eq X hA,
      Lib.N22_1Fin.exitCurve_eq _ (Lib.N24_3Fin.starts_adm (Lib.N24_3Fin.adm_ray X hA)),
      Lib.N22_1Fin.exitCurve_eq _ (Lib.N24_3Fin.starts_adm hA)]
    exact (Lib.N24_3Fin.path_img X hA).symm
  rw [← FU.2] at aJ hJ
  rw [← GV.2] at hJ'
  have aU := ae_of_ae_map FU.1 aJ
  have hAU := ae_of_ae_map FU.1 hJ
  have aGV := ae_of_ae_map GV.1 hJ'
  have t1 : ∀ᵐ h ∂gffLaw U m, Ray.stop V B' (G (pullAdd V g u h)) = S (pullAdd V g u h) :=
    ae_of_ae_map hT.aemeasurable (by rw [field m hm]; exact hS.ae_eq_mk)
  have t2 : ∀ᵐ h ∂gffLaw U m, Lib.N22_1Fin.Adm q B' (Ray.stop V B' (G (pullAdd V g u h))) :=
    ae_of_ae_map hT.aemeasurable (by rw [field m hm]; exact aGV)
  filter_upwards [aU, hAU, t1, t2] with h h1 hA h3 h4
  rw [← Lib.N22_1Fin.exitCurve_eq _ (Lib.N24_3Fin.starts_adm h4), h3,
    ← Lib.N22_1Fin.exitCurve_eq _ (Lib.N24_3Fin.starts_adm hA), h1]
  simp only [hcc, hΦdef, hshift, p10b_unshift]

/-- Theorem 4.1: the change of chart for the line from the singular point, when the seed has no
singularity left at `0` (no `b` and `r = 2πχ`). -/
theorem p10b_ray_chart_ordinary (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hb : p.b = 0) (h2 : p.r = fullTurn * chi (dual p.K))
    (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (hℓ : ChartTurn (InteriorChart.mk dWin V f g a) ℓ) (θ : ℝ) :
    let c := InteriorChart.mk dWin V f g a
    let q := p.sourceSeed
    let m := chartMean c q p.sourceMean ℓ
    HasLawOn (gffLaw dWin p.sourceMean) (chartField c q ℓ) (gffLaw V m) ∧
    ∃ G : Fld V → Ray, RaySample (.proper V m) q (gffLaw V m) 0 θ id G ∧
      ∀ B, exitWindow B dWin → ∀ᵐ h ∂gffLaw dWin p.sourceMean,
        (Ray.stop V (c.image B) (G (chartField c q ℓ h))).exitPath (c.image B) =
          ((Ray.stop dWin B (p.sourceRay θ h)).exitPath B).map (atInfinity f) := by
  intro c q m
  set k := dual p.K with hkdef
  have hk : flowing k := ⟨Lib.N15_1.dual_pos hp.1, Lib.N15_1.dual_lt_four hp.1⟩
  have hq : q = Seed.flow k 0 0 := by
    have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have h3 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
    have e : p.r / lam k - 2 = 2 - k + fullTurn * 0 / lam k := by
      rw [mul_zero, zero_div, add_zero, h2]
      show fullTurn * (2 / Real.sqrt k - Real.sqrt k / 2) / (π / Real.sqrt k) - 2 = 2 - k
      have := Real.pi_pos
      unfold fullTurn
      field_simp
      nlinarith
    show (⟨dual p.K, p.r / lam (dual p.K) - 2, -p.b⟩ : Seed) = ⟨k, 2 - k + fullTurn * 0 / lam k, 0⟩
    rw [hb, neg_zero, ← hkdef, e]
  have hflat := Lib.N24_3Fin.flat_flow hk.1
  have hqg : q.good := by
    rw [hq]
    refine ⟨hk.1, ?_⟩
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]; linarith [hk.2]
  have hqq : q.q = k := by rw [hq]; rfl
  have hqb : q.b = 0 := by rw [hq]; rfl
  have hqA : q.A = 0 := by
    have h4 := hflat.a
    rw [← hq] at h4
    have h5 : q.a = 2 * q.σ + q.A := rfl
    linarith
  set u : ℂ → ℝ := fun w => -q.σ * a w with hudef
  have hσ : q.σ = chi k := by show chi q.q = chi k; rw [hqq]
  have hfield : chartField c q ℓ = pullAdd V g u := by
    funext h
    show pullAdd V g _ h = pullAdd V g u h
    congr 1
    funext w
    show -(chi q.q * a w) - q.A * ℓ w - q.b * Real.log ‖dslope g 0 w‖ = -q.σ * a w
    rw [hqA, hqb, hqq, hσ]; ring
  have hmean : m = fun w => p.sourceMean (g w) + u w := by
    funext w
    show p.sourceMean (g w) - chi q.q * a w - q.A * ℓ w - q.b * Real.log ‖dslope g 0 w‖ = _
    rw [hqA, hqb, hqq]; simp only [hudef, hσ]; ring
  have hsrc : properData dWin p.sourceMean :=
    ⟨Lib.N26_4Fin.disk_data.1, Lib.N26_4Fin.disk_data.2.1, Lib.N26_4Fin.disk_data.2.2.1,
      Lib.N26_4Fin.disk_data.2.2.2.1, Lib.N72_0FinSrc.source_harmonic p⟩
  have hch := Lib.N24_3Fin.ch_of_good hc hsrc.2.2.1
  have hV : ∀ m0, properData dWin m0 → properData V fun w => m0 (g w) + u w := by
    intro m0 h0
    have h6 := Lib.N24_3.image_properData hc h0 k
    have e : (InteriorChart.mk dWin V f g a).imageMean k m0 = fun w => m0 (g w) + u w := by
      funext w
      show m0 (g w) - chi k * a w = m0 (g w) + -q.σ * a w
      rw [hσ]; ring
    rw [e] at h6
    exact h6
  have hm'd := hV _ hsrc
  obtain ⟨G, -, hG⟩ := Lib.N43_1Fin.ray_known IGBlueprint.n27_3 IGBlueprint.n28_3 hk hm'd.1
    hm'd.2.2.2.1 hm'd.2.1 hm'd.2.2.2.2 hm'd.2.2.1 θ
  rw [← hq] at hG
  have hF : RaySample (.proper dWin p.sourceMean) q (gffLaw dWin p.sourceMean) 0 θ id (p.sourceRay θ) :=
    (Lib.N72_0FinSrc.sourceVersion_of_a₀ hp hr θ).2
  have H := p10b_lines q hqg hc hsrc (u := u) (continuousOn_const.mul hch.acont) hV
    (fun C O h C' O' h' B X m0 h0 => by
      have hO : Lib.N24_3Fin.OneExit q := fun W n hW B hB =>
        ((Lib.N22_1Fin.n22_1_of q W n hqg hW).1 B hB).1
      have h7 := Lib.N24_3Fin.law_img X (p := q) (hq ▸ hflat) hO h0
      have e : Lib.N24_3Fin.meanI g a q.σ m0 = fun w => m0 (g w) + u w := by
        funext w
        show m0 (g w) - q.σ * a w = m0 (g w) + -q.σ * a w
        ring
      rw [e] at h7
      exact h7)
    θ (p.sourceRay θ) hF G hG
  rw [hfield, hmean]
  exact ⟨H.1, G, hG, fun B hB => H.2 B hB⟩

/-! ### The general seed -/

/-- A circle around a point outside the image of the disk is not contained in the image. -/
theorem p10b_circle {V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ}
    (hc : (InteriorChart.mk dWin V f g a).good) {c : ℂ} (hcV : c ∉ points V) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.sphere c r, w ∉ points V := by
  by_contra hcon
  push Not at hcon
  have h0 : (0:ℂ) ∈ points dWin := Lib.N26_4Fin.disk_data.2.2.1
  have hch := Lib.N24_3Fin.ch_of_good hc h0
  have hD : points dWin = Metric.ball (0:ℂ) 1 := Lib.N40_2Rep.points_dWin
  have hgd : DifferentiableOn ℂ g (points V) := hch.gd
  have hfd : DifferentiableOn ℂ f (Metric.ball (0:ℂ) 1) := hD ▸ hch.fd
  have hgm : MapsTo g (points V) (Metric.ball (0:ℂ) 1) := hD ▸ hch.gbij.mapsTo
  have hfg : ∀ w ∈ points V, f (g w) = w := fun w hw => hc.2.2.2.2.2.1.2 hw
  have hfm : ∀ z ∈ Metric.ball (0:ℂ) 1, f z ∈ points V := fun z hz => hch.bij.mapsTo (hD ▸ hz)
  have hh : DifferentiableOn ℂ (fun z => deriv f z / (f z - c)) (Metric.ball (0:ℂ) 1) := by
    refine ((hfd.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn).div (hfd.sub_const c)
      fun z hz h => hcV ?_
    rw [← sub_eq_zero.1 h]; exact hfm z hz
  obtain ⟨H, hH⟩ := hh.isExactOn_ball
  have hγ : ∀ θ, circleMap c r θ ∈ points V := fun θ => hcon _ (circleMap_mem_sphere c hr.le θ)
  have hder : ∀ θ, HasDerivAt (fun t => H (g (circleMap c r t)) - t * Complex.I) 0 θ := by
    intro θ
    have hw := hγ θ
    have h1 : HasDerivAt g (deriv g (circleMap c r θ)) (circleMap c r θ) :=
      (hgd.differentiableAt (V.isOpen.mem_nhds hw)).hasDerivAt
    have h2 : HasDerivAt f (deriv f (g (circleMap c r θ))) (g (circleMap c r θ)) :=
      (hfd.differentiableAt (Metric.isOpen_ball.mem_nhds (hgm hw))).hasDerivAt
    have h3 : deriv f (g (circleMap c r θ)) * deriv g (circleMap c r θ) = 1 := by
      refine (h2.comp _ h1).unique ?_
      refine (hasDerivAt_id (circleMap c r θ)).congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hw] with w hw'
      exact hfg w hw'
    have h4 := ((hH _ (hgm hw)).comp _ h1).comp θ (hasDerivAt_circleMap c r θ)
    have h5 : deriv f (g (circleMap c r θ)) / (f (g (circleMap c r θ)) - c)
        * deriv g (circleMap c r θ) * (circleMap 0 r θ * Complex.I) = Complex.I := by
      rw [hfg _ hw]
      have h6 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
      rw [show circleMap c r θ - c = circleMap 0 r θ from circleMap_sub_center c r θ]
      field_simp
      linear_combination h3
    rw [h5] at h4
    have h7 : HasDerivAt (fun t : ℝ => (t:ℂ) * Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    have h8 := h4.sub h7
    rwa [sub_self] at h8
  have hconst := is_const_of_deriv_eq_zero (fun θ => (hder θ).differentiableAt) (fun θ => (hder θ).deriv)
    (2 * π) 0
  have hper : circleMap c r (2 * π) = circleMap c r 0 := by
    have := periodic_circleMap c r 0
    simpa using this
  simp only [hper, Complex.ofReal_zero, zero_mul, sub_zero] at hconst
  have h9 : ((2 * π : ℝ) : ℂ) * Complex.I = 0 := by linear_combination -hconst
  rcases mul_eq_zero.1 h9 with h | h
  · exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Complex.ofReal_eq_zero.1 h)
  · exact Complex.I_ne_zero h

/-- Compact connected sets with two points in the image of the disk have positive capacity. -/
theorem p10b_cps {V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (hc : (InteriorChart.mk dWin V f g a).good)
    (hVt : V ≠ ⊤) : Lib.N72_0FinSrc.Cps V := by
  intro K hK hKc hKV hnt
  have hne : ∃ c0, c0 ∉ points V := by
    by_contra h
    push Not at h
    exact hVt (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall h))
  obtain ⟨c0, hc0⟩ := hne
  obtain ⟨c1, hc1s, hc1⟩ := p10b_circle hc hc0 one_pos
  have h01 : c0 ≠ c1 := fun h => by
    rw [← h, Metric.mem_sphere, dist_self] at hc1s
    exact zero_ne_one hc1s
  have hex : ∃ c, c ∉ points V ∧ ∃ u ∈ K, ∃ v ∈ K, dist u c < dist v c := by
    by_contra hcon
    push Not at hcon
    have hinf : K.Infinite := hKc.infinite_of_nontrivial hnt
    set e := hinf.natEmbedding K with he
    have hed : ∀ i j : ℕ, i ≠ j → ((e i : K) : ℂ) ≠ (e j : K) := fun i j hij h =>
      hij (e.injective (Subtype.ext h))
    have heq : ∀ c, c ∉ points V → ∀ i, dist ((e i : K) : ℂ) c = dist ((e 0 : K) : ℂ) c :=
      fun c hcc i => le_antisymm (hcon c hcc _ (e 0).2 _ (e i).2) (hcon c hcc _ (e i).2 _ (e 0).2)
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := ℂ) (P := ℂ) Complex.finrank_real_complex h01 (hed 0 1 (by norm_num))
      (p := ((e 2 : K) : ℂ)) rfl (heq c0 hc0 1) (heq c0 hc0 2) rfl (heq c1 hc1 1) (heq c1 hc1 2) with h | h
    · exact hed 2 0 (by norm_num) h
    · exact hed 2 1 (by norm_num) h
  obtain ⟨c, hcV, u, hu, v, hv, huv⟩ := hex
  rw [dist_eq_norm, dist_eq_norm] at huv
  have ha : 0 < ‖u - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hcV (h ▸ hKV hu))
  have h1 := Lib.N26_3Fin.log_le_capacity hK hKV (c := c) ha huv.le (fun r hr => by
      have h2 := hKc.intermediate_value hu hv (f := fun w => ‖w - c‖) (by fun_prop) ⟨hr.1.le, hr.2.le⟩
      obtain ⟨w, hw, h3⟩ := h2
      exact ⟨w, mem_sphere_iff_norm.2 h3, hw⟩) fun r hr => p10b_circle hc hcV (ha.trans hr.1)
  have h2 : 0 < Real.log (‖v - c‖ / ‖u - c‖) := Real.log_pos ((one_lt_div ha).2 huv)
  have h3 : 0 < 16 * π ^ 2 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) h3.le

/-- Theorems 4.1 and 4.6: the change of chart for the line from the singular point, from the change
of chart for the exit law. -/
theorem p10b_ray_chart_of (hlawAll : ChartExitLaw)
    (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (hℓ : ChartTurn (InteriorChart.mk dWin V f g a) ℓ) (θ : ℝ) :
    let c := InteriorChart.mk dWin V f g a
    let q := p.sourceSeed
    let m := chartMean c q p.sourceMean ℓ
    HasLawOn (gffLaw dWin p.sourceMean) (chartField c q ℓ) (gffLaw V m) ∧
    ∃ G : Fld V → Ray, RaySample (.proper V m) q (gffLaw V m) 0 θ id G ∧
      ∀ B, exitWindow B dWin → ∀ᵐ h ∂gffLaw dWin p.sourceMean,
        (Ray.stop V (c.image B) (G (chartField c q ℓ h))).exitPath (c.image B) =
          ((Ray.stop dWin B (p.sourceRay θ h)).exitPath B).map (atInfinity f) := by
  intro c q m
  have hsrc : properData dWin p.sourceMean :=
    ⟨Lib.N26_4Fin.disk_data.1, Lib.N26_4Fin.disk_data.2.1, Lib.N26_4Fin.disk_data.2.2.1,
      Lib.N26_4Fin.disk_data.2.2.2.1, Lib.N72_0FinSrc.source_harmonic p⟩
  have hch := Lib.N24_3Fin.ch_of_good hc hsrc.2.2.1
  have hr0 : 0 < p.r := Lib.N72_0FinSrc.r_pos_of_a₀ hp.1 hr
  have hqg : q.good := (Lib.N72_0FinSrc.seed_good_iff hp.1).2 hr0
  have hgd : DifferentiableOn ℂ g (points V) := hch.gd
  have h0V : (0:ℂ) ∈ points V := hch.f0 ▸ hch.bij.mapsTo hsrc.2.2.1
  have hF0 : ∀ w ∈ points V, dslope g 0 w ≠ 0 := fun w hw => (hℓ.2.2 w hw).1
  have hFd : DifferentiableOn ℂ (dslope g 0) (points V) :=
    (Complex.differentiableOn_dslope (V.isOpen.mem_nhds h0V)).2 hgd
  set u := chartAdd g a ℓ q with hudef
  have hlog : ContinuousOn (fun w => Real.log ‖dslope g 0 w‖) (points V) :=
    hFd.continuousOn.norm.log fun w hw => norm_ne_zero_iff.2 (hF0 w hw)
  have hu : ContinuousOn u (points V) :=
    ((continuousOn_const.mul hch.acont).neg.sub (continuousOn_const.mul hℓ.1)).sub
      (continuousOn_const.mul hlog)
  have hhℓ : InnerProductSpace.HarmonicOnNhd ℓ (points V) := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen z hz
    obtain ⟨P, hP⟩ := (hFd.mono hball).isExactOn_ball
    have hL : Lift (Metric.ball z ε) P ℓ := ⟨hℓ.1.mono hball, fun w hw => by
      rw [(hP w hw).deriv]; exact hℓ.2.2 w (hball hw)⟩
    exact Lib.N4_1.harmonicOnNhd_lift Metric.isOpen_ball
      (fun w hw => (hP w hw).differentiableAt.differentiableWithinAt) hL z (Metric.mem_ball_self hε)
  have hhlog : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖dslope g 0 w‖) (points V) :=
    fun z hz => (hFd.analyticAt (V.isOpen.mem_nhds hz)).harmonicAt_log_norm (hF0 z hz)
  have hV : ∀ m0, properData dWin m0 → properData V fun w => m0 (g w) + u w := by
    intro m0 h0
    have h6 := Lib.N24_3.image_properData hc h0 q.q
    refine ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, fun z hz => ?_⟩
    have h7 := ((h6.2.2.2.2 z hz).sub ((hhℓ z hz).const_smul (c := q.A))).sub
      ((hhlog z hz).const_smul (c := q.b))
    have e : (fun w => m0 (g w) + u w) = (InteriorChart.mk dWin V f g a).imageMean q.q m0
        - q.A • ℓ - q.b • fun w => Real.log ‖dslope g 0 w‖ := by
      funext w
      simp only [hudef, chartAdd, InteriorChart.imageMean, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]; exact h7
  have hm'd := hV _ hsrc
  have hqk : flowing q.q := by
    have h := Lib.N72_0FinSrc.dual_pos hp.1
    exact ⟨h.1, h.2⟩
  obtain ⟨G, -, hG⟩ := Lib.N72_0FinSrc.ray_known_of hqg
    (Lib.N72_0FinSrc.plane_version (k := q.q) (ρ := q.ρ) (b := q.b) hqk hqg.2) hm'd.1 hm'd.2.2.2.1
    hm'd.2.1 hm'd.2.2.2.2 hm'd.2.2.1
    (by rw [Lib.N27_5.around_zero]; exact p10b_cps hc hm'd.2.2.2.1) θ
  have hF : RaySample (.proper dWin p.sourceMean) q (gffLaw dWin p.sourceMean) 0 θ id (p.sourceRay θ) :=
    (Lib.N72_0FinSrc.sourceVersion_of_a₀ hp hr θ).2
  have H := p10b_lines q hqg hc hsrc (u := u) hu hV
    (fun C O h C' O' h' B X m0 h0 => by
      have hO : Lib.N24_3Fin.OneExit q := fun W n hW B hB =>
        ((Lib.N22_1Fin.n22_1_of q W n hqg hW).1 B hB).1
      exact hlawAll q hqg hO dWin V f g a ℓ C O h C' O' h' B X m0 h0 hℓ)
    θ (p.sourceRay θ) hF G hG
  have hmean : m = fun w => p.sourceMean (g w) + u w := by
    funext w
    show p.sourceMean (g w) - chi q.q * a w - q.A * ℓ w - q.b * Real.log ‖dslope g 0 w‖ = _
    simp only [hudef, chartAdd]; ring
  have hfield : chartField c q ℓ = pullAdd V g u := rfl
  rw [hfield, hmean]
  exact ⟨H.1, G, hG, fun B hB => H.2 B hB⟩

end IGBlueprint.PrintedIV
