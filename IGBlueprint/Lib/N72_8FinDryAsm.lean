import IGBlueprint.Lib.N72_8FinDryCpl
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N72_8FinSlrAsm

/-!
# Node 72.8, `DiskRay`: the assembly in the plane

`planeMeet_of`: `PlaneMeet` from the parts in the plane. The half-plane field `G` over a disc of the plane is added by a coupling; the wall line runs along a listed ray of `G` (`LineRay`); the
chart from the past carries it to a listed ray of `h` (`ChartAc`); countably many charts and constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt)
open IGBlueprint.Lib.N72_3Fin (Fit Root)
open IGBlueprint.Lib.N72_4Fin (one dfl srcP xc)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)

theorem uB_H : uB ⊆ H := fun w hw => by
  have h1 : |(w - 2 * Complex.I).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)
  have h2 : (w - 2 * Complex.I).im = w.im - 2 := by simp
  rw [h2] at h1
  show 0 < w.im
  linarith [(abs_lt.1 h1).1]

theorem to_mem {j : Dsc} (hj : j.ok) {w : ℂ} (hw : w ∈ uB) : j.to w ∈ ball j.2.1 j.2.2 := by
  unfold Dsc.to
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hj.1.le]
  exact mul_lt_of_lt_one_right hj.1 (mem_ball_iff_norm.1 hw)

theorem back_to {j : Dsc} (hj : j.ok) (w : ℂ) : j.back (j.to w) = w := by
  have : (j.2.2 : ℂ) ≠ 0 := by exact_mod_cast hj.1.ne'
  unfold Dsc.to Dsc.back; field_simp; ring

theorem back_mem {j : Dsc} (hj : j.ok) {y : ℂ} (hy : y ∈ ball j.2.1 j.2.2) : j.back y ∈ uB := by
  unfold Dsc.back uB
  rw [mem_ball_iff_norm, add_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hj.1.le, div_lt_one hj.1]
  exact mem_ball_iff_norm.1 hy

theorem ae_smul_iff {X : Type} [MeasurableSpace X] {μ : Measure X} {c : ℝ≥0∞} (hc : c ≠ 0) {C : X → Prop} : (∀ᵐ x ∂(c • μ), C x) ↔ ∀ᵐ x ∂μ, C x := by
  simp only [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem ac_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} (h : μ ≪ ν) {f : X → Y} (hf : AEMeasurable f ν) : μ.map f ≪ ν.map f := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr (h.ae_le hf.ae_eq_mk)]
  exact h.map hf.measurable_mk

theorem restr_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {S : Set Y} (hS : NullMeasurableSet S (μ.map f)) :
    (μ.map f).restrict S = (μ.restrict (f ⁻¹' S)).map f := by
  refine Measure.ext fun T hT => ?_
  rw [Measure.restrict_apply hT, Measure.map_apply₀ hf (hT.nullMeasurableSet.inter hS), Measure.map_apply_of_aemeasurable hf.restrict hT,
    Measure.restrict_apply₀ (hf.restrict.nullMeasurableSet_preimage hT)]
  rfl

/-- What holds given an event holds on the event. -/
theorem of_cond {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B : Set Ω} (hB : NullMeasurableSet B μ) {C : Ω → Prop}
    (h : ∀ᵐ x ∂ProbabilityTheory.cond μ B, C x) : ∀ᵐ x ∂μ, x ∈ B → C x := by
  refine (ae_restrict_iff'₀ hB).1 ?_
  have h1 : ∀ᵐ x ∂((μ B)⁻¹ • μ.restrict B), C x := h
  rwa [ae_smul_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at h1

theorem lat_add (p : ConeProfile) (m n m' n' : ℤ) : lat p m n + lat p m' n' = lat p (m + m') (n + n') := by unfold lat; push_cast; ring
theorem lat_neg (p : ConeProfile) (m n : ℤ) : -lat p m n = lat p (-m) (-n) := by unfold lat; push_cast; ring

/-- The field of the ball in a chart is the field of the half-plane in the chart. -/
theorem fit_up {V : Window} (hV : V ≤ hWin) {F : ℂ → ℂ} {A : ℂ → ℝ} {k : ℝ} (hd : DifferentiableOn ℂ F uB) (hi : InjOn F uB) (hm : MapsTo F uB (points V)) (hA : Lift uB F A)
    {h : HField} {d : Fld V} {a c : ℝ} (e : restrictField V h = shift d a) :
    coordField (win uB) F A k (shift d c) = coordField (win uB) F A k (shift h (c - a)) := by
  have hu : points (win uB) = uB := Rid.ball_pts _ _
  have e1 : shift d c = restrictField V (shift h (c - a)) := by
    rw [N29_12Fin.restrict_shift hV, e, N21_2Fin.shift_shift]; congr 1; ring
  rw [e1]
  exact N25_6Fin.pullAdd_restr (by rw [hu]; exact hd) (by rw [hu]; exact hi) (by rw [hu]; exact hm) hV (by rw [hu]; exact continuousOn_const.mul hA.1) _

/-- **One chart.** -/
theorem chart_line (h1 : LineRay) (h3 : SheetAc) (h4 : FieldFit) (h6 : ChartAc) {p : ConeProfile} (hp : Fit p) (s : Side) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hr2 : r < 1/2)
    (hB : ball z₀ r ⊆ H) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → WPField (srcP p).r} {u : Ω → DiskPair} {t : Ω → ℝ} {h : Ω → HField} (mx : AEMeasurable x P) (mh : AEMeasurable h P) (ax : P.map x ≪ wpField (srcP p).r)
    (ah : P.map h ≪ b.law) (hT : ∀ᵐ ω ∂P, AtTurn p (x ω) (u ω) (t ω))
    (hf : ∀ᵐ ω ∂P, ∃ m n : ℤ, restrictField (win (ball z₀ r)) (h ω) = shift (dfl p ((u ω).1.W 0) (u ω).2 s (win (ball z₀ r))) (lat p m n))
    {X : Type} [MeasurableSpace X] {ρ : WPField (srcP p).r → X} {j : Dsc} {E : Set X} {F : X → ℂ → ℂ} {A : X → ℂ → ℝ} (mρ : AEMeasurable ρ (wpField (srcP p).r)) (hj : j.ok)
    (mE : MeasurableSet E) (mF : ∀ w ∈ uB, Measurable fun y => F y w)
    (hE : ∀ y ∈ E, DifferentiableOn ℂ (F y) uB ∧ InjOn (F y) uB ∧ MapsTo (F y) uB (ball z₀ r) ∧ Lift uB (F y) (A y))
    (hac : ((wpField (srcP p).r).restrict (ρ ⁻¹' E)).map (fun x => (ρ x, sfl p j x)) ≪ ((wpField (srcP p).r).map ρ).prod ((wpField (srcP p).r).map (sfl p j)))
    (hpl : ∀ᵐ x ∂wpField (srcP p).r, ∀ u t, AtTurn p x u t → ρ x ∈ E → ∀ w ∈ uB, pl p x u t (F (ρ x) w) = j.to w) :
    ∀ᵐ ω ∂P, ρ (x ω) ∈ E → ∀ τ : ℝ, Complex.exp ((wln p (x ω).rep s).pos τ) ∈ ball j.2.1 j.2.2 → ∃ m n : ℤ, ∃ i,
      ∃ σ ∈ Lv (dual p.K) (lat p m n / chi (dual p.K)) b (z i) (h ω),
        Germ (fun v => F (ρ (x ω)) (j.back (Complex.exp ((wln p (x ω).rep s).pos v)))) (Xr (dual p.K) (lat p m n / chi (dual p.K)) b (z i) (h ω)) τ σ := by
  obtain ⟨-, -, -, hs, -⟩ := N72_4Fin.src_facts hp
  have hk := N47_2Fin.dual_flowing hp.1.1
  have hχ : chi (dual p.K) ≠ 0 := Slr.chi_ne hp
  have hwp := N42_4Fin.prob_wp hs
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (win uB)) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨0⟩
  have := N43_2Fin.isProb_law hk hb
  have hu : win uB ≤ hWin := ball_le uB_H
  have hV : win (ball z₀ r) ≤ hWin := ball_le hB
  have hVp : points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts _ _
  obtain ⟨m1, a1⟩ := h3 p hp j hj b hb
  have : IsProbabilityMeasure ((wpField (srcP p).r).map (sfl p j)) := (Measure.isProbabilityMeasure_map_iff m1).2 inferInstance
  have : IsProbabilityMeasure ((wpField (srcP p).r).map ρ) := (Measure.isProbabilityMeasure_map_iff mρ).2 inferInstance
  have mS : AEMeasurable (fun ω => sfl p j (x ω)) P := (m1.mono_ac ax).comp_aemeasurable mx
  have mR : AEMeasurable (fun ω => ρ (x ω)) P := (mρ.mono_ac ax).comp_aemeasurable mx
  have aS : P.map (fun ω => sfl p j (x ω)) ≪ b.law.map (restrictField (win uB)) := by
    have h := (ac_map ax m1).trans a1
    rwa [AEMeasurable.map_map_of_aemeasurable (m1.mono_ac ax) mx] at h
  obtain ⟨Q, q0, q1, q2, q3, q4, q5⟩ := exists_cpl (N25_2.measurable_restrictField hu) mS aS
  have up : ∀ {C : Ω → Prop}, (∀ᵐ ω ∂P, C ω) → ∀ᵐ y ∂Q, C y.1 := fun {C} h => by
    rw [← q1] at h; exact ae_of_ae_map measurable_fst.aemeasurable h
  have fs : ∀ {Y : Type} [MeasurableSpace Y] {f : Ω → Y}, AEMeasurable f P → AEMeasurable (fun y : Ω × HField => f y.1) Q := fun {Y} _ {f} hf => by
    have h' : AEMeasurable f (Q.map Prod.fst) := by rw [q1]; exact hf
    exact h'.comp_measurable measurable_fst
  have fm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ω → Y}, AEMeasurable f P → Q.map (fun y : Ω × HField => f y.1) = P.map f := fun {Y} _ {f} hf => by
    have h' : AEMeasurable f (Q.map Prod.fst) := by rw [q1]; exact hf
    have h2 := AEMeasurable.map_map_of_aemeasurable h' measurable_fst.aemeasurable
    rw [q1] at h2; exact h2.symm
  -- the joint law
  have hjo : (Q.restrict ((fun y => ρ (x y.1)) ⁻¹' E)).map (fun y => (ρ (x y.1), y.2)) ≪ ((wpField (srcP p).r).map ρ).prod b.law := by
    refine q5 X (fun ω => ρ (x ω)) _ _ E mR mE a1 (Measure.AbsolutelyContinuous.trans ?_ hac)
    have n1 : NullMeasurableSet (ρ ⁻¹' E) (P.map x) := (mρ.mono_ac ax).nullMeasurableSet_preimage mE
    have e1 : (P.map x).restrict (ρ ⁻¹' E) = (P.restrict (x ⁻¹' (ρ ⁻¹' E))).map x := restr_map mx n1
    have m2 : AEMeasurable (fun x => (ρ x, sfl p j x)) ((wpField (srcP p).r).restrict (ρ ⁻¹' E)) := (mρ.prodMk m1).restrict
    have h := ac_map (ax.restrict (ρ ⁻¹' E)) m2
    rw [e1, AEMeasurable.map_map_of_aemeasurable (by rw [← e1]; exact m2.mono_ac (ax.restrict _)) mx.restrict] at h
    exact h
  have ho := up (ae_of_ae_map mx (ax.ae_le ((h4 p hp).and hpl)))
  have hl := h1 p hp s j hj b hb z hz (Ω × HField) Q (fun y => x y.1) Prod.snd (fs mx) measurable_snd.aemeasurable (by rw [fm mx]; exact ax) q2 q3
  set B : Set (Ω × HField) := (fun y => ρ (x y.1)) ⁻¹' E with hBd
  have nB : NullMeasurableSet B Q := (fs mR).nullMeasurableSet_preimage mE
  suffices key : ∀ᵐ y ∂Q, y ∈ B → ∀ m n m' n' : ℤ, restrictField (win uB) y.2 = coordField (win uB) (F (ρ (x y.1))) (A (ρ (x y.1))) (chi (dual p.K))
        (shift (h y.1) ((lat p m' n' / chi (dual p.K) - (s.θ + π + lat p m n / chi (dual p.K))) * chi (dual p.K))) →
      ∀ i, ∀ τ ∈ Lv (dual p.K) (s.θ + π + lat p m n / chi (dual p.K)) b (z i) y.2, Xr (dual p.K) (s.θ + π + lat p m n / chi (dual p.K)) b (z i) y.2 τ ∈ uB →
        ∃ j, ∃ σ ∈ Lv (dual p.K) (lat p m' n' / chi (dual p.K)) b (z j) (h y.1),
          Germ (fun t => F (ρ (x y.1)) (Xr (dual p.K) (s.θ + π + lat p m n / chi (dual p.K)) b (z i) y.2 t)) (Xr (dual p.K) (lat p m' n' / chi (dual p.K)) b (z j) (h y.1)) τ σ by
    refine q4 _ ?_
    filter_upwards [key, hl, ho, up hT, up hf, q3] with y k1 k2 k3 k4 k5 k6 hy τ hτ
    obtain ⟨m, n, i, σ, hσ, hG⟩ := k2 τ hτ
    obtain ⟨g1, g2, g3, g4⟩ := hE _ hy
    obtain ⟨c1, c2, k7⟩ := k3.1 _ _ k4 s j hj z₀ r hr hr2 hB (F (ρ (x y.1))) (A (ρ (x y.1))) g1 g2 g3 g4 (k3.2 _ _ k4 hy)
    obtain ⟨d1, d2, k8⟩ := k5
    have e1 : lat p c1 c2 - chi (dual p.K) * (s.θ + π) - lat p d1 d2 =
        (lat p (m + c1 + -d1) (n + c2 + -d2) / chi (dual p.K) - (s.θ + π + lat p m n / chi (dual p.K))) * chi (dual p.K) := by
      rw [← lat_add, ← lat_add, ← lat_neg]; field_simp; ring
    have h9 := k6.trans (k7.trans (fit_up hV g1 g2 (by rw [hVp]; exact g3) g4 k8))
    rw [e1] at h9
    have hp0 := hG.pos
    obtain ⟨i', σ', hσ', hG'⟩ := k1 hy m n _ _ h9 i σ hσ (by rw [hp0]; exact back_mem hj hτ)
    exact ⟨_, _, i', σ', hσ', (N65_4Fin.germ_map hG _).trans hG'⟩
  by_cases h0 : Q B = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy' using absurd hy' hy
  set Q' := ProbabilityTheory.cond Q B with hQ'
  have : IsProbabilityMeasure Q' := cond_isProbabilityMeasure h0
  have ac : Q' ≪ Q := cond_absolutelyContinuous
  refine of_cond nB ?_
  have nE : ∀ᵐ y ∂Q', ρ (x y.1) ∈ E := by
    have h2 : ∀ᵐ y ∂Q.restrict B, y ∈ B := ae_restrict_mem₀ nB
    exact (ae_smul_iff (ENNReal.inv_ne_zero.2 (measure_ne_top Q B))).2 h2
  have hj' : Q'.map (fun y => (ρ (x y.1), y.2)) ≪ ((wpField (srcP p).r).map ρ).prod b.law := by
    show ((Q B)⁻¹ • Q.restrict B).map _ ≪ _
    rw [Measure.map_smul (hf := ((fs mR).prodMk measurable_snd.aemeasurable).restrict)]
    exact (Measure.smul_absolutelyContinuous).trans hjo
  have hh' : Q'.map (fun y => h y.1) ≪ b.law := by
    refine (ac_map ac (fs mh)).trans ?_
    rw [fm mh]; exact ah
  have hch := ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun m' : ℤ => ae_all_iff.2 fun n' : ℤ =>
    h6 (dual p.K) hk (s.θ + π + lat p m n / chi (dual p.K)) (lat p m' n' / chi (dual p.K)) b b hb hb z z hz hz (Ω × HField) X Q' ((wpField (srcP p).r).map ρ)
      (fun y => ρ (x y.1)) Prod.snd (fun y => h y.1) ((fs mR).mono_ac ac) measurable_snd.aemeasurable ((fs mh).mono_ac ac) hj' hh' (2 * Complex.I) 1 (win (ball z₀ r)) E F A
      one_pos uB_H (by rw [hVp]; exact hB) mE mF (fun y hy => ⟨(hE y hy).1, (hE y hy).2.1, by rw [hVp]; exact (hE y hy).2.2.1, (hE y hy).2.2.2⟩)
  filter_upwards [hch, nE] with y k1 k2 m n m' n' using k1 m n m' n' k2

/-- **`PlaneMeet`** from the parts in the plane. -/
theorem planeMeet_of (h1 : LineRay) (h2 : PastChart) (h3 : SheetAc) (h4 : FieldFit) (h5 : WallPic) (h6 : ChartAc) : PlaneMeet := by
  intro p hp s z₀ r hr hr2 hB b hb z hz Ω _ P _ x u t h mx mh ax ah hT hf
  have hB' : ball z₀ r ⊆ H := ball_subset_closedBall.trans hB
  obtain ⟨X, _, ρ, J, E, F, A, mρ, hJ, hc⟩ := h2 p hp z₀ r hr hr2 hB
  have key := ae_all_iff.2 fun n => chart_line h1 h3 h4 h6 hp s hr hr2 hB' hb hz mx mh ax ah hT hf mρ (hJ n).1 (hJ n).2.1 (hJ n).2.2.1 (hJ n).2.2.2.1 (hJ n).2.2.2.2
    (hc.mono fun x hx u t a => (hx u t a).1 n)
  filter_upwards [key, hT, ae_of_ae_map mx (ax.ae_le (hc.and (h5 p hp)))] with ω k1 k2 k3 Y Z q V hR v hv w hw hZ
  have hN := k2.near
  have hR' : Root p.K (p.r = p.a₀) (u ω).1 Y Z q V :=
    N72_3Fin.Roo.root_turn (r := (u ω).1) (s := Lst.bar (u ω).1.W) (b := 0) hN.gen hN.lim (funext fun t => (zero_add _).symm) hR
  obtain ⟨ζ, w1, w2, w3⟩ := k3.2 _ _ k2 Y Z q V hR' s
  obtain ⟨c1, c2⟩ := k3.1 _ _ k2
  obtain ⟨n, hn, w', hw', e⟩ := c2 w hw
  obtain ⟨hj, -, -, hE, -⟩ := hJ n
  obtain ⟨g1, g2, g3, -⟩ := hE _ hn
  have e2 : Complex.exp ((wln p (x ω).rep s).pos (ζ v)) = (J n).to w' := by rw [← w3 v hv w (hB' hw) hZ, ← e, c1 n hn w' hw']
  obtain ⟨m, n', i, σ, hσ, hG⟩ := k1 n hn (ζ v) (by rw [e2]; exact to_mem hj hw')
  refine ⟨m, n', i, σ, hσ, Germ.trans (y := fun v => F n (ρ (x ω)) ((J n).back (Complex.exp ((wln p (x ω).rep s).pos v)))) ?_ hG⟩
  -- the wall near `v`
  have hO : IsOpen (F n (ρ (x ω)) '' uB) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball g1 g2
  have e3 : ∀ᶠ v' in 𝓝 v, (Z s).run v' ∈ pt '' (F n (ρ (x ω)) '' uB) := (N17_2Window.continuous_run (Z s)).continuousAt.eventually
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).mem_nhds (by rw [hZ]; exact ⟨w, ⟨w', hw', e⟩, rfl⟩))
  obtain ⟨δ, hδ, e4⟩ := Metric.eventually_nhds_iff_ball.1 (e3.and (Ioo_mem_nhds hv.1 hv.2))
  have e5 : ∀ v' ∈ Icc (v - δ / 2) (v + δ / 2), (Z s).run v' ∈ pt '' (F n (ρ (x ω)) '' uB) ∧ v' ∈ Ioo (0 : ℝ) 1 := fun v' hv' =>
    e4 v' (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)
  have hI : Icc (v - δ / 2) (v + δ / 2) ⊆ Ioo 0 1 := fun v' hv' => (e5 v' hv').2
  refine ⟨δ / 2, half_pos hδ, ζ, rfl, w1.mono hI, w2.mono hI, fun v' hv' => ?_⟩
  obtain ⟨⟨_, ⟨y, hy, rfl⟩, e6⟩, e7⟩ := e5 v' hv'
  have e8 := w3 v' e7 _ (hB' (g3 hy)) e6.symm
  rw [c1 n hn y hy] at e8
  show F n (ρ (x ω)) ((J n).back (Complex.exp ((wln p (x ω).rep s).pos (ζ v')))) = value ((Z s).run v')
  rw [← e8, back_to hj, ← e6]; rfl

end IGBlueprint.Lib.N72_8Fin.Dry
