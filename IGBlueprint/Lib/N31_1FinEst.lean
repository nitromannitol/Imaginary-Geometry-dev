import IGBlueprint.Lib.N31_1FinOne
import IGBlueprint.Lib.N31_1FinRd
import IGBlueprint.Lib.N31_1FinRdg

/-!
# Node 31.1: the reader of one window

`GoodF`: the almost sure properties of a plane field which are used over one record. `win_joined`: a window through which a
good model ray is seen joins the ray from `0` to the ray from its seat. `exists_win_reader`: a reader of the window with a
mean at least `p` in the model; `p` depends on `k` only. Where the reader does not vanish the two rays are joined.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Fin (Bk Sees Lands)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)
open IGBlueprint.Lib.N21_2Fin (planeField)

variable {k : ℝ}

/-- The almost sure properties of the plane field: the ray from `0` is regular, the samples of the rays from the points
`Y n` are read by the ray kernels, and a trial with gap zero joins the two rays. -/
structure GoodF (hk : flowing k) (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (Y : ℕ → ℂ) (J : PlaneField → ℤ)
    (T : ℕ → PlaneField → Ray) (h : PlaneField) : Prop where
  nice : Nice (ray F θ 0 h)
  fine : N29_7Fin.Fine (ray F θ 0 h)
  smp : ∀ n, Smp (good hk) (Y n) θ (T n) h
  join : ∀ (n : ℕ) (d : Side) (O K : Set ℂ),
    (Passage.ray ⊤ 0 ((ray F θ 0 h).addIndex (J h)).sequence k θ).trial (Passage.ray ⊤ (Y n) (T n h) k θ) k d 0 O →
    (∀ r < 0, ln F θ 0 h r ∈ K) → O ⊆ K → Joined (ln F θ 0 h) (ln F θ (Y n) h) K

variable {F : WPField (sd k).r → PlaneRay} {θ Λ : ℝ} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
  {d : Side} {e : PlaneRay} {y : ℂ}

theorem win_joined (hk : flowing k) {h : PlaneField} (hG : GoodF hk F θ Y J T h)
    (hrec : e.absolute 0 = (ray F θ 0 h).absolute 0) (hw : Win0 Λ d e y.re y.im) {C : ℝ}
    (htr : e.trace 0 ⊆ ball 0 C) (hC : ∀ u : ℂ, Vis e 0 u → u.im ≤ 2 → cexp (Psi e 0 u) ∈ ball (0 : ℂ) C) {n : ℕ} {g : Ray}
    (hg : N28_2Fin.Fine (around hWin I) g) (hL : Lands k d (univ \ badx d e y) g)
    (hS : Sees k ⊤ (Y n) θ (hCap 2) (wf e y.re y.im) (fun v => wa e y.re y.im v + J h * (2 * π)) g (T n h)) :
    Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C) := by
  have h1 := trial_of_sees hk hrec hG.nice hG.fine (J h) hw hC (hG.smp n).fine hg hL hS
  have h2 : e.trace 0 = (ray F θ 0 h).trace 0 := (N27_1Q14.same_of_absolute hrec (s := 0) le_rfl).trace le_rfl
  have h3 : ∀ r < 0, ln F θ 0 h r ∈ closedBall (0 : ℂ) C := fun r hr => by
    have h4 : (ray F θ 0 h).η r ∈ e.trace 0 := h2 ▸ mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hr.le))
    have h5 : ln F θ 0 h r = (ray F θ 0 h).η r := add_zero ((ray F θ 0 h).η r)
    rw [h5]
    exact ball_subset_closedBall (htr h4)
  exact hG.join n d (ball 0 C) (closedBall 0 C) h1 h3 ball_subset_closedBall

theorem measurable_lft (k θ : ℝ) (n : ℤ) : Measurable (lft k θ n) := by
  have h : lft k θ n = fun h => shift h (θ * (sd k).σ + -(n : ℝ) * (sd k).r) := by
    funext h
    unfold lft
    rw [N29_1.moveField_plane_zero, N21_2Fin.shift_shift]
  rw [h]
  exact N25_2.measurable_add_fld _

theorem measurable_lft_J (k θ : ℝ) (hJ : Measurable J) : Measurable fun h => lft k θ (J h) h := by
  intro B hB
  have h1 : (fun h => lft k θ (J h) h) ⁻¹' B = ⋃ n : ℤ, J ⁻¹' {n} ∩ lft k θ n ⁻¹' B := by
    ext h
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hh => ⟨J h, rfl, hh⟩, fun ⟨n, h2, h3⟩ => by rw [h2]; exact h3⟩
  rw [h1]
  exact MeasurableSet.iUnion fun n => (hJ (measurableSet_singleton n)).inter (measurable_lft k θ n hB)

/-- **The reader of a window.** -/
theorem exists_win_reader (hk : flowing k) (d : Side) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ {Λ : ℝ} {e : PlaneRay} {y : ℂ}, Win0 Λ d e y.re y.im →
      volume {t ∈ Bk d e 0 | ¬ Iso e 0 t} = 0 →
      LQGMetric.ZBAdmissible (ow e) →
      (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) = gffLaw (ow e) (e.extMean (sd k) 0) →
      (∀ v ∈ halfDisk 4, |e.extMean (sd k) 0 (wf e y.re y.im v) - chi k * wa e y.re y.im v - d.sign * lam k| ≤ v.im) →
      ∃ G : Fld (hCap 2) → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
        p ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => d.sign * lam k) ∧
        ∀ {F : WPField (sd k).r → PlaneRay} {θ C : ℝ} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
          {n : ℕ} {μ : Measure PlaneField}, Measurable J → Measurable (T n) →
          (∀ᵐ h ∂μ, GoodF hk F θ Y J T h) → (∀ᵐ h ∂μ, e.absolute 0 = (ray F θ 0 h).absolute 0) →
          μ.map (fun h => restrictField (ow e) (lft k θ (J h) h)) =
            (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) →
          e.trace 0 ⊆ ball 0 C → (∀ u : ℂ, Vis e 0 u → u.im ≤ 2 → cexp (Psi e 0 u) ∈ ball (0 : ℂ) C) →
          cexp (Psi e 0 y) = Y n →
          ∀ᵐ h ∂μ, G (wrd k e y (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
            Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C) := by
  obtain ⟨p, hp, hW⟩ := N31_1FinN1.wallTrialSet hk d isOpen_univ (mem_univ (0 : ℝ))
  refine ⟨p, hp, fun {Λ e y} hw hnull hadm hfl hmean => ?_⟩
  obtain ⟨R, hRa, hRF, hRp⟩ := hW (badx d e y) (badx_null hw.pos hnull)
  have hpt : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap 2
  have hc4 : points (hCap 2) ⊆ halfDisk 4 := hpt.subset.trans hd24
  have hI2 : I ∈ halfDisk 2 := ⟨show 0 < I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  obtain ⟨G, hGm, hG1, hGp, hGr⟩ := exists_reader_top hk (d.sign * lam k) (N31_1FinN1.cap_le 2) (hpt ▸ hI2)
    (hpt ▸ N31_1FinN1.disc_sc) (by rw [hpt]; exact isBounded_ball.subset inter_subset_right) hRa
    fun g hg => (hRF g hg).1
  refine ⟨G, hGm, hG1, hRp.trans hGp, ?_⟩
  intro F θ C Y J T n μ hJ hT hgood hrec hlaw htr hC hseat
  have hm : MapsTo (wf e y.re y.im) (halfDisk 4) (points (ow e)) := fun v hv => by
    rw [points_ow hw.fine.gen]; exact (hw.ext hv).1
  have hrm : Measurable (wrd k e y : Fld (ow e) → Fld (hCap 2)) := measurable_wrd hw hm
  have hlm : Measurable fun h : PlaneField => restrictField (ow e) (lft k θ (J h) h) :=
    (N25_2.measurable_restrictField le_top).comp (measurable_lft_J k θ hJ)
  have hred : ∀ i : ℤ, ∀ᵐ h ∂μ, J h = i → G (wrd k e y (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
      Joined (ln F θ 0 h) (ln F θ (Y n) h) (closedBall 0 C) := fun i => by
    have hset : MeasurableSet {h | J h = i} := hJ (measurableSet_singleton i)
    refine (ae_restrict_iff' hset).1 ?_
    have hlift : Lift (points (hCap 2)) (wf e y.re y.im) fun v => wa e y.re y.im v + i * (2 * π) :=
      ⟨(hw.lift.1.mono hc4).add continuousOn_const, fun v hv => N59_2Fin.argOf_add_int (hw.lift.2 v (hc4 hv)) i⟩
    have hfI : wf e y.re y.im I = Y n := by
      rw [← hseat]
      unfold wf N27_1Fin.ph
      rw [Complex.re_add_im]
    have hac : (μ.restrict {h | J h = i}).map
        (coordField (hCap 2) (wf e y.re y.im) (fun v => (wa e y.re y.im v + i * (2 * π)) - θ) (chi k)) ≪
          (gffLaw hWin fun _ => d.sign * lam k).map (restrictField (hCap 2)) := by
      have h1 : (μ.restrict {h | J h = i}).map
          (coordField (hCap 2) (wf e y.re y.im) (fun v => (wa e y.re y.im v + i * (2 * π)) - θ) (chi k)) =
          (μ.restrict {h | J h = i}).map (fun h => wrd k e y (restrictField (ow e) (lft k θ (J h) h))) := by
        refine Measure.map_congr ((ae_restrict_iff' hset).2 (Eventually.of_forall fun h hh => ?_))
        show _ = wrd k e y (restrictField (ow e) (lft k θ (J h) h))
        rw [show J h = i from hh, wrd_lft hk hw]
      rw [h1]
      refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.map (hrm.comp hlm)).trans ?_
      have h2 := Measure.map_map (μ := μ) hrm hlm
      have hmp : Measurable (planeField (ow e) e (sd k) 0 : DiskField → Fld (ow e)) := by
        have hWe : points (ow e) ⊆ e.exterior 0 := (points_ow hw.fine.gen).subset
        exact N27_1Q8.meas_pull (N21_2Fin.jd hw.fine.gen hWe) (N21_2Fin.ji hw.fine.gen hWe) (N21_2Fin.jm hw.fine.gen hWe)
          (N21_2Fin.contOn_chartTerm hw.fine.gen (sd k) hWe)
      have h3 := Measure.map_map (μ := gffLaw dWin (wM k e)) hrm hmp
      have h4 : (wrd k e y : Fld (ow e) → Fld (hCap 2)) ∘ planeField (ow e) e (sd k) 0 =
          pullAdd (hCap 2) (wch y) (wL k e y) :=
        funext fun D => wrd_disc hw (points_ow hw.fine.gen).subset hm D
      rw [h4] at h3
      show μ.map ((wrd k e y : Fld (ow e) → Fld (hCap 2)) ∘ fun h => restrictField (ow e) (lft k θ (J h) h)) ≪ _
      rw [← h2, hlaw, h3]
      exact wrd_ac hw hadm hfl hmean
    have h5 := hGr (w := Y n) (θ := θ) (S := T n) (f := wf e y.re y.im) (α := fun v => wa e y.re y.im v + i * (2 * π)) hT
      (hw.diff.mono hc4) (hw.inj.mono hc4) hfI hlift (μ := μ.restrict {h | J h = i})
      (ae_restrict_of_ae (hgood.mono fun h hh => hh.smp n)) hac
    filter_upwards [h5, ae_restrict_mem hset, ae_restrict_of_ae hgood, ae_restrict_of_ae hrec] with h h6 h7 h8 h9 h0
    have h7' : J h = i := h7
    rw [h7', wrd_lft hk hw] at h0
    obtain ⟨g, hg, hs⟩ := h6 h0
    rw [← h7'] at hs
    exact win_joined hk h8 h9 hw htr hC (hRF g hg).1 (hRF g hg).2 hs
  filter_upwards [ae_all_iff.2 hred] with h hh using hh (J h) rfl

end IGBlueprint.Lib.N31_1Fin
