import IGBlueprint.Lib.N63_6FinCom

/-!
# Node 63.6: the common curve

`common`: if the fields of two samples agree in two real symmetric charts, then for every compact connected set around the seed one
curve with an end beyond this set goes to beginnings of both paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx)
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

variable {k R : ℝ}

/-- One side of `common`, for a fixed random chart. -/
theorem one_side {L l : ℂ → ℂ} {A : HField} {Q : Curve} (C : Cht R L l) {v₀ u : ℂ} {o : Smp} (ht : |o.1| < R - 1)
    (hX : Good o.2) (ho : o.2 ∈ ChartCodeGood) {ρ : ℝ} (hρ : ρ < 1) (hK : primCode o.2 '' closedBall (0:ℂ) 1 ⊆ closedBall 0 ρ)
    (hr : (cmpS L l o).2 ∈ ChartCodeGood → Rdo k 0 (L v₀) (cmpS L l o) A Q) (hu : 0 < u.im) (h1 : ‖u‖ < 1) (huv : cf o u = v₀)
    {i : RatIx (points hWin)} (hi : Fit u i) :
    let c := codeO (.flow k 0 0) Complex.I 0 (ratW _ i).1 (ratW _ i).2 (pullAdd (ratW (points hWin) i).2 (cq o u)
      (fun v => -chi k * ca o u v) (coordField (hCap R) L (fun v => (l v).im) (chi k) A))
    c.trace ⊆ pt '' closure (points (ratW _ i).2) ∧ c.finish ∉ pt '' points (ratW _ i).1 ∧
      ((c.map (atInfinity (cq o u))).map (atInfinity L)).Prefix Q := by
  obtain ⟨g1, g2, g3⟩ := cmp_eq C ht hX ho.2 hρ hK
  have hb : ∀ v ∈ ball (0:ℂ) 1, cf o v ∈ ball (0:ℂ) R := fun v hv => by
    have h2 := mem_closedBall_zero_iff.1 (hK ⟨v, ball_subset_closedBall hv, rfl⟩)
    rw [mem_ball_zero_iff]
    have h := norm_add_le (o.1 : ℂ) (primCode o.2 v)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    show ‖(o.1 : ℂ) + primCode o.2 v‖ < R
    linarith
  have hO : points (ratW (points hWin) i).2 ⊆ points (dw u) := subset_closure.trans hi.2
  have h2 := hr g1 u hu h1 (by rw [g2 u (mem_ball_zero_iff.2 h1), huv]) i hi
  unfold Rel cde at h2
  rw [fq_cmp C ho g2 g3 hb hu hO] at h2
  obtain ⟨h3, h4, h5⟩ := h2
  refine ⟨h3, h4, ?_⟩
  have hP := (ratW_basis (points hWin)).pair i
  have hKc : IsCompact (pt '' closure (points (ratW (points hWin) i).2)) := hP.cpt.image OnePoint.continuous_coe
  have hc1 : ContinuousOn (atInfinity (cq o u)) (pt '' closure (points (ratW (points hWin) i).2)) :=
    (N43_1Fin.contOn_atInfinity (dw u).isOpen (cq_hol ho).continuousOn).mono (image_mono hi.2)
  have hc2 : ContinuousOn (atInfinity L) (atInfinity (cq o u) '' (pt '' closure (points (ratW (points hWin) i).2))) := by
    refine (N43_1Fin.contOn_atInfinity isOpen_ball C.hol.continuousOn).mono ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨cq o u v, hb _ (af_ball (hi.2 hv)), rfl⟩
  rw [N17_2Chart.map_map hKc (hKc.image_of_continuousOn hc1) h3 hc1 (mapsTo_image _ _) hc2]
  rw [N17_2Chart.map_congr (g := atInfinity (cq (cmpS L l o) u)) h3]
  · exact h5
  · rintro _ ⟨v, hv, rfl⟩
    exact congrArg pt (g2 _ (af_ball (hi.2 hv))).symm

/-- **The common curve of two samples.** -/
theorem common (hR : 1 < R) {L l L' l' : ℂ → ℂ} (C : Cht R L l) (C' : Cht R L' l') {A A' : HField} {Q Q' : Curve} {v₀ : ℂ}
    (h1 : Rdg k (L v₀) A Q) (h2 : Rdg k (L' v₀) A' Q')
    (he : coordField (hCap R) L (fun v => (l v).im) (chi k) A = coordField (hCap R) L' (fun v => (l' v).im) (chi k) A')
    {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hKs : K ⊆ halfDisk 1) (hv : v₀ ∈ K) :
    ∃ (e : Curve) (K' : Set ℂ), IsCompact K' ∧ K' ⊆ halfDisk R ∧ e.trace ⊆ pt '' K' ∧ e.finish ∉ pt '' K ∧
      (e.map (atInfinity L)).Prefix Q ∧ (e.map (atInfinity L')).Prefix Q' := by
  -- a radius
  obtain ⟨w, hw, hwm⟩ := hK.exists_isMaxOn ⟨v₀, hv⟩ continuous_norm.continuousOn
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hKs hw).2
  set r := (1 + ‖w‖) / 2 with hr
  set δ := min (R - 1) ((1 - ‖w‖) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨a, _, _, ha0, hab, hbc, hc1, E₀, hEm, hE0, hE1, hE2, hE3⟩ := exists_room (r := r) (by positivity) (by rw [hr]; linarith)
  have ha1 : (a : ℝ) < 1 := by
    have h3 : (a : ℝ) < _ := Rat.cast_lt.2 (hab.trans hbc)
    exact h3.trans hc1
  -- a shift and a chart
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (Measure.dense_of_ae ((side C h1).and (side C' h2))).exists_dist_lt 0 hδ0
  rw [dist_comm, Real.dist_eq, sub_zero] at t3
  have tR : |t| < R - 1 := t3.trans_le (min_le_left _ _)
  obtain ⟨X, hX, x1, x2⟩ : ∃ X ∈ E₀, ((cmpS L l (t,X)).2 ∈ ChartCodeGood → Rdo k 0 (L v₀) (cmpS L l (t,X)) A Q) ∧
      ((cmpS L' l' (t,X)).2 ∈ ChartCodeGood → Rdo k 0 (L' v₀) (cmpS L' l' (t,X)) A' Q') := by
    by_contra hn
    refine hE0 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [t1 tR, t2 tR] with X x1 x2 hX
    exact hn ⟨X, hX, x1 (hE1 hX), x2 (hE1 hX)⟩
  obtain ⟨-, ⟨ρ, hρ, hρK⟩, hin⟩ := hE3 X hX
  set o : Smp := (t,X) with ho'
  have ho : o.2 ∈ ChartCodeGood := hE2 hX
  -- the points of the set in the chart
  have hpre : ∀ y ∈ K, ∃ u ∈ ball (0:ℂ) 1, 0 < u.im ∧ cf o u = y := fun y hy => by
    have h3 : y - t ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall_zero_iff]
      have h4 := norm_sub_le y (t : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      have h5 : ‖y‖ ≤ ‖w‖ := hwm hy
      have h6 := t3.trans_le (min_le_right _ _)
      rw [hr]; linarith
    obtain ⟨u, hu, hue⟩ := hin h3
    have hub : u ∈ ball (0:ℂ) 1 := ball_subset_ball ha1.le hu
    have h7 : cf o u = y := by show (t : ℂ) + primCode X u = y; rw [hue]; ring
    exact ⟨u, hub, cf_side ho hub (by rw [h7]; exact (hKs hy).1), h7⟩
  obtain ⟨u, hub, hu, huv⟩ := hpre v₀ hv
  have hun := mem_ball_zero_iff.1 hub
  obtain ⟨e1, Cf⟩ := cq_conf (o := o) ho hu hun
  set F := Function.invFunOn (cq o u) (points (dw u))
  have hKD : K ⊆ points (imW (cq o u) (dw u)) := fun y hy => by
    rw [e1]
    obtain ⟨u', h3, h4, h5⟩ := hpre y hy
    have hne : ((u.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    have h6 : af u ((u' - u.re) / u.im) = u' := by unfold af; field_simp; ring
    refine ⟨(u' - u.re) / u.im, ⟨?_, by rw [h6]; exact mem_ball_zero_iff.1 h3⟩, by unfold cq; rw [h6]; exact h5⟩
    have h7 := af_im u ((u' - u.re) / u.im)
    rw [h6] at h7
    exact pos_of_mul_pos_right (h7 ▸ h4) hu.le
  have hFK : F '' K ⊆ points (dw u) := by rintro _ ⟨y, hy, rfl⟩; exact Cf.bij.mapsTo (hKD hy)
  obtain ⟨i, i1, i2⟩ := (ratW_basis (points hWin)).ex (F '' K) (points (dw u))
    (hK.image_of_continuousOn (Cf.fd.continuousOn.mono hKD)) (hKc.image _ (Cf.fd.continuousOn.mono hKD)) (dw u).isOpen hFK (dw_le u)
  have hI : F v₀ = Complex.I := by
    have h3 : cq o u Complex.I = v₀ := by unfold cq; rw [af_I]; exact huv
    rw [← h3]; exact Cf.inv.2 (dw_I hun)
  have hfit : Fit u i := ⟨hI ▸ i1 ⟨v₀, hv, rfl⟩, i2⟩
  have hP := (ratW_basis (points hWin)).pair i
  obtain ⟨s1, s2, s3⟩ := one_side C (o := o) tR (hE1 hX) ho hρ hρK x1 hu hun huv hfit
  obtain ⟨-, -, s3'⟩ := one_side C' (o := o) tR (hE1 hX) ho hρ hρK x2 hu hun huv hfit
  rw [← he] at s3'
  set c := codeO (.flow k 0 0) Complex.I 0 (ratW (points hWin) i).1 (ratW (points hWin) i).2
    (pullAdd (ratW (points hWin) i).2 (cq o u) (fun v => -chi k * ca o u v) (coordField (hCap R) L (fun v => (l v).im) (chi k) A))
  have hcc : ContinuousOn (cq o u) (closure (points (ratW (points hWin) i).2)) := (cq_hol ho).continuousOn.mono i2
  have hcs : ContinuousOn (atInfinity (cq o u)) c.trace :=
    ((N43_1Fin.contOn_atInfinity (dw u).isOpen (cq_hol ho).continuousOn).mono (image_mono i2)).mono s1
  refine ⟨c.map (atInfinity (cq o u)), cq o u '' closure (points (ratW (points hWin) i).2), hP.cpt.image_of_continuousOn hcc, ?_,
    N43_1Fin.trace_map_sub hP.cpt hcc s1, ?_, s3, s3'⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨cq_up ho hu (i2 hv), ?_⟩
    have h2 := mem_closedBall_zero_iff.1 (hρK ⟨_, ball_subset_closedBall (af_ball (i2 hv)), rfl⟩)
    have h := norm_add_le (t : ℂ) (primCode X (af u v))
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [mem_ball_zero_iff]
    show ‖(t : ℂ) + primCode X (af u v)‖ < R
    linarith
  · rw [finish_mapK hcs]
    rintro ⟨y, hy, hye⟩
    obtain ⟨v, hv, hve⟩ := s1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h3 : c.finish = pt v := hve.symm
    rw [h3] at hye s2
    have h4 : y = cq o u v := OnePoint.coe_injective hye
    refine s2 ⟨v, i1 ⟨y, hy, ?_⟩, rfl⟩
    rw [h4]; exact Cf.inv.2 (i2 hv)

end IGBlueprint.Lib.N63_6Fin
