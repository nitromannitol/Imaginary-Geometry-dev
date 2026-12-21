
/-- Borel density reads in the same finite-dimensional coordinates. -/
def diskDensityRead (a : CircleWord) (q b : ℝ) (z : ℂ) (p : RadialCode × ℝ) : DiskCoord a :=
  let c (i : a.Idx) := Real.cot ((decodeRadial p.1).gap a i p.2.toNNReal/2)
  (Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*c i)/2, c,
    diskMapRead (p.1.1,p.2.toNNReal,z)*radQ (diskImageRead z (p.1,p.2.toNNReal)),
    radQ (diskImageRead z (p.1,p.2.toNNReal)),radialDerivFactor (diskImageRead z (p.1,p.2.toNNReal)))

theorem measurable_diskDensityRead (a : CircleWord) (q b : ℝ) (z : ℂ) : Measurable (diskDensityRead a q b z) := by
  let c (i : a.Idx) (p : RadialCode × ℝ) := Real.cot ((decodeRadial p.1).gap a i p.2.toNNReal/2)
  have hc (i : a.Idx) : Measurable (c i) := by
    have h := ((measurable_decodeRadial_gap a i).comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))).div_const 2
    simp only [c,Real.cot_eq_cos_div_sin]
    exact (Real.continuous_cos.measurable.comp h).div (Real.continuous_sin.measurable.comp h)
  have hX : Measurable (fun p : RadialCode × ℝ => diskImageRead z (p.1,p.2.toNNReal)) :=
    (measurable_diskImageRead z).comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hQ : Measurable radQ := by unfold radQ; exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
  have hD : Measurable radialDerivFactor := by unfold radialDerivFactor; exact (measurable_const.div ((measurable_const.sub measurable_id).pow_const _)).sub_const _
  have hg : Measurable (fun p : RadialCode × ℝ => diskMapRead (p.1.1,p.2.toNNReal,z)) :=
    measurable_diskMapRead.comp (measurable_fst.fst.prodMk ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_const))
  exact (measurable_const.sub ((Finset.measurable_sum _ fun i _ => measurable_const.mul (hc i)).div_const 2)).prodMk
    ((measurable_pi_iff.2 hc).prodMk ((hg.mul (hQ.comp hX)).prodMk ((hQ.comp hX).prodMk (hD.comp hX))))

/-- Total variation is read measurably from the same path history. -/
def diskVariationRead (a : CircleWord) (q b : ℝ) (z : ℂ) (p : RadialCode × ℝ≥0) : ℝ :=
    ∫ u in (0:ℝ)..p.2,‖diskDensityRead a q b z (p.1,u)‖

theorem measurable_diskVariationRead (a : CircleWord) (q b : ℝ) (z : ℂ) : Measurable (diskVariationRead a q b z) :=
  measurable_intervalIntegral_at ((measurable_diskDensityRead a q b z).norm.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd

theorem diskDensityRead_past (a : CircleWord) (q b : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {t : ℝ≥0} {u : ℝ} (hst : u.toNNReal≤t) {z : ℂ} (hz : z∈r.dom u.toNNReal) :
    diskDensityRead a q b z (encodePast r t,u)=diskCoordDensity a q b r z u := by
  unfold diskDensityRead diskCoordDensity
  simp only [Prod.fst,Prod.snd,decodeRadial_encodePast hc]
  have hgap (i : a.Idx) : (⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩ : Radial).gap a i u.toNNReal=r.gap a i u.toNNReal := by
    change r.V i.val (min t u.toNNReal)+a.offset i-r.W (min t u.toNNReal)=r.gap a i u.toNNReal
    rw [min_eq_right hst]
    rfl
  simp only [hgap,(diskMapRead_past hc hst z).2 hz,diskImageRead_past hc hst hz,radialImageFactor]
  rfl

theorem diskVariationRead_past (a : CircleWord) (q b : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (z : ℂ) (t : ℝ≥0) (hz : z∈r.dom t) :
    diskVariationRead a q b z (encodePast r t,t)=∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖ := by
  unfold diskVariationRead
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
  have hst := Real.toNNReal_le_iff_le_coe.2 hu.2
  exact congrArg norm (diskDensityRead_past a q b hc hst (radial_dom_subset_before hst hz))
