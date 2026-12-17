import IGBlueprint.Lib.N2_4Corrector
import InteractingSLE.Spec.Zhan.StripNoncollisionGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25 InteractingSLE.Zhan

variable {nL nR : ℕ} {sk : ℝ} {k : Fin nR}

/-- The force gap as a fraction of the passive gap. -/
def gapRatio (sk : ℝ) (k : Fin nR) (p : StateE nL nR × ℝ) : ℝ :=
  gapU sk k p / gapX sk p

/-- The uncentred distance between the passive and force points. -/
def pointDistance (k : Fin nR) (p : StateE nL nR × ℝ) : ℝ := p.1.2.2.2 - p.1.2.1 k

theorem pointDistance_eq (p : StateE nL nR × ℝ) :
    pointDistance k p = gapX sk p - gapU sk k p := by
  unfold pointDistance gapX gapU
  ring

theorem contDiffOn_gapRatio :
    ContDiffOn ℝ 3 (gapRatio (nL := nL) sk k) (scaleRegion sk k) := by
  unfold gapRatio
  refine ContDiffOn.div ?_ ?_ fun _ hp => (gapX_pos hp).ne'
  · unfold gapU stW
    fun_prop
  · unfold gapX stW
    fun_prop

theorem partialSnd_gapRatio {p : StateE nL nR × ℝ} (hp : p ∈ scaleRegion sk k) :
    Ito.partialSnd (gapRatio sk k) p = sk * (gapRatio sk k p - 1) / gapX sk p := by
  have hu := ratio_mem hp
  have hdiff := (contDiffOn_gapRatio.contDiffAt ((isOpen_scaleRegion sk k).mem_nhds hp)).differentiableAt
    (by norm_num)
  have hchain := partialSnd_comp_of_hasDerivAt hdiff (hasDerivAt_scaleFn (α := 0) (β := 0) hu)
  change Ito.partialSnd (scaleObs 0 0 sk k) p =
    scaleDens 0 0 (gapRatio sk k p) * Ito.partialSnd (gapRatio sk k) p at hchain
  rw [partialSnd_scaleObs hp] at hchain
  simp only [scaleDens, neg_zero, Real.rpow_zero, mul_one, one_mul] at hchain
  rw [← hchain, gapRatio]
  have hdist := pointDistance_eq (sk := sk) (k := k) p
  unfold pointDistance at hdist
  rw [show p.1.2.1 k - p.1.2.2.2 = gapU sk k p - gapX sk p by linarith]
  field_simp [(gapX_pos hp).ne'] <;> ring

theorem itoGen_gapRatio {q ρ : ℝ} (hq : 0 < q) (hsk : sk ^ 2 = q)
    {p : StateE nL nR × ℝ} (hp : p ∈ scaleRegion sk k) {v : StateE nL nR}
    (hU : v.2.1 k - v.1 = (2 + ρ) / gapU sk k p)
    (hX : v.2.2.2 - v.1 = 2 / gapX sk p + ρ / gapU sk k p) :
    let r := gapRatio sk k p
    Ito.itoGen (gapRatio sk k) p v =
      ((2 + ρ) / r - ρ - q + (q - 2) * r) / gapX sk p ^ 2 := by
  dsimp only
  set r := gapRatio sk k p with hr
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  have hI : r ∈ Ioo 0 1 := ratio_mem hp
  have hI' : ∀ᶠ s in 𝓝 r, s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hI
  have hF : ContDiffAt ℝ 2 (scaleFn α β) r :=
    (contDiffOn_scaleFn.contDiffAt hI').of_le (by norm_num)
  have hR : ContDiffAt ℝ 2 (gapRatio sk k) p :=
    (contDiffOn_gapRatio.contDiffAt ((isOpen_scaleRegion sk k).mem_nhds hp)).of_le (by norm_num)
  have hchain := itoGen_comp_of_hasDerivAt hF hR
    (hI'.mono fun _ hs => hasDerivAt_scaleFn (α := α) (β := β) hs)
    (hasDerivAt_scaleDens (α := α) (β := β) hI) v
  change Ito.itoGen (scaleObs α β sk k) p v =
    scaleDens α β r * Ito.itoGen (gapRatio sk k) p v +
      1 / 2 * (scaleDens α β r * (-α / r - β / (1 - r))) * Ito.partialSnd (gapRatio sk k) p ^ 2 at hchain
  rw [itoGen_scaleObs_eq_zero hq hsk rfl rfl hp hU hX, partialSnd_gapRatio hp, ← hr] at hchain
  have hD := (scaleDens_pos (α := α) (β := β) hI).ne'
  have hgen : Ito.itoGen (gapRatio sk k) p v =
      - (1 / 2 * (-α / r - β / (1 - r)) * (sk * (r - 1) / gapX sk p) ^ 2) := by
    apply (mul_right_inj' hD).1
    linear_combination -hchain
  rw [hgen, div_pow, mul_pow, hsk]
  dsimp [α, β]
  field_simp [hq.ne', hI.1.ne', (sub_pos.2 hI.2).ne', (gapX_pos hp).ne']
  <;> ring

/-- The corrected negative logarithm of the distance on the one-mark state space. -/
def correctedDistance (q α β a sk : ℝ) (k : Fin nR) (p : StateE nL nR × ℝ) : ℝ :=
  -Real.log (pointDistance k p) + exposureCorrector q α β a (gapRatio sk k p)

theorem contDiffOn_correctedDistance {q α β a : ℝ} (hq : q ≠ 0) (hα : 0 < α)
    (ha : a ∈ Ioo 0 1) :
    ContDiffOn ℝ 3 (correctedDistance (nL := nL) q α β a sk k) (scaleRegion sk k) := by
  unfold correctedDistance
  refine ContDiffOn.add (ContDiffOn.neg (ContDiffOn.log ?_ ?_)) ?_
  · unfold pointDistance
    fun_prop
  · intro p hp
    rw [pointDistance_eq (sk := sk)]
    exact (sub_pos.2 hp.2).ne'
  · exact (contDiffOn_exposureCorrector hq hα ha).comp contDiffOn_gapRatio fun _ hp => ratio_mem hp

theorem itoGen_logDistance {ρ : ℝ} {p : StateE nL nR × ℝ} (hp : p ∈ scaleRegion sk k)
    {v : StateE nL nR}
    (hU : v.2.1 k - v.1 = (2 + ρ) / gapU sk k p)
    (hX : v.2.2.2 - v.1 = 2 / gapX sk p + ρ / gapU sk k p) :
    Ito.itoGen (fun y => -Real.log (pointDistance k y)) p v = 2 / (gapU sk k p * gapX sk p) := by
  let F : StateE nL nR × ℝ → ℝ := fun y => -Real.log (pointDistance k y)
  have hpos : 0 < pointDistance k p := by rw [pointDistance_eq (sk := sk)]; exact sub_pos.2 hp.2
  have hcd : ContDiffAt ℝ 2 F p := by
    unfold F
    refine ContDiffAt.neg (ContDiffAt.log ?_ hpos.ne')
    unfold pointDistance
    fun_prop
  have hfst : Ito.partialFst F p v = -(pointDistance k p)⁻¹ * (v.2.2.2 - v.2.1 k) := by
    refine Ito.partialFst_eq_of_hasDerivAt (hcd.differentiableAt (by norm_num)) ?_
    have hline := (((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.2 - v.2.1 k)).const_add (pointDistance k p))
    have hlog : HasDerivAt (-Real.log) (-(pointDistance k p)⁻¹)
        (pointDistance k p + (0 : ℝ) * (v.2.2.2 - v.2.1 k)) := by
      rw [zero_mul, add_zero]
      exact (Real.hasDerivAt_log hpos.ne').neg
    have hd := (hlog.comp 0 hline).congr_of_eventuallyEq (.of_forall (fun t => by
      show F (p.1 + t • v, p.2) = _
      simp only [F, Function.comp_apply, pointDistance, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, id_eq]
      congr 2
      ring))
    simpa only [one_mul] using hd
  have hsnd : Ito.partialSndSnd F p = 0 := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hcd (g := fun _ => 0) ?_ (hasDerivAt_const _ _)
    have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : StateE nL nR × ℝ)) p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hev := hline.eventually (hcd.eventually (by simp))
    filter_upwards [hev] with y hy
    apply Ito.partialSnd_eq_of_hasDerivAt (hy.differentiableAt (by norm_num))
    change HasDerivAt (fun _ : ℝ => -Real.log (pointDistance k p)) 0 y
    exact hasDerivAt_const _ _
  change Ito.itoGen F p v = _
  have hv : v.2.2.2 - v.2.1 k = 2 / gapX sk p - 2 / gapU sk k p := by
    rw [show v.2.2.2 - v.2.1 k = (v.2.2.2 - v.1) - (v.2.1 k - v.1) by ring, hU, hX]
    ring
  rw [Ito.itoGen, hfst, hsnd, mul_zero, add_zero, hv, pointDistance_eq (sk := sk)]
  field_simp [(gapX_pos hp).ne', hp.1.ne', (sub_pos.2 hp.2).ne']
  <;> ring

theorem itoGen_correctedDistance {q ρ a : ℝ} (hq : 0 < q) (hsk : sk ^ 2 = q)
    (hρ : -2 < ρ) (ha : a ∈ Ioo 0 1) {p : StateE nL nR × ℝ} (hp : p ∈ scaleRegion sk k)
    {v : StateE nL nR} (hU : v.2.1 k - v.1 = (2 + ρ) / gapU sk k p)
    (hX : v.2.2.2 - v.1 = 2 / gapX sk p + ρ / gapU sk k p) :
    Ito.itoGen (correctedDistance q (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) a sk k) p v = 0 := by
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  have hα : 0 < α := div_pos (mul_pos (by norm_num) (by linarith)) hq
  have hr : gapRatio sk k p ∈ Ioo 0 1 := ratio_mem hp
  have hR : ContDiffAt ℝ 2 (gapRatio sk k) p :=
    (contDiffOn_gapRatio.contDiffAt ((isOpen_scaleRegion sk k).mem_nhds hp)).of_le (by norm_num)
  have hC : ContDiffAt ℝ 2 (exposureCorrector q α β a) (gapRatio sk k p) :=
    ((contDiffOn_exposureCorrector hq.ne' hα ha).contDiffAt (isOpen_Ioo.mem_nhds hr)).of_le (by norm_num)
  have hpos : 0 < pointDistance k p := by rw [pointDistance_eq (sk := sk)]; exact sub_pos.2 hp.2
  have hlog : ContDiffAt ℝ 2 (fun y : StateE nL nR × ℝ => -Real.log (pointDistance k y)) p := by
    refine ContDiffAt.neg (ContDiffAt.log ?_ hpos.ne')
    unfold pointDistance
    fun_prop
  have hr' : ∀ᶠ s in 𝓝 (gapRatio sk k p), s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hr
  have hchain := itoGen_comp_of_hasDerivAt hC hR
    (hr'.mono fun _ hz => hasDerivAt_exposureCorrector (q := q) (β := β) hα ha hz)
    (hasDerivAt_exposureSlope (q := q) (β := β) hα hr) v
  change Ito.itoGen (fun z => -Real.log (pointDistance k z) +
    (exposureCorrector q α β a ∘ gapRatio sk k) z) p v = 0
  rw [Ito.itoGen_add hlog (hC.comp p hR)]
  rw [show exposureCorrector q α β a ∘ gapRatio sk k =
    (fun z => exposureCorrector q α β a (gapRatio sk k z)) from rfl]
  rw [itoGen_logDistance hp hU hX,
    hchain, itoGen_gapRatio hq hsk hp hU hX, partialSnd_gapRatio hp]
  set r := gapRatio sk k p with hrdef
  have hY := (gapX_pos hp).ne'
  have hIdentity : gapU sk k p = r * gapX sk p := (div_mul_cancel₀ _ hY).symm
  have hgen := exposureSlope_generator hq hρ hr
  change q / 2 * (1 - r) ^ 2 * deriv (exposureSlope q α β) r +
    ((2 + ρ) / r - ρ - q + (q - 2) * r) * exposureSlope q α β r + 2 / r = 0 at hgen
  rw [(hasDerivAt_exposureSlope (q := q) (β := β) hα hr).deriv] at hgen
  rw [hIdentity, div_pow, mul_pow, hsk]
  convert congrArg (fun z : ℝ => z / gapX sk p ^ 2) hgen using 1 <;>
    field_simp [hY, hr.1.ne', hq.ne', (sub_pos.2 hr.2).ne'] <;> ring

end IGBlueprint.Lib.N2_4
