import IGBlueprint.S35TargetsData
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N35_3DiskPush

/-!
# Node 35.3: the branch of a radial pair, cut at times of its path

`driver35`, `start35`, `cutParam35` and `cutExtend35` of the sub-root of `disk_disk35`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The branch of a radial path towards `v`, cut at radial time `τ`. -/
noncomputable def radialCut35 (r : Radial) (v : ℂ) (τ : ℝ≥0) : Curve :=
  (Curve.ofFun fun s => pt (r.tip ((τ:ℝ)*s).toNNReal)).map (diskToHalf v)

theorem driver35 (K : ℝ) (w : Word) (hK : 4 < K) (v : ℂ) (hv : v ∈ H)
    (hiv : interiorGraph K w v) :
    ∀ᵐ h ∂w.field K, Continuous (radialTarget K w v h).W ∧
      (radialTarget K w v h).W 0 = (w.circular K v).w := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ha, _, _, _, hlaw, _⟩ := hiv
  have h1 : (diskK K 0 (w.diskConstant K v) (w.circular K v)).map Prod.fst
      = radial K (0/Real.sqrt K) (w.circular K v) :=
    ((Classical.epsilon_spec (p := DiskKernels K 0 (w.diskConstant K v))
      (N21_1Pair.exists_diskKernels_all K 0 _ hK0)).2 _ ha.1).1.1
  have h2 := hlaw.1.fst
  have h3 : (w.field K).map (fun h => radialTarget K w v h)
      = radial K (0/Real.sqrt K) (w.circular K v) := by
    rw [← h1, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have h4 := N24_1.ae_radial_solves_all (μ := 0/Real.sqrt K) hK0 ha
  rw [← h3] at h4
  filter_upwards [ae_of_ae_map h2 h4] with h hh
  exact ⟨hh.2.1, hh.2.2.2.1⟩

/-- The disk path of a radial path, before the chart. -/
def diskPath35 (r : Radial) (u : ℝ) : Sph :=
  if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0

theorem continuousOn_diskPath35 (r : Radial)
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) :
    ContinuousOn (diskPath35 r) unitInterval := by
  have htip : Continuous r.tip := by
    have h := hr.2.1.1
    have e : {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h
    exact continuousOn_univ.1 h
  let F : ℝ → ℂ := fun u => if u < 1 then r.tip (u/(1-u)).toNNReal else 0
  have hF : ContinuousOn F (Icc 0 1) := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with h | h
    · have hc : ContinuousAt (fun u : ℝ => r.tip (u/(1-u)).toNNReal) x :=
        htip.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 h.ne')))
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h] with u hu
      exact (if_pos hu).symm
    · subst h
      have hF1 : F 1 = 0 := if_neg (lt_irrefl _)
      have hins : Icc (0:ℝ) 1 ⊆ insert 1 (Ico 0 1) := fun u hu =>
        (lt_or_eq_of_le hu.2).elim (fun h => Or.inr ⟨hu.1, h⟩) Or.inl
      refine ContinuousWithinAt.mono ?_ hins
      rw [continuousWithinAt_insert_self]
      show Tendsto F (𝓝[Ico 0 1] 1) (𝓝 (F 1))
      rw [hF1]
      have hsub : Tendsto (fun u : ℝ => 1 - u) (𝓝[Ico 0 1] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_pos.2 hu.2
      have hdiv : Tendsto (fun u : ℝ => u/(1-u)) (𝓝[Ico 0 1] 1) atTop := by
        have h1 : Tendsto (fun u : ℝ => u) (𝓝[Ico 0 1] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        exact Filter.Tendsto.pos_mul_atTop one_pos h1 (tendsto_inv_nhdsGT_zero.comp hsub)
      refine Tendsto.congr' ?_
        (hr.2.2.comp (tendsto_real_toNNReal_atTop.comp hdiv))
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (if_pos hu.2).symm
  have e : diskPath35 r = fun u => pt (F u) := by
    funext u
    simp only [diskPath35, F]
    split_ifs <;> rfl
  rw [e]
  exact OnePoint.continuous_coe.comp_continuousOn hF

theorem map_path35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) :
    r.path.map (diskToHalf v) = Curve.ofFun (diskToHalf v ∘ diskPath35 r) ∧
      ContinuousOn (diskToHalf v ∘ diskPath35 r) unitInterval :=
  ⟨N5_2.map_ofFun (continuousOn_diskPath35 r hr) (N59_2.diskToHalf_continuous hv),
    (N59_2.diskToHalf_continuous hv).comp_continuousOn (continuousOn_diskPath35 r hr)⟩

theorem diskToHalf_zero35 (v : ℂ) : diskToHalf v (pt 0) = pt v := by
  change (if (0:ℂ) = 1 then pole else pt ((v - 0 * star v)/(1 - 0))) = pt v
  rw [if_neg zero_ne_one]
  simp

theorem diskToHalf_coe35 (v z : ℂ) (hz : z ≠ 1) :
    diskToHalf v (pt z) = pt ((v - z * star v)/(1 - z)) := by
  change (if z = 1 then pole else pt ((v - z * star v)/(1 - z))) = _
  rw [if_neg hz]

theorem start35 (K : ℝ) (w : Word) (v : ℂ) (hv : v ∈ H) (r : Radial)
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (h0 : r.W 0 = (w.circular K v).w) :
    (r.path.map (diskToHalf v)).start = pt 0 := by
  obtain ⟨hm, hc⟩ := map_path35 r hr v hv
  rw [hm, N4_3Rep.start_ofFun hc]
  have htip : r.tip 0 = cis (r.W 0) :=
    N20_2.radialTip_time_zero (hr.2.1.2 0 (by rw [hr.1]; exact ENNReal.coe_lt_top))
  have e0 : diskPath35 r 0 = pt (cis (2 * v.arg)) := by
    have : diskPath35 r 0 = pt (r.tip 0) := by
      simp [diskPath35]
    rw [this, htip, h0]
    have : (w.circular K v).w = 2 * v.arg := by
      show 2 * (v - ((0:ℝ):ℂ)).arg = 2 * v.arg
      rw [Complex.ofReal_zero, sub_zero]
    rw [this]
  have hv0 : 0 < v.im := hv
  have hnum : v - cis (2 * v.arg) * star v = 0 := by
    have h1 : (‖v‖:ℂ) * Complex.exp ((v.arg:ℂ) * Complex.I) = v :=
      Complex.norm_mul_exp_arg_mul_I v
    have h2 : star v = (‖v‖:ℂ) * Complex.exp (-((v.arg:ℂ) * Complex.I)) := by
      conv_lhs => rw [← h1]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have h3 : cis (2 * v.arg) * star v = v := by
      rw [h2]
      unfold cis
      rw [mul_left_comm, ← Complex.exp_add]
      conv_rhs => rw [← h1]
      congr 2
      push_cast
      ring
    rw [h3, sub_self]
  have hne : cis (2 * v.arg) ≠ 1 := by
    intro h
    rw [h, one_mul] at hnum
    have := congrArg Complex.im hnum
    simp at this
    linarith
  show diskToHalf v (diskPath35 r 0) = pt 0
  rw [e0, diskToHalf_coe35 _ _ hne, hnum, zero_div]

/-- The initial part of a curve given by a function is that function on an initial interval. -/
theorem part_zero_ofFun35 {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    {φ : unitInterval → unitInterval} (hm : Monotone φ) (hs : Function.Surjective φ)
    (hφ : ∀ u : unitInterval, (Curve.ofFun F).run (φ u) = F u) (x : unitInterval) :
    (Curve.ofFun F).part 0 (φ x) = Curve.ofFun (fun s => F ((x:ℝ) * s)) := by
  set c := Curve.ofFun F with hc
  set t : ℝ := (φ x : ℝ) with ht
  have ht0 : 0 ≤ t := (φ x).2.1
  have ht1 : t ≤ 1 := (φ x).2.2
  have hG : ContinuousOn (fun s : ℝ => c.run (t * s)) unitInterval := by
    refine (N5_2Fin.continuousOn_run c).comp (continuous_const.mul continuous_id).continuousOn
      fun s hs => ⟨mul_nonneg ht0 hs.1, mul_le_one₀ ht1 hs.1 hs.2⟩
  have hpart : c.part 0 t = Curve.ofFun (fun s : ℝ => c.run (t * s)) := by
    refine N5_2.ofFun_congr fun s _ => ?_
    show c.run (0 + (t - 0) * s) = c.run (t * s)
    rw [zero_add, sub_zero]
  let y : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one ((x:ℝ) * s)
  have hy : ∀ s ∈ unitInterval, (y s : ℝ) = (x:ℝ) * s := fun s hs => by
    show ((projIcc (0:ℝ) 1 zero_le_one _ : unitInterval) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨mul_nonneg x.2.1 hs.1, mul_le_one₀ x.2.2 hs.1 hs.2⟩
  have hFy : ∀ s ∈ unitInterval, F ((x:ℝ) * s) = c.run (φ (y s) : ℝ) := fun s hs => by
    rw [hφ, hy s hs]
  have hym : Monotone y := fun a b hab =>
    monotone_projIcc zero_le_one (mul_le_mul_of_nonneg_left hab x.2.1)
  have hyx : ∀ s ∈ unitInterval, (φ (y s) : ℝ) ≤ t := fun s hs => by
    refine hm (show y s ≤ x from Subtype.coe_le_coe.1 ?_)
    rw [hy s hs]
    exact mul_le_of_le_one_right x.2.1 hs.2
  rw [hpart]
  symm
  rcases eq_or_lt_of_le ht0 with h | h
  · refine N5_2.ofFun_congr fun s hs => ?_
    have h1 : (φ (y s) : ℝ) = 0 := le_antisymm (h ▸ hyx s hs) (φ (y s)).2.1
    rw [hFy s hs, h1, ← h, zero_mul]
  · have hφc : Continuous φ := hm.continuous_of_surjective hs
    let ψ : ℝ → ℝ := fun s => (φ (y s) : ℝ) / t
    have hψI : ∀ s ∈ unitInterval, ψ s ∈ unitInterval := fun s hs =>
      ⟨div_nonneg (φ (y s)).2.1 ht0, (div_le_one h).2 (hyx s hs)⟩
    have hψc : ContinuousOn ψ unitInterval :=
      ((continuous_subtype_val.comp (hφc.comp (continuous_projIcc.comp
        (continuous_const.mul continuous_id)))).div_const t).continuousOn
    have hψm : MonotoneOn ψ unitInterval := fun a _ b _ hab =>
      div_le_div_of_nonneg_right (hm (hym hab)) ht0
    have h00 : φ 0 = 0 := by
      obtain ⟨a, ha⟩ := hs 0
      exact le_antisymm ((hm (show (0:unitInterval) ≤ a from a.2.1)).trans ha.le) (φ 0).2.1
    have hψ0 : ψ 0 = 0 := by
      have h1 : y 0 = 0 := Subtype.ext (by rw [hy 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; rfl)
      show (φ (y 0) : ℝ) / t = 0
      rw [h1, h00]
      simp
    have hψ1 : ψ 1 = 1 := by
      have h1 : y 1 = x := Subtype.ext (by rw [hy 1 ⟨zero_le_one, le_rfl⟩, mul_one])
      show (φ (y 1) : ℝ) / t = 1
      rw [h1]
      exact div_self h.ne'
    refine (N5_2.ofFun_congr fun s hs => ?_).trans (N5_2.ofFun_comp hG hψI hψc hψm hψ0 hψ1)
    show F ((x:ℝ) * s) = c.run (t * ((φ (y s) : ℝ) / t))
    rw [mul_div_cancel₀ _ h.ne', hFy s hs]

/-- The cut branch at radial time `τ` is the branch up to the path parameter `τ/(1+τ)`. -/
theorem radialCut_eq35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) (τ : ℝ≥0) :
    radialCut35 r v τ = Curve.ofFun (fun s => pt (r.tip ((τ:ℝ)*s).toNNReal) |> diskToHalf v) ∧
    radialCut35 r v τ = Curve.ofFun (fun s =>
      diskToHalf v (diskPath35 r (((τ:ℝ)/(1+τ)) * s))) := by
  have htip : Continuous r.tip := by
    have h := hr.2.1.1
    have e : {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h
    exact continuousOn_univ.1 h
  have hc : Continuous fun s : ℝ => pt (r.tip ((τ:ℝ)*s).toNNReal) :=
    OnePoint.continuous_coe.comp (htip.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id)))
  have h1 : radialCut35 r v τ
      = Curve.ofFun (fun s => diskToHalf v (pt (r.tip ((τ:ℝ)*s).toNNReal))) :=
    N5_2.map_ofFun hc.continuousOn (N59_2.diskToHalf_continuous hv)
  refine ⟨h1, h1.trans ?_⟩
  have hτ : 0 ≤ (τ:ℝ) := τ.coe_nonneg
  have h1τ : 0 < 1 + (τ:ℝ) := by linarith
  set x : ℝ := (τ:ℝ)/(1+τ) with hx
  have hx0 : 0 ≤ x := div_nonneg hτ h1τ.le
  have hx1 : x < 1 := (div_lt_one h1τ).2 (by linarith)
  have hxs : ∀ s ∈ unitInterval, x * s < 1 := fun s hs =>
    lt_of_le_of_lt (mul_le_of_le_one_right hx0 hs.2) hx1
  have hF : ∀ s ∈ unitInterval, diskToHalf v (diskPath35 r (x * s))
      = diskToHalf v (pt (r.tip (x*s/(1-x*s)).toNNReal)) := fun s hs => by
    rw [diskPath35, if_pos (hxs s hs)]
  rcases eq_or_lt_of_le hτ with h | h
  · refine N5_2.ofFun_congr fun s hs => ?_
    have hx00 : x = 0 := by rw [hx, ← h, zero_div]
    rw [hF s hs, hx00, ← h]
    simp
  · let ψ : ℝ → ℝ := fun s => s * (1 + τ) / (1 + τ * s)
    have hden : ∀ s ∈ unitInterval, 0 < 1 + (τ:ℝ) * s := fun s hs => by
      linarith [mul_nonneg hτ hs.1]
    have hψI : ∀ s ∈ unitInterval, ψ s ∈ unitInterval := fun s hs =>
      ⟨div_nonneg (mul_nonneg hs.1 h1τ.le) (hden s hs).le, (div_le_one (hden s hs)).2
        (by nlinarith [hs.2])⟩
    have hψc : ContinuousOn ψ unitInterval :=
      (continuousOn_id.mul continuousOn_const).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => (hden s hs).ne'
    have hψm : MonotoneOn ψ unitInterval := fun a ha b hb hab => by
      refine (div_le_div_iff₀ (hden a ha) (hden b hb)).2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hab h1τ.le]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = 1 := by
      show (1:ℝ) * (1 + τ) / (1 + τ * 1) = 1
      rw [one_mul, mul_one, div_self h1τ.ne']
    have hGc : ContinuousOn (fun s => diskToHalf v (diskPath35 r (x * s))) unitInterval :=
      (map_path35 r hr v hv).2.comp (continuous_const.mul continuous_id).continuousOn
        fun s hs => ⟨mul_nonneg hx0 hs.1, (hxs s hs).le⟩
    refine ((N5_2.ofFun_congr fun s hs => ?_).trans
      (N5_2.ofFun_comp hGc hψI hψc hψm hψ0 hψ1))
    show diskToHalf v (pt (r.tip ((τ:ℝ)*s).toNNReal))
      = diskToHalf v (diskPath35 r (x * ψ s))
    rw [hF _ (hψI s hs)]
    have e : x * ψ s / (1 - x * ψ s) = τ * s := by
      have h2 := (hden s hs).ne'
      have h3 : x * ψ s = τ * s / (1 + τ * s) := by
        show (τ:ℝ)/(1+τ) * (s * (1 + τ) / (1 + τ * s)) = _
        field_simp
      have h4 : 1 - x * ψ s = 1 / (1 + τ * s) := by
        rw [h3, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
        ring
      rw [h4, h3]
      field_simp
    rw [e]

theorem cutParam35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v) (t : ℝ) (ht : t ∈ unitInterval)
    (hav : availableTogether half (pt v) (pt u) (r.path.map (diskToHalf v)) t) :
    ∃ τ : ℝ≥0, (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ ∧
      (u-v)/(u-star v) ∈ r.dom τ := by
  obtain ⟨hm, hc⟩ := map_path35 r hr v hv
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  obtain ⟨x, hx⟩ := hsur ⟨t, ht⟩
  have htx : (φ x : ℝ) = t := by rw [hx]
  have hpart : (r.path.map (diskToHalf v)).part 0 t
      = Curve.ofFun (fun s => diskToHalf v (diskPath35 r ((x:ℝ) * s))) := by
    rw [hm, ← htx, part_zero_ofFun35 hc hmo hsur hφ x]
    rfl
  obtain ⟨hvB, huB, A, ⟨z0, hz0, hA⟩, hvA, huA⟩ := hav
  have hGc : ContinuousOn (fun s => diskToHalf v (diskPath35 r ((x:ℝ) * s))) unitInterval :=
    hc.comp (continuous_const.mul continuous_id).continuousOn
      fun s hs => ⟨mul_nonneg x.2.1 hs.1, mul_le_one₀ x.2.2 hs.1 hs.2⟩
  have htr : ((r.path.map (diskToHalf v)).part 0 t).trace
      = (fun s => diskToHalf v (diskPath35 r ((x:ℝ) * s))) '' unitInterval := by
    rw [hpart, N5_2.trace_ofFun hGc]
  have hx1 : (x:ℝ) < 1 := by
    refine lt_of_le_of_ne x.2.2 fun h => hvB ?_
    rw [htr]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    show diskToHalf v (diskPath35 r ((x:ℝ) * 1)) = pt v
    rw [mul_one, h, diskPath35, if_neg (lt_irrefl _), diskToHalf_zero35]
  have h1x : 0 < 1 - (x:ℝ) := by linarith
  set τ : ℝ≥0 := ((x:ℝ)/(1-x)).toNNReal with hτ
  have hτr : (τ:ℝ) = (x:ℝ)/(1-x) := Real.coe_toNNReal _ (div_nonneg x.2.1 h1x.le)
  have hxτ : (τ:ℝ)/(1+τ) = x := by
    rw [hτr]
    have : 1 + (x:ℝ)/(1-x) = 1/(1-x) := by
      field_simp
      ring
    rw [this]
    field_simp
  have hcut : (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ := by
    rw [hpart, (radialCut_eq35 r hr v hv τ).2, hxτ]
  refine ⟨τ, hcut, ?_⟩
  have hB : IsCompact ((r.path.map (diskToHalf v)).part 0 t).trace := by
    rw [htr]
    exact isCompact_Icc.image_of_continuousOn hGc
  set B := ((r.path.map (diskToHalf v)).part 0 t).trace with hBdef
  have hO : IsOpen (H ∩ (fun z : ℂ => pt z) ⁻¹' Bᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (hB.isClosed.isOpen_compl.preimage OnePoint.continuous_coe)
  have hmem : ∀ p ∈ H, pt p ∉ B → pt p ∈ closure A → pt p ∈ A := by
    intro p hp hpB hpA
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p ⟨hp, hpB⟩
    have hopen : IsOpen ((fun z : ℂ => pt z) '' ball p ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hpA _ hopen ⟨p, mem_ball_self hε, rfl⟩
    have hpre : IsPreconnected ((fun z : ℂ => pt z) '' ball p ε) :=
      (convex_ball p ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hsub : (fun z : ℂ => pt z) '' ball p ε ⊆ half \ B := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, (hball hz).1, rfl⟩, (hball hz).2⟩
    have hy3 : y ∈ connectedComponentIn (half \ B) z0 := hA ▸ hy2
    have h5 := hpre.subset_connectedComponentIn hy1 hsub
    rw [← connectedComponentIn_eq hy3, ← hA] at h5
    exact h5 ⟨p, mem_ball_self hε, rfl⟩
  have huA' : pt u ∈ A := hmem u hu huB huA
  have hvA' : pt v ∈ A := hmem v hv hvB hvA
  have hAsub : A ⊆ half \ B := hA ▸ connectedComponentIn_subset _ _
  have hApre : IsPreconnected A := hA ▸ isPreconnected_connectedComponentIn
  set C : Set ℂ := (fun z : ℂ => pt z) ⁻¹' A with hC
  have hCpre : IsPreconnected C := by
    refine hApre.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap fun p hp => ?_
    obtain ⟨z, _, hz⟩ := (hAsub hp).1
    exact ⟨z, hz⟩
  have hCH : ∀ z ∈ C, z ∈ H := by
    intro z hz
    obtain ⟨z', hz', he⟩ := (hAsub hz).1
    exact OnePoint.coe_injective he ▸ hz'
  set m : ℂ → ℂ := fun z => (z - v)/(z - star v) with hmdef
  have hv0 : 0 < v.im := hv
  have hden : ∀ z ∈ H, z - star v ≠ 0 := by
    intro z hz h
    have h1 := congrArg Complex.im (sub_eq_zero.1 h)
    have h2 : 0 < z.im := hz
    simp at h1
    linarith
  have hmD : ∀ z ∈ H, ‖m z‖ < 1 := by
    intro z hz
    have h2 : 0 < z.im := hz
    have h3 : ‖z - v‖ < ‖z - star v‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos h2 hv0]
    show ‖(z - v)/(z - star v)‖ < 1
    rw [norm_div]
    exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) h3)).2 h3
  have hback : ∀ z ∈ H, diskToHalf v (pt (m z)) = pt z := by
    intro z hz
    have h1 : m z ≠ 1 := by
      intro h
      have h2 := hmD z hz
      rw [h, norm_one] at h2
      exact lt_irrefl _ h2
    have h2 := hden z hz
    have h3 : v - star v ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have h4 : 1 - m z = (v - star v)/(z - star v) := by
      show 1 - (z - v)/(z - star v) = _
      rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
      ring
    rw [diskToHalf_coe35 _ _ h1]
    congr 1
    rw [h4, div_eq_iff (div_ne_zero h3 h2)]
    show v - (z - v)/(z - star v) * star v = z * ((v - star v)/(z - star v))
    field_simp
    ring
  set T : Set ℂ := radialTip r.W '' Icc 0 τ with hT
  have htipB : ∀ s ∈ Icc (0:ℝ≥0) τ, diskToHalf v (pt (r.tip s)) ∈ B := by
    intro s hs
    have hc' : ContinuousOn (fun σ => diskToHalf v (pt (r.tip ((τ:ℝ)*σ).toNNReal)))
        unitInterval := by
      have htip : ContinuousOn r.tip univ := by
        have h := hr.2.1.1
        have e : {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} = univ := by
          ext t
          simp [hr.1]
        rwa [e] at h
      exact (N59_2.diskToHalf_continuous hv).comp_continuousOn
        (OnePoint.continuous_coe.comp ((continuousOn_univ.1 htip).comp
          (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    rw [hBdef, hcut, (radialCut_eq35 r hr v hv τ).1, N5_2.trace_ofFun hc']
    have hsτ : (s:ℝ) ≤ τ := NNReal.coe_le_coe.2 hs.2
    refine ⟨(s:ℝ)/τ, ⟨div_nonneg s.coe_nonneg τ.coe_nonneg,
      div_le_one_of_le₀ hsτ τ.coe_nonneg⟩, ?_⟩
    have e : ((τ:ℝ) * ((s:ℝ)/τ)).toNNReal = s := by
      rcases eq_or_ne (τ:ℝ) 0 with h | h
      · have : (s:ℝ) = 0 := le_antisymm (h ▸ hsτ) s.coe_nonneg
        rw [this, zero_div, mul_zero, Real.toNNReal_zero]
        exact (NNReal.coe_eq_zero.1 this).symm
      · rw [mul_div_cancel₀ _ h, Real.toNNReal_coe]
    show diskToHalf v (pt (r.tip ((τ:ℝ) * ((s:ℝ)/τ)).toNNReal)) = _
    rw [e]
  have hsub : m '' C ⊆ D \ T := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_ball_zero_iff.2 (hmD z (hCH z hz)), ?_⟩
    rintro ⟨s, hs, hse⟩
    have h1 := htipB s hs
    have h2 : r.tip s = m z := hse
    rw [h2, hback z (hCH z hz)] at h1
    exact (hAsub hz).2 h1
  have hmc : ContinuousOn m C := fun z hz =>
    ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (hden z (hCH z hz))).continuousWithinAt
  have h0 : (0:ℂ) ∈ m '' C := ⟨v, hvA', by simp [hmdef]⟩
  have h6 := (hCpre.image m hmc).subset_connectedComponentIn h0 hsub
  have hgen := (hr.2.1.2 τ (by rw [hr.1]; exact ENNReal.coe_lt_top)).2.2.2.2.2
  show (u-v)/(u-star v) ∈ radialDomain r.W τ
  rw [hgen]
  exact h6 ⟨u, huA', rfl⟩

/-- The tip of a generated radial path leaves every earlier trace. -/
theorem tip_trace_grows35 {W : Angle} {τ τ' : ℝ≥0} (h : diskGenerated W τ)
    (h' : diskGenerated W τ') (hτ : τ < τ') :
    ¬ radialTip W '' Icc 0 τ' ⊆ radialTip W '' Icc 0 τ := by
  intro hsub
  have he : radialTip W '' Icc 0 τ' = radialTip W '' Icc 0 τ :=
    hsub.antisymm (image_mono (Icc_subset_Icc le_rfl hτ.le))
  obtain ⟨_, hd, hbij, hinv, hder, hU⟩ := h
  obtain ⟨_, hd', hbij', hinv', hder', hU'⟩ := h'
  have hUU : radialDomain W τ' = radialDomain W τ := by rw [hU', hU, he]
  rw [hUU] at hbij' hinv'
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hg0 : radialMap W τ 0 = 0 := N21_3.radialMap_zero W τ
  have hg0' : radialMap W τ' 0 = 0 := N21_3.radialMap_zero W τ'
  have h0U : (0:ℂ) ∈ radialDomain W τ := by
    have hne : (connectedComponentIn (D \ radialTip W '' Icc 0 τ) 0).Nonempty := by
      rw [← hU]
      exact ⟨_, hbij.mapsTo h0D⟩
    have := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
    rwa [← hU] at this
  have hf0 : radialInv W τ 0 = 0 := by
    have := hinv.2 h0U
    rwa [hg0] at this
  have hUD : radialDomain W τ ⊆ D := by
    rw [hU]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  -- the second map is differentiable on the common domain
  have hgd' : DifferentiableOn ℂ (radialMap W τ') (radialDomain W τ) := by
    have h1 := N28_2.differentiableOn_invFunOn_ball hd' hbij'.injOn
    have h2 : radialInv W τ' '' ball 0 1 = radialDomain W τ := hbij'.image_eq
    rw [h2] at h1
    refine h1.congr fun y hy => ?_
    have hex : ∃ a ∈ ball (0:ℂ) 1, radialInv W τ' a = y := hbij'.surjOn hy
    have h3 := Function.invFunOn_mem hex
    have h4 := Function.invFunOn_eq hex
    have h5 := hinv'.1 h3
    rw [h4] at h5
    exact h5
  set k : ℂ → ℂ := radialMap W τ' ∘ radialInv W τ with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hgd'.comp hd hbij.mapsTo
  have hk0 : k 0 = 0 := by
    show radialMap W τ' (radialInv W τ 0) = 0
    rw [hf0, hg0']
  have hkm : MapsTo k (ball 0 1) (closedBall (k 0) 1) := by
    intro y hy
    rw [hk0]
    have h1 : radialInv W τ y ∈ radialDomain W τ := hbij.mapsTo hy
    have h2 : radialInv W τ y ∈ radialDomain W τ' := hUU ▸ h1
    exact ball_subset_closedBall (radialMap_mem h2)
  have hfd : DifferentiableAt ℂ (radialInv W τ) 0 := hd.differentiableAt (isOpen_ball.mem_nhds h0D)
  have hgne : ∀ σ : ℝ≥0, deriv (radialMap W σ) 0 = (Real.exp σ : ℂ) →
      HasDerivAt (radialMap W σ) (Real.exp σ : ℂ) 0 := by
    intro σ hσ
    have h1 : DifferentiableAt ℂ (radialMap W σ) 0 := by
      refine differentiableAt_of_deriv_ne_zero ?_
      rw [hσ]
      exact_mod_cast (Real.exp_pos _).ne'
    exact hσ ▸ h1.hasDerivAt
  have hfder : deriv (radialInv W τ) 0 = (Real.exp τ : ℂ)⁻¹ := by
    have h1 : HasDerivAt (radialMap W τ ∘ radialInv W τ)
        ((Real.exp τ : ℂ) * deriv (radialInv W τ) 0) 0 := by
      have h2 := hgne τ hder
      rw [← hf0] at h2
      exact h2.comp 0 hfd.hasDerivAt
    have h3 : HasDerivAt (radialMap W τ ∘ radialInv W τ) 1 0 := by
      refine (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h0D] with y hy
      exact hinv.1 hy
    exact eq_inv_of_mul_eq_one_right (h1.unique h3)
  have hkder : deriv k 0 = (Real.exp τ' : ℂ) * (Real.exp τ : ℂ)⁻¹ := by
    have h2 := hgne τ' hder'
    rw [← hf0] at h2
    rw [← hfder]
    exact (h2.comp 0 hfd.hasDerivAt).deriv
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball hkd hkm one_pos
  rw [hkder, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Real.exp_pos _).le)),
    div_one, mul_inv_le_iff₀ (Real.exp_pos _), one_mul, Real.exp_le_exp] at hS
  exact absurd (NNReal.coe_le_coe.1 hS) (not_le.2 hτ)

theorem cutExtend35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) (τ τ' : ℝ≥0) (hτ : τ < τ') (t : ℝ) (ht : t ∈ unitInterval)
    (he : (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ) :
    radialCut35 r v τ' ≠ radialCut35 r v τ ∧
      ∃ t' ∈ Ioc t 1, (r.path.map (diskToHalf v)).part 0 t' = radialCut35 r v τ' := by
  have htip : Continuous r.tip := by
    have h := hr.2.1.1
    have e : {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h
    exact continuousOn_univ.1 h
  have htrace : ∀ σ : ℝ≥0, (radialCut35 r v σ).trace
      = (fun z => diskToHalf v (pt z)) '' (r.tip '' Icc 0 σ) := by
    intro σ
    have hc : Continuous fun s => diskToHalf v (pt (r.tip ((σ:ℝ)*s).toNNReal)) :=
      (N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp (htip.comp
        (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))))
    rw [(radialCut_eq35 r hr v hv σ).1]
    refine (N5_2.trace_ofFun hc.continuousOn).trans ?_
    rw [image_image]
    have e : (fun s : ℝ => ((σ:ℝ)*s).toNNReal) '' unitInterval = Icc 0 σ := by
      ext s
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
        exact mul_le_of_le_one_right σ.coe_nonneg ha.2
      · intro hs
        have hsσ : (s:ℝ) ≤ σ := NNReal.coe_le_coe.2 hs.2
        refine ⟨(s:ℝ)/σ, ⟨div_nonneg s.coe_nonneg σ.coe_nonneg,
          div_le_one_of_le₀ hsσ σ.coe_nonneg⟩, ?_⟩
        rcases eq_or_ne (σ:ℝ) 0 with h | h
        · have : (s:ℝ) = 0 := le_antisymm (h ▸ hsσ) s.coe_nonneg
          simp only [this, zero_div, mul_zero, Real.toNNReal_zero]
          exact (NNReal.coe_eq_zero.1 this).symm
        · simp only [mul_div_cancel₀ _ h, Real.toNNReal_coe]
    rw [← e, image_image]
  have hgen : ∀ σ : ℝ≥0, diskGenerated r.W σ := fun σ =>
    hr.2.1.2 σ (by rw [hr.1]; exact ENNReal.coe_lt_top)
  have hgrow : ¬ (radialCut35 r v τ').trace ⊆ (radialCut35 r v τ).trace := by
    intro h
    rw [htrace, htrace] at h
    have hinj : Function.Injective (fun z => diskToHalf v (pt z)) :=
      (N59_2.diskToHalf_injective hv).comp OnePoint.coe_injective
    exact tip_trace_grows35 (hgen τ) (hgen τ') hτ ((image_subset_image_iff hinj).1 h)
  have hne : radialCut35 r v τ' ≠ radialCut35 r v τ := fun h => hgrow (by rw [h])
  refine ⟨hne, ?_⟩
  obtain ⟨hm, hc⟩ := map_path35 r hr v hv
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  have h1τ : 0 < 1 + (τ':ℝ) := by linarith [τ'.coe_nonneg]
  let x : unitInterval := ⟨(τ':ℝ)/(1+τ'), div_nonneg τ'.coe_nonneg h1τ.le,
    (div_le_one h1τ).2 (by linarith)⟩
  have hpart : (r.path.map (diskToHalf v)).part 0 (φ x) = radialCut35 r v τ' := by
    rw [hm, part_zero_ofFun35 hc hmo hsur hφ x, (radialCut_eq35 r hr v hv τ').2]
    rfl
  refine ⟨φ x, ⟨?_, (φ x).2.2⟩, hpart⟩
  by_contra hle
  rw [not_lt] at hle
  refine hgrow ?_
  rw [← hpart, ← he, N15_1.trace_part _ le_rfl (φ x).2.1 (φ x).2.2,
    N15_1.trace_part _ le_rfl ht.1 ht.2]
  exact image_mono (Icc_subset_Icc le_rfl hle)

end IGBlueprint.Lib.N35_3
