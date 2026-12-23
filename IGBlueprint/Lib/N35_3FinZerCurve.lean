import IGBlueprint.Lib.N35_3FinZerCut
import IGBlueprint.Lib.N35_3Cuts
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N20_2ColD

/-!
# Node 35.3: from equal first pieces to a common prefix

`common_prefix`: if the first pieces of two radial paths in the common half-plane window are one curve, then the image of
the second path in the first disk passes through each cut of the first path before the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N35_3 (sphT35 diskPath35 continuousOn_diskPath35 part_zero_ofFun35)

theorem map_ofFun_on {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {A : Set Sph} (hA : IsCompact A)
    (hFA : ∀ u ∈ unitInterval, F u ∈ A) {g : SphereMap} (hg : ContinuousOn g A) :
    (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  have hR : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
  have e1 : Curve.ofFun F = Curve.ofRaw (N5_2.rawOf F) := rfl
  rw [e1, N17_2Chart.map_ofRaw hA (fun u => by rw [hR]; exact hFA u u.2) hg, ← N5_2.ofFun_raw]
  refine N5_2.ofFun_congr fun u hu => ?_
  rw [projIcc_of_mem _ hu]
  exact congrArg g (hR ⟨u, hu⟩)

theorem part_part (c : Curve) {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) :
    (c.part 0 s).part 0 t = c.part 0 (s * t) := by
  refine N5_2.ofFun_congr fun u hu => ?_
  have h1 : t * u ∈ unitInterval := ⟨mul_nonneg ht.1 hu.1, (mul_le_of_le_one_right ht.1 hu.2).trans ht.2⟩
  show (c.part 0 s).run (0 + (t - 0) * u) = c.run (0 + (s * t - 0) * u)
  rw [zero_add, zero_add, sub_zero, sub_zero, N17_1Fin.part_run c hs h1, mul_assoc]

theorem sph_cont {g : ℂ → ℂ} {A : Set ℂ} (hg : ContinuousOn g A) : ContinuousOn (sphT35 g) (pt '' A) := by
  rintro _ ⟨w, hw, rfl⟩
  show Tendsto (sphT35 g) (𝓝[pt '' A] (pt w)) (𝓝 (sphT35 g (pt w)))
  have h1 : map pt (𝓝[A] w) = 𝓝[pt '' A] (pt w) := OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq A w
  rw [← h1, tendsto_map'_iff]
  exact (OnePoint.continuous_coe.tendsto _).comp (hg w hw)

theorem compact_pt {A : Set ℂ} (hA : IsCompact A) : IsCompact (pt '' A) := hA.image OnePoint.continuous_coe

theorem norm_tip_le {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) : ‖radialTip W t‖ ≤ 1 := by
  have h1 := N20_2.radialTip_mem_closure h
  have h3 : radialDomain W t ⊆ D := fun z hz => (connectedComponentIn_subset _ _ (h.2.2.2.2.2 ▸ hz)).1
  exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono h3 h1))

/-- The path of a radial path, cut at a radial time, through a map of the closed disk. -/
theorem path_part {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall 0 1)) (τ : ℝ≥0) :
    ∃ s ∈ unitInterval, (r.path.map (sphT35 g)).part 0 s =
      Curve.ofFun (fun s => pt (g (r.tip ((τ:ℝ)*s).toNNReal))) := by
  have hgen : ∀ t, diskGenerated r.W t := fun t => hr.2.1.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  have hmem : ∀ u ∈ unitInterval, diskPath35 r u ∈ pt '' closedBall (0 : ℂ) 1 := fun u _ => by
    unfold diskPath35
    split_ifs
    · exact ⟨_, mem_closedBall_zero_iff.2 (norm_tip_le (hgen _)), rfl⟩
    · exact ⟨0, by simp, rfl⟩
  have hc0 := continuousOn_diskPath35 r hr
  have hgc := sph_cont hg
  have hA := compact_pt (isCompact_closedBall (0 : ℂ) 1)
  have hm : r.path.map (sphT35 g) = Curve.ofFun (sphT35 g ∘ diskPath35 r) := map_ofFun_on hc0 hA hmem hgc
  have hc : ContinuousOn (sphT35 g ∘ diskPath35 r) unitInterval := hgc.comp hc0 hmem
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  have hτ : 0 ≤ (τ:ℝ) := τ.coe_nonneg
  have h1τ : 0 < 1 + (τ:ℝ) := by linarith
  set x : ℝ := (τ:ℝ)/(1+τ) with hx
  have hx0 : 0 ≤ x := div_nonneg hτ h1τ.le
  have hx1 : x < 1 := (div_lt_one h1τ).2 (by linarith)
  refine ⟨φ ⟨x, hx0, hx1.le⟩, (φ _).2, ?_⟩
  rw [hm, part_zero_ofFun35 hc hmo hsur hφ ⟨x, hx0, hx1.le⟩]
  have hxs : ∀ s ∈ unitInterval, x * s < 1 := fun s hs =>
    lt_of_le_of_lt (mul_le_of_le_one_right hx0 hs.2) hx1
  have hF : ∀ s ∈ unitInterval, (sphT35 g ∘ diskPath35 r) (x * s) =
      pt (g (r.tip (x*s/(1-x*s)).toNNReal)) := fun s hs => by
    show sphT35 g (diskPath35 r (x * s)) = _
    rw [diskPath35, ite_eq_left (hxs s hs)]; rfl
  let ψ : ℝ → ℝ := fun s => s * (1 + τ) / (1 + τ * s)
  have hden : ∀ s ∈ unitInterval, 0 < 1 + (τ:ℝ) * s := fun s hs => by linarith [mul_nonneg hτ hs.1]
  have hψI : ∀ s ∈ unitInterval, ψ s ∈ unitInterval := fun s hs =>
    ⟨div_nonneg (mul_nonneg hs.1 h1τ.le) (hden s hs).le, (div_le_one (hden s hs)).2 (by nlinarith [hs.2])⟩
  have hψc : ContinuousOn ψ unitInterval :=
    (continuousOn_id.mul continuousOn_const).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun s hs => (hden s hs).ne'
  have hψm : MonotoneOn ψ unitInterval := fun a ha b hb hab => by
    refine (div_le_div_iff₀ (hden a ha) (hden b hb)).2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hab h1τ.le]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 1 := by
    show (1:ℝ) * (1 + τ) / (1 + τ * 1) = 1
    rw [one_mul, mul_one, div_self h1τ.ne']
  have hGc : ContinuousOn (fun s => (sphT35 g ∘ diskPath35 r) (x * s)) unitInterval :=
    hc.comp (continuous_const.mul continuous_id).continuousOn
      fun s hs => ⟨mul_nonneg hx0 hs.1, (hxs s hs).le⟩
  refine ((N5_2.ofFun_congr fun s hs => ?_).trans (N5_2.ofFun_comp hGc hψI hψc hψm hψ0 hψ1)).symm
  show pt (g (r.tip ((τ:ℝ)*s).toNNReal)) = (sphT35 g ∘ diskPath35 r) (x * ψ s)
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

/-- A shorter piece of a radial path is a prefix of a longer one. -/
theorem piece_part {f : ℝ≥0 → ℂ} (hf : Continuous f) {q τ : ℝ≥0} (hq : q ≤ τ) :
    ∃ s ∈ unitInterval, (Curve.ofFun fun s => pt (f ((τ:ℝ)*s).toNNReal)).part 0 s =
      Curve.ofFun (fun s => pt (f ((q:ℝ)*s).toNNReal)) := by
  have hc : ContinuousOn (fun s : ℝ => pt (f ((τ:ℝ)*s).toNNReal)) unitInterval :=
    (OnePoint.continuous_coe.comp (hf.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id)))).continuousOn
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  have hx : (q:ℝ)/τ ∈ unitInterval :=
    ⟨div_nonneg q.coe_nonneg τ.coe_nonneg, div_le_one_of_le₀ (NNReal.coe_le_coe.2 hq) τ.coe_nonneg⟩
  refine ⟨φ ⟨(q:ℝ)/τ, hx⟩, (φ _).2, ?_⟩
  rw [part_zero_ofFun35 hc hmo hsur hφ ⟨(q:ℝ)/τ, hx⟩]
  refine N5_2.ofFun_congr fun s _ => ?_
  show pt (f ((τ:ℝ)*((q:ℝ)/τ*s)).toNNReal) = _
  have : (τ:ℝ)*((q:ℝ)/τ*s) = q*s := by
    rcases eq_or_ne (τ:ℝ) 0 with h | h
    · have h1 : (q:ℝ) = 0 := le_antisymm (h ▸ NNReal.coe_le_coe.2 hq) q.coe_nonneg
      rw [h, h1]; ring
    · field_simp
  rw [this]

theorem inv_im {o : Opening} (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ o.poleImage) :
    0 ≤ (o.inv v).im := by
  have h1 := f_inv hz hne
  set w := o.inv v
  by_contra hc
  rw [not_le] at hc
  rw [← h1, Opening.f, norm_div, norm_mul, norm_pole hz, one_mul] at hv
  have h2 : ‖w - star o.z‖ < ‖w - o.z‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    nlinarith [mul_neg_of_neg_of_pos hc hz]
  rcases (norm_nonneg (w - star o.z)).eq_or_lt with h3 | h3
  · have h4 : o.f w = 0 := by rw [Opening.f, norm_eq_zero.1 h3.symm, div_zero]
    have h5 : w = star o.z := sub_eq_zero.1 (norm_eq_zero.1 h3.symm)
    have h6 : v = 0 := by rw [← h1, h4]
    have h7 : w = o.z := by
      show o.inv v = o.z
      have hP := pole_ne_zero hz
      rw [h6, Opening.inv, zero_mul, zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_left₀ _ hP]
    rw [h7] at hc
    linarith
  · rw [div_le_one h3] at hv
    linarith

/-- The first piece of a radial path, through a map of the closed half-plane. -/
theorem cut_map {o : Opening} (g : Geo o) {r : Radial} (h : Reg o r) {f : ℂ → ℂ}
    (hf : ContinuousOn f {w : ℂ | 0 ≤ w.im}) :
    (o.cut r).map (sphT35 f) = Curve.ofFun fun t => pt (f (o.inv (r.tip ((o.time r : ℝ)*t).toNNReal))) := by
  have hz := g.z_pos
  have hle : ∀ t ∈ unitInterval, ((o.time r : ℝ)*t).toNNReal ≤ o.time r := fun t ht =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (o.time r).coe_nonneg ht.2)
  have ht := h.tips g.z_big g.R_pos le_rfl
  have hA : IsCompact (closedBall (0 : ℂ) o.R ∩ {w : ℂ | 0 ≤ w.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  refine map_ofFun_on (F := fun t => pt (o.inv (r.tip ((o.time r : ℝ)*t).toNNReal))) ?_ (compact_pt hA) ?_
    (sph_cont (hf.mono inter_subset_right))
  · refine OnePoint.continuous_coe.comp_continuousOn fun t hu => ?_
    have h1 : ContinuousAt (fun s => o.inv (radialTip r.W s)) ((o.time r : ℝ)*t).toNNReal := by
      unfold Opening.inv
      exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
        (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 (ht _ (hle t hu)).1)
    exact (ContinuousAt.comp (f := fun t : ℝ => ((o.time r : ℝ)*t).toNNReal) h1
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  · intro t hu
    have h1 := ht _ (hle t hu)
    exact ⟨_, ⟨mem_closedBall_zero_iff.2 h1.2, inv_im hz (norm_tip_le (h.gen _)) h1.1⟩, rfl⟩

/-- **A common prefix.** -/
theorem common_prefix {o o' : Opening} {T : ℂ → ℂ} (m : Match o o' T) (hT : ContinuousOn T (closedBall 0 1))
    {r r' : Radial} (h : Reg o r) (h' : Reg o' r') (hlim : Tendsto r'.tip atTop (𝓝 0))
    (hc : o'.cut r' = o.cut r) {q : ℝ≥0} (hq : q ≤ o.time r) :
    ∃ s ∈ unitInterval, (r'.path.map (sphT35 T)).part 0 s =
      Curve.ofFun (fun s => pt (r.tip ((q:ℝ)*s).toNNReal)) := by
  have g := m.geo
  have g' := m.geo'
  have hf := continuousOn_f g.z_pos
  have hle : ∀ (p : Opening) (s : Radial), ∀ t ∈ unitInterval, ((p.time s : ℝ)*t).toNNReal ≤ p.time s :=
    fun p s t ht => Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (p.time s).coe_nonneg ht.2)
  have e1 := cut_map g h hf
  have e2 := cut_map g' h' hf
  have e3 : (Curve.ofFun fun t => pt (T (r'.tip ((o'.time r' : ℝ)*t).toNNReal))) =
      Curve.ofFun fun t => pt (r.tip ((o.time r : ℝ)*t).toNNReal) := by
    rw [hc, e1] at e2
    refine Eq.trans ?_ (e2.symm.trans ?_)
    · refine N5_2.ofFun_congr fun t ht => ?_
      have h1 := (h'.tips g'.z_big g'.R_pos le_rfl) _ (hle o' r' t ht)
      show pt (T (radialTip r'.W _)) = pt (o.f (o'.inv (radialTip r'.W _)))
      rw [← m.comp _ (inv_im g'.z_pos (norm_tip_le (h'.gen _)) h1.1), f_inv g'.z_pos h1.1]
    · refine N5_2.ofFun_congr fun t ht => ?_
      have h1 := (h.tips g.z_big g.R_pos le_rfl) _ (hle o r t ht)
      show pt (o.f (o.inv (radialTip r.W _))) = pt (radialTip r.W _)
      rw [f_inv g.z_pos h1.1]
  obtain ⟨s1, hs1, e4⟩ := path_part ⟨h'.life, h'.valid, hlim⟩ hT (o'.time r')
  obtain ⟨s2, hs2, e5⟩ := piece_part (f := r.tip) h.tip_cont hq
  refine ⟨s1*s2, ⟨mul_nonneg hs1.1 hs2.1, (mul_le_of_le_one_right hs1.1 hs2.2).trans hs1.2⟩, ?_⟩
  rw [← part_part _ hs1 hs2, e4, e3, e5]

end IGBlueprint.Lib.N35_3Zer
