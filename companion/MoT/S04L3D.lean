import MoT.S04L3C

/-!
# L3, part D: the level tends to zero

The product formula of part C is used with a weight in the level which concentrates at zero from above. On the side of the levels
`L_a → L_0`; on the side of the past the density of `X_t` near zero and the bridge appear. Result: `tendsto_atLast`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction
open QuantumZipper.Williams (occVar occConst occWeight)

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

/-- A weight on `(0,1)`. -/
def tent (s : ℝ) : ℝ≥0 := (min s (1 - s)).toNNReal

/-- A weight which is one at zero and zero from one on. -/
def cut (r : ℝ) : ℝ≥0 := (1 - r).toNNReal

@[fun_prop] theorem continuous_tent : Continuous tent := by unfold tent; fun_prop
@[fun_prop] theorem continuous_cut : Continuous cut := by unfold cut; fun_prop

theorem tent_le (s : ℝ) : tent s ≤ 1 := by
  rw [tent, Real.toNNReal_le_one]
  rcases le_total s 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem tent_zero {s : ℝ} (h : s ∉ Ioo (0 : ℝ) 1) : tent s = 0 := by
  rw [tent, Real.toNNReal_eq_zero]
  by_contra hc
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hc)
  exact h ⟨h1, by linarith⟩

theorem cut_le {r : ℝ} (h : 0 ≤ r) : cut r ≤ 1 := by rw [cut, Real.toNNReal_le_one]; linarith

/-- The total weight. -/
def c₀ : ℝ≥0∞ := ∫⁻ s, (tent s : ℝ≥0∞)

theorem measurable_tent : Measurable fun s => (tent s : ℝ≥0∞) := continuous_tent.measurable.coe_nnreal_ennreal

theorem c₀_ne_top : c₀ ≠ ∞ := by
  refine ((lintegral_mono (g := (Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ≥0∞)) fun s => ?_).trans_lt ?_).ne
  · by_cases h : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h]; exact ENNReal.coe_le_one_iff.2 (tent_le s)
    · simp [tent_zero h]
  · rw [lintegral_indicator measurableSet_Ioo]; simp

theorem c₀_ne_zero : c₀ ≠ 0 := by
  refine ((lintegral_pos_iff_support measurable_tent).2 (lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1) ?_))).ne'
  · simp
  · intro s hs
    have : 0 < tent s := Real.toNNReal_pos.2 (lt_min hs.1 (by linarith [hs.2]))
    simpa using this.ne'

/-- Change of variables `a = ε s` in the weight. -/
theorem lintegral_tent {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, ((ε⁻¹.toNNReal * tent (a / ε) : ℝ≥0) : ℝ≥0∞) * f a = ∫⁻ s, (tent s : ℝ≥0∞) * f (ε * s) := by
  have h := (measurableEmbedding_mulLeft₀ hε.ne').lintegral_map (μ := volume) fun a => (tent (a / ε) : ℝ≥0∞) * f a
  rw [Real.map_volume_mul_left hε.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hε), smul_eq_mul] at h
  simp only [mul_div_cancel_left₀ _ hε.ne'] at h
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a => ?_
  rw [ENNReal.coe_mul, mul_assoc]; rfl

/-- `Φ` with the weights in the level and in the time. -/
def psi (ε : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (q : ℝ≥0 × HalfPath) : ℝ≥0∞ :=
  ((ε⁻¹.toNNReal * tent (q.2 q.1 / ε) * (cut (ε * q.1) * Φ q) : ℝ≥0) : ℝ≥0∞)

theorem bcf_le {X : Type*} [TopologicalSpace X] (F : X →ᵇ ℝ≥0) (x : X) : F x ≤ nndist F 0 := by
  have h := F.dist_coe_le_dist (g := 0) x
  rw [← coe_nndist, ← coe_nndist, NNReal.coe_le_coe] at h
  have h2 : nndist (F x) ((0 : X →ᵇ ℝ≥0) x) = F x := by
    apply NNReal.eq
    rw [coe_nndist, NNReal.dist_eq]
    simp
  rwa [h2] at h

theorem nice_psi {ε : ℝ} (hε : 0 < ε) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) : Nice (psi ε Φ) where
  cont := by
    have h1 : Continuous fun q : ℝ≥0 × HalfPath => q.2 q.1 := by fun_prop
    have h2 : Continuous fun q => Φ q := Φ.continuous
    exact ENNReal.continuous_coe.comp (by fun_prop)
  bdd := by
    refine ⟨ε⁻¹.toNNReal * 1 * (1 * nndist Φ 0), fun q => ENNReal.coe_le_coe.2 ?_⟩
    gcongr
    · exact tent_le _
    · exact cut_le (by positivity)
    · exact bcf_le Φ q
  supp := by
    refine ⟨ε⁻¹.toNNReal, fun q hq => ?_⟩
    have h1 : ε⁻¹ ≤ q.1 := by simpa using Real.toNNReal_le_iff_le_coe.1 hq
    have h2 : cut (ε * q.1) = 0 := by
      rw [cut, Real.toNNReal_eq_zero, sub_nonpos]
      calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        _ ≤ ε * q.1 := by gcongr
    simp [psi, h2]

/-! ## The side of the levels -/

/-- The path up to its last visit to `a`, with the time of this visit. -/
def pre (a : ℝ) (x : HalfPath) : ℝ≥0 × HalfPath := (lastVisit x a, stopPath (lastVisit x a) x)

theorem measurable_pre : Measurable fun p : HalfPath × ℝ => pre p.2 p.1 :=
  measurable_lv.prodMk (continuous_stopPath.measurable.comp (measurable_lv.prodMk measurable_fst))

theorem tendsto_atLast (v : ℝ) {d : ℝ} (hd : 0 < d) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (F : HalfPath →ᵇ ℝ≥0) :
    Tendsto (fun ε => atLast v d (psi ε Φ) fun x => F x) (𝓝[>] 0)
      (𝓝 (c₀ * ∫⁻ x, (Φ (pre 0 x) : ℝ≥0∞) * F (post 0 x) ∂driftLaw v d 0)) := by
  have hg : ∀ᵐ p ∂(driftLaw v d 0).prod (volume : Measure ℝ), Good p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_good' v hd)
  let G : ℝ → HalfPath × ℝ → ℝ≥0 := fun ε p => cut (ε * lastVisit p.1 p.2) * Φ (pre p.2 p.1) * F (post p.2 p.1)
  have hG : ∀ ε, Measurable (G ε) := fun ε => by
    have h1 : Measurable fun p : HalfPath × ℝ => cut (ε * lastVisit p.1 p.2) :=
      continuous_cut.measurable.comp ((measurable_coe_nnreal_real.comp measurable_lv).const_mul ε)
    exact (h1.mul (Φ.continuous.measurable.comp measurable_pre)).mul (F.continuous.measurable.comp measurable_pst)
  let H : ℝ → HalfPath × ℝ → ℝ≥0∞ := fun ε p => (tent p.2 : ℝ≥0∞) * G ε (p.1, ε * p.2)
  have hH : ∀ ε, Measurable (H ε) := fun ε =>
    (measurable_tent.comp measurable_snd).mul
      ((hG ε).comp (measurable_fst.prodMk (measurable_snd.const_mul ε))).coe_nnreal_ennreal
  have hpos : ∀ {x : HalfPath}, Good x → ∀ {a : ℝ}, 0 < a → 0 < lastVisit x a := by
    intro x hx a ha
    obtain ⟨t, -, e⟩ := hx.visit (s := 0) (a := a) (by rw [hx.zero]; exact ha.le)
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := hx.apply_lastVisit ⟨t, e⟩
    rw [h0, hx.zero] at this
    exact ha.ne this
  have e1 : ∀ ε, 0 < ε → atLast v d (psi ε Φ) (fun x => F x) = ∫⁻ p, H ε p ∂(driftLaw v d 0).prod volume := by
    intro ε hε
    have hN := (nice_psi hε Φ).cont.measurable
    have hm : Measurable fun p : HalfPath × ℝ =>
        (if 0 < lastVisit p.1 p.2 then psi ε Φ (pre p.2 p.1) else 0) * (F (post p.2 p.1) : ℝ≥0∞) :=
      (Measurable.ite (measurableSet_lt measurable_const measurable_lv) (hN.comp measurable_pre) measurable_const).mul
        (F.continuous.measurable.comp measurable_pst).coe_nnreal_ennreal
    show ∫⁻ p, (if 0 < lastVisit p.1 p.2 then psi ε Φ (pre p.2 p.1) else 0) * (F (post p.2 p.1) : ℝ≥0∞)
      ∂(driftLaw v d 0).prod volume = _
    rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ (hH ε).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good' v hd] with x hx
    show _ = ∫⁻ s, (tent s : ℝ≥0∞) * (fun a => (G ε (x, a) : ℝ≥0∞)) (ε * s)
    refine Eq.trans ?_ (lintegral_tent hε fun a => (G ε (x, a) : ℝ≥0∞))
    refine lintegral_congr fun a => ?_
    split_ifs with h0
    · simp only [psi, pre, stopPath, ContinuousMap.coe_mk, min_self, hx.apply_of_pos h0, G]
      push_cast
      ring
    · have : a / ε ∉ Ioo (0 : ℝ) 1 := fun h => h0 (hpos hx (by have := mul_pos h.1 hε; rwa [div_mul_cancel₀ _ hε.ne'] at this))
      simp [tent_zero this]
  have e2 : c₀ * ∫⁻ x, (Φ (pre 0 x) : ℝ≥0∞) * F (post 0 x) ∂driftLaw v d 0 =
      ∫⁻ p : HalfPath × ℝ, (tent p.2 : ℝ≥0∞) * ((Φ (pre 0 p.1) : ℝ≥0∞) * F (post 0 p.1)) ∂(driftLaw v d 0).prod volume := by
    have h1 : Measurable fun x : HalfPath => (Φ (pre 0 x) : ℝ≥0∞) * F (post 0 x) :=
      (Φ.continuous.measurable.comp (measurable_pre.comp measurable_prodMk_right)).coe_nnreal_ennreal.mul
        (F.continuous.measurable.comp (measurable_pst.comp measurable_prodMk_right)).coe_nnreal_ennreal
    have h2 : Measurable fun p : HalfPath × ℝ => (tent p.2 : ℝ≥0∞) * ((Φ (pre 0 p.1) : ℝ≥0∞) * F (post 0 p.1)) :=
      (measurable_tent.comp measurable_snd).mul (h1.comp measurable_fst)
    rw [lintegral_prod _ h2.aemeasurable, ← lintegral_const_mul _ h1]
    refine lintegral_congr fun x => ?_
    exact (lintegral_mul_const _ measurable_tent).symm
  rw [e2]
  refine Tendsto.congr' (f₁ := fun ε => ∫⁻ p, H ε p ∂(driftLaw v d 0).prod volume) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (e1 ε hε).symm
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun p : HalfPath × ℝ => (tent p.2 : ℝ≥0∞) * ((1 * nndist Φ 0 * nndist F 0 : ℝ≥0) : ℝ≥0∞)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall hH
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun p => ?_
    dsimp only [H, G]
    gcongr
    · exact cut_le (mul_nonneg (mem_Ioi.1 hε).le (NNReal.coe_nonneg _))
    · exact bcf_le Φ _
    · exact bcf_le F _
  · have h2 : Measurable fun p : HalfPath × ℝ => (tent p.2 : ℝ≥0∞) * ((1 * nndist Φ 0 * nndist F 0 : ℝ≥0) : ℝ≥0∞) :=
      (measurable_tent.comp measurable_snd).mul_const _
    rw [lintegral_prod _ h2.aemeasurable]
    simp only [lintegral_mul_const _ measurable_tent, lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top c₀_ne_top ENNReal.coe_ne_top
  · filter_upwards [hg] with p hp
    by_cases hs : p.2 ∈ Ioo (0 : ℝ) 1
    · refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
      rw [← ENNReal.coe_mul]
      refine ENNReal.tendsto_coe.2 ?_
      have h1 : Tendsto (fun ε : ℝ => ε * p.2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hε hs.1
      have h2 := hp.tendsto_lastVisit.comp h1
      have h3 : Tendsto (fun ε : ℝ => cut (ε * lastVisit p.1 (ε * p.2))) (𝓝[>] 0) (𝓝 1) := by
        have h4 : Tendsto (fun ε : ℝ => ε * (lastVisit p.1 (ε * p.2) : ℝ)) (𝓝[>] 0) (𝓝 (0 * (lastVisit p.1 0 : ℝ))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul ((NNReal.continuous_coe.tendsto _).comp h2)
        rw [zero_mul] at h4
        have h5 := (continuous_cut.tendsto 0).comp h4
        rwa [show cut 0 = 1 by simp [cut]] at h5
      have h6 : Tendsto (fun ε : ℝ => pre (ε * p.2) p.1) (𝓝[>] 0) (𝓝 (pre 0 p.1)) :=
        h2.prodMk_nhds ((continuous_stopPath.tendsto (lastVisit p.1 0, p.1)).comp (h2.prodMk_nhds tendsto_const_nhds))
      have h7 := (h3.mul ((Φ.continuous.tendsto _).comp h6)).mul ((F.continuous.tendsto _).comp (hp.tendsto_post.comp h1))
      rw [one_mul] at h7
      exact h7
    · simp only [H, tent_zero hs, ENNReal.coe_zero, zero_mul]
      exact tendsto_const_nhds

end MoT.S04L3
