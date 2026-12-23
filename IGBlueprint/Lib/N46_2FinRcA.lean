import IGBlueprint.Lib.N46_2FinCrB
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 46.2: the past is a function of its area and of its path in area

`mk (a,s)`: the curve `u ↦ s(a u)`, a measurable function of the pair; `mk_past`: it gives back the past of a label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "𝕀" => unitInterval

/-! ### A path at a random time -/

/-- The value of the path `s` at the time `t`, from the values at rational times. -/
def evl (s : ℝ → Sph) (t : ℝ) : Sph := limUnder atTop fun n : ℕ => s ((⌊t * ((n : ℝ)+1)⌋ : ℝ) / ((n : ℝ)+1))

theorem floor_lim (t : ℝ) : Tendsto (fun n : ℕ => (⌊t * ((n : ℝ)+1)⌋ : ℝ) / ((n : ℝ)+1)) atTop (𝓝 t) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have h1 := Int.floor_le (t * ((n : ℝ)+1))
  have h2 := Int.lt_floor_add_one (t * ((n : ℝ)+1))
  have e : (⌊t * ((n : ℝ)+1)⌋ : ℝ) / ((n : ℝ)+1) - t = ((⌊t * ((n : ℝ)+1)⌋ : ℝ) - t * ((n : ℝ)+1)) / ((n : ℝ)+1) := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos h]
  refine div_le_div_of_nonneg_right ?_ h.le
  rw [abs_le]; constructor <;> linarith

theorem evl_eq {s : ℝ → Sph} (hs : Continuous s) (t : ℝ) : evl s t = s t := ((hs.tendsto t).comp (floor_lim t)).limUnder_eq

theorem meas_evl (d : ℝ) : Measurable fun q : ℝ × (ℝ → Sph) => evl q.2 (q.1 * d) := by
  have hP : PolishSpace Sph := inferInstance
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  have h1 : Measurable fun q : ℝ × (ℝ → Sph) => ⌊q.1 * d * ((n : ℝ)+1)⌋ := ((measurable_fst.mul_const d).mul_const _).floor
  have h2 : Measurable fun q : ℤ × (ℝ → Sph) => q.2 ((q.1 : ℝ) / ((n : ℝ)+1)) :=
    measurable_from_prod_countable_right fun m =>
      (measurable_pi_apply ((m : ℝ) / ((n : ℝ)+1)) : Measurable fun s : ℝ → Sph => s ((m : ℝ) / ((n : ℝ)+1)))
  exact (h2.comp (h1.prodMk measurable_snd)).stronglyMeasurable

/-! ### The curve -/

def obs (f : RawCurve) (n : ℕ) : Sph := f (TopologicalSpace.denseSeq 𝕀 n)

theorem obs_emb : MeasurableEmbedding obs := by
  have hc : Continuous obs := continuous_pi fun n => continuous_eval_const (F := RawCurve) _
  refine hc.measurableEmbedding fun f g h => ?_
  refine DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq 𝕀).equalizer f.continuous g.continuous ?_)
  exact funext fun n => congrFun h n

theorem raw_of : ∃ G : (ℕ → Sph) → RawCurve, Measurable G ∧ ∀ f, G (obs f) = f := by
  obtain ⟨G, hG, h⟩ := obs_emb.exists_measurable_extend measurable_id fun _ => ⟨default⟩
  exact ⟨G, hG, fun f => congrFun h f⟩

/-- **A curve from its length and its clock path.** -/
theorem exists_mk : ∃ F : ℝ × (ℝ → Sph) → Curve, Measurable F ∧
    ∀ (a : ℝ) (s : ℝ → Sph), Continuous s → ∀ f : RawCurve, (∀ u : 𝕀, f u = s (a*u)) → F (a,s) = Curve.ofRaw f := by
  obtain ⟨G, hG, h⟩ := raw_of
  refine ⟨fun q => Curve.ofRaw (G fun n => evl q.2 (q.1 * (TopologicalSpace.denseSeq 𝕀 n : ℝ))),
    CurveBorel.continuous_ofRaw.measurable.comp (hG.comp (measurable_pi_iff.2 fun n => meas_evl _)), fun a s hs f hf => ?_⟩
  show Curve.ofRaw (G fun n => evl s (a * (TopologicalSpace.denseSeq 𝕀 n : ℝ))) = _
  rw [← h f]
  congr 2
  funext n
  rw [evl_eq hs]; exact (hf _).symm

theorem ofRaw_comp {f g : RawCurve} (e : 𝕀 ≃o 𝕀) (h : ∀ u, f u = g (e u)) : Curve.ofRaw f = Curve.ofRaw g := by
  refine Quot.sound (le_antisymm ((CurveBorel.matchCost_le_mc f g e).trans (CurveBorel.mc_le f g e fun u => ?_)) (CurveBorel.matchCost_nonneg f g))
  rw [h u, CurveBorel.sdist_self]

/-! ### The past -/

variable {c : Curve} {z : SeedList}

/-- The past in area is the path in area, stopped. -/
theorem past_sPath (h : c.cellFilling z) {T : ℝ} (hT : T ∈ 𝕀) (x : ℝ) :
    (c.part 0 T).sPath x = c.sPath (min x (ar c T)) := by
  have hm := ar_strict h
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hb1 : (c.part 0 T).sTime 1 = ar c T := by rw [cut_sTime hT h1I, mul_one]
  rcases le_or_gt x 0 with hx | hx
  · unfold Curve.sPath
    rw [ite_eq_left hx, ite_eq_left ((min_le_left _ _).trans hx)]
    show (c.part 0 T).run 0 = c.run 0
    rw [cut_run hT h0I, mul_zero]
  rcases le_or_gt (ar c T) x with hx' | hx'
  · rw [min_eq_right hx', ← sTime_eq c hT, sPath_at h hT]
    unfold Curve.sPath
    rw [ite_eq_right (not_le.2 hx), ite_eq_left (by rw [hb1]; exact hx')]
    show (c.part 0 T).run 1 = _
    rw [cut_run hT h1I, mul_one]
  · rw [min_eq_left hx'.le]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hT.1 ((ar_cont c).mono (Icc_subset_Icc_right hT.2)) (show x ∈ Icc (ar c 0) (ar c T) from
      ⟨by rw [ar_zero h]; exact hx.le, hx'.le⟩)
    have htI : t ∈ 𝕀 := ⟨ht.1, ht.2.trans hT.2⟩
    have h1 : 0 < t := lt_of_le_of_ne ht.1 fun e => by rw [← e, ar_zero h] at hx; exact lt_irrefl _ hx
    have h2 : t < T := lt_of_le_of_ne ht.2 fun e => by rw [e] at hx'; exact lt_irrefl _ hx'
    rw [cut_sPath h hT h1 h2, ← sTime_eq c htI, sPath_at h htI]

/-- **The past from its clock.** -/
theorem mk_past {F : ℝ × (ℝ → Sph) → Curve} (hF : ∀ (a : ℝ) (s : ℝ → Sph), Continuous s → ∀ f : RawCurve, (∀ u : 𝕀, f u = s (a*u)) →
    F (a,s) = Curve.ofRaw f) (hz : DenseRange z) (h : c.cellFilling z) {T : ℝ} (hT : T ∈ 𝕀) (hT0 : 0 < T) :
    F ((c.part 0 T).sTime 1, (c.part 0 T).sPath) = c.part 0 T := by
  have hm := ar_strict h
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hb1 : (c.part 0 T).sTime 1 = ar c T := by rw [cut_sTime hT h1I, mul_one]
  have ha : 0 < ar c T := by rw [← ar_zero h]; exact hm h0I hT hT0
  have hsc : Continuous c.sPath := (areaStep c z hz h).2.2.1
  have hs : Continuous (c.part 0 T).sPath := by
    rw [show (c.part 0 T).sPath = fun x => c.sPath (min x (ar c T)) from funext (past_sPath h hT)]
    exact hsc.comp (continuous_id.min continuous_const)
  let f : RawCurve := ⟨fun u => (c.part 0 T).sPath (ar c T * u), hs.comp (continuous_const.mul continuous_subtype_val)⟩
  rw [hb1, hF _ _ hs f fun u => rfl]
  let g : RawCurve := ⟨fun u => c.run (T * u), (cont_run c).comp (continuous_const.mul continuous_subtype_val)⟩
  have hg : c.part 0 T = Curve.ofRaw g := N1_2.ofFun_eq_ofRaw fun u => by
    show c.run (T*u) = c.run (0 + (T-0)*u)
    rw [zero_add, sub_zero]
  rw [hg]
  have hTu : ∀ u : 𝕀, T * u ∈ 𝕀 := fun u => ⟨mul_nonneg hT.1 u.2.1, (mul_le_of_le_one_right hT.1 u.2.2).trans hT.2⟩
  let φ : 𝕀 → 𝕀 := fun u => ⟨ar c (T*u) / ar c T, div_nonneg (ar_nonneg _ _) ha.le,
    (div_le_one ha).2 (ar_mono c (mul_le_of_le_one_right hT.1 u.2.2))⟩
  have hφ : StrictMono φ := fun u v huv => Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right (hm (hTu u) (hTu v) (mul_lt_mul_of_pos_left huv hT0)) ha)
  have hφs : Function.Surjective φ := fun v => by
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc hT.1 ((ar_cont c).mono (Icc_subset_Icc_right hT.2)) (show ar c T * v ∈ Icc (ar c 0) (ar c T) from
      ⟨by rw [ar_zero h]; exact mul_nonneg ha.le v.2.1, mul_le_of_le_one_right ha.le v.2.2⟩)
    refine ⟨⟨t/T, div_nonneg ht.1 hT0.le, (div_le_one hT0).2 ht.2⟩, Subtype.ext ?_⟩
    show ar c (T * (t/T)) / ar c T = v
    rw [mul_div_cancel₀ _ hT0.ne', h2, mul_div_cancel_left₀ _ ha.ne']
  symm
  refine ofRaw_comp (hφ.orderIsoOfSurjective φ hφs) fun u => ?_
  show c.run (T*u) = (c.part 0 T).sPath (ar c T * (ar c (T*u) / ar c T))
  rw [mul_div_cancel₀ _ ha.ne', past_sPath h hT, min_eq_left (ar_mono c (mul_le_of_le_one_right hT.1 u.2.2)), ← sTime_eq c (hTu u),
    sPath_at h (hTu u)]

end IGBlueprint.Lib.N46_2Fin
