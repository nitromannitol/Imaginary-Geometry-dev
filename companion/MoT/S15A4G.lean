import MoT.S15A4D
import MoT.S15A4F
import MoT.S13C2A
import MoT.S12GB
import MoT.S13C0A

/-!
# 15.A42, part G: the chart of a component which is read from the open set and two boundary points

`chartAt W z x y` is an explicit Borel function of the open set `W`, the point `z` and two points `x`, `y` on the boundary of the component of `z`.
Every chart (of a Jordan domain) from the half-plane onto the component with the values `x` at `0` and `y` at `∞` is `chartAt W z x y` after a
dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace
open MoT.S05M2 (cpt Disky rmap rinv pend)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S15A4

/-- A dense sequence of points. -/
def den (n : ℕ) : ℂ := denseSeq ℂ n

/-- The first point of the sequence in the component of `z` at distance less than `1/(j+1)` from `x`. -/
def nearSeq (W : Window) (z x : ℂ) (j : ℕ) : ℂ :=
  den (sInf {m | den m ∈ points (cpt W z) ∧ dist (den m) x < 1 / ((j : ℝ) + 1)})

variable {W V : Window} {z x y : ℂ}

theorem nearSeq_spec (hx : x ∈ closure (points (cpt W z))) (j : ℕ) :
    nearSeq W z x j ∈ points (cpt W z) ∧ dist (nearSeq W z x j) x < 1 / ((j : ℝ) + 1) := by
  refine first_spec (p := fun m => den m ∈ points (cpt W z) ∧ dist (den m) x < 1 / ((j : ℝ) + 1)) ?_
  have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hx _ hj
  have ho : IsOpen (points (cpt W z) ∩ ball x (1 / ((j : ℝ) + 1))) := (cpt W z).isOpen.inter isOpen_ball
  obtain ⟨m, hm⟩ := (denseRange_denseSeq ℂ).exists_mem_open ho ⟨w, hw, by rwa [mem_ball, dist_comm]⟩
  exact ⟨m, hm⟩

theorem nearSeq_tendsto (hx : x ∈ closure (points (cpt W z))) : Tendsto (nearSeq W z x) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => (nearSeq_spec hx j).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The prime end at `x`, as a point of the circle. -/
def endAt (W : Window) (z x : ℂ) : ℂ := pend W z (nearSeq W z x)

/-- The chart with `x` at `0` and `y` at `∞`. -/
def chartAt (W : Window) (z x y w : ℂ) : ℂ := rmap W z (toDisc (endAt W z x) (endAt W z y) w)

/-- The data give a chart. -/
def Ok (W : Window) (z x y : ℂ) : Prop :=
  Disky W z ∧ ‖endAt W z x‖ = 1 ∧ ‖endAt W z y‖ = 1 ∧ endAt W z x ≠ endAt W z y

theorem Ok.conf (h : Ok W z x y) (hV : points W ⊆ points V) : Conf (chartAt W z x y) hWin V := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht := tau_im h2 h3 h4
  have hn := (S05M2.rmap_isNorm h1).1
  have hm : MapsTo (toDisc (endAt W z x) (endAt W z y)) H (ball 0 1) := fun w hw => toDisc_mem h3 ht hw
  exact ⟨hn.1.comp (toDisc_diff ht) hm, hn.2.injOn.comp (toDisc_inj h3 ht) hm,
    fun w hw => hV (S05M2.cpt_sub W z (hn.2.mapsTo (hm hw)))⟩

/-- In a chart which is injective on the closed half-plane, points converge if their images do. -/
theorem strip_tends {F : SphereMap} {U : Region} {a b v : Sph} (hF : StripChart F U a b) (hv : v ∈ closure half) {P : ℕ → ℂ}
    (hP : ∀ n, P n ∈ H) (h : Tendsto (fun n => F (pt (P n))) atTop (𝓝 (F v))) : Tendsto (fun n => pt (P n)) atTop (𝓝 v) := by
  have hm : ∀ n, pt (P n) ∈ closure half := fun n => subset_closure ⟨_, hP n, rfl⟩
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  refine hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hm) fun w hw hcl => ?_
  refine hF.2 hw hv ?_
  have h1 : Tendsto F (𝓝 w ⊓ map (fun n => pt (P n)) atTop) (𝓝 (F w)) :=
    (hF.1.1.2 w hw).mono_left (inf_le_inf_left _ (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hm))))
  have h2 : ClusterPt (F w) (map (F ∘ fun n => pt (P n)) atTop) := MapClusterPt.tendsto_comp' h1 hcl
  have h3 : ClusterPt (F w) (𝓝 (F v)) := h2.mono h
  exact @eq_of_nhds_neBot _ _ _ _ _ h3

theorem lim_zero {P : ℕ → ℂ} (h : Tendsto (fun n => pt (P n)) atTop (𝓝 (pt 0))) : Tendsto P atTop (𝓝 0) :=
  (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 h

theorem lim_infty {P : ℕ → ℂ} (h : Tendsto (fun n => pt (P n)) atTop (𝓝 pole)) : Tendsto (fun n => ‖P n‖) atTop atTop := by
  have h1 : Tendsto P atTop (coclosedCompact ℂ) := by
    rw [← OnePoint.comap_coe_nhds_infty]; exact tendsto_comap_iff.2 h
  rw [coclosedCompact_eq_cocompact] at h1
  exact (tendsto_norm_cocompact_atTop (E := ℂ)).comp h1

/-- **The charts agree up to a dilation.** -/
theorem chart_match {F : SphereMap} (hF : StripChart F (onSphere (cpt W z)) (pt x) (pt y)) (hz : z ∈ points W)
    (hne : points W ≠ univ) :
    Ok W z x y ∧ ∃ α : ℝ, 0 < α ∧ ∀ w ∈ H, localCoord F w = chartAt W z x y (α * w) := by
  have hdom : pole ∉ onSphere (cpt W z) := by
    rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
  obtain ⟨l, d, b⟩ := S13C0.chart_fin hF.1 hdom
  have hpre : pt ⁻¹' (onSphere (cpt W z)) = points (cpt W z) := preimage_image_eq _ OnePoint.coe_injective
  rw [hpre] at b
  have hG : IsConformalBijection (localCoord F) H (points (cpt W z)) := ⟨d, b⟩
  have hD := S13C2.disky_of_chart hG hz hne
  obtain ⟨r1, r2, r3⟩ := S05M2.rinv_spec hD
  have hN : BijOn (rinv W z ∘ localCoord F) H (ball 0 1) := r1.2.comp b
  have hNd : DifferentiableOn ℂ (rinv W z ∘ localCoord F) H := r1.1.comp d b.mapsTo
  obtain ⟨a, b', c, d', hdet, hform⟩ := disc_form hNd hN
  have key : ∀ (v : Sph) (x : ℂ), v ∈ closure half → F v = pt x →
      ∃ P : ℕ → ℂ, (∀ n, P n ∈ H ∧ localCoord F (P n) = nearSeq W z x n) ∧ Tendsto (fun n => pt (P n)) atTop (𝓝 v) := by
    intro v x hv e
    have hx : x ∈ closure (points (cpt W z)) := by
      refine S12G.closure_points.2 (e ▸ ?_)
      have := hF.1.1.2.image_closure (mem_image_of_mem F hv)
      rwa [hF.1.1.1.2.2.1.image_eq] at this
    choose P hP using fun n => b.surjOn (nearSeq_spec hx n).1
    refine ⟨P, hP, strip_tends hF hv (fun n => (hP n).1) ?_⟩
    rw [e]
    refine ((OnePoint.continuous_coe.tendsto x).comp (nearSeq_tendsto hx)).congr fun n => ?_
    rw [l _ (hP n).1, (hP n).2]; rfl
  have m0 : pt 0 ∈ closure half := by
    have := Lib.N34_4.OfChordMeas.real_mem_cl 0
    simpa [realPt] using this
  obtain ⟨P, hP, hPt⟩ := key (pt 0) x m0 hF.1.2.1
  obtain ⟨P', hP', hPt'⟩ := key pole y Lib.N34_4.OfChordMeas.pole_mem_cl hF.1.2.2
  have e1 : endAt W z x = (b' - d' * Complex.I) / (b' + d' * Complex.I) := by
    refine Tendsto.limUnder_eq ((disc_zero hdet (lim_zero hPt)).congr fun n => ?_)
    rw [← (hform _ (hP n).1).2, Function.comp_apply, (hP n).2]
  have e2 : endAt W z y = (a - c * Complex.I) / (a + c * Complex.I) := by
    refine Tendsto.limUnder_eq ((disc_infty hdet (lim_infty hPt')).congr fun n => ?_)
    rw [← (hform _ (hP' n).1).2, Function.comp_apply, (hP' n).2]
  obtain ⟨n1, n2, hn, α, hα, h⟩ := disc_eq hdet
  refine ⟨⟨hD, by rw [e1]; exact n1, by rw [e2]; exact n2, by rw [e1, e2]; exact hn⟩, α, hα, fun w hw => ?_⟩
  rw [chartAt, e1, e2, ← h w (hform w hw).1, ← (hform w hw).2, Function.comp_apply, r3 _ (b.mapsTo hw)]

/-! ## Measurability -/

variable {Ω : Type} [MeasurableSpace Ω] {w : Ω → Window} {b p q : Ω → ℂ}

theorem meas_nearSeq (hw : Measurable w) (hb : Measurable b) (hp : Measurable p) (j : ℕ) :
    Measurable fun ω => nearSeq (w ω) (b ω) (p ω) j := by
  refine (measurable_from_top (f := den)).comp (meas_first fun m => ?_)
  have h1 : MeasurableSet {ω | den m ∈ points (cpt (w ω) (b ω))} :=
    ((hw.prodMk hb).prodMk measurable_const : Measurable fun ω => ((w ω, b ω), den m)) S05M2.meas_dom
  exact h1.inter (measurableSet_lt (measurable_const.dist hp) measurable_const)

theorem meas_seq (hw : Measurable w) (hb : Measurable b) (hp : Measurable p) :
    Measurable fun ω => nearSeq (w ω) (b ω) (p ω) := by
  rw [measurable_pi_iff]
  exact fun j => meas_nearSeq hw hb hp j

attribute [local irreducible] nearSeq pend in
theorem meas_endAt (hw : Measurable w) (hb : Measurable b) (hp : Measurable p) : Measurable fun ω => endAt (w ω) (b ω) (p ω) := by
  have h2 : Measurable fun ω => (w ω, b ω, nearSeq (w ω) (b ω) (p ω)) := hw.prodMk (hb.prodMk (meas_seq hw hb hp))
  have h3 := S05M2.measurable_pend.comp h2
  simp only [endAt]
  exact h3

theorem meas_toDisc (hp : Measurable p) (hq : Measurable q) (v : ℂ) : Measurable fun ω => toDisc (p ω) (q ω) v := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have ht : Measurable fun ω => tau (p ω) (q ω) := measurable_const.mul (measurable_const.sub (hq.mul (hc.comp hp)))
  exact hq.mul ((measurable_const.add (hc.comp ht)).div (measurable_const.add ht))

theorem meas_chartAt (hw : Measurable w) (hb : Measurable b) (hp : Measurable p) (hq : Measurable q) (v : ℂ) :
    Measurable fun ω => chartAt (w ω) (b ω) (p ω) (q ω) v :=
  S05M2.measurable_rmap.comp (hw.prodMk (hb.prodMk (meas_toDisc (meas_endAt hw hb hp) (meas_endAt hw hb hq) v)))

theorem meas_ok (hw : Measurable w) (hb : Measurable b) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {ω | Ok (w ω) (b ω) (p ω) (q ω)} := by
  have h1 := meas_endAt hw hb hp
  have h2 := meas_endAt hw hb hq
  exact ((hw.prodMk hb) S05M2.measurableSet_disky).inter ((measurableSet_eq_fun h1.norm measurable_const).inter
    ((measurableSet_eq_fun h2.norm measurable_const).inter (measurableSet_eq_fun h1 h2).compl))

end MoT.S15A4
