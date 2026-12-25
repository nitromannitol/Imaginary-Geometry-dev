import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# 16.C5b: the sphere is the quotient of the chain.

Text: `paper/parts/22-zip.tex`, lines 795 to 815 and 831 to 845.
The path `p` agrees at the pinch pairs, hence at their limits, hence on the fibres of the curve (`Sk16.fibres`, proved), so `Φ` is well defined.
Continuity along an ultrafilter: it lives on the trace (compactness of the time line), or in one bead (compactness of the closed
half-plane), or it leaves every bead; then both families shrink and a bead can be replaced by one of its boundary points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.S16C5

/-! ## The ends of a bank -/

theorem time_zero {u : ℝ → ℝ} {a b : ℝ} (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) (hab : a < b) :
    Tendsto u (𝓝[>] 0) (𝓝 a) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hc.trans (hi ▸ mem_image_of_mem u hx : u x ∈ Ioo a b).1
  · obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hc hab)
    obtain ⟨x, hx, rfl⟩ : y ∈ u '' Ioi 0 := hi ▸ ⟨hy1, hy2.trans_le (min_le_right _ _)⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x from hx)] with z hz
    exact (hm hz.1 hx hz.2).trans (hy2.trans_le (min_le_left _ _))

theorem time_top {u : ℝ → ℝ} {a b : ℝ} (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) (hab : a < b) :
    Tendsto u atTop (𝓝 b) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hc hab)
    obtain ⟨x, hx, rfl⟩ : y ∈ u '' Ioi 0 := hi ▸ ⟨(le_max_right _ _).trans_lt hy1, hy2⟩
    filter_upwards [eventually_gt_atTop x] with z hz
    exact ((le_max_left _ _).trans_lt hy1).trans (hm hx ((show (0 : ℝ) < x from hx).trans hz) hz)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hi ▸ mem_image_of_mem u hx : u x ∈ Ioo a b).2.trans hc

theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure H := by
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [this]; simp
  exact image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨_, h1, rfl⟩

theorem sign_abs (s : Side) (x : ℝ) : |s.sign * x| = |x| := by cases s <;> simp [Side.sign]

theorem bank_zero (s : Side) : Tendsto (fun x : ℝ => realPt (s.sign * x)) (𝓝[>] 0) (𝓝[closure half] pt 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => realPt_mem _⟩
  have h : Continuous fun x : ℝ => realPt (s.sign * x) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [realPt] using h1

theorem bank_top (s : Side) : Tendsto (fun x : ℝ => realPt (s.sign * x)) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => realPt_mem _⟩
  have h1 : Tendsto (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sign_abs] using tendsto_abs_atTop_atTop
  exact OnePoint.tendsto_coe_infty.comp h1

theorem zero_mem : pt 0 ∈ closure half := by simpa [realPt] using realPt_mem 0

theorem pole_mem : pole ∈ closure half :=
  isClosed_closure.mem_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin (bank_top .right)) (.of_forall fun _ => realPt_mem _)

/-- A map whose bank `s` runs along `p` has its marks at the values of `p` at the ends of the time interval. -/
theorem marks {G : SphereMap} (hG : ContinuousOn G (closure half)) {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {s : Side}
    {u : ℝ → ℝ} {a b : ℝ} (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1)
    (hl : ∀ x, 0 < x → G (realPt (s.sign * x)) = p (u x)) : G (pt 0) = p a ∧ G pole = p b := by
  have hu : ∀ x : ℝ, 0 < x → u x ∈ unitInterval := fun x hx =>
    have h := (hi ▸ mem_image_of_mem u hx : u x ∈ Ioo a b)
    ⟨h0.trans h.1.le, h.2.le.trans h1⟩
  constructor
  · have e1 := (hG _ zero_mem).tendsto.comp (bank_zero s)
    have e2 := (hp a ⟨h0, hab.le.trans h1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨time_zero hm hi hab, by filter_upwards [self_mem_nhdsWithin] with x hx using hu x hx⟩)
    refine tendsto_nhds_unique e1 (e2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (hl x hx).symm
  · have e1 := (hG _ pole_mem).tendsto.comp (bank_top s)
    have e2 := (hp b ⟨h0.trans hab.le, h1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨time_top hm hi hab, by filter_upwards [eventually_gt_atTop 0] with x hx using hu x hx⟩)
    refine tendsto_nhds_unique e1 (e2.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx using (hl x hx).symm

/-! ## Continuity along an ultrafilter -/

/-- A map which is read continuously on a compact set is continuous along ultrafilters which live on the image. -/
theorem tendsto_of_compact {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f g : X → Sph} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) {Φ : SphereMap} (h : ∀ x ∈ K, Φ (f x) = g x) {z : Sph} {V : Ultrafilter Sph} (hV : ↑V ≤ 𝓝 z)
    (hfV : f '' K ∈ V) : Tendsto Φ V (𝓝 (Φ z)) := by
  obtain ⟨x0, -, -⟩ := V.nonempty_of_mem hfV |>.some_mem
  have : ∀ y ∈ f '' K, ∃ x ∈ K, f x = y := fun y hy => hy
  let r : Sph → X := fun y => if h : ∃ x ∈ K, f x = y then h.choose else x0
  have hr : ∀ y ∈ f '' K, r y ∈ K ∧ f (r y) = y := fun y hy => by
    have h1 : ∃ x ∈ K, f x = y := hy
    simp only [r, dite_eq_left h1]; exact h1.choose_spec
  have hrK : ∀ᶠ y in (V : Filter Sph), r y ∈ K := by filter_upwards [hfV] with y hy using (hr y hy).1
  obtain ⟨x, hx, hl⟩ := hK.ultrafilter_le_nhds (V.map r) (le_principal_iff.2 hrK)
  have hl' : Tendsto r V (𝓝[K] x) := tendsto_nhdsWithin_iff.2 ⟨hl, hrK⟩
  have h1 : Tendsto (fun y => f (r y)) V (𝓝 (f x)) := (hf x hx).tendsto.comp hl'
  have h2 : f x = z := tendsto_nhds_unique (h1.congr' (by filter_upwards [hfV] with y hy using (hr y hy).2)) hV
  rw [← h2, h x hx]
  refine ((hg x hx).tendsto.comp hl').congr' ?_
  filter_upwards [hfV] with y hy
  rw [Function.comp_apply, ← h _ (hr y hy).1, (hr y hy).2]

attribute [local instance] Lib.CurveBorel.sphMetric

/-- A point of the open half-plane and a point of its boundary have images at distance at most the diameter of the image of the half-plane. -/
theorem dist_le_sDiam {G : SphereMap} (hG : ContinuousOn G (closure half)) {v w : Sph} (hv : v ∈ half) (hw : w ∈ closure half) :
    dist (G v) (G w) ≤ sDiam (G '' half) := by
  have : (𝓝[half] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
  have h1 : Tendsto G (𝓝[half] w) (𝓝 (G w)) := (hG w hw).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  refine le_of_tendsto (tendsto_const_nhds.dist h1) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (Lib.CurveBorel.dist_le_sdist _ _).trans
    (Lib.N17_2Far.sdist_le_sDiam (mem_image_of_mem _ hv) (mem_image_of_mem _ hy))

/-- **Gluing along a compact seam.** `c` is a path, `F m` maps of the closed half-plane which with `c` cover the sphere, `Φ` is read
continuously on the path and in every chart, and the images shrink in the source and in the target. Then `Φ` is continuous. -/
theorem continuous_glue {c p : ℝ → Sph} (hc : ContinuousOn c unitInterval) (hp : ContinuousOn p unitInterval) {I : Set ℕ}
    {F G : ℕ → SphereMap} (hF : ∀ m ∈ I, ContinuousOn (F m) (closure half)) (hG : ∀ m ∈ I, ContinuousOn (G m) (closure half))
    (hcov : ∀ z, z ∈ c '' unitInterval ∨ ∃ m ∈ I, z ∈ F m '' half) (hb : ∀ m ∈ I, F m (pt 0) ∈ c '' unitInterval)
    (hFs : ∀ ε > 0, {m | m ∈ I ∧ ε < sDiam (F m '' half)}.Finite) (hGs : ∀ ε > 0, {m | m ∈ I ∧ ε < sDiam (G m '' half)}.Finite)
    {Φ : SphereMap} (h1 : ∀ t ∈ unitInterval, Φ (c t) = p t) (h2 : ∀ m ∈ I, ∀ w ∈ closure half, Φ (F m w) = G m w) :
    Continuous Φ := by
  refine continuous_iff_ultrafilter.2 fun z V hV => ?_
  have key : ∀ W : Ultrafilter Sph, ↑W ≤ 𝓝 z → c '' unitInterval ∈ W → Tendsto Φ W (𝓝 (Φ z)) := fun W hW hT =>
    tendsto_of_compact isCompact_Icc hc hp h1 hW hT
  by_cases hT : c '' unitInterval ∈ V
  · exact key V hV hT
  by_cases hM : ∃ m ∈ I, F m '' half ∈ V
  · obtain ⟨m, hm, h⟩ := hM
    exact tendsto_of_compact isClosed_closure.isCompact (hF m hm) (hG m hm) (h2 m hm) hV
      (mem_of_superset h (image_mono subset_closure))
  push Not at hM
  -- every point off the path is moved to the mark of its bead
  let e : Sph → Sph := fun y => if h : ∃ m ∈ I, y ∈ F m '' half then F h.choose (pt 0) else y
  have he : ∀ y ∉ c '' unitInterval, ∃ m ∈ I, y ∈ F m '' half ∧ e y = F m (pt 0) := fun y hy => by
    have h := (hcov y).resolve_left hy
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [e, dite_eq_left h]⟩
  have hoff : ∀ᶠ y in (V : Filter Sph), y ∉ c '' unitInterval := Ultrafilter.compl_mem_iff_notMem.2 hT
  have hfin : ∀ S : Set ℕ, S.Finite → S ⊆ I → ∀ᶠ y in (V : Filter Sph), ∀ m ∈ S, y ∉ F m '' half := fun S hS hSI =>
    (eventually_all_finite hS).2 fun m hm => Ultrafilter.compl_mem_iff_notMem.2 (hM m (hSI hm))
  have hsmall : ∀ ε > 0, ∀ᶠ y in (V : Filter Sph), dist y (e y) ≤ ε ∧ dist (Φ y) (Φ (e y)) ≤ ε := fun ε hε => by
    filter_upwards [hoff, hfin _ (hFs ε hε) fun m hm => hm.1, hfin _ (hGs ε hε) fun m hm => hm.1] with y hy hy1 hy2
    obtain ⟨m, hm, ⟨w, hw, rfl⟩, hem⟩ := he y hy
    have e1 : sDiam (F m '' half) ≤ ε := not_lt.1 fun h => hy1 m ⟨hm, h⟩ (mem_image_of_mem _ hw)
    have e2 : sDiam (G m '' half) ≤ ε := not_lt.1 fun h => hy2 m ⟨hm, h⟩ (mem_image_of_mem _ hw)
    rw [hem, h2 m hm _ (subset_closure hw), h2 m hm _ zero_mem]
    exact ⟨(dist_le_sDiam (hF m hm) hw zero_mem).trans e1, (dist_le_sDiam (hG m hm) hw zero_mem).trans e2⟩
  have d1 : Tendsto (fun y => dist y (e y)) V (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with y hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; linarith [hy.1]
  have d2 : Tendsto (fun y => dist (Φ y) (Φ (e y))) V (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with y hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; linarith [hy.2]
  have hez : Tendsto e V (𝓝 z) := (tendsto_iff_of_dist d1).1 hV
  refine (tendsto_iff_of_dist d2).2 (key (V.map e) hez ?_)
  show ∀ᶠ y in (V : Filter Sph), e y ∈ c '' unitInterval
  filter_upwards [hoff] with y hy
  obtain ⟨m, hm, -, h⟩ := he y hy
  rw [h]; exact hb m hm

end MoT.S16C5
