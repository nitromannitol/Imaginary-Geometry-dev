import IGBlueprint.Lib.N7_4FinBA
import IGBlueprint.Lib.N7_4FinH
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N8_2FinLip
import IGBlueprint.Lib.N17_2Raw

/-!
# Node 7.4: a small cut and its chart

`cut_map`: the image of a curve up to the visit of `B` depends only on the curve up to the visit of `A`, if
the map sends `A` into `B`. `near_of`: the sizes of the driver, the time and the flanks at the exit of a
ball. `chart_far`: the chart of the cut sends the outside of a larger ball outside the ball. `ae_exit`:
almost every stage leaves a small ball during its lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (cut farSet isClosed_farSet pt_mem_farSet pole_mem_farSet)
open IGBlueprint.Lib.N10_6Fin (Gd ES Tm GSt)
open IGBlueprint.Lib.N10_7Fin (exitS exitS_valid exit_spec)

/-! ### Images of cut curves -/

/-- The first visit of a closed set by a raw curve. -/
theorem raw_first (p : RawCurve) {E : Set Sph} (hE : IsClosed E) :
    ∃ τ : unitInterval, (∀ u < τ, p u ∉ E) ∧ (p τ ∈ E ∨ τ = 1) := by
  by_cases h : ∃ u, p u ∈ E
  · have hc : IsCompact {u | p u ∈ E} := (hE.preimage p.continuous).isCompact
    obtain ⟨τ, hτ, hl⟩ := hc.exists_isLeast h
    exact ⟨τ, fun u hu hm => absurd (hl hm) (not_le.2 hu), .inl hτ⟩
  · exact ⟨1, fun u _ hm => h ⟨u, hm⟩, .inr rfl⟩

/-- A raw curve run beyond its first visit has the same part up to it. -/
theorem raw_through (p : RawCurve) {E : Set Sph} {σ τ : unitInterval} (hστ : σ ≤ τ)
    (h1 : ∀ u < σ, p u ∉ E) (h2 : p σ ∈ E) :
    (Curve.ofRaw (N6_1C.cut.curry (p, τ))).through E = (Curve.ofRaw p).through E := by
  rw [N6_1.through_ofRaw p h1 (.inl h2)]
  obtain ⟨v, hv, hv0⟩ : ∃ v : unitInterval, N6_1C.tmul τ v = σ ∧ ((τ : ℝ) = 0 → v = 0) := by
    rcases eq_or_lt_of_le τ.2.1 with h0 | h0
    · refine ⟨0, Subtype.ext ?_, fun _ => rfl⟩
      show (τ : ℝ) * 0 = σ
      rw [mul_zero]
      exact le_antisymm σ.2.1 (h0 ▸ hστ)
    · refine ⟨⟨(σ : ℝ) / τ, div_nonneg σ.2.1 h0.le, (div_le_one h0).2 hστ⟩, Subtype.ext ?_,
        fun h => absurd h h0.ne'⟩
      show (τ : ℝ) * ((σ : ℝ) / τ) = σ
      field_simp
  have h3 : ∀ u < v, (N6_1C.cut.curry (p, τ)) u ∉ E := by
    intro u hu
    show p (N6_1C.tmul τ u) ∉ E
    rcases eq_or_lt_of_le τ.2.1 with h0 | h0
    · rw [hv0 h0.symm] at hu
      exact absurd hu (not_lt.2 u.2.1)
    · refine h1 _ ?_
      rw [← hv]
      show (τ : ℝ) * u < τ * v
      exact mul_lt_mul_of_pos_left hu h0
  rw [N6_1.through_ofRaw _ h3 (.inl (by show p (N6_1C.tmul τ v) ∈ E; rw [hv]; exact h2))]
  congr 1
  ext u
  show p (N6_1C.tmul τ (N6_1C.tmul v u)) = p (N6_1C.tmul σ u)
  congr 1
  refine Subtype.ext ?_
  show (τ : ℝ) * (v * u) = σ * u
  rw [← hv, ← mul_assoc]
  rfl

/-- **The image of a cut curve, cut again.** -/
theorem cut_map {Y : Curve} {f : SphereMap} (hY : Y.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ q ∈ closure half, q ∈ A → f q ∈ B) :
    ((Y.through A).map f).through B = (Y.map f).through B := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hp : ∀ u, Y.rep u ∈ closure half := fun u => hY (N17_2Chart.rep_mem_trace Y u)
  obtain ⟨τ, h1, h2⟩ := raw_first Y.rep hA
  have e1 : Y.through A = Curve.ofRaw (N6_1C.cut.curry (Y.rep, τ)) := by
    have := N6_1.through_ofRaw Y.rep h1 h2
    rwa [N17_2Chart.ofRaw_rep] at this
  have hp' : ∀ u, N6_1C.cut.curry (Y.rep, τ) u ∈ closure half := fun u => hp (N6_1C.tmul τ u)
  set q := N17_2Chart.comp f Y.rep hf hp with hq
  have e2 : (Y.through A).map f = Curve.ofRaw (N6_1C.cut.curry (q, τ)) := by
    rw [e1, N17_2Chart.map_ofRaw hK hp' hf]
    rfl
  have e3 : Y.map f = Curve.ofRaw q := N17_2Chart.map_eq hK hY hf
  rw [e2, e3]
  rcases h2 with h2 | h2
  · have hqB : q τ ∈ B := h _ (hp τ) h2
    obtain ⟨σ, h3, h4⟩ := raw_first q hB
    have hστ : σ ≤ τ := not_lt.1 fun hlt => h3 τ hlt hqB
    refine raw_through q hστ h3 (h4.elim id fun h5 => ?_)
    have : σ = τ := le_antisymm hστ (h5 ▸ τ.2.2)
    rw [this]
    exact hqB
  · congr 2
    ext u
    show q (N6_1C.tmul τ u) = q u
    congr 1
    refine Subtype.ext ?_
    show (τ : ℝ) * u = u
    rw [h2]
    exact one_mul _

/-- Curves with the same cut have images with the same cut. -/
theorem cut_agree {Y Y' : Curve} {f f' : SphereMap} (hY : Y.trace ⊆ closure half)
    (hY' : Y'.trace ⊆ closure half) (hf : ContinuousOn f (closure half))
    (hff : EqOn f f' (closure half)) {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ q ∈ closure half, q ∈ A → f q ∈ B) (he : Y.through A = Y'.through A) :
    (Y.map f).through B = (Y'.map f').through B := by
  rw [← N17_2Chart.map_congr hY' hff, ← cut_map hY hf hA hB h, he, cut_map hY' hf hA hB h]

/-! ### Sizes at the exit of a ball -/

/-- The sizes of a stage at a time before it leaves a ball. -/
structure Near (R : ℝ) (a : Stage) (T : ℝ≥0) : Prop where
  gst : a ∈ GSt
  rad : 0 < R
  pos : 0 < T
  lt : (T : ℝ≥0∞) < a.life
  drv : ∀ s ≤ T, |a.W s| ≤ 5 * R
  time : √(T : ℝ) ≤ R

theorem near_of {R : ℝ} (hR : 0 < R) {a : Stage} (ha : a ∈ ES (exitS R)) : Near R a (exT R a) := by
  have hg := N10_6Fin.Gd.gst ha.1
  obtain ⟨h1, h2, h3⟩ := exit_spec hR ha
  have h4 := (N10_6Fin.ES_spec (exitS_valid R) ha).1
  refine ⟨hg, hR, h1, h4, fun s hs => N8_3Fin.abs_driver_le hg.1 hg.2.1 hg.2.2 hR h4.le h2 hs, ?_⟩
  have h5 : 2 * ((exT R a : ℝ≥0) : ℝ) ≤ R ^ 2 :=
    N5_4Fin.time_le_of_trace hg.1 hg.2.1 hg.2.2 h4 hR fun t ht => by
      rw [mem_closedBall, dist_zero_right]
      rcases ht.lt_or_eq with h | h
      · exact (h2 t h).le
      · rw [h]; exact h3.le
  refine Real.sqrt_le_iff.2 ⟨hR.le, ?_⟩
  linarith [(exT R a).2]

section Images

open InteractingSLE.MartChar.RealFlow

/-- The images of real points under a small driver. -/
theorem img_near {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ 5 * R) (ht : √T ≤ R) :
    0 ≤ rightImg g 0 T ∧ rightImg g 0 T ≤ 7 * R ∧ ∀ x, 0 ≤ x → x ≤ rightImg g x T := by
  have h1 : ∀ x, 0 ≤ x → x ≤ rightImg g x T := fun x hx => by
    have := rightImg_mono_time hg x le_rfl hT
    rwa [rightImg_zero hg h0 hx] at this
  refine ⟨h1 0 le_rfl, ?_, h1⟩
  have h2 := N8_2Fin.rightImg_near_le (W := fun _ => (0 : ℝ)) (W' := g) continuous_const hg hT
    (by positivity : (0 : ℝ) ≤ 5 * R) (fun s hs => by rw [zero_sub, abs_neg]; exact h s hs) 0 0
  rw [N1_2.rightImg_zero_driver le_rfl hT, sub_self, abs_zero, add_zero] at h2
  have h3 : √((0 : ℝ) ^ 2 + 4 * T) ≤ 2 * R := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := (Real.sqrt_le_left hR.le).1 ht
    nlinarith
  linarith

end Images

namespace Near

variable {R : ℝ} {a : Stage} {T : ℝ≥0}

theorem bd (h : Near R a T) : ∀ s ∈ Icc (0 : ℝ) T, |a.toDrive.realDriver s| ≤ 5 * R := fun _ hs =>
  h.drv _ (Real.toNNReal_le_iff_le_coe.2 hs.2)

theorem right (h : Near R a T) :
    0 ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T ∧
    InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T ≤ 7 * R ∧
    ∀ x, 0 ≤ x → x ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver x T :=
  img_near (N10_6Fin.contRD h.gst) (N10_6Fin.zeroRD h.gst) h.rad T.2
  h.bd h.time

theorem left (h : Near R a T) :
    0 ≤ InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) 0 T ∧
    InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) 0 T ≤ 7 * R ∧
    ∀ x, 0 ≤ x → x ≤ InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) x T :=
  img_near (g := fun s => -a.toDrive.realDriver s)
  (N10_6Fin.contRD h.gst).neg (by rw [N10_6Fin.zeroRD h.gst, neg_zero]) h.rad T.2
  (fun s hs => by rw [abs_neg]; exact h.bd s hs) h.time

/-- The flanks are small. -/
theorem flk_le (h : Near R a T) (d : Side) : |flk d a T| ≤ 12 * R := by
  have h1 := abs_le.1 (h.bd T ⟨T.2, le_rfl⟩)
  cases d
  · obtain ⟨h2, h3, -⟩ := h.left
    show |-InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) 0 T -
      a.toDrive.realDriver T| ≤ _
    rw [abs_le]
    constructor <;> linarith [h.rad]
  · obtain ⟨h2, h3, -⟩ := h.right
    show |InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T -
      a.toDrive.realDriver T| ≤ _
    rw [abs_le]
    constructor <;> linarith [h.rad]

/-- The chart read from a flank. -/
theorem chart_cont (h : Near R a T) (b : ℝ) :
    ContinuousOn (a.zipChart T ∘ aff 1 b) (closure half) :=
  (N4_6PostPhys.zipChart_geom h.gst.1 h.gst.2.1 h.gst.2.2 h.pos h.lt).1.comp
    (N17_2Chart.continuous_aff one_pos b).continuousOn (N17_2Chart.mapsTo_aff one_pos b)

/-- **The outside of a larger ball is sent outside the ball.** -/
theorem chart_far (h : Near R a T) {b : ℝ} (hb : |b| ≤ 12 * R) :
    ∀ q ∈ closure half, q ∈ farSet (200 * R) → (a.zipChart T ∘ aff 1 b) q ∈ farSet R := by
  have hR := h.rad
  obtain ⟨h1, -, h3, -⟩ := N4_6PostPhys.zipChart_geom h.gst.1 h.gst.2.1 h.gst.2.2 h.pos h.lt
  have hpole : a.zipChart T pole = pole := (N10_7Fin.zp_stage h.gst h.pos h.lt).2.2.1
  have key : ∀ z : ℂ, 0 < z.im → 200 * R ≤ ‖z‖ → (a.zipChart T ∘ aff 1 b) (pt z) ∈ farSet R := by
    intro z hz hzR
    have hz' : (1 : ℂ) * z + b ∈ QuantumZipper.H := by
      show 0 < ((1 : ℂ) * z + b).im
      simpa using hz
    show a.zipChart T (aff 1 b (pt z)) ∈ _
    rw [N17_2Chart.aff_pt, Complex.ofReal_one, h3 _ hz', pt_mem_farSet]
    have h4 := N5_4.norm_unzip_sub_le h.gst.2.1 h.gst.2.2 (t := T) h.drv hz'
    have h5 : ‖(b : ℂ)‖ ≤ 12 * R := by rw [Complex.norm_real]; exact hb
    have h6 : ‖z‖ ≤ ‖a.unzip T (1 * z + b)‖ + ‖a.unzip T (1 * z + b) - (1 * z + b)‖ + ‖(b : ℂ)‖ := by
      have e : z = a.unzip T (1 * z + b) - (a.unzip T (1 * z + b) - (1 * z + b)) - b := by ring
      calc ‖z‖ = ‖a.unzip T (1 * z + b) - (a.unzip T (1 * z + b) - (1 * z + b)) - b‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h7 := h.time
    linarith
  intro q hq hqR
  rcases N1_1.mem_cl_cases hq with rfl | ⟨z, hz, rfl⟩
  · show a.zipChart T (aff 1 b pole) ∈ _
    rw [show aff 1 b pole = pole from rfl, hpole]
    exact pole_mem_farSet R
  · have hzR := pt_mem_farSet.1 hqR
    set γ : ℝ → Sph := fun δ => pt (z + δ * Complex.I) with hγ
    have hγc : Continuous γ := OnePoint.continuous_coe.comp (by fun_prop)
    have him : ∀ δ : ℝ, (z + δ * Complex.I).im = z.im + δ := fun δ => by simp
    have hre : ∀ δ : ℝ, (z + δ * Complex.I).re = z.re := fun δ => by simp
    have hγm : MapsTo γ (Ioi 0) half := fun δ hδ =>
      ⟨_, by show 0 < (z + δ * Complex.I).im; rw [him]; exact add_pos_of_nonneg_of_pos hz hδ, rfl⟩
    have h0 : γ 0 = pt z := by simp [hγ]
    have ht : Tendsto γ (𝓝[>] 0) (𝓝[closure half] (pt z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h0 ▸ (hγc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact subset_closure (hγm hδ)
    refine (isClosed_farSet R).mem_of_tendsto ((h.chart_cont b (pt z) hq).tendsto.comp ht) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    refine key _ (by rw [him]; exact add_pos_of_nonneg_of_pos hz hδ') (hzR.trans ?_)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre, him]
    nlinarith [mul_nonneg hz hδ'.le]

end Near

/-! ### Almost every stage leaves a small ball -/

/-- The radii below the marks. -/
theorem exists_small (w : Word) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ w.marks, x ≠ 0 → r ≤ |x| := by
  have hf := (N5_2Fin.finite_marks w).subset (sdiff_subset (s := w.marks) (t := {0}))
  rcases (w.marks \ {0}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx h0 => ?_⟩
    have : x ∈ w.marks \ {0} := ⟨hx, h0⟩
    rw [h] at this
    exact absurd this (notMem_empty x)
  · obtain ⟨y, hy, hm⟩ := exists_min_image _ (fun x : ℝ => |x|) hf h
    exact ⟨|y|, abs_pos.2 hy.2, fun x hx h0 => hm x ⟨hx, h0⟩⟩

variable {k : ℝ} {w : Word}

open InteractingSLE.Theorem14.SB.Vq (IsBadPoint wR wL)

/-- Bad points are beyond a mark. -/
theorem bad_norm (hw : w.ready) {R : ℝ} (hm : ∀ x ∈ w.marks, x ≠ 0 → R < |x|) {z : ℂ}
    (hz : IsBadPoint w.xL w.xR w.ρL w.ρR z) : R < ‖z‖ := by
  by_contra hc
  have hzR : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (not_lt.1 hc)
  have h0 : ¬ IsBadPoint w.xL w.xR w.ρL w.ρR 0 := fun h => by
    have := (bad_side' (s := .right) hw h (by simp)).1
    simp at this
  refine h0 ⟨rfl, ?_⟩
  obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hz
  · refine Or.inl ⟨le_rfl, le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h2⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.zero_re]
    refine ⟨fun h => h.trans h1, fun h => not_lt.1 fun hj => ?_⟩
    have h3 := hm _ (Or.inr (Or.inr ⟨j, rfl⟩)) hj.ne'
    rw [abs_of_pos hj] at h3
    linarith [le_abs_self z.re]
  · refine Or.inr ⟨le_rfl, le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h2⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.zero_re]
    refine ⟨fun h => h1.trans h, fun h => not_lt.1 fun hj => ?_⟩
    have h3 := hm _ (Or.inr (Or.inl ⟨j, rfl⟩)) hj.ne
    rw [abs_of_neg hj] at h3
    linarith [neg_abs_le z.re]

/-- **Almost every stage leaves a ball below the marks during its lifetime.** -/
theorem ae_leaves (hk : ordinary k) (hw : w.ready) {R : ℝ} (hm : ∀ x ∈ w.marks, x ≠ 0 → R < |x|) :
    ∀ᵐ a ∂stageLaw k w, a ∈ ES (exitS R) := by
  have h1 := N8_3Fin.ae_finish hk hw
  have h2 : ∀ᵐ a ∂stageLaw k w, a.path.finish ≠ pole → ∃ z, a.path.finish = pt z ∧
      IsBadPoint w.xL w.xR w.ρL w.ρR z := by
    exact ae_of_ae_map (f := Stage.path) (PathMeasurable.aemeasurable_path hk.1 hw.1) h1
  filter_upwards [N10_6Fin.ae_Gd hk.1 hw.1, N6_2Assembly.ae_life_pos hk hw, h2] with a ha hl h3
  have hg := (N10_6Fin.Gd.gst ha).1
  set O : Set Sph := (pt '' closedBall (0 : ℂ) R)ᶜ with hO
  have hOo : IsOpen O :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hfin : a.path.finish ∈ O := by
    by_cases h : a.path.finish = pole
    · rw [h]
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · obtain ⟨z, hz, hb⟩ := h3 h
      rw [hz]
      rintro ⟨y, hy, e⟩
      rw [OnePoint.coe_injective e, mem_closedBall, dist_zero_right] at hy
      exact absurd (bad_norm hw hm hb) (not_lt.2 hy)
  obtain ⟨t, ht, htO⟩ := N10_7Fin.near_end hg hl hOo hfin
  refine (N10_6Fin.of_hit (exitS_valid R) ha ht ?_).1
  refine Set.not_disjoint_iff.2 ⟨pt (a.η t), (N10_7Fin.mem_seg hg).2 ⟨t, le_rfl, rfl⟩, ?_⟩
  refine pt_mem_farSet.2 (not_lt.1 fun h => htO ⟨_, ?_, rfl⟩)
  rw [mem_closedBall, dist_zero_right]
  exact h.le

end IGBlueprint.Lib.N7_4Fin
