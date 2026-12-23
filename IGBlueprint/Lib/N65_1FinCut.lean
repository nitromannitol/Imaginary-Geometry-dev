import IGBlueprint.Lib.N65_1FinNer
import IGBlueprint.Lib.N63_6FinLnd
import IGBlueprint.Lib.N63_6FinAft
import Mathlib.Topology.Order.IntermediateValue

/-!
# Node 65.1: the chart at a time seen from an earlier time

`off_trace`: near a point over the trace at an earlier time the inverse map misses the whole trace. `Over a t₁ I`: on the interval `I` the inverse map
at `t₁` is injective with values in the trace until `t₁`. `cut_chart`: in the coordinates of a time `t'` shortly before `T` a small half-disk around a point
`p` over `a.η t'` is mapped into the domain of the later line, the point `p` to the root, and the points on one side of `p` to the ray of the side `σ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg drv_cont drv_zero zip_eq zip_plate trace_eta)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later later_rst later_reg)
open IGBlueprint.Lib.N63_6Fin (Sym)
open IGBlueprint.Lib.N4_6Gen (Gen)
open IGBlueprint.Lib.N62_4 (futureStage)
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {w v : Word} {a : Stage} {σ : Side}

theorem le_top' (hl : a.life = ⊤) (t : ℝ≥0) : (t : ℝ≥0∞) ≤ a.life := by rw [hl]; exact le_top
theorem lt_top' (hl : a.life = ⊤) (t : ℝ≥0) : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top

theorem zip_not (h : Reg w a) {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) {s : ℝ≥0} (hs : s ≤ t) :
    zipMap a t z ≠ a.η s := by
  intro he
  have h1 := (h.geo h0 ht).up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [← N27_4Fin.pt_zip (h.geo h0 ht) (up_bar hz), he] at h1
  exact h1.2 ((trace_eta h h0).2 ⟨s, ⟨zero_le, hs⟩, rfl⟩)

/-- **Near a point over the trace the inverse map misses the whole trace.** -/
theorem off_trace (h : Reg w a) (hl : a.life = ⊤) {T t₁ : ℝ≥0} (hT : T < t₁) {p : ℂ} (hp : p ∈ Hbar) (he : zipMap a t₁ p = a.η T) :
    ∃ r > 0, ∀ z ∈ QuantumZipper.H, ‖z - p‖ < r → ∀ s, zipMap a t₁ z ≠ a.η s := by
  have h0 : 0 < t₁ := pos_of_gt hT
  have hall := le_top' hl
  -- the later part of the trace is closed
  have hcl : IsClosed (a.η '' Ici t₁) := by
    refine ((Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap h.cont (fun s t hst => h.inj (hall s) (hall t) hst) ?_).isClosedMap) _ isClosed_Ici
    refine (IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩))
    rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact N2_8Transfer.tendsto_norm_of_pole (h.gen.2.2.2 hl)
  have hn : a.η T ∉ a.η '' Ici t₁ := by
    rintro ⟨s, hs, h1⟩
    have h2 := h.inj (hall s) (hall T) h1
    exact absurd (h2 ▸ hs : t₁ ≤ T) (not_le.2 hT)
  have h1 := ((zip_plate h h0 (hall t₁)).cont p hp).preimage_mem_nhdsWithin (hcl.isOpen_compl.mem_nhds (by rw [he]; exact hn))
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨r, hr, fun z hz hzr s hs => ?_⟩
  rcases le_total s t₁ with h3 | h3
  · exact zip_not h h0 (hall t₁) hz h3 hs
  · exact h2 ⟨by rw [mem_ball, dist_eq_norm]; exact hzr, up_bar hz⟩ ⟨s, h3, hs.symm⟩

/-- The real points of `I` lie over the trace until `t₁`, and the inverse map is injective on `I`. -/
structure Over (a : Stage) (t₁ : ℝ≥0) (I : Set ℝ) : Prop where
  inj : InjOn (fun x : ℝ => zipMap a t₁ x) I
  into : ∀ x ∈ I, zipMap a t₁ x ∈ a.η '' Icc 0 t₁

/-- On the interval the times over the points are monotone: next to `p` there are points over earlier times. -/
theorem over_earlier (h : Reg w a) (hl : a.life = ⊤) {T t₁ t' : ℝ≥0} (hT : T ≤ t₁) (ht' : t' < T) {p₀ p ε : ℝ} (hO : Over a t₁ (Ioo (p₀-ε) (p₀+ε)))
    (hp : p ∈ Ioo (p₀-ε) (p₀+ε)) (he₀ : zipMap a t₁ p₀ = a.η T) (he : zipMap a t₁ p = a.η t') {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Ioo (p₀-ε) (p₀+ε), |y - p| < δ ∧ ∃ s < t', zipMap a t₁ y = a.η s := by
  have h0 : 0 < t₁ := (pos_of_gt ht').trans_le hT
  have hall := le_top' hl
  have hp₀ : p₀ ∈ Ioo (p₀-ε) (p₀+ε) := by constructor <;> linarith [hp.1, hp.2]
  choose! τ hτ hτe using hO.into
  have hinj : InjOn a.η (Icc 0 t₁) := h.inj.mono fun s _ => hall s
  have hτi : InjOn τ (Ioo (p₀-ε) (p₀+ε)) := fun x hx y hy hxy => hO.inj hx hy (by
    show zipMap a t₁ x = zipMap a t₁ y
    rw [← hτe x hx, ← hτe y hy, hxy])
  have hf : ContinuousOn (fun x : ℝ => zipMap a t₁ x) (Ioo (p₀-ε) (p₀+ε)) :=
    (zip_plate h h0 (hall t₁)).cont.comp Complex.continuous_ofReal.continuousOn fun x _ => N59_1Fin.real_mem x
  have hτc : ContinuousOn τ (Ioo (p₀-ε) (p₀+ε)) := by
    have hemb : Topology.IsClosedEmbedding (fun s : Icc (0:ℝ≥0) t₁ => a.η s) :=
      Continuous.isClosedEmbedding (h.cont.comp continuous_subtype_val) fun s t hst => Subtype.ext (hinj s.2 t.2 hst)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : Ioo (p₀-ε) (p₀+ε) => (⟨τ x, hτ x x.2⟩ : Icc (0:ℝ≥0) t₁) := by
      refine hemb.isInducing.continuous_iff.2 ?_
      refine (continuousOn_iff_continuous_domRestrict.1 hf).congr fun x => ?_
      exact (hτe x x.2).symm
    exact continuous_subtype_val.comp h1
  have eT : τ p₀ = T := hinj (hτ _ hp₀) ⟨zero_le, hT⟩ ((hτe _ hp₀).trans he₀)
  have et : τ p = t' := hinj (hτ _ hp) ⟨zero_le, ht'.le.trans hT⟩ ((hτe _ hp).trans he)
  have key : ∃ y ∈ Ioo (p₀-ε) (p₀+ε), |y - p| < δ ∧ τ y < τ p := by
    have hε : p₀ - ε < p₀ + ε := hp₀.1.trans hp₀.2
    rcases hτc.strictMonoOn_of_injOn_Ioo hε hτi with hm | hm
    · obtain ⟨y, h1, h2⟩ := exists_between (max_lt hp.1 (show p - δ < p by linarith))
      have hy : y ∈ Ioo (p₀-ε) (p₀+ε) := ⟨(le_max_left _ _).trans_lt h1, h2.trans hp.2⟩
      refine ⟨y, hy, ?_, hm hy hp h2⟩
      have := (le_max_right (p₀-ε) (p-δ)).trans_lt h1
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨y, h1, h2⟩ := exists_between (lt_min hp.2 (show p < p + δ by linarith))
      have hy : y ∈ Ioo (p₀-ε) (p₀+ε) := ⟨hp.1.trans h1, h2.trans_le (min_le_left _ _)⟩
      refine ⟨y, hy, ?_, hm hp hy h1⟩
      have := h2.trans_le (min_le_right (p₀+ε) (p+δ))
      rw [abs_lt]; constructor <;> linarith
  obtain ⟨y, h1, h2, h3⟩ := key
  exact ⟨y, h1, h2, τ y, et ▸ h3, (hτe y h1).symm⟩

/-- The later stage at a time of the carrier. -/
theorem later_facts (h : Reg w a) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) (hG : futureStage a t ∈ Gen) (ho : (a.reword w t).ordered) :
    Rst a (later a w t) t ∧ Reg (a.reword w t) (later a w t) ∧ (later a w t).life = ⊤ := by
  have R := later_rst h hG ht (lt_top' hl t)
  refine ⟨R, later_reg h hG ht (lt_top' hl t) ho fun s _ s' _ hst => ?_, by rw [R.life, hl]; exact ENNReal.top_sub_coe⟩
  have h3 : (later a w t).η s = (later a w t).η s' := hst
  have h2 : a.η (t+s) = a.η (t+s') := by rw [← N59_1Fin.later_tip R, ← N59_1Fin.later_tip R, h3]
  exact add_left_cancel (h.inj (le_top' hl _) (le_top' hl _) h2)

/-- What the chart of the pocket needs about a chart of a half-disk (`pocket_follow`). -/
structure CutChart (σ : Side) (c : Curve) (M : ℂ → ℂ) (μ : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ M (halfDisk 1)
  inj : InjOn M (halfDisk 1)
  cont : ContinuousOn M (ball 0 1 ∩ Hbar)
  off : ∀ z ∈ halfDisk 1, M z ∈ H ∧ pt (M z) ∉ c.trace
  real : ∀ u ∈ Ioo (-1:ℝ) 1, pt (M u) ∈ c.trace ∨ ∃ y ∈ σ.ray, M u = (y:ℝ)
  beyond : ∃ u ∈ Ioo (-1:ℝ) 1, ∃ y ∈ σ.ray, M u = (y:ℝ)
  zero : M 0 = 0
  lift : Lift (halfDisk 1) M μ

/-- The chart of a half-disk around `p` in the coordinates of the time `t'`. -/
def cutM (a : Stage) (w : Word) (t' t₁ : ℝ≥0) (p : ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ := zipMap (later a w t') (t₁ - t') (p + E z)
def cutA (a : Stage) (w : Word) (t' t₁ : ℝ≥0) (p : ℝ) (E θE : ℂ → ℂ) (z : ℂ) : ℝ := zipArg (later a w t') (t₁ - t') (p + E z) + (θE z).im

theorem cutM_comp (h : Reg w a) (hl : a.life = ⊤) {t₁ t' : ℝ≥0} (ht0 : 0 < t') (ht : t' < t₁) (hG : futureStage a t' ∈ Gen) (ho : (a.reword w t').ordered)
    {p : ℝ} {E : ℂ → ℂ} {z : ℂ} (hz : (p:ℂ) + E z ∈ Hbar) : zipMap a t' (cutM a w t' t₁ p E z) = zipMap a t₁ (p + E z) := by
  obtain ⟨R, hb, hbl⟩ := later_facts h hl ht0 hG ho
  have h1 := N59_1Fin.zip_comp h R hb (tsub_pos_of_lt ht) (le_top' hbl _) _ hz
  rw [add_tsub_cancel_of_le ht.le] at h1
  exact h1.symm

theorem sym_bar {E θE : ℂ → ℂ} (S : Sym E θE) (p : ℝ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h0 : z ∈ Hbar) : (p:ℂ) + E z ∈ Hbar := by
  show (0:ℝ) ≤ ((p:ℂ) + E z).im
  rw [add_im, ofReal_im, zero_add]; exact S.up hz h0

theorem sym_up {E θE : ℂ → ℂ} (S : Sym E θE) (p : ℝ) {z : ℂ} (hz : z ∈ halfDisk 1) : (p:ℂ) + E z ∈ QuantumZipper.H := by
  show (0:ℝ) < ((p:ℂ) + E z).im
  rw [add_im, ofReal_im, zero_add]; exact S.maps hz

theorem sym_real {E θE : ℂ → ℂ} (S : Sym E θE) (p : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : (p:ℂ) + E u = ((p + (E u).re : ℝ) : ℂ) := by
  rw [S.real hu]; push_cast; simp

/-- **The chart at `t₁` in the coordinates of an earlier time.** -/
theorem cut_chart (h : Reg w a) (hl : a.life = ⊤) {T t₁ t' : ℝ≥0} (hT : T < t₁) (ht0 : 0 < t') (ht : t' < T) (hG : futureStage a t' ∈ Gen)
    (ho : (a.reword w t').ordered) {p₀ p r : ℝ} (hO : Over a t₁ (Ioo (p₀-r) (p₀+r))) (he₀ : zipMap a t₁ p₀ = a.η T)
    (hoff : ∀ z ∈ QuantumZipper.H, ‖z - p₀‖ < r → ∀ s, zipMap a t₁ z ≠ a.η s) (hσ : ∀ x : ℝ, |x - p₀| < r → x ∈ σ.ray)
    (he : zipMap a t₁ p = a.η t') {E θE : ℂ → ℂ} (S : Sym E θE) (hE : ∀ z ∈ ball (0:ℂ) 1, ‖(p:ℂ) + E z - p₀‖ < r) :
    CutChart σ (later a w t').path (cutM a w t' t₁ p E) (cutA a w t' t₁ p E θE) := by
  obtain ⟨R, hb, hbl⟩ := later_facts h hl ht0 hG ho
  have htt := ht.trans hT
  have hu : 0 < t₁ - t' := tsub_pos_of_lt htt
  have hP := zip_plate hb hu (le_top' hbl _)
  have hP' := zip_plate h ht0 (le_top' hl t')
  have hcomp : ∀ {z}, (p:ℂ) + E z ∈ Hbar → zipMap a t' (cutM a w t' t₁ p E z) = zipMap a t₁ (p + E z) := fun hz => cutM_comp h hl ht0 htt hG ho hz
  have hmaps : MapsTo (fun z => (p:ℂ) + E z) (halfDisk 1) QuantumZipper.H := fun z hz => sym_up S p hz
  have hgeo := hb.geo hu (le_top' hbl _)
  have hreal : ∀ u ∈ Ioo (-1:ℝ) 1, (∃ s, cutM a w t' t₁ p E u = (later a w t').η s) ∨ ∃ y ∈ σ.ray, cutM a w t' t₁ p E u = (y:ℝ) := fun u hu' => by
    have h1 := sym_real S p hu'
    have hx : p + (E u).re ∈ σ.ray := hσ _ (by
      have := hE u (N63_6Fin.real_ball hu')
      rw [h1, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this; exact this)
    have h2 : pt (cutM a w t' t₁ p E u) = (later a w t').zipChart (t₁ - t') (realPt (p + (E u).re)) := by
      show pt (zipMap _ _ (p + E u)) = _
      rw [h1]; exact N27_4Fin.pt_zip hgeo (N59_1Fin.real_mem _)
    rcases hgeo.bd σ _ hx with h3 | ⟨y, hy, h3⟩
    · rw [← h2] at h3
      obtain ⟨s, -, h4⟩ := (trace_eta hb hu).1 h3
      exact Or.inl ⟨s, h4.symm⟩
    · rw [← h2] at h3; exact Or.inr ⟨y, hy, OnePoint.coe_injective h3⟩
  refine ⟨?_, ?_, ?_, fun z hz => ?_, fun u hu' => ?_, ?_, ?_, ?_⟩
  · exact hP.hol.comp ((differentiableOn_const _).add (S.hol.mono inter_subset_right)) hmaps
  · exact fun z hz y hy hzy => S.inj hz.2 hy.2 (add_left_cancel (hP.inj (hmaps hz) (hmaps hy) hzy))
  · exact hP.cont.comp (continuousOn_const.add (S.hol.continuousOn.mono inter_subset_left)) fun z hz => sym_bar S p hz.1 hz.2
  · have h1 : cutM a w t' t₁ p E z ∈ H := hP.up (hmaps hz)
    refine ⟨h1, fun h2 => ?_⟩
    obtain ⟨s, h3⟩ := (N63_6Fin.path_time hb hbl).1 h2
    refine hoff _ (hmaps hz) (hE z hz.2) (t' + s) ?_
    rw [← hcomp (up_bar (hmaps hz)), ← h3, N59_1Fin.later_tip R]
  · rcases hreal u hu' with ⟨s, h1⟩ | h1
    · exact Or.inl ((N63_6Fin.path_time hb hbl).2 ⟨s, h1.symm⟩)
    · exact Or.inr h1
  · -- the points over earlier times
    have hE0 : ‖(p:ℂ) - p₀‖ < r := by simpa [S.zero] using hE 0 (mem_ball_self one_pos)
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at hE0
    have hcE : ContinuousOn (fun u : ℝ => p + (E u).re) (Ioo (-1) 1) := fun u hu' =>
      (continuousAt_const.add (Complex.continuous_re.continuousAt.comp ((S.deriv_at (N63_6Fin.real_ball hu')).continuousAt.comp
        Complex.continuous_ofReal.continuousAt))).continuousWithinAt
    have hhalf : (-(1/2):ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
    have m1 := S.mono hhalf.1 hhalf.2.2 (by norm_num : (-(1/2):ℝ) < 0)
    have m2 := S.mono hhalf.2.2 hhalf.2.1 (by norm_num : (0:ℝ) < 1/2)
    simp only [S.zero_re] at m1 m2
    obtain ⟨y, hy, hyp, s, hs, hys⟩ := over_earlier h hl hT.le ht hO (by constructor <;> linarith [hE0.1, hE0.2]) he₀ he
      (δ := min (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re) (lt_min (by linarith) m2)
    have hy1 := abs_lt.1 hyp
    have k1 := min_le_left (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re
    have k2 := min_le_right (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re
    obtain ⟨u, hu1, hu2⟩ := isPreconnected_Ioo.intermediate_value hhalf.1 hhalf.2.1 hcE
      (show y ∈ Icc (p + (E ((-(1/2):ℝ):ℂ)).re) (p + (E ((1/2:ℝ):ℂ)).re) from ⟨by linarith [hy1.1], by linarith [hy1.2]⟩)
    refine ⟨u, hu1, ?_⟩
    rcases hreal u hu1 with ⟨s', h1⟩ | h1
    · exfalso
      have h2 := hcomp (z := u) (by rw [sym_real S p hu1]; exact N59_1Fin.real_mem _)
      rw [h1, N59_1Fin.later_tip R, sym_real S p hu1, show p + (E u).re = y from hu2, hys] at h2
      have h3 := h.inj (le_top' hl _) (le_top' hl _) h2
      exact absurd (h3 ▸ hs) (not_lt.2 le_self_add)
    · exact h1
  · have h0 : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
    have h1 := sym_bar S p (mem_ball_self one_pos) h0
    refine N63_6Fin.tip_only h hl ht0 (hP.maps h1) ?_
    have h2 := hcomp h1
    rw [S.zero, add_zero, he] at h2
    exact h2
  · refine ⟨(hP.lift.1.comp (continuousOn_const.add (S.hol.continuousOn.mono inter_subset_right)) hmaps).add S.lift.1, fun z hz => ?_⟩
    have d1 := (hP.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hmaps hz))).hasDerivAt
    have d2 := (S.hol.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt.const_add (p:ℂ)
    have h1 : deriv (cutM a w t' t₁ p E) z = deriv (zipMap (later a w t') (t₁ - t')) (p + E z) * deriv E z := (d1.comp z d2).deriv
    rw [h1]
    exact N4_5X.argOf_mul (hP.lift.2 _ (hmaps hz)) (S.lift.2 z hz)

end IGBlueprint.Lib.N65_1Fin
