import IGBlueprint.Lib.N53_1FinHDefs
import IGBlueprint.Lib.N46_2FinMeaF
import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N29_5FinPack

/-!
# Node 53.1: the set of paths and curves with `Between` is measurable up to null sets

The complement of `Between a b P`, `P` the points of a curve `Y` in the logarithmic plane, is a union of projections of Borel sets of the triples `(a, b, Y)` and of a
point, a time or two times and a half disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart fill_at all_open)
open IGBlueprint.Lib.N5_3Fin (clampPt continuous_clampPt clampPt_eq)
open IGBlueprint.Lib.N29_12Fin (Pt)
open IGBlueprint.Lib.N46_2Fin (rayOf kap kap_cont boxOf slit_pole slit_val pt_mem_closure pt_val raw_injective ofRaw_simple measurable_box measurable_start)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Two paths and a curve. -/
abbrev Trp : Type := Pt × Pt × Curve

/-- The points of the curve in the logarithmic plane. -/
def pts (Y : Curve) : Set ℂ := {z | packed z ∈ Y.trace}

theorem packed_cont : Continuous packed := OnePoint.continuous_coe.comp continuous_pk

theorem pts_closed (Y : Curve) : IsClosed (pts Y) := (N9_8.isClosed_trace Y).preimage packed_cont

theorem meas_pts {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ} {Y : Ω → Curve} (hf : Measurable f) (hY : Measurable Y) : MeasurableSet {ω | f ω ∈ pts (Y ω)} :=
  ((packed_cont.measurable.comp hf).prodMk hY) N27_4Fin.measurableSet_mem_trace

/-- A point is off a path. -/
theorem meas_out {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ} {a : Ω → Pt} (hf : Measurable f) (ha : Measurable a) : MeasurableSet {ω | f ω ∉ armPts (rayOf (a ω))} := by
  have : LocallyCompactSpace (Ici (0:ℝ)) := isClosed_Ici.locallyCompactSpace
  have h1 : MeasurableSet {z : ℂ × Pt | ∀ t : Ici (0:ℝ), z.1 ≠ z.2 t} := all_open (isOpen_ne_fun (continuous_fst.comp continuous_fst)
    ((continuous_snd.comp continuous_fst).eval (continuous_subtype_val.comp continuous_snd)))
  convert (hf.prodMk ha) h1 using 1
  ext ω
  exact ⟨fun h t e => h ⟨t, t.2, e.symm⟩, fun h ⟨t, ht, e⟩ => h ⟨t, ht⟩ e.symm⟩

/-! ### The arcs -/

def rwa' (a : Pt) (t₁ t₂ : ℝ) : RawCurve := ⟨fun v => pt (a (t₁ + (t₂ - t₁) * v)), OnePoint.continuous_coe.comp (a.continuous.comp (by fun_prop))⟩

theorem rwa_arc (a : Pt) (t₁ t₂ : ℝ) : N28_2Fin.arc (rayOf a).u t₁ t₂ = Curve.ofRaw (rwa' a t₁ t₂) := N17_2Chart.ofFun_eq fun _ => rfl

theorem rwa_cont : Continuous fun q : Pt × ℝ × ℝ => rwa' q.1 q.2.1 q.2.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun z : (Pt × ℝ × ℝ) × unitInterval => pt (z.1.1 (z.1.2.1 + (z.1.2.2 - z.1.2.1) * z.2))
  refine OnePoint.continuous_coe.comp ?_
  fun_prop

theorem rwa_inj {a : Pt} {t₁ t₂ : ℝ} (h : t₁ < t₂) : Function.Injective (rwa' a t₁ t₂) ↔ InjOn (rayOf a).u (Icc t₁ t₂) := by
  have hd : 0 < t₂ - t₁ := sub_pos.2 h
  constructor
  · intro hi x hx y hy e
    have hm : ∀ {x}, x ∈ Icc t₁ t₂ → (x - t₁) / (t₂ - t₁) ∈ unitInterval ∧ t₁ + (t₂ - t₁) * ((x - t₁) / (t₂ - t₁)) = x := fun {x} hx =>
      ⟨⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩, by field_simp; ring⟩
    have h1 := @hi ⟨_, (hm hx).1⟩ ⟨_, (hm hy).1⟩ (by
      show pt (a _) = pt (a _)
      rw [(hm hx).2, (hm hy).2]; exact congrArg pt e)
    rw [← (hm hx).2, ← (hm hy).2]
    have h2 : (x - t₁) / (t₂ - t₁) = (y - t₁) / (t₂ - t₁) := congrArg Subtype.val h1
    rw [h2]
  · intro hi x y e
    have hm : ∀ x : unitInterval, t₁ + (t₂ - t₁) * x ∈ Icc t₁ t₂ := fun x => ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    have h1 := hi (hm x) (hm y) (OnePoint.coe_injective e)
    exact Subtype.ext (mul_left_cancel₀ hd.ne' (add_left_cancel h1))

theorem rwa_off (a : Pt) (t₁ t₂ : ℝ) : pole ∉ (Curve.ofRaw (rwa' a t₁ t₂)).trace := by
  rw [← rwa_arc, N28_2Fin.arc, N5_2.trace_ofFun (f := fun v : ℝ => pt ((rayOf a).u (t₁ + (t₂ - t₁) * v)))
    (OnePoint.continuous_coe.comp (a.continuous.comp (by fun_prop))).continuousOn]
  rintro ⟨v, -, h⟩; exact OnePoint.coe_ne_infty _ h

/-! ### The half disks -/

/-- The point of the Borel chart over the point `w` of the half disk of radius `r` at `x`. -/
def obs (F : BankMap) (x r : ℝ) (w : ℂ) : Sph := F (clampPt ((r : ℂ) * w + x))

theorem obs_cont : Continuous fun q : BankMap × ℝ × ℝ × ℂ => obs q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  continuous_fst.eval (continuous_clampPt.comp (by fun_prop))

/-- The value of the slit chart. -/
def vl (F : BankMap) (s : ℂ) (x r : ℝ) (w : ℂ) : ℂ := s + kap (obs F x r w)

theorem obs_slit {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {x r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ halfDisk 1) :
    (c.slitChart (pt ((r : ℂ) * w + x)) ≠ pole ↔ obs (boxOf c) x r w ≠ pt 0) ∧
      (obs (boxOf c) x r w ≠ pt 0 → c.slitChart (pt ((r : ℂ) * w + x)) = pt (vl (boxOf c) (value c.start) x r w)) := by
  have h0 : 0 < w.im := hw.1
  have h : 0 ≤ ((r : ℂ) * w + x).im := by simp; positivity
  have e : obs (boxOf c) x r w = fillChart (boxOf c) (pt ((r : ℂ) * w + x)) := by
    rw [obs, fill_at _ (pt_mem_closure h)]
    congr 1
    exact Subtype.ext (clampPt_eq h)
  have h1 := slit_pole hs hp (pt_mem_closure h)
  rw [← e] at h1
  refine ⟨not_congr h1, fun h2 => ?_⟩
  have h3 := slit_val hs hp (pt_mem_closure h) fun h' => h2 (h1.1 h')
  rw [← e] at h3
  rw [vl, ← h3, pt_val fun h' => h2 (h1.1 h')]

theorem disk_scale {c : Curve} {x r : ℝ} (hr : 0 < r) (A : Set Sph) : bankDisk c x r ⊆ A ↔ ∀ w ∈ halfDisk 1, c.slitChart (pt ((r : ℂ) * w + x)) ∈ A := by
  constructor
  · intro h w hw
    refine h ⟨(r : ℂ) * w, ⟨?_, ?_⟩, rfl⟩
    · show 0 < ((r : ℂ) * w).im
      have : 0 < w.im := hw.1
      simp; positivity
    · have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; nlinarith
  · rintro h _ ⟨z, hz, rfl⟩
    have h1 := h (((r⁻¹ : ℝ) : ℂ) * z) ⟨by
      show 0 < (((r⁻¹ : ℝ) : ℂ) * z).im
      have : 0 < z.im := hz.1
      rw [Complex.im_ofReal_mul]; positivity, by
      have h1 : ‖z‖ < r := mem_ball_zero_iff.1 hz.2
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one]; exact h1⟩
    have e : (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * z) = z := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
    rwa [e] at h1

/-- The half disk of radius one. -/
abbrev D1 : Type := {w : ℂ // w ∈ halfDisk 1}

theorem d1_open : IsOpen (halfDisk 1) := N29_7Fin.H_open.inter isOpen_ball

instance : Nonempty D1 := ⟨⟨(1 / 2 : ℝ) * Complex.I, by show 0 < (((1 / 2 : ℝ) : ℂ) * Complex.I).im; simp, by rw [mem_ball_zero_iff]; simp; norm_num⟩⟩

/-- The half disk is off the two paths. -/
def Ofb (F : BankMap) (s : ℂ) (x r : ℝ) (a b : Pt) : Prop := ∀ y : D1 × Ici (0:ℝ), obs F x r y.1 ≠ pt 0 ∧ vl F s x r y.1 ≠ a y.2 ∧ vl F s x r y.1 ≠ b y.2

theorem vl_cont {F : BankMap} {s : ℂ} {x r : ℝ} {w : ℂ} (h : obs F x r w ≠ pt 0) :
    ContinuousAt (fun q : (BankMap × ℝ × ℝ × ℂ) × ℂ => vl q.1.1 q.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2) ((F, x, r, w), s) := by
  refine continuousAt_snd.add (ContinuousAt.comp (g := kap) (kap_cont h) (obs_cont.comp continuous_fst).continuousAt)

theorem meas_ofb : MeasurableSet {q : (BankMap × ℂ × ℝ × ℝ) × Pt × Pt | Ofb q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2} := by
  have : LocallyCompactSpace D1 := d1_open.locallyCompactSpace
  have : LocallyCompactSpace (Ici (0:ℝ)) := isClosed_Ici.locallyCompactSpace
  refine all_open (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  obtain ⟨⟨⟨F, s, x, r⟩, a, b⟩, w, t⟩ := z
  have hz : obs F x r w ≠ pt 0 ∧ vl F s x r w ≠ a t ∧ vl F s x r w ≠ b t := hz
  have m1 : Continuous fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => ((z.1.1.1, z.1.1.2.2.1, z.1.1.2.2.2, (z.2.1 : ℂ)), z.1.1.2.1) := by fun_prop
  have h1 : Continuous fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => obs z.1.1.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1 := obs_cont.comp (continuous_fst.comp m1)
  have h2 : ContinuousAt (fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => vl z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1) (((F, s, x, r), a, b), w, t) :=
    ContinuousAt.comp (g := fun q : (BankMap × ℝ × ℝ × ℂ) × ℂ => vl q.1.1 q.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2)
      (f := fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => ((z.1.1.1, z.1.1.2.2.1, z.1.1.2.2.2, (z.2.1 : ℂ)), z.1.1.2.1)) (vl_cont hz.1) m1.continuousAt
  have h3 : Continuous fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => z.1.2.1 z.2.2 :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).eval (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have h4 : Continuous fun z : ((BankMap × ℂ × ℝ × ℝ) × Pt × Pt) × D1 × Ici (0:ℝ) => z.1.2.2 z.2.2 :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).eval (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  exact (h1.continuousAt.eventually_ne hz.1).and (((h2.prodMk h3.continuousAt).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hz.2.1)).and
    ((h2.prodMk h4.continuousAt).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hz.2.2)))

/-- The half disk consists of points of the curve. -/
def Inp' (F : BankMap) (s : ℂ) (x r : ℝ) (Y : Curve) : Prop := ∀ i : ℕ, vl F s x r (TopologicalSpace.denseSeq D1 i) ∈ pts Y

theorem ofb_iff {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {x r : ℝ} (hr : 0 < r) {a b : Pt} :
    bankDisk c x r ⊆ pt '' (armPts (rayOf a) ∪ armPts (rayOf b))ᶜ ↔ Ofb (boxOf c) (value c.start) x r a b := by
  rw [disk_scale hr]
  constructor
  · rintro h ⟨⟨w, hw⟩, t, ht⟩
    obtain ⟨h1, h2⟩ := obs_slit hs hp (x := x) hr hw
    obtain ⟨z, hz, e⟩ := h w hw
    have h3 := h1.1 (by rw [← e]; exact OnePoint.coe_ne_infty _)
    have h4 : z = vl (boxOf c) (value c.start) x r w := OnePoint.coe_injective (e.trans (h2 h3))
    exact ⟨h3, fun h => hz (.inl ⟨t, ht, (h4.trans h).symm⟩), fun h => hz (.inr ⟨t, ht, (h4.trans h).symm⟩)⟩
  · intro h w hw
    have h3 := (h ⟨⟨w, hw⟩, 0, self_mem_Ici⟩).1
    rw [(obs_slit hs hp hr hw).2 h3]
    refine ⟨_, ?_, rfl⟩
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    exacts [(h ⟨⟨w, hw⟩, t, ht⟩).2.1 e.symm, (h ⟨⟨w, hw⟩, t, ht⟩).2.2 e.symm]

theorem inp_iff {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {x r : ℝ} (hr : 0 < r) {a b : Pt} (hO : Ofb (boxOf c) (value c.start) x r a b) {Y : Curve} :
    bankDisk c x r ⊆ pt '' pts Y ↔ Inp' (boxOf c) (value c.start) x r Y := by
  have hne : ∀ w ∈ halfDisk 1, obs (boxOf c) x r w ≠ pt 0 := fun w hw => (hO ⟨⟨w, hw⟩, 0, self_mem_Ici⟩).1
  rw [disk_scale hr]
  constructor
  · intro h i
    set w := TopologicalSpace.denseSeq D1 i
    obtain ⟨z, hz, e⟩ := h w w.2
    rw [(obs_slit hs hp hr w.2).2 (hne w w.2)] at e
    rw [← OnePoint.coe_injective e]; exact hz
  · intro h w hw
    rw [(obs_slit hs hp hr hw).2 (hne w hw)]
    refine ⟨_, ?_, rfl⟩
    have h1 : Continuous fun w : D1 => vl (boxOf c) (value c.start) x r w := continuous_iff_continuousAt.2 fun w =>
      ContinuousAt.comp (g := fun q : (BankMap × ℝ × ℝ × ℂ) × ℂ => vl q.1.1 q.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2) (f := fun w : D1 => ((boxOf c, x, r, (w : ℂ)), value c.start))
        (vl_cont (hne w w.2)) (by fun_prop)
    have h2 := (TopologicalSpace.denseRange_denseSeq D1).induction_on (p := fun w : D1 => vl (boxOf c) (value c.start) x r w ∈ pts Y) ⟨w, hw⟩ ((pts_closed Y).preimage h1) h
    exact h2

end IGBlueprint.Lib.N53_1Fin
