import IGBlueprint.Lenses
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N17_2Chart

/-! Node 34.3: lens incidence is unchanged by a whole-turn translation of the log plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-! ### The compressed coordinates -/

lemma squeeze_lt (x : ℝ) : squeeze x < 1 := by
  unfold squeeze
  rw [div_lt_one Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two x]

lemma neg_lt_squeeze (x : ℝ) : -1 < squeeze x := by
  unfold squeeze
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.neg_pi_div_two_lt_arctan x]

lemma abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := abs_lt.2 ⟨neg_lt_squeeze x, squeeze_lt x⟩

lemma squeeze_strictMono : StrictMono squeeze := fun x y h => by
  unfold squeeze
  have := Real.arctan_strictMono h
  exact div_lt_div_of_pos_right (by linarith) Real.pi_pos

lemma continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

lemma squeeze_tan {y : ℝ} (hy : |y| < 1) : squeeze (Real.tan (π * y / 2)) = y := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  unfold squeeze
  rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp

lemma tan_squeeze (x : ℝ) : Real.tan (π * squeeze x / 2) = x := by
  have h : π * squeeze x / 2 = Real.arctan x := by
    unfold squeeze
    field_simp
  rw [h, Real.tan_arctan]

/-- The planar value of `packed`. -/
def packedC (w : ℂ) : ℂ :=
  (squeeze w.re : ℂ) + (((1 - |squeeze w.re|) * squeeze w.im : ℝ) : ℂ) * Complex.I

lemma packed_eq (w : ℂ) : packed w = pt (packedC w) := rfl

lemma packedC_re (w : ℂ) : (packedC w).re = squeeze w.re := by simp [packedC]

lemma packedC_im (w : ℂ) : (packedC w).im = (1 - |squeeze w.re|) * squeeze w.im := by
  simp [packedC]

lemma pt_injective : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h

lemma packedC_injective : Function.Injective packedC := by
  intro u v h
  have h1 : squeeze u.re = squeeze v.re := by
    rw [← packedC_re, ← packedC_re, h]
  have h2 : squeeze u.im = squeeze v.im := by
    have h3 := congrArg Complex.im h
    rw [packedC_im, packedC_im, h1] at h3
    have h4 : 0 < 1 - |squeeze v.re| := by linarith [abs_squeeze_lt v.re]
    exact mul_left_cancel₀ h4.ne' h3
  exact Complex.ext (squeeze_strictMono.injective h1) (squeeze_strictMono.injective h2)

lemma packed_injective : Function.Injective packed := fun u v h => by
  rw [packed_eq, packed_eq] at h
  exact packedC_injective (pt_injective h)

lemma unpack_packed (w : ℂ) : unpack (packed w) = w := by
  unfold unpack
  exact packed_injective (Classical.epsilon_spec (p := fun z => packed z = packed w) ⟨w, rfl⟩)

lemma packed_ne_pt (w : ℂ) {s : ℝ} (hs : |s| = 1) : packed w ≠ pt s := by
  intro h
  have h1 := congrArg Complex.re (pt_injective (packed_eq w ▸ h))
  rw [packedC_re, Complex.ofReal_re] at h1
  have := abs_squeeze_lt w.re
  rw [h1, hs] at this
  exact lt_irrefl _ this

lemma continuous_packedC : Continuous packedC := by
  unfold packedC
  have h1 : Continuous fun w : ℂ => squeeze w.re := continuous_squeeze.comp Complex.continuous_re
  have h2 : Continuous fun w : ℂ => squeeze w.im := continuous_squeeze.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

lemma continuous_pt : Continuous pt := OnePoint.continuous_coe

lemma continuous_packed : Continuous packed :=
  continuous_pt.comp continuous_packedC

/-- At a vertical end the compressed point tends to the corresponding vertex. -/
lemma tendsto_packed {α : Type} {l : Filter α} {w : α → ℂ} {L : Filter ℝ} {s : ℝ} (hs : |s| = 1)
    (hL : Tendsto squeeze L (𝓝 s)) (hw : Tendsto (fun a => (w a).re) l L) :
    Tendsto (fun a => packed (w a)) l (𝓝 (pt s)) := by
  have hX : Tendsto (fun a => squeeze (w a).re) l (𝓝 s) := hL.comp hw
  have hc : Tendsto (fun a => packedC (w a)) l (𝓝 (s : ℂ)) := by
    have h1 : Tendsto (fun a => ((squeeze (w a).re : ℝ) : ℂ)) l (𝓝 (s : ℂ)) :=
      (Complex.continuous_ofReal.tendsto s).comp hX
    have h2 : Tendsto (fun a => (((1 - |squeeze (w a).re|) * squeeze (w a).im : ℝ) : ℂ)) l
        (𝓝 0) := by
      have h3 : Tendsto (fun a => (1 - |squeeze (w a).re|) * squeeze (w a).im) l (𝓝 0) := by
        have h4 : Tendsto (fun a => 1 - |squeeze (w a).re|) l (𝓝 0) := by
          have h5 := (tendsto_const_nhds (x := (1:ℝ)) (f := l)).sub hX.abs
          rwa [hs, sub_self] at h5
        refine squeeze_zero_norm (fun a => ?_) (by simpa using h4.abs)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_squeeze_lt _).le
      have h6 := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h3
      simpa [Function.comp_def] using h6
    have h7 := h1.add (h2.mul_const Complex.I)
    rw [zero_mul, add_zero] at h7
    exact h7
  exact (continuous_pt.tendsto _).comp hc

lemma tendsto_squeeze_atTop : Tendsto squeeze atTop (𝓝 1) := by
  have h : Tendsto Real.arctan atTop (𝓝 (π / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h2 := (h.const_mul 2).div_const π
  have e : 2 * (π / 2) / π = 1 := by field_simp
  rw [e] at h2
  exact h2

lemma tendsto_squeeze_atBot : Tendsto squeeze atBot (𝓝 (-1)) := by
  have h : Tendsto Real.arctan atBot (𝓝 (-(π / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have h2 := (h.const_mul 2).div_const π
  have e : 2 * -(π / 2) / π = -1 := by field_simp
  rw [e] at h2
  exact h2

/-! ### The packed line of a proper simple passage -/

/-- A continuous simple log line running from the left end to the right end. -/
structure ProperLine (a : Passage) : Prop where
  cont : Continuous a.pos
  inj : Function.Injective a.pos
  bot : Tendsto (fun t => (a.pos t).re) atBot atBot
  top : Tendsto (fun t => (a.pos t).re) atTop atTop

def logit (t : ℝ) : ℝ := Real.log (t / (1 - t))

def lineFun (a : Passage) (t : ℝ) : Sph :=
  if t ≤ 0 then pt (-1) else if 1 ≤ t then pt 1 else packed (a.pos (logit t))

lemma packedLine_eq_ofFun (a : Passage) : a.packedLine = Curve.ofFun (lineFun a) := rfl

lemma lineFun_zero (a : Passage) : lineFun a 0 = pt (-1) := by simp [lineFun]

lemma lineFun_one (a : Passage) : lineFun a 1 = pt 1 := by
  unfold lineFun
  rw [if_neg (by norm_num), if_pos le_rfl]

lemma lineFun_mid (a : Passage) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    lineFun a t = packed (a.pos (logit t)) := by
  unfold lineFun
  rw [if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]

lemma logit_injOn : InjOn logit (Ioo (0:ℝ) 1) := by
  intro s hs t ht h
  have h1 : (0:ℝ) < 1 - s := by linarith [hs.2]
  have h2 : (0:ℝ) < 1 - t := by linarith [ht.2]
  have h3 := Real.log_injOn_pos (mem_Ioi.2 (div_pos hs.1 h1)) (mem_Ioi.2 (div_pos ht.1 h2)) h
  rw [div_eq_div_iff h1.ne' h2.ne'] at h3
  nlinarith

lemma logit_surj (T : ℝ) : ∃ t ∈ Ioo (0:ℝ) 1, logit t = T := by
  have he := Real.exp_pos T
  have h1 : (0:ℝ) < 1 + Real.exp T := by linarith
  refine ⟨Real.exp T / (1 + Real.exp T), ⟨div_pos he h1, (div_lt_one h1).2 (by linarith)⟩, ?_⟩
  unfold logit
  have h2 : 1 - Real.exp T / (1 + Real.exp T) = 1 / (1 + Real.exp T) := by
    field_simp
    ring
  have h3 : Real.exp T / (1 + Real.exp T) / (1 / (1 + Real.exp T)) = Real.exp T := by
    field_simp
  rw [h2, h3, Real.log_exp]

lemma continuousAt_logit {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ContinuousAt logit t := by
  have h1 : (0:ℝ) < 1 - t := by linarith [ht.2]
  unfold logit
  exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1.ne').log
    (div_pos ht.1 h1).ne'

lemma tendsto_logit_zero : Tendsto logit (𝓝[Ioo (0:ℝ) 1] 0) atBot := by
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun t : ℝ => t / (1 - t)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      have h3 := h2.tendsto
      rw [zero_div] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun t ht => div_pos ht.1 (by linarith [ht.2])
  exact Real.tendsto_log_nhdsGT_zero.comp h1

lemma tendsto_logit_one : Tendsto logit (𝓝[Ioo (0:ℝ) 1] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun t : ℝ => 1 - t) 1 := continuousAt_const.sub continuousAt_id
      have h3 := h2.tendsto
      rw [sub_self] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun t ht => mem_Ioi.2 (by linarith [ht.2])
  have h4 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[Ioo (0:ℝ) 1] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1
  have h5 : Tendsto (fun t : ℝ => t) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h6 := h5.pos_mul_atTop one_pos h4
  exact Real.tendsto_log_atTop.comp h6

lemma continuousOn_lineFun {a : Passage} (ha : ProperLine a) : ContinuousOn (lineFun a) unitInterval := by
  intro t ht
  have hmid : ∀ s ∈ Ioo (0:ℝ) 1, ContinuousAt (lineFun a) s := by
    intro s hs
    have h1 : ContinuousAt (fun r => packed (a.pos (logit r))) s :=
      (continuous_packed.comp ha.cont).continuousAt.comp (continuousAt_logit hs)
    exact h1.congr (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun r hr => (lineFun_mid a hr).symm)
  have hev : ∀ x : ℝ, (fun r => packed (a.pos (logit r))) =ᶠ[𝓝[Ioo (0:ℝ) 1] x] lineFun a :=
    fun x => eventually_mem_nhdsWithin.mono fun r hr => (lineFun_mid a hr).symm
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have h1 : ContinuousWithinAt (lineFun a) (Ioo 0 1) 0 := by
      show Tendsto (lineFun a) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (lineFun a 0))
      rw [lineFun_zero]
      have h2 := tendsto_packed (s := -1) (by norm_num) tendsto_squeeze_atBot
        (ha.bot.comp tendsto_logit_zero)
      rw [Complex.ofReal_neg, Complex.ofReal_one] at h2
      exact h2.congr' (hev 0)
    have h3 := continuousWithinAt_insert_self.2 h1
    rw [Ioo_insert_left one_pos] at h3
    refine h3.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, mem_Iio.2 zero_lt_one, fun r hr => ⟨hr.2.1, hr.1⟩⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    have h2 : ContinuousWithinAt (lineFun a) (Ioo 0 1) 1 := by
      show Tendsto (lineFun a) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (lineFun a 1))
      rw [lineFun_one]
      have h3 := tendsto_packed (s := 1) (by norm_num) tendsto_squeeze_atTop
        (ha.top.comp tendsto_logit_one)
      rw [Complex.ofReal_one] at h3
      exact h3.congr' (hev 1)
    have h4 := continuousWithinAt_insert_self.2 h2
    rw [Ioo_insert_right one_pos] at h4
    refine h4.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, mem_Ioi.2 zero_lt_one, fun r hr => ⟨hr.1, hr.2.2⟩⟩
  exact (hmid t ⟨h0, h1⟩).continuousWithinAt

def lineRaw (a : Passage) (ha : ProperLine a) : RawCurve :=
  ⟨fun t => lineFun a t, (continuousOn_lineFun ha).restrict⟩

lemma lineRaw_apply {a : Passage} (ha : ProperLine a) (t : unitInterval) :
    lineRaw a ha t = lineFun a t := rfl

lemma packedLine_eq {a : Passage} (ha : ProperLine a) : a.packedLine = Curve.ofRaw (lineRaw a ha) := by
  rw [packedLine_eq_ofFun]
  exact N17_2Chart.ofFun_eq fun t => rfl

lemma pt_neg_one_ne : pt (-1) ≠ pt 1 := fun h => by
  have := pt_injective h
  norm_num at this

lemma lineRaw_injective {a : Passage} (ha : ProperLine a) : Function.Injective (lineRaw a ha) := by
  have hc : ∀ t : unitInterval, (t:ℝ) = 0 ∨ (t:ℝ) = 1 ∨ (t:ℝ) ∈ Ioo (0:ℝ) 1 := fun t => by
    rcases eq_or_lt_of_le t.2.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr ⟨h, h'⟩)
  have hm1 : ∀ w : ℂ, packed w ≠ pt (-1) := fun w => by
    have := packed_ne_pt w (s := -1) (by norm_num)
    rwa [Complex.ofReal_neg, Complex.ofReal_one] at this
  have hp1 : ∀ w : ℂ, packed w ≠ pt 1 := fun w => by
    have := packed_ne_pt w (s := 1) (by norm_num)
    rwa [Complex.ofReal_one] at this
  intro s t h
  rw [lineRaw_apply, lineRaw_apply] at h
  apply Subtype.ext
  rcases hc s with hs | hs | hs <;> rcases hc t with ht | ht | ht
  · rw [hs, ht]
  · rw [hs, ht, lineFun_zero, lineFun_one] at h; exact absurd h pt_neg_one_ne
  · rw [hs, lineFun_zero, lineFun_mid a ht] at h; exact absurd h.symm (hm1 _)
  · rw [hs, ht, lineFun_zero, lineFun_one] at h; exact absurd h.symm pt_neg_one_ne
  · rw [hs, ht]
  · rw [hs, lineFun_one, lineFun_mid a ht] at h; exact absurd h.symm (hp1 _)
  · rw [ht, lineFun_zero, lineFun_mid a hs] at h; exact absurd h (hm1 _)
  · rw [ht, lineFun_one, lineFun_mid a hs] at h; exact absurd h (hp1 _)
  · rw [lineFun_mid a hs, lineFun_mid a ht] at h
    exact logit_injOn hs ht (ha.inj (packed_injective h))

lemma packedLine_simple {a : Passage} (ha : ProperLine a) : a.packedLine.Simple := by
  rw [packedLine_eq ha]
  exact N4_5B.simple_ofRaw (lineRaw_injective ha)

lemma packedLine_start {a : Passage} (ha : ProperLine a) : a.packedLine.start = pt (-1) := by
  rw [packedLine_eq ha, N4_3Rep.start_ofRaw, lineRaw_apply]
  exact lineFun_zero a

lemma packedLine_finish {a : Passage} (ha : ProperLine a) : a.packedLine.finish = pt 1 := by
  rw [packedLine_eq ha, N4_3Rep.finish_ofRaw, lineRaw_apply]
  exact lineFun_one a

lemma packedLine_openTrace {a : Passage} (ha : ProperLine a) :
    a.packedLine.openTrace = packed '' range a.pos := by
  rw [packedLine_eq ha, N4_5B.openTrace_ofRaw (lineRaw_injective ha)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [lineRaw_apply, lineFun_mid a ht]
    exact ⟨_, mem_range_self _, rfl⟩
  · rintro ⟨w, ⟨T, rfl⟩, rfl⟩
    obtain ⟨t, ht, e⟩ := logit_surj T
    refine ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, ?_⟩
    rw [lineRaw_apply, lineFun_mid a ht, e]

lemma packedLine_trace {a : Passage} (ha : ProperLine a) :
    a.packedLine.trace ⊆ {pt (-1), pt 1} ∪ packed '' range a.pos := by
  rw [packedLine_eq ha, N4_7Dim.trace_ofRaw]
  rintro x ⟨t, rfl⟩
  rw [lineRaw_apply]
  unfold lineFun
  split_ifs
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨_, mem_range_self _, rfl⟩

/-! ### Walls of a simple curve between its own ends -/

lemma firstTime_start (c : Curve) : c.firstTime {c.start} = 0 := by
  have h0 : (0:ℝ) ∈ insert (1:ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({c.start} : Set Sph)} :=
    Or.inr ⟨unitInterval.zero_mem, rfl⟩
  have hb : ∀ r ∈ insert (1:ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({c.start} : Set Sph)}, (0:ℝ) ≤ r := by
    rintro r (rfl | hr)
    · exact zero_le_one
    · exact hr.1.1
  exact le_antisymm (csInf_le ⟨0, hb⟩ h0) (le_csInf ⟨0, h0⟩ hb)

lemma firstTime_finish {c : Curve} (hc : c.Simple) : c.firstTime {c.finish} = 1 := by
  have h1 : insert (1:ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({c.finish} : Set Sph)} = {1} := by
    ext r
    constructor
    · rintro (rfl | ⟨hr, he⟩)
      · rfl
      · exact hc hr unitInterval.one_mem he
    · intro h
      exact Or.inl h
  change sInf (insert (1:ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({c.finish} : Set Sph)}) = 1
  rw [h1, csInf_singleton]

lemma precedes_ends {c : Curve} (hc : c.Simple) : c.precedes c.start c.finish := by
  refine ⟨⟨0, unitInterval.zero_mem, rfl⟩, ⟨1, unitInterval.one_mem, rfl⟩, ?_⟩
  rw [firstTime_start, firstTime_finish hc]
  exact zero_le_one

lemma between_ends {c : Curve} (hc : c.Simple) : c.between c.start c.finish = c := by
  have h : c.part 0 1 = c := by
    have h1 : c.part 0 1 = Curve.ofFun c.run := by
      unfold Curve.part
      congr 1
      funext t
      rw [sub_zero, one_mul, zero_add]
    rw [h1]
    exact N1_2.ofFun_run (N4_3Rep.hasRep c)
  unfold Curve.between
  rw [firstTime_start, firstTime_finish hc]
  exact h

lemma zero_mem_closure_half : pt 0 ∈ closure half := by
  have h : (0:ℂ) ∈ closure H := by
    have e : H = {z : ℂ | 0 < z.im} := rfl
    rw [e, Complex.closure_setOf_lt_im]
    simp
  exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt h)

lemma pole_mem_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℂ) + 1) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have e : (fun n : ℕ => ‖((n:ℂ) + 1) * Complex.I‖) = fun n : ℕ => (n:ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, ← Nat.cast_add_one, Complex.norm_natCast,
        Nat.cast_add_one]
    rw [e]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => pt (((n:ℂ) + 1) * Complex.I)) atTop (𝓝 pole) := by
    have h3 := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact] at h3
    exact h3.comp h1
  refine mem_closure_of_tendsto h2 (Filter.Eventually.of_forall fun n => mem_image_of_mem pt ?_)
  show 0 < (((n:ℂ) + 1) * Complex.I).im
  simp only [Complex.mul_im, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero]
  positivity

/-- The walls of a lens around two disjoint log lines are the whole lines,
and its two vertices are the two ends of the log plane. -/
lemma entry_exit {l : Lens} {a c : Passage} (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos)) (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) : l.entry = pt (-1) ∧ l.exit = pt 1 := by
  obtain ⟨⟨he1, hx1, hle1⟩, ⟨he2, hx2, _⟩, _, _⟩ := hw
  have hne : l.entry ≠ l.exit := fun h =>
    OnePoint.coe_ne_infty (0:ℂ)
      (hv.2.2.2.1.injOn zero_mem_closure_half pole_mem_closure_half h)
  have hmem : ∀ x, x ∈ a.packedLine.trace → x ∈ c.packedLine.trace → x = pt (-1) ∨ x = pt 1 := by
    intro x h1 h2
    rcases packedLine_trace ha h1 with h3 | ⟨u, hu, e1⟩
    · exact h3
    rcases packedLine_trace hc h2 with h3 | ⟨v, hv', e2⟩
    · exact h3
    have : u = v := packed_injective (e1.trans e2.symm)
    exact absurd (this ▸ hu) (disjoint_right.1 hd hv')
  have hs := packedLine_simple ha
  have key : ∀ x y, a.packedLine.precedes x y → x = pt 1 → y = pt (-1) → False := by
    rintro x y ⟨_, _, h⟩ rfl rfl
    have h1 := firstTime_start a.packedLine
    rw [packedLine_start ha] at h1
    have h2 := firstTime_finish hs
    rw [packedLine_finish ha] at h2
    rw [h1, h2] at h
    exact not_le.2 one_pos h
  rcases hmem _ he1 he2 with h1 | h1 <;> rcases hmem _ hx1 hx2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨h1, h2⟩
  · exact (key _ _ ⟨he1, hx1, hle1⟩ h1 h2).elim
  · exact absurd (h1.trans h2.symm) hne

lemma walls_iff_banks {l : Lens} {a c : Passage} (ha : ProperLine a) (hc : ProperLine c)
    (he : l.entry = pt (-1)) (hx : l.exit = pt 1) :
    l.walls a.packedLine c.packedLine ↔
      packed '' range a.pos = bank l.chart .right ∧ packed '' range c.pos = bank l.chart .left := by
  have hsa := packedLine_simple ha
  have hsc := packedLine_simple hc
  have pa := precedes_ends hsa
  have pc := precedes_ends hsc
  have ba := between_ends hsa
  have bc := between_ends hsc
  rw [packedLine_start ha, packedLine_finish ha] at pa ba
  rw [packedLine_start hc, packedLine_finish hc] at pc bc
  unfold Lens.walls
  rw [he, hx, ba, bc, packedLine_openTrace ha, packedLine_openTrace hc]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨pa, pc, h.1, h.2⟩⟩

/-! ### The whole-turn translation -/

/-- The vertical translation by `c`, read in the compressed vertical coordinate. -/
def stretch (c y : ℝ) : ℝ := if |y| < 1 then squeeze (Real.tan (π * y / 2) + c) else y

lemma stretch_squeeze (c x : ℝ) : stretch c (squeeze x) = squeeze (x + c) := by
  rw [stretch, if_pos (abs_squeeze_lt x), tan_squeeze]

lemma stretch_stretch (c y : ℝ) : stretch (-c) (stretch c y) = y := by
  by_cases h : |y| < 1
  · rw [← squeeze_tan h, stretch_squeeze, stretch_squeeze, add_neg_cancel_right]
  · simp only [stretch, if_neg h]

lemma abs_stretch_lt {c y : ℝ} (h : |y| < 1) : |stretch c y| < 1 := by
  rw [stretch, if_pos h]
  exact abs_squeeze_lt _

lemma monotone_stretch (c : ℝ) : Monotone (stretch c) := by
  intro y z h
  by_cases hy : |y| < 1 <;> by_cases hz : |z| < 1
  · rw [← squeeze_tan hy, ← squeeze_tan hz] at h
    rw [← squeeze_tan hy, ← squeeze_tan hz, stretch_squeeze, stretch_squeeze]
    exact squeeze_strictMono.monotone
      (by linarith [squeeze_strictMono.le_iff_le.1 h])
  · have h1 := (abs_lt.1 (abs_stretch_lt (c := c) hy)).2
    have h2 : (1:ℝ) ≤ z := by
      by_contra h3
      exact hz (abs_lt.2 ⟨lt_of_lt_of_le (abs_lt.1 hy).1 h, not_le.1 h3⟩)
    have h4 : stretch c z = z := by rw [stretch, if_neg hz]
    linarith
  · have h1 := (abs_lt.1 (abs_stretch_lt (c := c) hz)).1
    have h2 : y ≤ -1 := by
      by_contra h3
      exact hy (abs_lt.2 ⟨not_le.1 h3, lt_of_le_of_lt h (abs_lt.1 hz).2⟩)
    have h4 : stretch c y = y := by rw [stretch, if_neg hy]
    linarith
  · rw [stretch, stretch, if_neg hy, if_neg hz]
    exact h

lemma continuous_stretch (c : ℝ) : Continuous (stretch c) :=
  (monotone_stretch c).continuous_of_surjective fun y => ⟨stretch (-c) y, by
    have := stretch_stretch (-c) y
    rwa [neg_neg] at this⟩

def shiftC (c : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, if |z.re| < 1 then (1 - |z.re|) * stretch c (z.im / (1 - |z.re|)) else z.im⟩

lemma shiftC_re (c : ℝ) (z : ℂ) : (shiftC c z).re = z.re := rfl

lemma shiftC_shiftC (c : ℝ) (z : ℂ) : shiftC (-c) (shiftC c z) = z := by
  apply Complex.ext
  · rfl
  change (if |z.re| < 1 then (1 - |z.re|) * stretch (-c) ((shiftC c z).im / (1 - |z.re|))
    else (shiftC c z).im) = z.im
  by_cases h : |z.re| < 1
  · have h1 : (1 - |z.re|) ≠ 0 := by linarith
    have h2 : (shiftC c z).im = (1 - |z.re|) * stretch c (z.im / (1 - |z.re|)) := if_pos h
    rw [if_pos h, h2, mul_div_cancel_left₀ _ h1, stretch_stretch, mul_div_cancel₀ _ h1]
  · have h2 : (shiftC c z).im = z.im := if_neg h
    rw [if_neg h, h2]

lemma norm_shiftC_sub (c : ℝ) (z : ℂ) : ‖shiftC c z - z‖ ≤ 2 * max 0 (1 - |z.re|) := by
  have e : shiftC c z - z = (((shiftC c z).im - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [shiftC_re]
    · simp
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : |z.re| < 1
  swap
  · have h2 : (shiftC c z).im = z.im := if_neg h
    rw [h2, sub_self, abs_zero]
    positivity
  have h0 : 0 < 1 - |z.re| := by linarith
  have h2 : (shiftC c z).im = (1 - |z.re|) * stretch c (z.im / (1 - |z.re|)) := if_pos h
  have h3 : (shiftC c z).im - z.im = (1 - |z.re|) *
      (stretch c (z.im / (1 - |z.re|)) - z.im / (1 - |z.re|)) := by
    rw [h2, mul_sub, mul_div_cancel₀ _ h0.ne']
  rw [h3, abs_mul, abs_of_pos h0, max_eq_right h0.le, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  by_cases hy : |z.im / (1 - |z.re|)| < 1
  · have := abs_sub (stretch c (z.im / (1 - |z.re|))) (z.im / (1 - |z.re|))
    linarith [abs_stretch_lt (c := c) hy]
  · rw [stretch, if_neg hy, sub_self, abs_zero]
    norm_num

lemma continuous_shiftC (c : ℝ) : Continuous (shiftC c) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : |w.re| < 1
  · have h0 : (1 - |w.re|) ≠ 0 := by linarith
    have h1 : ContinuousAt (fun z : ℂ => (1 - |z.re|)) w :=
      (continuous_const.sub Complex.continuous_re.abs).continuousAt
    have h2 : ContinuousAt (fun z : ℂ => (z.re : ℂ) +
        (((1 - |z.re|) * stretch c (z.im / (1 - |z.re|)) : ℝ) : ℂ) * Complex.I) w := by
      have h3 : ContinuousAt (fun z : ℂ => stretch c (z.im / (1 - |z.re|))) w :=
        (continuous_stretch c).continuousAt.comp (Complex.continuous_im.continuousAt.div h1 h0)
      exact (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.add
        ((Complex.continuous_ofReal.continuousAt.comp (h1.mul h3)).mul continuousAt_const)
    refine h2.congr ?_
    have hopen : IsOpen {z : ℂ | |z.re| < 1} :=
      isOpen_lt Complex.continuous_re.abs continuous_const
    refine Filter.eventually_of_mem (hopen.mem_nhds h) fun z hz => ?_
    apply Complex.ext
    · simp [shiftC_re]
    · have h4 : (shiftC c z).im = (1 - |z.re|) * stretch c (z.im / (1 - |z.re|)) := if_pos hz
      rw [h4]
      simp
  · have h0 : shiftC c w = w := by
      apply Complex.ext
      · rfl
      · exact if_neg h
    have h1 : Tendsto (fun z => shiftC c z - z) (𝓝 w) (𝓝 0) := by
      refine squeeze_zero_norm (norm_shiftC_sub c) ?_
      have h2 : Continuous fun z : ℂ => 2 * max 0 (1 - |z.re|) :=
        continuous_const.mul (continuous_const.max (continuous_const.sub Complex.continuous_re.abs))
      have h3 := h2.tendsto w
      rwa [max_eq_left (by linarith [not_lt.1 h]), mul_zero] at h3
    have h4 := h1.add (tendsto_id (x := 𝓝 w))
    simp only [sub_add_cancel, zero_add, id] at h4
    show Tendsto (shiftC c) (𝓝 w) (𝓝 (shiftC c w))
    rw [h0]
    exact h4

def shiftHomeo (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun := shiftC c
  invFun := shiftC (-c)
  left_inv := shiftC_shiftC c
  right_inv z := by
    have := shiftC_shiftC (-c) z
    rwa [neg_neg] at this
  continuous_toFun := continuous_shiftC c
  continuous_invFun := continuous_shiftC (-c)

lemma shiftC_packedC (c : ℝ) (w : ℂ) : shiftC c (packedC w) = packedC (w + (c:ℂ) * Complex.I) := by
  have e1 : (w + (c:ℂ) * Complex.I).re = w.re := by simp
  have e2 : (w + (c:ℂ) * Complex.I).im = w.im + c := by simp
  apply Complex.ext
  · rw [shiftC_re, packedC_re, packedC_re, e1]
  have h : |(packedC w).re| < 1 := by
    rw [packedC_re]; exact abs_squeeze_lt _
  have h0 : (1 - |squeeze w.re|) ≠ 0 := by linarith [abs_squeeze_lt w.re]
  have h4 : (shiftC c (packedC w)).im = (1 - |(packedC w).re|) *
      stretch c ((packedC w).im / (1 - |(packedC w).re|)) := if_pos h
  rw [h4, packedC_re, packedC_im, mul_div_cancel_left₀ _ h0, stretch_squeeze, packedC_im, e1, e2]

/-- Translation by a whole number of turns, on the sphere of compressed coordinates. -/
def turnHomeo (g : ℤ) : Sph ≃ₜ Sph := (shiftHomeo (fullTurn * g)).onePointCongr

def sphereAdd (g : ℤ) : Sph ≃ₜ Sph :=
  (Homeomorph.addRight ((fullTurn:ℂ) * g * Complex.I)).onePointCongr

def planeAdd (g : ℤ) : ℂ ≃ₜ ℂ := Homeomorph.addRight ((fullTurn:ℂ) * g * Complex.I)

lemma planeAdd_apply (g : ℤ) (w : ℂ) : planeAdd g w = deck g w := rfl

lemma turnHomeo_pt (g : ℤ) (z : ℂ) : turnHomeo g (pt z) = pt (shiftC (fullTurn * g) z) := rfl

lemma sphereAdd_pt (g : ℤ) (z : ℂ) : sphereAdd g (pt z) = pt (deck g z) := rfl

lemma turnHomeo_packed (g : ℤ) (w : ℂ) : turnHomeo g (packed w) = packed (deck g w) := by
  rw [packed_eq, packed_eq, turnHomeo_pt, shiftC_packedC]
  unfold deck
  push_cast
  rfl

lemma turnHomeo_vertex (g : ℤ) {s : ℝ} (hs : |s| = 1) : turnHomeo g (pt s) = pt s := by
  rw [turnHomeo_pt]
  congr 1
  apply Complex.ext
  · rfl
  have h : ¬ |((s:ℂ)).re| < 1 := by rw [Complex.ofReal_re, hs]; exact lt_irrefl _
  exact if_neg h

lemma turnHomeo_image_packed (g : ℤ) (S : Set ℂ) :
    turnHomeo g '' (packed '' S) = packed '' (deck g '' S) := by
  rw [image_image, image_image]
  exact image_congr fun w _ => turnHomeo_packed g w

/-! ### Translating a lens -/

lemma range_shift {a a' : Passage} {g : ℤ} (h : ∀ t, a'.pos t = deck g (a.pos t)) :
    range a'.pos = planeAdd g '' range a.pos := by
  rw [← range_comp]
  exact congrArg range (funext h)

lemma ProperLine.shift {a a' : Passage} {g : ℤ} (ha : ProperLine a)
    (h : ∀ t, a'.pos t = deck g (a.pos t)) : ProperLine a' := by
  have e : a'.pos = planeAdd g ∘ a.pos := funext h
  have er : (fun t => (a'.pos t).re) = fun t => (a.pos t).re := by
    funext t
    rw [h t]
    simp [deck]
  exact ⟨e ▸ (planeAdd g).continuous.comp ha.cont, e ▸ (planeAdd g).injective.comp ha.inj,
    er ▸ ha.bot, er ▸ ha.top⟩

lemma far_shift {S : Set ℂ} (g : ℤ) {L : Filter ℝ}
    (hL : Tendsto (fun y => y - fullTurn * g) L L) {z : ℂ}
    (h : ∀ᶠ (y:ℝ) in L, z ∈ connectedComponentIn Sᶜ ((y:ℂ) * Complex.I)) :
    ∀ᶠ (y:ℝ) in L, planeAdd g z ∈ connectedComponentIn (planeAdd g '' S)ᶜ ((y:ℂ) * Complex.I) := by
  refine (hL.eventually h).mono fun y hy => ?_
  have hF : ((((y - fullTurn * g : ℝ)) : ℂ) * Complex.I) ∈ Sᶜ := by
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at hy
    exact hy
  have e1 := (planeAdd g).image_connectedComponentIn (s := Sᶜ) hF
  have e2 : planeAdd g (((y - fullTurn * g : ℝ) : ℂ) * Complex.I) = (y:ℂ) * Complex.I := by
    rw [planeAdd_apply]
    unfold deck
    push_cast
    ring
  have e3 : planeAdd g '' Sᶜ = (planeAdd g '' S)ᶜ := image_compl_eq (planeAdd g).bijective
  rw [e2, e3] at e1
  rw [← e1]
  exact mem_image_of_mem _ hy

lemma tendsto_sub_top (d : ℝ) : Tendsto (fun y : ℝ => y - d) atTop atTop := by
  exact (tendsto_atTop_add_const_right atTop (-d) (tendsto_id (x := (atTop : Filter ℝ)))).congr
    fun y => (sub_eq_add_neg y d).symm

lemma tendsto_sub_bot (d : ℝ) : Tendsto (fun y : ℝ => y - d) atBot atBot := by
  exact (tendsto_atBot_add_const_right atBot (-d) (tendsto_id (x := (atBot : Filter ℝ)))).congr
    fun y => (sub_eq_add_neg y d).symm

lemma deck_neg_deck (g : ℤ) (z : ℂ) : deck (-g) (deck g z) = z := by
  unfold deck
  push_cast
  ring

lemma above_shift {a a' : Passage} {g : ℤ} (h : ∀ t, a'.pos t = deck g (a.pos t)) :
    planeAdd g '' a.above ⊆ a'.above := by
  rintro _ ⟨z, hz, rfl⟩
  unfold Passage.above
  rw [mem_setOf_eq, range_shift h]
  exact far_shift g (tendsto_sub_top _) hz

lemma below_shift {a a' : Passage} {g : ℤ} (h : ∀ t, a'.pos t = deck g (a.pos t)) :
    planeAdd g '' a.below ⊆ a'.below := by
  rintro _ ⟨z, hz, rfl⟩
  unfold Passage.below
  rw [mem_setOf_eq, range_shift h]
  exact far_shift g (tendsto_sub_bot _) hz

lemma gap_shift {a c a' c' : Passage} {g : ℤ} (ha : ∀ t, a'.pos t = deck g (a.pos t))
    (hc : ∀ t, c'.pos t = deck g (c.pos t)) :
    a'.gapRegion c' = planeAdd g '' a.gapRegion c := by
  have ha' : ∀ t, a.pos t = deck (-g) (a'.pos t) := fun t => by rw [ha, deck_neg_deck]
  have hc' : ∀ t, c.pos t = deck (-g) (c'.pos t) := fun t => by rw [hc, deck_neg_deck]
  apply Subset.antisymm
  · intro z hz
    refine ⟨planeAdd (-g) z, ⟨above_shift ha' (mem_image_of_mem _ hz.1),
      below_shift hc' (mem_image_of_mem _ hz.2)⟩, ?_⟩
    have := deck_neg_deck (-g) z
    rwa [neg_neg] at this
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨above_shift ha (mem_image_of_mem _ hz.1), below_shift hc (mem_image_of_mem _ hz.2)⟩

def shiftLens (g : ℤ) (l : Lens) : Lens :=
  ⟨⟨planeAdd g '' points l.dom, (planeAdd g).isOpenMap _ l.dom.isOpen⟩,
    turnHomeo g ∘ l.chart, l.turn⟩

/-- Translating both walls by whole turns translates an incident lens. -/
theorem shiftLens_incident (l : Lens) (a c a' c' : Passage) (g : ℤ)
    (ha : ProperLine a) (hc : ProperLine c) (hd : Disjoint (range a.pos) (range c.pos))
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (h : l.incident a c) : (shiftLens g l).incident a' c' := by
  obtain ⟨hv, hgap, hw⟩ := h
  obtain ⟨he, hx⟩ := entry_exit ha hc hd hv hw
  have hv0 := hv
  obtain ⟨⟨hreg1, hreg2, hbij, hcont, hdiff⟩, hmaps, hcc, hbc, hpair⟩ := hv
  have hroom : (shiftLens g l).room = turnHomeo g '' l.room := by
    change packed '' (deck g '' points l.dom) = turnHomeo g '' (packed '' points l.dom)
    rw [turnHomeo_image_packed]
  have hsph : onSphere (shiftLens g l).dom = sphereAdd g '' onSphere l.dom := by
    change pt '' (deck g '' points l.dom) = sphereAdd g '' (pt '' points l.dom)
    rw [image_image, image_image]
    rfl
  have hval : EqOn (pt ∘ unpack ∘ (shiftLens g l).chart)
      (sphereAdd g ∘ (pt ∘ unpack ∘ l.chart)) half := by
    intro x hx'
    obtain ⟨w, _, e⟩ := hmaps hx'
    change pt (unpack (turnHomeo g (l.chart x))) = sphereAdd g (pt (unpack (l.chart x)))
    rw [← e, turnHomeo_packed, unpack_packed, unpack_packed, sphereAdd_pt]
  have hvalid : (shiftLens g l).valid := by
    refine ⟨⟨hreg1, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsph]
      exact ⟨(sphereAdd g).isOpenMap _ hreg2.1,
        hreg2.2.image _ (sphereAdd g).continuous.continuousOn⟩
    · rw [hsph]
      exact (((sphereAdd g).injective.injOn.bijOn_image).comp hbij).congr hval.symm
    · exact ((sphereAdd g).continuous.comp_continuousOn hcont).congr hval
    · intro z hz _
      have hhalf : IsOpen H := by
        have : pt ⁻¹' half = H := by
          unfold half
          exact preimage_image_eq _ pt_injective
        rw [← this]
        exact hreg1.1.preimage continuous_pt
      have hzH : z ∈ H := by
        obtain ⟨w, hw', e⟩ := hz
        exact pt_injective e ▸ hw'
      have hfin : ∀ y ∈ H, (pt ∘ unpack ∘ l.chart) (pt y) ≠ pole := fun y _ h' =>
        OnePoint.coe_ne_infty _ h'
      have e : localCoord (pt ∘ unpack ∘ (shiftLens g l).chart) =ᶠ[𝓝 z]
          fun y => localCoord (pt ∘ unpack ∘ l.chart) y + (fullTurn:ℂ) * g * Complex.I := by
        refine Filter.eventually_of_mem (hhalf.mem_nhds hzH) fun y hy => ?_
        unfold localCoord
        simp only [Function.comp_def]
        have := hval (mem_image_of_mem pt hy)
        simp only [Function.comp_def] at this
        rw [this, sphereAdd_pt]
        rfl
      exact (((hdiff z hz (hfin z hzH)).add_const _).congr_of_eventuallyEq e)
    · intro x hx'
      change turnHomeo g (l.chart x) ∈ packed '' (deck g '' points l.dom)
      rw [← turnHomeo_image_packed]
      exact mem_image_of_mem _ (hmaps hx')
    · exact (turnHomeo g).continuous.comp_continuousOn hcc
    · rw [hroom, ← (turnHomeo g).image_closure]
      exact ((turnHomeo g).injective.injOn.bijOn_image).comp hbc
    · have hfinite : ∀ z ∈ closure H \ {(0:ℂ)}, ∃ w, l.chart (pt z) = packed w := by
        intro z hz
        have hzc : pt z ∈ closure half := by
          unfold half
          exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt hz.1)
        by_cases hzH : z ∈ H
        · obtain ⟨w, _, e⟩ := hmaps (mem_image_of_mem pt hzH)
          exact ⟨w, e.symm⟩
        have him : z.im = 0 := by
          have h1 : closure H ⊆ {w : ℂ | 0 ≤ w.im} :=
            closure_minimal (fun w (hw' : 0 < w.im) => hw'.le)
              (isClosed_le continuous_const Complex.continuous_im)
          exact le_antisymm (not_lt.1 fun h' => hzH h') (h1 hz.1)
        have hzre : pt z = realPt z.re := by
          unfold realPt
          congr 1
          exact Complex.ext rfl (by simp [him])
        have hre : z.re ≠ 0 := fun h0 => hz.2 (Complex.ext h0 him)
        have hbank : ∃ s : Side, l.chart (pt z) ∈ bank l.chart s := by
          rcases lt_or_gt_of_ne hre with hneg | hpos
          · refine ⟨.left, mem_image_of_mem _ ?_⟩
            rw [hzre]
            exact mem_image_of_mem _ (show (0:ℝ) < Side.sign .left * z.re by
              simp only [Side.sign]; linarith)
          · refine ⟨.right, mem_image_of_mem _ ?_⟩
            rw [hzre]
            exact mem_image_of_mem _ (show (0:ℝ) < Side.sign .right * z.re by
              simp only [Side.sign]; linarith)
        have hb := (walls_iff_banks ha hc he hx).1 hw
        obtain ⟨s, hs⟩ := hbank
        cases s
        · rw [← hb.2] at hs
          obtain ⟨w, _, e⟩ := hs
          exact ⟨w, e.symm⟩
        · rw [← hb.1] at hs
          obtain ⟨w, _, e⟩ := hs
          exact ⟨w, e.symm⟩
      have hlift : ∀ z ∈ closure H \ {(0:ℂ)},
          (shiftLens g l).liftMap z = l.liftMap z + (fullTurn:ℂ) * g * Complex.I := by
        intro z hz
        obtain ⟨w, e⟩ := hfinite z hz
        change unpack (turnHomeo g (l.chart (pt z))) = unpack (l.chart (pt z)) + _
        rw [e, turnHomeo_packed, unpack_packed, unpack_packed]
        rfl
      refine ⟨hpair.1, fun z hz w hw' hzw => ?_⟩
      rw [hlift z hz, hlift w hw', add_sub_add_right_eq_sub]
      exact hpair.2 z hz w hw' hzw
  refine ⟨hvalid, ?_, ?_⟩
  · rw [gap_shift ea ec]
    obtain ⟨z, hz, e⟩ := hgap
    refine ⟨planeAdd g z, mem_image_of_mem _ hz, ?_⟩
    have e1 := (planeAdd g).image_connectedComponentIn hz
    change planeAdd g '' points l.dom = _
    rw [e, e1]
  · have ha' := ha.shift ea
    have hc' := hc.shift ec
    have he' : (shiftLens g l).entry = pt (-1) := by
      change turnHomeo g l.entry = pt (-1)
      have h1 := turnHomeo_vertex g (s := -1) (by norm_num)
      rw [Complex.ofReal_neg, Complex.ofReal_one] at h1
      rw [he, h1]
    have hx'' : (shiftLens g l).exit = pt 1 := by
      change turnHomeo g l.exit = pt 1
      have h1 := turnHomeo_vertex g (s := 1) (by norm_num)
      rw [Complex.ofReal_one] at h1
      rw [hx, h1]
    have hb := (walls_iff_banks ha hc he hx).1 hw
    refine (walls_iff_banks ha' hc' he' hx'').2 ⟨?_, ?_⟩
    · have : bank (shiftLens g l).chart .right = turnHomeo g '' bank l.chart .right := by
        unfold bank
        rw [image_image]
        rfl
      rw [this, ← hb.1, turnHomeo_image_packed, range_shift ea]
      rfl
    · have : bank (shiftLens g l).chart .left = turnHomeo g '' bank l.chart .left := by
        unfold bank
        rw [image_image]
        rfl
      rw [this, ← hb.2, turnHomeo_image_packed, range_shift ec]
      rfl

theorem shift_incident (l : Lens) (a c a' c' : Passage) (g : ℤ)
    (ha : ProperLine a) (hc : ProperLine c) (hd : Disjoint (range a.pos) (range c.pos))
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (h : l.incident a c) :
    ∃ l' : Lens, l'.incident a' c' ∧ points l'.dom = deck g '' points l.dom :=
  ⟨shiftLens g l, shiftLens_incident l a c a' c' g ha hc hd ea ec h, rfl⟩

end IGBlueprint.Lib.N34_3
