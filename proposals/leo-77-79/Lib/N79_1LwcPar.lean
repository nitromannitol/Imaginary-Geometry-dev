import IGBlueprint.Lib.N79_1LwcRng

/-!
# Node 79.1, `LawCode`: Borel versions of the two maps of a cut and of the way back

The normalized disc chart and the normalized ring map are Borel functions of the three curves and the modulus. A Borel function of the cut and a point
of the strip can be read at the physical point: the strip modulo one turn is embedded, so the way back is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Lib.N79_1Lwc

theorem measurable_proj : Measurable proj := by
  classical
  have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
    (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
    measurable_id measurable_const measurableSet_Ioo
  unfold proj
  convert h

theorem measurable_clamp : Measurable clamp := by
  classical
  have h := Measurable.dite (s := closedBall (0 : ℂ) 1) (f := fun u : closedBall (0 : ℂ) 1 => u)
    (g := fun _ : ((closedBall (0 : ℂ) 1)ᶜ : Set ℂ) => (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1))
    measurable_id measurable_const measurableSet_closedBall
  unfold clamp
  convert h

variable {Y : Type*} [MeasurableSpace Y]

theorem measurable_sfun {κ : Y → Code} {s : Y → ℝ} {w : Y → ℂ} (hκ : Measurable κ) (hs : Measurable s)
    (hw : Measurable w) : Measurable fun y => sfun (κ y) (s y) (w y) := by
  have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
  exact hev.comp (hκ.prodMk ((measurable_proj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hs))).prodMk
    (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))

theorem measurable_fval_comp {f : Y → Maps} {z : Y → ℂ} (hf : Measurable f) (hz : Measurable z) :
    Measurable fun y => fval (f y) (z y) := by
  have : CompleteSpace Sph := complete_of_compact
  have hev : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  exact measurable_value.comp (hev.comp (hf.prodMk (measurable_clamp.comp hz)))

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {a b c : X → Curve} {s : X → ℝ}

/-- The two maps are Borel functions of the data. -/
theorem exists_param (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    ∃ (D : Set X) (f : X → Maps) (κ : X → Code), MeasurableSet D ∧ Measurable f ∧ Measurable κ ∧
      (∀ x ∈ D, (x, f x, κ x) ∈ Graph a b c s) ∧
      ∀ x f' κ', (x, f', κ') ∈ Graph a b c s → x ∈ D ∧ f x = f' ∧ κ x = κ' := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  let g : X → Maps × Code := Function.extend (fun q : Graph a b c s => q.1.1) (fun q => q.1.2)
    fun _ => (ContinuousMap.const _ (pt 0), ContinuousMap.const _ 0)
  have hg : Measurable g := hemb.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const
  have hge : ∀ q : Graph a b c s, g q.1.1 = q.1.2 := fun q => hinj.extend_apply _ _ q
  refine ⟨range fun q : Graph a b c s => q.1.1, fun x => (g x).1, fun x => (g x).2, hemb.measurableSet_range,
    measurable_fst.comp hg, measurable_snd.comp hg, ?_, fun x f' κ' h => ?_⟩
  · rintro _ ⟨q, rfl⟩
    show (q.1.1, g q.1.1) ∈ Graph a b c s
    rw [hge]
    exact q.2
  · have := hge ⟨(x, f', κ'), h⟩
    exact ⟨⟨⟨(x, f', κ'), h⟩, rfl⟩, congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The strip modulo one turn. -/
def fund (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m ∧ w.im ∈ Ico 0 (2 * π)}

/-- The physical point of a point of the strip, read from the codes. -/
def phys (f : Maps) (κ : Code) (m : ℝ) (w : ℂ) : ℂ := fval f (sfun κ m w)

omit [StandardBorelSpace X] in
theorem injOn_phys {x : X} {f : Maps} {κ : Code} (h : (x, f, κ) ∈ Graph a b c s) : InjOn (phys f κ (s x)) (fund (s x)) := by
  obtain ⟨hp, hf, hκ⟩ := h
  have hs := hκ.pos
  have hb : ∀ w, sfun κ (s x) w ∈ ball (0 : ℂ) 1 := fun w => mem_ball_zero_iff.2 (hκ.maps _).1
  intro w hw w' hw' he
  have h1 := hκ.inj (injOn_fval hp hf (hb w) (hb w') he)
  have hm : ∀ v ∈ fund (s x), 1 - v.re / s x ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    have h2 : 0 < v.re / s x := div_pos hv.1.1 hs
    have h3 : v.re / s x < 1 := (div_lt_one hs).2 hv.1.2
    exact ⟨by linarith, by linarith⟩
  have h2 : 1 - w.re / s x = 1 - w'.re / s x := by
    have := congrArg (fun p : Dom => (p.1 : ℝ)) h1
    simp only at this
    rwa [proj_of_mem (hm w hw), proj_of_mem (hm w' hw')] at this
  have h3 : w.re = w'.re := by
    have : w.re / s x = w'.re / s x := by linarith
    exact (div_left_inj' hs.ne').1 this
  have h4 : Circle.exp w.im = Circle.exp w'.im := congrArg Prod.snd h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h4
  have h2p : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have h5 : (n : ℝ) < 1 := by
    by_contra hc
    have : (1 : ℝ) * (2 * π) ≤ n * (2 * π) := mul_le_mul_of_nonneg_right (not_lt.1 hc) h2p.le
    linarith [hw.2.2, hw'.2.1]
  have h6 : (-1 : ℝ) < n := by
    by_contra hc
    have : (n : ℝ) * (2 * π) ≤ (-1) * (2 * π) := mul_le_mul_of_nonneg_right (not_lt.1 hc) h2p.le
    linarith [hw.2.1, hw'.2.2]
  have h7 : n = 0 := by
    have h8 : n < 1 := by exact_mod_cast h5
    have h9 : -1 < n := by exact_mod_cast h6
    omega
  rw [h7, Int.cast_zero, zero_mul, add_zero] at hn
  exact Complex.ext h3 hn

/-- **The way back is Borel.** -/
theorem exists_back {D : Set X} {f : X → Maps} {κ : X → Code} (hs : Measurable s) (hD : MeasurableSet D) (hf : Measurable f)
    (hκ : Measurable κ) (hG : ∀ x ∈ D, (x, f x, κ x) ∈ Graph a b c s) :
    (∃ B : Set (X × ℂ), MeasurableSet B ∧ ∀ x ∈ D, ∀ z, (x, z) ∈ B ↔ z ∈ phys (f x) (κ x) (s x) '' fund (s x)) ∧
    ∀ M : X × ℂ → ℝ, Measurable M → ∃ M' : X × ℂ → ℝ, Measurable M' ∧
      ∀ x ∈ D, ∀ w ∈ fund (s x), M' (x, phys (f x) (κ x) (s x) w) = M (x, w) := by
  set S : Set (X × ℂ) := {q | q.1 ∈ D ∧ q.2 ∈ fund (s q.1)} with hS
  have hsq : Measurable fun q : X × ℂ => s q.1 := hs.comp measurable_fst
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {q : X × ℂ | 0 < q.2.re} := measurableSet_lt measurable_const (Complex.measurable_re.comp measurable_snd)
    have h2 : MeasurableSet {q : X × ℂ | q.2.re < s q.1} := measurableSet_lt (Complex.measurable_re.comp measurable_snd) hsq
    have h3 : MeasurableSet {q : X × ℂ | q.2.im ∈ Ico 0 (2 * π)} := (Complex.measurable_im.comp measurable_snd) measurableSet_Ico
    exact (measurable_fst hD).inter ((h1.inter h2).inter h3)
  have : StandardBorelSpace S := hSm.standardBorel
  let Φ : S → X × ℂ := fun q => (q.1.1, phys (f q.1.1) (κ q.1.1) (s q.1.1) q.1.2)
  have h1 : Measurable fun q : S => q.1.1 := measurable_fst.comp measurable_subtype_coe
  have h2 : Measurable fun q : S => q.1.2 := measurable_snd.comp measurable_subtype_coe
  have hΦ : Measurable Φ := h1.prodMk (measurable_fval_comp (hf.comp h1) (measurable_sfun (hκ.comp h1) (hs.comp h1) h2))
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨x, w⟩, hx, hw⟩ ⟨⟨x', w'⟩, hx', hw'⟩ he
    have h3 : x = x' := congrArg Prod.fst he
    subst h3
    have h4 : w = w' := injOn_phys (hG x hx) hw hw' (congrArg Prod.snd he)
    subst h4
    rfl
  have hemb : MeasurableEmbedding Φ := hΦ.measurableEmbedding hinj
  refine ⟨⟨range Φ, hemb.measurableSet_range, fun x hx z => ⟨?_, ?_⟩⟩, fun M hM => ?_⟩
  · rintro ⟨⟨⟨x', w⟩, hx', hw⟩, he⟩
    have h3 : x' = x := congrArg Prod.fst he
    subst h3
    exact ⟨w, hw, congrArg Prod.snd he⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨(x, w), hx, hw⟩, rfl⟩
  · refine ⟨Function.extend Φ (fun q => M q.1) fun _ => 0, hemb.measurable_extend (hM.comp measurable_subtype_coe) measurable_const,
      fun x hx w hw => ?_⟩
    exact hinj.extend_apply _ _ (⟨(x, w), hx, hw⟩ : S)

end IGBlueprint.Lib.N79_1Lwc
