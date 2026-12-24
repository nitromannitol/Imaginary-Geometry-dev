import IGBlueprint.Lib.N81_1FinRot
import IGBlueprint.Lib.N81_1FinComA
import IGBlueprint.Lib.N81_2FinWnd

/-!
# Node 81.1: `FirstEndCommon`

Taken over from `81.1/P15_firstEndCommon.lean` of the other group (lines 539 to 1343), text and names unchanged; what is in `N81_2FinWnd` and `N81_1FinRot` is left out.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! ### The winding between two times -/

theorem measurable_value' : Measurable value := by
  have : BorelSpace Sph := ⟨rfl⟩
  refine measurable_of_continuousOn_compl_singleton pole fun y hy => ?_
  refine ContinuousAt.continuousWithinAt ?_
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

/-- A proper curve has a continuous argument between its ends. -/
theorem exists_argLift {A : Curve} (hA : A ∈ properCurves) : ∃ θ : ℝ → ℝ, A.argLift θ := by
  have hav : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0 := by
    intro t ht
    have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inr rfl⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inl rfl⟩
  have hpt : ∀ q : Sph, q ≠ pole → q ≠ pt 0 → pt (value q) = q ∧ value q ≠ 0 := by
    intro q
    induction q using OnePoint.rec with
    | infty => exact fun h _ => absurd rfl h
    | coe z =>
      intro _ h0
      refine ⟨rfl, fun hz => h0 ?_⟩
      have : z = 0 := hz
      rw [this]; rfl
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).locallyPathConnectedSpace
  set f : Ioo (0 : ℝ) 1 → ℂ := fun t => value (A.run t) with hf
  have hfc : Continuous f := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have h : (fun t : Ioo (0 : ℝ) 1 => A.run t) = ((↑) : ℂ → Sph) ∘ f := by
      funext t
      exact ((hpt _ (hav t t.2).1 (hav t t.2).2).1).symm
    rw [← h]
    exact (N17_2Window.continuous_run A).comp continuous_subtype_val
  have hf0 : ∀ t, f t ≠ 0 := fun t => (hpt _ (hav t t.2).1 (hav t t.2).2).2
  obtain ⟨l, hl, hexp⟩ := N27_5.exists_continuous_log f hfc hf0
  refine ⟨fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Complex.continuous_im.comp hl).congr fun t => ?_
    change (l t).im = if h : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0
    rw [dite_eq_left t.2]
  · refine ⟨(hav t ht).1, (hav t ht).2, ?_⟩
    have he : Complex.exp (l ⟨t, ht⟩) = value (A.run t) := hexp ⟨t, ht⟩
    simp only [dite_eq_left ht]
    rw [← he, Complex.norm_exp, cis, eq_div_iff (by
      exact_mod_cast (Real.exp_pos _).ne'), mul_comm, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]

/-! ### The first time at a radius -/

theorem measurable_radius (r : ℝ) : Measurable fun c : Curve => c.firstRadius r :=
  N2_9.measurable_firstTime (isClosed_radiusSet r)

/-- Before the time `b` at which a curve from the origin has modulus `r` it takes every smaller modulus. -/
theorem exists_modulus {A : Curve} (hA : A ∈ properCurves) {b r s : ℝ} (hb : b ∈ radTimes A r)
    (hb1 : b < 1) (hs : 0 < s) (hsr : s ≤ r) : ∃ t ∈ Icc 0 b, t ∈ radTimes A s := by
  have h0 : A.run 0 = pt 0 := hA.1
  have hfin : ∀ t ∈ Icc 0 b, A.run t ≠ pole := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, h0]; exact OnePoint.coe_ne_infty _
    · exact (proper_run hA ⟨h, ht.2.trans_lt hb1⟩).2
  have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 b) := by
    intro t ht
    have hv : ContinuousAt value (A.run t) := by
      have hne := hfin t ht
      revert hne
      induction A.run t using OnePoint.rec with
      | infty => exact fun h => absurd rfl h
      | coe z => exact fun _ => OnePoint.continuousAt_coe.2 continuousAt_id
    exact (hv.comp_continuousWithinAt (N17_2Window.continuous_run A).continuousWithinAt).norm
  have hz : ‖value (A.run 0)‖ = 0 := by rw [h0]; exact norm_zero
  have hbr : ‖value (A.run b)‖ = r := (mem_radiusSet.1 hb.2).2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb.1.1 hcont
    (show s ∈ Icc ‖value (A.run 0)‖ ‖value (A.run b)‖ from
      ⟨by rw [hz]; exact hs.le, by rw [hbr]; exact hsr⟩)
  exact ⟨t, ht, ⟨ht.1, ht.2.trans hb.1.2⟩, mem_radiusSet.2 ⟨hfin t ht, he⟩⟩

/-! ### A curve lifted by a proper line -/

/-- The curve of a proper logarithmic line, parametrised by the logit. -/
noncomputable def lineCurve (f : ℝ → ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else if 1 ≤ t then pole else pt (Complex.exp (f (lt t)))

theorem lineCurve_zero (f : ℝ → ℂ) : lineCurve f 0 = pt 0 := by simp [lineCurve]

theorem lineCurve_one (f : ℝ → ℂ) : lineCurve f 1 = pole := by
  rw [lineCurve, ite_eq_right (by norm_num), ite_eq_left le_rfl]

theorem lineCurve_mid (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    lineCurve f t = pt (Complex.exp (f (lt t))) := by
  rw [lineCurve, ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]

theorem continuousOn_lineCurve {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (lineCurve f) (Icc 0 1) := by
  intro t ht
  rcases Icc_cases ht with rfl | rfl | h
  · have h1 : Tendsto (lineCurve f) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have h2 : Tendsto (fun t => Complex.exp (f (lt t))) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atBot.comp (hf.lo.comp tendsto_lt_zero)
      refine ((OnePoint.continuous_coe.tendsto _).comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (lineCurve_mid f ht).symm
    have h2 : ContinuousWithinAt (lineCurve f) (insert 0 (Ioi 0)) 0 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineCurve_zero]; exact h1)
    exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
  · have h1 : Tendsto (lineCurve f) (𝓝[<] 1) (𝓝 pole) := by
      have h2 : Tendsto (fun t => Complex.exp (f (lt t))) (𝓝[<] 1) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atTop.comp (hf.hi.comp tendsto_lt_one)
      have h3 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
        have := OnePoint.tendsto_coe_infty (X := ℂ)
        rwa [coclosedCompact_eq_cocompact] at this
      refine (h3.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (lineCurve_mid f ht).symm
    have h2 : ContinuousWithinAt (lineCurve f) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineCurve_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
  · have h1 : ContinuousAt (fun t => pt (Complex.exp (f (lt t)))) t :=
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hf.cont)).continuousAt.comp (f := lt)
        (continuousOn_lt.continuousAt (Ioo_mem_nhds h.1 h.2))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact (lineCurve_mid f hs).symm

theorem proper_of_line {a : Passage} (ha : a.line) : ProperLine a.pos :=
  ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩

theorem lift_eq {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun (lineCurve a.pos) := by
  have e1 : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) := by
    unfold Passage.packedLine
    congr 1
    funext t
    unfold lineArc
    split_ifs <;> rfl
  have e2 : (fun t => expPacked (pt (lineArc a.pos t))) = lineCurve a.pos := by
    funext t
    unfold lineArc lineCurve
    split_ifs
    · exact N34_3.expPacked_neg_one
    · exact N34_3.expPacked_one
    · exact N34_3.expPacked_packed_gap _
  have hF : ContinuousOn (fun t => pt (lineArc a.pos t)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn ha)
  rw [e1, N62_7Fin.map_ofFun hF (by rw [e2]; exact continuousOn_lineCurve ha), e2]

/-- A lifted curve is proper. -/
theorem lifted_proper {a : Passage} {A : Curve} (ha : ProperLine a.pos)
    (hA : A = Curve.ofFun (lineCurve a.pos)) : A ∈ properCurves := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (continuousOn_lineCurve ha)
  subst hA
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : (Curve.ofFun (lineCurve a.pos)).run 0 = pt 0 := by
    have := hφ.run 0 h0
    rwa [hφ.toClk.zero, lineCurve_zero] at this
  have e1 : (Curve.ofFun (lineCurve a.pos)).run 1 = pole := by
    have := hφ.run 1 h1
    rwa [hφ.toClk.one, lineCurve_one] at this
  refine ⟨e0, e1, Set.disjoint_left.2 ?_⟩
  rintro y ⟨t, ht, rfl⟩ hy
  obtain ⟨u, hu, rfl⟩ := hφ.surj (Ioo_subset_Icc_self ht)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
    · rw [← h, hφ.toClk.zero] at ht
      exact lt_irrefl _ ht.1
    · rw [h, hφ.toClk.one] at ht
      exact lt_irrefl _ ht.2
  rw [hφ.run u hu, lineCurve_mid _ hu'] at hy
  rcases hy with hy | hy
  · exact Complex.exp_ne_zero _ (OnePoint.coe_injective hy)
  · exact OnePoint.coe_ne_infty _ hy

/-- The argument of a lifted curve at its first time of modulus `r` is the height of the line when it
first reaches the vertical `log r`, up to a constant. -/
theorem lifted_arg {a : Passage} {A : Curve} (ha : ProperLine a.pos)
    (hA : A = Curve.ofFun (lineCurve a.pos)) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → ∀ T : ℝ, (a.pos T).re = Real.log r →
      (∀ x < T, (a.pos x).re < Real.log r) →
      A.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧ θ (A.firstRadius r) = (a.pos T).im + c := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (continuousOn_lineCurve ha)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, A.run (φ u) = lineCurve a.pos u := fun u hu => by
    rw [hA]
    exact hφ.run u hu
  -- the logistic clock
  set k : ℝ → ℝ := fun x => Real.exp x / (1 + Real.exp x) with hk
  have hkI : ∀ x, k x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have := Real.exp_pos x
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hkl : ∀ x, lt (k x) = x := fun x => by
    have h := Real.exp_pos x
    have e : k x / (1 - k x) = Real.exp x := by
      simp only [hk]
      field_simp
      ring
    rw [N29_5Fin.lt, e, Real.log_exp]
  have hkc : Continuous k := by
    refine Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => ?_
    have := Real.exp_pos x
    positivity
  have hval : ∀ x, A.run (φ (k x)) = pt (Complex.exp (a.pos x)) := fun x => by
    rw [hrun _ (Ioo_subset_Icc_self (hkI x)), lineCurve_mid _ (hkI x), hkl]
  have hin : ∀ x, φ (k x) ∈ Ioo (0 : ℝ) 1 := fun x => by
    have hm := hφ.maps (Ioo_subset_Icc_self (hkI x))
    refine ⟨hm.1.lt_of_ne fun h => ?_, hm.2.lt_of_ne fun h => ?_⟩
    · have h0 := hrun 0 ⟨le_rfl, zero_le_one⟩
      rw [hφ.toClk.zero, lineCurve_zero, h, hval] at h0
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h0)
    · have h1 := hrun 1 ⟨zero_le_one, le_rfl⟩
      rw [hφ.toClk.one, lineCurve_one, ← h, hval] at h1
      exact OnePoint.coe_ne_infty _ h1
  -- the difference of the two arguments is a constant
  set d : ℝ → ℝ := fun x => θ (φ (k x)) - (a.pos x).im with hd
  have hdc : Continuous d := by
    refine Continuous.sub ?_ (Complex.continuous_im.comp ha.cont)
    refine hθ.1.comp_continuous ?_ hin
    exact hφ.toClk.cont.comp_continuous hkc fun x => Ioo_subset_Icc_self (hkI x)
  have hcis : ∀ x, cis (d x) = 1 := fun x => by
    obtain ⟨-, -, h⟩ := hθ.2 _ (hin x)
    rw [hval] at h
    change cis (θ (φ (k x))) = Complex.exp (a.pos x) / (‖Complex.exp (a.pos x)‖ : ℂ) at h
    have e : Complex.exp (a.pos x) / (‖Complex.exp (a.pos x)‖ : ℂ) = cis ((a.pos x).im) := by
      rw [Complex.norm_exp, div_eq_iff (by exact_mod_cast (Real.exp_pos _).ne'), cis,
        Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]
    rw [e] at h
    have e2 : cis (d x) = cis (θ (φ (k x))) / cis ((a.pos x).im) := by
      unfold cis
      rw [← Complex.exp_sub]; congr 1; simp only [hd]; push_cast; ring
    rw [e2, h, div_self]
    exact Complex.exp_ne_zero _
  have hconst : ∀ x y, d x = d y := by
    intro x y
    by_contra hne
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((d y : ℂ) * Complex.I) = Complex.exp ((d x : ℂ) * Complex.I) from
        (hcis y).trans (hcis x).symm)
    have hn' : d y = d x + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul, add_zero] at hn'
      exact hne hn'.symm
    have hπ := Real.pi_pos
    have hmid : ∃ w ∈ uIcc (d x) (d y), w = d x + π ∨ w = d x - π := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        have hb : d y ≤ d x - π := by rw [hn']; nlinarith
        exact ⟨d x - π, mem_uIcc_of_ge hb (by linarith), Or.inr rfl⟩
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
        have hb : d x + π ≤ d y := by rw [hn']; nlinarith
        exact ⟨d x + π, mem_uIcc_of_le (by linarith) hb, Or.inl rfl⟩
    obtain ⟨w, hw, hw'⟩ := hmid
    obtain ⟨z, -, hzw⟩ := intermediate_value_uIcc hdc.continuousOn hw
    have h2 := hcis z
    rw [hzw] at h2
    have h3 : cis w = -cis (d x) := by
      unfold cis
      rcases hw' with rfl | rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      · push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [h3, hcis x] at h2
    norm_num at h2
  refine ⟨d 0, fun r hr T hT hfirst => ?_⟩
  have hmemT : φ (k T) ∈ radTimes A r := by
    refine ⟨Ioo_subset_Icc_self (hin T), mem_radiusSet.2 ?_⟩
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    change ‖Complex.exp (a.pos T)‖ = r
    rw [Complex.norm_exp, hT, Real.exp_log hr]
  have hFR : A.firstRadius r = φ (k T) := by
    rw [firstRadius_eq ⟨_, hmemT⟩]
    refine IsLeast.csInf_eq ⟨hmemT, fun s hs => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surj hs.1
    obtain ⟨hsp, hsn⟩ := mem_radiusSet.1 hs.2
    rw [hrun u hu] at hsp hsn
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
      · rw [← h, lineCurve_zero] at hsn
        have : ‖value (pt 0)‖ = 0 := norm_zero
        exact hr.ne (this.symm.trans hsn)
      · rw [h, lineCurve_one] at hsp
        exact hsp rfl
    rw [lineCurve_mid _ hu'] at hsn
    change ‖Complex.exp (a.pos (lt u))‖ = r at hsn
    rw [Complex.norm_exp] at hsn
    have hre : (a.pos (lt u)).re = Real.log r := by rw [← hsn, Real.log_exp]
    have hTu : T ≤ lt u := not_lt.1 fun h => (hfirst _ h).ne hre
    have hkT : k T ≤ u := by
      refine (lt_strictMono.le_iff_le (hkI T) hu').1 ?_
      rw [hkl]
      exact hTu
    exact hφ.mono (Ioo_subset_Icc_self (hkI T)) hu hkT
  rw [hFR]
  refine ⟨hin T, ?_⟩
  have := hconst T 0
  simp only [hd] at this ⊢
  linarith

/-- A proper line reaches each vertical for a first time. -/
theorem exists_first {f : ℝ → ℂ} (hf : ProperLine f) (L : ℝ) :
    ∃ T, (f T).re = L ∧ ∀ x < T, (f x).re < L := by
  have hc : Continuous fun t => (f t).re := Complex.continuous_re.comp hf.cont
  obtain ⟨t0, h0⟩ := (hf.lo.eventually_le_atBot L).exists
  obtain ⟨t1, h1, h01⟩ := ((hf.hi.eventually_ge_atTop L).and (eventually_ge_atTop t0)).exists
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc h01 hc.continuousOn ⟨h0, h1⟩
  have hK : IsCompact {t | (f t).re = L} := by
    have h := hf.isCompact_pre L L
    simpa only [Icc_self, mem_singleton_iff] using h
  obtain ⟨T, hT⟩ := hK.exists_isLeast ⟨u, hu⟩
  refine ⟨T, hT.1, fun x hx => ?_⟩
  by_contra h
  rw [not_lt] at h
  obtain ⟨t2, h2, h2x⟩ := ((hf.lo.eventually_le_atBot L).and (eventually_le_atBot x)).exists
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc h2x hc.continuousOn ⟨h2, h⟩
  exact absurd (hT.2 hwL) (not_le.2 (hw.2.trans_lt hx))

end IGBlueprint.Piece

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! ### Every proper curve reaches every radius -/

theorem radTimes_nonempty {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    (radTimes A r).Nonempty := by
  by_contra h
  set U : Set Sph := ((↑) : ℂ → Sph) '' Metric.ball 0 r with hU
  set V : Set Sph := (((↑) : ℂ → Sph) '' Metric.closedBall 0 r)ᶜ with hV
  have hUo : IsOpen U := OnePoint.isOpenMap_coe _ isOpen_ball
  have hVo : IsOpen V :=
    ((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint U V := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ hy
    exact hy ⟨z, ball_subset_closedBall hz, rfl⟩
  have hcover : A.run '' Icc 0 1 ⊆ U ∪ V := by
    rintro y ⟨t, ht, rfl⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨z, hz, he⟩ := not_not.1 hc.2
    have hnr : ¬ ‖z‖ < r := fun h' => hc.1 ⟨z, by simpa using h', he⟩
    have hzr : ‖z‖ = r := le_antisymm (by simpa using hz) (not_lt.1 hnr)
    exact h ⟨t, ht, ⟨z, hzr, he⟩⟩
  have h0 : (A.run '' Icc 0 1 ∩ U).Nonempty := by
    refine ⟨A.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, ?_⟩
    have e : A.run 0 = pt 0 := hA.1
    rw [e]
    exact ⟨0, mem_ball_self hr, rfl⟩
  have hsub := (isPreconnected_Icc.image A.run
    (N17_2Window.continuous_run A).continuousOn).subset_left_of_subset_union hUo hVo hdisj hcover h0
  obtain ⟨z, -, hz⟩ := hsub (mem_image_of_mem A.run (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩))
  have e : A.run 1 = pole := hA.2.1
  rw [e] at hz
  exact OnePoint.coe_ne_infty _ hz

theorem radius_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ radTimes A r ∧ A.firstRadius r ∈ Ioo (0 : ℝ) 1 := by
  have hne := radTimes_nonempty hA hr
  have hm : A.firstRadius r ∈ radTimes A r := by
    rw [firstRadius_eq hne]
    exact (compact_radTimes A r).sInf_mem hne
  refine ⟨hm, hm.1.1.lt_of_ne fun h => ?_, hm.1.2.lt_of_ne fun h => ?_⟩
  · have h2 := (mem_radiusSet.1 hm.2).2
    have e : A.run 0 = pt 0 := hA.1
    rw [← h, e] at h2
    have h3 : ‖value (pt 0)‖ = 0 := norm_zero
    exact hr.ne (h3.symm.trans h2)
  · have h2 := (mem_radiusSet.1 hm.2).1
    have e : A.run 1 = pole := hA.2.1
    rw [h, e] at h2
    exact h2 rfl

theorem radius_mono {A : Curve} (hA : A ∈ properCurves) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    A.firstRadius s ≤ A.firstRadius r := by
  have h := radius_mem hA (hs.trans_le hsr)
  obtain ⟨t, ht, htm⟩ := exists_modulus hA h.1 h.2.2 hs hsr
  rw [firstRadius_eq ⟨t, htm⟩]
  exact (csInf_le (compact_radTimes A s).bddBelow htm).trans ht.2

/-- The first time at a radius depends continuously on the radius from the left. -/
theorem tendsto_radius {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s => A.firstRadius s) (𝓝[<] r) (𝓝 (A.firstRadius r)) := by
  have hR := radius_mem hA hr
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [Ioo_mem_nhdsLT hr] with s hs
      exact ha0.trans (radius_mem hA hs.1).2.1
    have ha1 : a < 1 := ha.trans hR.2.2
    have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 a) := by
      intro t ht
      have hne : A.run t ≠ pole := by
        rcases ht.1.eq_or_lt with h | h
        · have e : A.run 0 = pt 0 := hA.1
          rw [← h, e]; exact OnePoint.coe_ne_infty _
        · exact (proper_run hA ⟨h, ht.2.trans_lt ha1⟩).2
      have hv : ContinuousAt value (A.run t) := by
        revert hne
        induction A.run t using OnePoint.rec with
        | infty => exact fun h => absurd rfl h
        | coe z => exact fun _ => OnePoint.continuousAt_coe.2 continuousAt_id
      exact (hv.comp_continuousWithinAt
        (N17_2Window.continuous_run A).continuousWithinAt).norm
    obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 ha0) hcont
    have hm : ‖value (A.run t0)‖ < r := by
      by_contra h
      rw [not_lt] at h
      have ht01 : t0 < 1 := ht0.2.trans_lt ha1
      have hsub : Icc 0 t0 ⊆ Icc 0 a := Icc_subset_Icc le_rfl ht0.2
      have hz : ‖value (A.run 0)‖ = 0 := by
        have e : A.run 0 = pt 0 := hA.1
        rw [e]; exact norm_zero
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht0.1 (hcont.mono hsub)
        (show r ∈ Icc ‖value (A.run 0)‖ ‖value (A.run t0)‖ from ⟨by rw [hz]; exact hr.le, h⟩)
      have htm : t ∈ radTimes A r := by
        refine ⟨⟨ht.1, (ht.2.trans ht01.le)⟩, mem_radiusSet.2 ⟨?_, he⟩⟩
        rcases ht.1.eq_or_lt with h' | h'
        · have e : A.run 0 = pt 0 := hA.1
          rw [← h', e]; exact OnePoint.coe_ne_infty _
        · exact (proper_run hA ⟨h', ht.2.trans_lt ht01⟩).2
      have h1 : A.firstRadius r ≤ t := by
        rw [firstRadius_eq ⟨t, htm⟩]
        exact csInf_le (compact_radTimes A r).bddBelow htm
      exact absurd (h1.trans (ht.2.trans ht0.2)) (not_le.2 ha)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hm hr)] with s hs
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs.1
    by_contra h
    rw [not_lt] at h
    have hRs := radius_mem hA hs0
    have h1 := hmax (show A.firstRadius s ∈ Icc (0 : ℝ) a from ⟨hRs.2.1.le, h⟩)
    have h2 := (mem_radiusSet.1 hRs.1.2).2
    exact absurd ((le_max_left _ _).trans_lt hs.1) (not_lt.2 (h2 ▸ h1))
  · filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    exact (radius_mono hA hs.1 hs.2.le).trans_lt ha

/-! ### The two curves of an ordered pair -/

/-- Between rational radii the windings of the two curves differ by at most `7`. -/
def closeSet : Set DirectedPair :=
  {x | ∀ q r : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → (r : ℝ) ∈ Ioo (0 : ℝ) 1 →
    |wind x.2 (x.2.firstRadius q) (x.2.firstRadius r)
      - wind x.1 (x.1.firstRadius q) (x.1.firstRadius r)| ≤ 7}

theorem measurableSet_closeSet : MeasurableSet closeSet := by
  have e : closeSet = ⋂ q : ℚ, ⋂ r : ℚ, ⋂ _ : (q : ℝ) ∈ Ioo (0 : ℝ) 1,
      ⋂ _ : (r : ℝ) ∈ Ioo (0 : ℝ) 1, {x : DirectedPair |
        |wind x.2 (x.2.firstRadius q) (x.2.firstRadius r)
          - wind x.1 (x.1.firstRadius q) (x.1.firstRadius r)| ≤ 7} := by
    ext x; simp only [closeSet, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have h : Measurable fun c : Curve => wind c (c.firstRadius q) (c.firstRadius r) :=
    measurable_wind (measurable_radius q) (measurable_radius r)
  exact measurableSet_le (continuous_abs.measurable.comp
    ((h.comp measurable_snd).sub (h.comp measurable_fst))) measurable_const

theorem translate_pos (a : Passage) (i : ℤ) (t : ℝ) :
    (a.translate i).pos t = a.pos t + fullTurn * i * Complex.I := rfl

theorem properLine_translate {a : Passage} (ha : ProperLine a.pos) (i : ℤ) :
    ProperLine (a.translate i).pos := by
  have hre : ∀ t, ((a.translate i).pos t).re = (a.pos t).re := fun t => by
    rw [translate_pos]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (a.translate i).pos = fun t => a.pos t + fullTurn * i * Complex.I :=
      funext (translate_pos a i)
    rw [e]; exact ha.cont.add continuous_const
  · intro s t h
    rw [translate_pos, translate_pos] at h
    exact ha.inj (add_right_cancel h)
  · exact ha.lo.congr fun t => (hre t).symm
  · exact ha.hi.congr fun t => (hre t).symm

theorem mem_closeSet {p q : Passage} {x : DirectedPair} (h : orderedLifts p q x) : x ∈ closeSet := by
  obtain ⟨⟨hpl, hpA⟩, ⟨hql, hqB⟩, hord⟩ := h
  have hp := proper_of_line hpl
  have hq := proper_of_line hql
  have eA : x.1 = Curve.ofFun (lineCurve p.pos) := by rw [← hpA]; exact lift_eq hp
  have eB : x.2 = Curve.ofFun (lineCurve q.pos) := by rw [← hqB]; exact lift_eq hq
  have e0 : ∀ a : Passage, (a.translate 0).pos = a.pos := fun a => funext fun t => by
    rw [translate_pos]; simp
  obtain ⟨hab, hbc, -⟩ := hord 0
  have h1 : Above p.pos q.pos := by
    have h := hab.2.2.2
    have e : (p.translate 0).above = upSet p.pos := by
      unfold Passage.above upSet
      rw [e0 p]
    rw [e, e0 q] at h
    exact h
  have h2 : Above q.pos (p.translate 1).pos := by
    have h := hbc.2.2.2
    have e : (q.translate 0).above = upSet q.pos := by
      unfold Passage.above upSet
      rw [e0 q]
    rw [e] at h
    exact h
  have hp1 := properLine_translate hp 1
  have hAp := lifted_proper hp eA
  have hBp := lifted_proper hq eB
  obtain ⟨θA, hθA⟩ := exists_argLift hAp
  obtain ⟨θB, hθB⟩ := exists_argLift hBp
  obtain ⟨cA, hA⟩ := lifted_arg hp eA hθA
  obtain ⟨cB, hB⟩ := lifted_arg hq eB hθB
  have key : ∀ r : ℝ, 0 < r → x.1.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧
      x.2.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧
      θB (x.2.firstRadius r) - θA (x.1.firstRadius r) ∈ Icc (cB - cA) (cB - cA + 2 * π) := by
    intro r hr
    obtain ⟨Ta, hTa, hfa⟩ := exists_first hp (Real.log r)
    obtain ⟨Tb, hTb, hfb⟩ := exists_first hq (Real.log r)
    have hAr := hA r hr Ta hTa hfa
    have hBr := hB r hr Tb hTb hfb
    have hre : ∀ t, ((p.translate 1).pos t).re = (p.pos t).re := fun t => by
      rw [translate_pos]; simp
    have i1 := first_arrival hp hq h1 hTa hfa hTb hfb
    have i2 := first_arrival hq hp1 h2 hTb hfb (tg := Ta) (by rw [hre]; exact hTa)
      (fun t ht => by rw [hre]; exact hfa t ht)
    have e : ((p.translate 1).pos Ta).im = (p.pos Ta).im + 2 * π := by
      rw [translate_pos]; simp [fullTurn]
    rw [e] at i2
    refine ⟨hAr.1, hBr.1, ?_, ?_⟩
    · rw [hAr.2, hBr.2]; linarith
    · rw [hAr.2, hBr.2]; linarith
  intro s r hs hr
  obtain ⟨sA, sB, ⟨s1, s2⟩⟩ := key s hs.1
  obtain ⟨rA, rB, ⟨r1, r2⟩⟩ := key r hr.1
  rw [wind_eq hθB sB rB, wind_eq hθA sA rA, abs_le]
  have hπ := Real.pi_lt_d2
  constructor <;> linarith

/-- Under the resampling rule almost every pair is ordered in this sense. -/
theorem ae_closeSet (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, x ∈ closeSet := by
  obtain ⟨hprob, -, ⟨K, hK, hR⟩, -⟩ := hP
  have : IsProbabilityMeasure P := hprob
  obtain ⟨κ, hκ, hκK⟩ := N6_3CondPos.exists_kernel hK
  have e := N6_3CondPos.map_eq_compProd hK measurable_fst measurable_snd hκK
  have eid : P.map (fun x : DirectedPair => (x.1, x.2)) = P := Measure.map_id
  rw [eid] at e
  rw [ae_iff]
  change P closeSetᶜ = 0
  have h0 : ((P.map Prod.fst).compProd κ) closeSetᶜ = 0 := by
    rw [Measure.compProd_apply measurableSet_closeSet.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hκK, hR] with A h1 h2
    rw [h1]
    have h3 : ∀ᵐ B ∂K A, (A, B) ∈ closeSet := by
      refine h2.2.2.2.mono fun B hB => ?_
      exact mem_closeSet hB.1
    exact ae_iff.1 h3
  rwa [← e] at h0

theorem firstEndCommon_aux : IGBlueprint.Root811.FirstEndCommon := by
  intro p _ P hP
  filter_upwards [hP.2.1, ae_closeSet p P hP] with x hx hc
  rintro c ⟨θA, hθA, hlim⟩
  obtain ⟨θB, hθB⟩ := exists_argLift hx.2
  refine ⟨θB, hθB, ?_⟩
  set D : ℝ → ℝ := fun r => θB (x.2.firstRadius r) - θA (x.1.firstRadius r) with hD
  have hcont : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto D (𝓝[<] r) (𝓝 (D r)) := by
    intro r hr
    have h1 : ∀ (A : Curve), A ∈ properCurves → ∀ θ : ℝ → ℝ, A.argLift θ →
        Tendsto (fun s => θ (A.firstRadius s)) (𝓝[<] r) (𝓝 (θ (A.firstRadius r))) := by
      intro A hA θ hθ
      have hm := (radius_mem hA hr.1).2
      exact (hθ.1.continuousAt (Ioo_mem_nhds hm.1 hm.2)).tendsto.comp (tendsto_radius hA hr.1)
    exact (h1 x.2 hx.2 θB hθB).sub (h1 x.1 hx.1 θA hθA)
  have hrat : ∀ q s : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → (s : ℝ) ∈ Ioo (0 : ℝ) 1 → |D s - D q| ≤ 7 := by
    intro q s hq hs
    have h := hc q s hq hs
    rw [wind_eq hθB (radius_mem hx.2 hq.1).2 (radius_mem hx.2 hs.1).2,
      wind_eq hθA (radius_mem hx.1 hq.1).2 (radius_mem hx.1 hs.1).2] at h
    have e : D s - D q = θB (x.2.firstRadius s) - θB (x.2.firstRadius q)
        - (θA (x.1.firstRadius s) - θA (x.1.firstRadius q)) := by
      simp only [hD]; ring
    rw [e]; exact h
  have hne : ∀ r : ℝ, (comap ((↑) : ℚ → ℝ) (𝓝[<] r)).NeBot := by
    intro r
    refine comap_neBot fun t ht => ?_
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < r from hl)
    exact ⟨q, hsub ⟨hq1, hq2⟩⟩
  have hext : ∀ (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → ∀ v : ℝ,
      (∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → |D q - v| ≤ 7) → |D r - v| ≤ 7 := by
    intro r hr v h
    have := hne r
    have h1 : Tendsto (fun q : ℚ => |D q - v|) (comap ((↑) : ℚ → ℝ) (𝓝[<] r)) (𝓝 |D r - v|) :=
      (((hcont r hr).comp tendsto_comap).sub_const v).abs
    refine le_of_tendsto h1 ?_
    have h2 : ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝[<] r), (q : ℝ) ∈ Ioo (0 : ℝ) r :=
      tendsto_comap.eventually (Ioo_mem_nhdsLT hr.1)
    exact h2.mono fun q hq => h q ⟨hq.1, hq.2.trans hr.2⟩
  have hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |D r - D s| ≤ 7 := by
    intro r hr s hs
    refine hext r hr (D s) fun q hq => ?_
    rw [abs_sub_comm]
    refine hext s hs (D q) fun q' hq' => ?_
    exact hrat q q' hq hq'
  set M := |D (1/2)| + 7 with hM
  have hDM : ∀ r ∈ Ioo (0 : ℝ) 1, |D r| ≤ M := by
    intro r hr
    have h := hbound r hr (1/2) ⟨by norm_num, by norm_num⟩
    have h2 := abs_sub_abs_le_abs_sub (D r) (D (1/2))
    linarith
  have hlog : Tendsto (fun r => (Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hsmall : Tendsto (fun r => -(AnnularCut.γ p) * D r / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => |AnnularCut.γ p| * M * |(Real.log r)⁻¹|) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hDM r hr) (abs_nonneg _)) (abs_nonneg _)
    · have h := (hlog.abs).const_mul (|AnnularCut.γ p| * M)
      rwa [abs_zero, mul_zero] at h
  have h := hlim.add hsmall
  rw [add_zero] at h
  refine h.congr fun r => ?_
  simp only [hD]
  ring

end IGBlueprint.Piece

namespace IGBlueprint.Root811

attribute [-instance] curveTopology

theorem firstEndCommon : FirstEndCommon := by
  exact IGBlueprint.Piece.firstEndCommon_aux

end IGBlueprint.Root811
