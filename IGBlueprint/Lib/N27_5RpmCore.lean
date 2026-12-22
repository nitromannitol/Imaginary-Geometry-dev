import IGBlueprint.Lib.N43_1FinRepM

/-!
# Node 27.5: `RepF` is a Borel relation

`measurableSet_repF`: for an open set `O` the pairs `(c, e)` with `RepF O c e` form a Borel set. The time `s` of a
witness may be moved up to a rational number (`shift`). For a given `s` the times `t`, `t'` are unique
(`times_unique`), so the pairs with a witness at `s` are an injective projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_5Rpm

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.StrongMarkov

local notation "I" => unitInterval

variable {O : Set Sph} {p q : RawCurve} {s t t' : ℝ}

/-- **The time `s` of a witness may be moved up while the first piece stays in `O`.** -/
theorem shift (h : Wit O p q s t t') (hi : InjOn (ex p) I) (hN : New q t t') {s' : ℝ} (hs : s ≤ s')
    (hs1 : s' < 1) (hO : ex p '' Icc 0 s' ⊆ O) : ∃ t₁, Wit O p q s' t₁ t' ∧ New q t₁ t' := by
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h5 : 0 < 1 - s := by linarith
  have hs0 : 0 < s := lt_of_le_of_ne h.hs.1 fun h2 => h.ne0 (by rw [← h2])
  have ht0 : 0 < t := lt_of_le_of_ne h.ht.1 fun h2 => h.ne0' (by rw [← h2])
  have hs'I : s' ∈ I := ⟨hs0.le.trans hs, hs1.le⟩
  have hP : 0 < Curve.clock (partOf p s 1) 1 := by
    refine clock_pos_of_ne (x := 0) (y := 1) ?_
    rw [ex_partOf _ h0I, ex_partOf _ h1I]
    simpa using h.ne1
  have hQ : 0 < Curve.clock (partOf q t t') 1 := by
    refine clock_pos_of_ne (x := 0) (y := 1) ?_
    rw [ex_partOf _ h0I, ex_partOf _ h1I]
    simpa [← h.ends.1, ← h.ends.2] using h.ne1
  let x : ℝ := (s' - s) / (1 - s)
  have hx : x ∈ I := ⟨div_nonneg (by linarith) h5.le, (div_le_one h5).2 (by linarith)⟩
  have hxs : s + (1 - s) * x = s' := by simp only [x]; field_simp; ring
  obtain ⟨y, hy, hxy⟩ := exists_phr hQ zero_le_one (y := phr (partOf p s 1) x)
    (by rw [phr_zero hQ, phr_one hQ]; exact phr_mem _ _)
  have htt := h.lt
  have hle : t ≤ t + (t' - t) * y := by nlinarith [hy.1]
  have hle' : t + (t' - t) * y ≤ t' := by nlinarith [hy.2]
  have e1 : Curve.ofRaw (partOf p s' 1) = Curve.ofRaw (partOf q (t + (t' - t) * y) t') := by
    have a1 := ofRaw_part hP hx h1I hx.2
    have a2 := ofRaw_part hQ hy h1I hy.2
    rw [phr_one hP, partOf_partOf _ hx h1I, hxs] at a1
    rw [phr_one hQ, hxy, ← h.eq, partOf_partOf _ hy h1I] at a2
    have a3 := a1.symm.trans a2
    simpa using a3
  have e2 : ex (partOf q t t') '' Icc 0 y = ex (partOf p s 1) '' Icc 0 x := by
    rw [← image_phr hP hx.1, ← image_phr hQ hy.1, phr_zero hP, phr_zero hQ, hxy, h.eq]
  refine ⟨t + (t' - t) * y, ⟨hs'I, ⟨ht0.le.trans hle, hle'.trans h.ht'.2⟩, h.ht', hle', hO, ?_, ?_, ?_, ?_,
    e1⟩, hN.1.mono (Icc_subset_Icc_left hle), ?_⟩
  · exact fun h2 => (hs0.trans_le hs).ne' (hi hs'I h0I h2)
  · exact fun h2 => hs1.ne (hi hs'I h1I h2)
  · rintro _ ⟨u, hu, rfl⟩
    rcases le_total u t with h2 | h2
    · exact h.inO' ⟨u, ⟨hu.1, h2⟩, rfl⟩
    · have h3 : 0 < t' - t := by linarith
      have hz : (u - t) / (t' - t) ∈ Icc 0 y :=
        ⟨div_nonneg (by linarith) h3.le, (div_le_iff₀ h3).2 (by linarith [hu.2])⟩
      have h4 : ex (partOf q t t') ((u - t) / (t' - t)) = ex q u := by
        rw [ex_partOf _ ⟨hz.1, hz.2.trans hy.2⟩]
        congr 1; field_simp; ring
      have h6 : ex q u ∈ ex (partOf p s 1) '' Icc 0 x := e2 ▸ ⟨_, hz, h4⟩
      obtain ⟨v, hv, hv'⟩ := h6
      rw [ex_partOf _ ⟨hv.1, hv.2.trans hx.2⟩] at hv'
      rw [← hv']
      exact hO ⟨_, ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩, rfl⟩
  · exact fun h2 => disjoint_left.1 hN.2 ⟨0, ⟨le_rfl, ht0⟩, rfl⟩ ⟨_, ⟨hle, hle'⟩, h2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rcases lt_or_ge u t with h2 | h2
    · exact disjoint_left.1 hN.2 ⟨u, ⟨hu.1, h2⟩, rfl⟩ ⟨v, ⟨hle.trans hv.1, hv.2⟩, hvu⟩
    · have h3 := hN.1 ⟨hle.trans hv.1, hv.2⟩ ⟨h2, hu.2.le.trans hle'⟩ hvu
      exact (hu.2.trans_le hv.1).ne' h3

/-- A witness may be taken at a rational time. -/
theorem rawF_iff (hO : IsOpen O) : RawF O p q ↔ InjOn (ex p) I ∧ ∃ r : ℚ, ∃ t t', Wit O p q r t t' ∧ New q t t' := by
  refine ⟨fun ⟨hi, s, t, t', h, hN⟩ => ⟨hi, ?_⟩, fun ⟨hi, r, t, t', h⟩ => ⟨hi, r, t, t', h⟩⟩
  have hs1 : s < 1 := lt_of_le_of_ne h.hs.2 fun h2 => h.ne1 (by rw [h2])
  have h1 : ex p ⁻¹' O ∈ 𝓝 s := (hO.preimage (continuous_ex p)).mem_nhds (h.inO ⟨s, ⟨h.hs.1, le_rfl⟩, rfl⟩)
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨1, hs1⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min hu hs1)
  refine ⟨r, ?_⟩
  obtain ⟨t₁, h2⟩ := shift h hi hN hr.le (hr'.trans_le (min_le_right _ _)) (by
    rintro _ ⟨v, hv, rfl⟩
    rcases le_total v s with h3 | h3
    · exact h.inO ⟨v, ⟨hv.1, h3⟩, rfl⟩
    · exact hu' ⟨h3, hv.2.trans_lt (hr'.trans_le (min_le_left _ _))⟩)
  exact ⟨t₁, t', h2⟩

theorem fst_unique {a b b' : ℝ} (ha : 0 ≤ a) (hb : b ≤ b') (hN' : New q b b')
    (h : ex q a = ex q b) : b ≤ a := by
  by_contra h1
  exact disjoint_left.1 hN'.2 ⟨a, ⟨ha, not_le.1 h1⟩, rfl⟩ ⟨b, ⟨le_rfl, hb⟩, h.symm⟩

/-- **The times on `q` are unique.** -/
theorem times_unique {a a' b b' : ℝ} (h : Wit O p q s a a') (hN : New q a a') (h' : Wit O p q s b b')
    (hN' : New q b b') : a = b ∧ a' = b' := by
  have e1 : ex q a = ex q b := h.ends.1.symm.trans h'.ends.1
  have e2 : ex q a' = ex q b' := h.ends.2.symm.trans h'.ends.2
  obtain rfl : a = b := le_antisymm (fst_unique h'.ht.1 h.le hN e1.symm)
    (fst_unique h.ht.1 h'.le hN' e1)
  refine ⟨rfl, ?_⟩
  rcases le_total a' b' with h1 | h1
  · exact hN'.1 ⟨h.le, h1⟩ ⟨h'.le, le_rfl⟩ e2
  · exact hN.1 ⟨h.le, le_rfl⟩ ⟨h'.le, h1⟩ e2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem measurableSet_inj [MeasurableSpace RawCurve] [BorelSpace RawCurve] :
    MeasurableSet {p : RawCurve | InjOn (ex p) I} := by
  let U : Set (RawCurve × ℝ × ℝ) := {z | z.2.1 ≠ z.2.2}
  let C : Set (RawCurve × ℝ × ℝ) := {z | ex z.1 z.2.1 = ex z.1 z.2.2}
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hC : IsClosed C := isClosed_eq (continuous_ev.comp (by fun_prop : Continuous
    fun z : RawCurve × ℝ × ℝ => (z.1, z.2.1))) (continuous_ev.comp (by fun_prop : Continuous
    fun z : RawCurve × ℝ × ℝ => (z.1, z.2.2)))
  convert (measurableSet_proj (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    hU hC).compl using 1
  ext p
  constructor
  · rintro h ⟨⟨x, y⟩, ⟨hx, hy⟩, h1, h2⟩; exact h1 (h hx hy h2)
  · intro h x hx y hy hxy
    by_contra h1
    exact h ⟨(x, y), ⟨hx, hy⟩, h1, hxy⟩

/-- The common piece is new: a Borel condition on the curve and the times. -/
theorem measurableSet_new [MeasurableSpace RawCurve] [BorelSpace RawCurve] :
    MeasurableSet {z : RawCurve × ℝ × ℝ | z.2.1 ∈ I ∧ z.2.2 ∈ I ∧ New z.1 z.2.1 z.2.2} := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have c1 : Continuous fun w : (RawCurve × ℝ × ℝ) × ℝ × ℝ => ex w.1.1 w.2.1 :=
    continuous_ev.comp (by fun_prop : Continuous fun w : (RawCurve × ℝ × ℝ) × ℝ × ℝ => (w.1.1, w.2.1))
  have c2 : Continuous fun w : (RawCurve × ℝ × ℝ) × ℝ × ℝ => ex w.1.1 w.2.2 :=
    continuous_ev.comp (by fun_prop : Continuous fun w : (RawCurve × ℝ × ℝ) × ℝ × ℝ => (w.1.1, w.2.2))
  let U₁ : Set ((RawCurve × ℝ × ℝ) × ℝ × ℝ) := {w | w.2.1 ≠ w.2.2}
  let U₂ : Set ((RawCurve × ℝ × ℝ) × ℝ × ℝ) := {w | w.2.1 < w.1.2.1}
  let D : Set ((RawCurve × ℝ × ℝ) × ℝ × ℝ) := {w | w.1.2.1 ≤ w.2.2 ∧ w.2.2 ≤ w.1.2.2 ∧
    ex w.1.1 w.2.1 = ex w.1.1 w.2.2}
  let C : Set ((RawCurve × ℝ × ℝ) × ℝ × ℝ) := {w | w.1.2.1 ≤ w.2.1 ∧ w.2.1 ≤ w.1.2.2} ∩ D
  have hU₁ : IsOpen U₁ := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hU₂ : IsOpen U₂ := isOpen_lt (by fun_prop) (by fun_prop)
  have l1 : IsClosed {w : (RawCurve × ℝ × ℝ) × ℝ × ℝ | w.1.2.1 ≤ w.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have l2 : IsClosed {w : (RawCurve × ℝ × ℝ) × ℝ × ℝ | w.2.2 ≤ w.1.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have l3 : IsClosed {w : (RawCurve × ℝ × ℝ) × ℝ × ℝ | w.1.2.1 ≤ w.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have l4 : IsClosed {w : (RawCurve × ℝ × ℝ) × ℝ × ℝ | w.2.1 ≤ w.1.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hD : IsClosed D := l1.inter (l2.inter (isClosed_eq c1 c2))
  have hC : IsClosed C := (l3.inter l4).inter hD
  have m1 : MeasurableSet {z : RawCurve × ℝ × ℝ | z.2.1 ∈ I ∧ z.2.2 ∈ I} :=
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun z : RawCurve × ℝ × ℝ => z.2.1)).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous fun z : RawCurve × ℝ × ℝ => z.2.2))).measurableSet
  convert (m1.inter (measurableSet_proj hK hU₁ hC).compl).inter (measurableSet_proj hK hU₂ hD).compl using 1
  ext ⟨q, t, t'⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨x, y⟩, -, a1, ⟨a2, a3⟩, a4, a5, a6⟩
      exact a1 (h3 ⟨a2, a3⟩ ⟨a4, a5⟩ a6)
    · rintro ⟨⟨x, y⟩, ⟨hx, -⟩, a1, a4, a5, a6⟩
      exact disjoint_left.1 h4 ⟨x, ⟨hx.1, a1⟩, rfl⟩ ⟨y, ⟨a4, a5⟩, a6.symm⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun x hx y hy hxy => ?_, disjoint_left.2 ?_⟩
    · by_contra h5
      exact h3 ⟨(x, y), ⟨⟨h1.1.trans hx.1, hx.2.trans h2.2⟩, ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩⟩, h5, hx,
        hy.1, hy.2, hxy⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      exact h4 ⟨(x, y), ⟨⟨hx.1, hx.2.le.trans h1.2⟩, ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩⟩, hx.2, hy.1, hy.2,
        hxy.symm⟩

/-- The witnesses at a given time `s`. -/
theorem measurableSet_wit [MeasurableSpace RawCurve] [BorelSpace RawCurve] (hO : IsOpen O) (s : ℝ) :
    MeasurableSet {z : (RawCurve × RawCurve) × ℝ × ℝ | Wit O z.1.1 z.1.2 s z.2.1 z.2.2 ∧
      New z.1.2 z.2.1 z.2.2} := by
  by_cases hs : s ∈ I
  swap
  · convert MeasurableSet.empty using 1
    exact eq_empty_of_forall_notMem fun z hz => hs hz.1.hs
  let U : Set ((RawCurve × RawCurve) × ℝ × ℝ) := {z | MapsTo (partOf z.1.1 0 s) univ O ∧
    ex z.1.1 s ≠ ex z.1.1 0 ∧ ex z.1.1 s ≠ ex z.1.1 1 ∧
    MapsTo (partOf z.1.2 0 z.2.1) univ O ∧ ex z.1.2 z.2.1 ≠ ex z.1.2 0}
  let C : Set ((RawCurve × RawCurve) × ℝ × ℝ) := {z | z.2.1 ≤ z.2.2 ∧
    Curve.ofRaw (partOf z.1.1 s 1) = Curve.ofRaw (partOf z.1.2 z.2.1 z.2.2)}
  have ev1 : ∀ a : ℝ, Continuous fun z : (RawCurve × RawCurve) × ℝ × ℝ => ex z.1.1 a := fun a =>
    continuous_ev.comp (by fun_prop : Continuous fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.1, a))
  have hop : IsOpen {p : RawCurve | MapsTo p univ O} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
    · exact hop.preimage (continuous_partOf.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.1, (0 : ℝ), s)))
    · exact isOpen_ne_fun (ev1 s) (ev1 0)
    · exact isOpen_ne_fun (ev1 s) (ev1 1)
    · exact hop.preimage (continuous_partOf.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.2, (0 : ℝ), z.2.1)))
    · exact isOpen_ne_fun (continuous_ev.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.2, z.2.1))) (continuous_ev.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.2, (0 : ℝ))))
  have l1 : IsClosed {z : (RawCurve × RawCurve) × ℝ × ℝ | z.2.1 ≤ z.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hC : IsClosed C := by
    refine l1.inter (isClosed_eq ?_ ?_)
    · exact CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.1, s, (1 : ℝ))))
    · exact CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp (by fun_prop : Continuous
        fun z : (RawCurve × RawCurve) × ℝ × ℝ => (z.1.2, z.2.1, z.2.2)))
  have hN := (by fun_prop : Continuous fun z : (RawCurve × RawCurve) × ℝ × ℝ =>
    (z.1.2, z.2.1, z.2.2)).measurable measurableSet_new
  convert (hU.measurableSet.inter hC.measurableSet).inter hN using 1
  ext ⟨⟨p, q⟩, t, t'⟩
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨⟨⟨(image_iff hs.1).1 h.inO, h.ne0, h.ne1, (image_iff h.ht.1).1 h.inO', h.ne0'⟩, h.le, h.eq⟩,
      h.ht, h.ht', hn⟩
  · rintro ⟨⟨⟨a1, a2, a3, a4, a5⟩, b1, b2⟩, h1, h2, hn⟩
    exact ⟨⟨hs, h1, h2, b1, (image_iff hs.1).2 a1, a2, a3, (image_iff h1.1).2 a4, a5, b2⟩, hn⟩

/-- **The representation relation of simple curves is Borel.** -/
theorem measurableSet_repF (hO : IsOpen O) : MeasurableSet {x : Curve × Curve | RepF O x.1 x.2} := by
  borelize RawCurve
  have hsc : SecondCountableTopology RawCurve := inferInstance
  have hP : PolishSpace RawCurve := inferInstance
  have key : MeasurableSet {y : RawCurve × RawCurve | RawF O y.1 y.2} := by
    convert (measurableSet_inj.preimage measurable_fst).inter (MeasurableSet.iUnion fun r : ℚ =>
      (measurableSet_wit hO r).image_of_measurable_injOn (measurable_fst :
        Measurable (Prod.fst : (RawCurve × RawCurve) × ℝ × ℝ → RawCurve × RawCurve)) ?_) using 1
    · ext ⟨p, q⟩
      refine (rawF_iff hO).trans (and_congr Iff.rfl ?_)
      simp only [mem_iUnion, mem_image]
      exact exists_congr fun r => ⟨fun ⟨t, t', h⟩ => ⟨((p, q), t, t'), h, rfl⟩, by
        rintro ⟨⟨⟨p', q'⟩, t, t'⟩, h, h1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨t, t', h⟩⟩
    · rintro ⟨y, t, t'⟩ ⟨h, hn⟩ ⟨y', u, u'⟩ ⟨h', hn'⟩ (rfl : y = y')
      obtain ⟨rfl, rfl⟩ := times_unique h hn h' hn'
      rfl
  exact ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_snd)) key

end IGBlueprint.Lib.N27_5Rpm
