import IGBlueprint.Lib.N81_2FinTipA

/-!
# Single tips at a generic capacity, part 2

`singleTips_of_xone`: the single tips from the one statement `XoneFibre` on the first curve.

Taken over from `78.1/SingleTips.lean` of the other group (lines 584 to 1191), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N78_Tips
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib
open ProbabilityTheory
open IGBlueprint.Lib.N77_1Fin

/-! ### The bad events and the lifts -/

theorem line_closed {f : ℝ → ℂ} (h : N29_1.ProperLine f) : IsClosed (range f) := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩).isClosedMap.isClosed_range
  rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_sup.2 ⟨h.tendsto_norm_atBot, h.tendsto_norm_atTop⟩

/-- A line is not mapped into itself by a nontrivial turn. -/
theorem turn_zero {f : ℝ → ℂ} (h : N29_1.ProperLine f) {m : ℤ} (hm : ∀ z ∈ range f, deck m z ∈ range f) : m = 0 := by
  by_contra hm0
  have key : ∀ j : ℕ, deck (m * j) (f 0) ∈ range f := by
    intro j
    induction j with
    | zero => simp [deck]
    | succ j ih =>
      have := hm _ ih
      rwa [show deck m (deck (m * j) (f 0)) = deck (m * (j + 1 : ℕ)) (f 0) by simp [deck]; ring] at this
  have hb := bounded_lifts h (f 0)
  have hmem : ∀ j : ℕ, -(m * j) ∈ {k : ℤ | f 0 - (k : ℂ) * (2 * π * Complex.I) ∈ range f} := by
    intro j
    show f 0 - ((-(m * j) : ℤ) : ℂ) * (2 * π * Complex.I) ∈ range f
    rw [show f 0 - ((-(m * j) : ℤ) : ℂ) * (2 * π * Complex.I) = deck (m * j) (f 0) by
      simp [deck, fullTurn]; ring]
    exact key j
  obtain ⟨u, hu⟩ := hb.1
  obtain ⟨l, hl⟩ := hb.2
  have hj := hu (hmem (u.natAbs + l.natAbs + 1))
  have hj' := hl (hmem (u.natAbs + l.natAbs + 1))
  set j : ℕ := u.natAbs + l.natAbs + 1 with hjd
  have h1 : (j : ℤ) ≤ |m * j| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hm0)
  rcases le_total 0 (m * j) with h2 | h2
  · rw [abs_of_nonneg h2] at h1; omega
  · rw [abs_of_nonpos h2] at h1; omega

/-- The sheets of two ordered pairs of lines agree. -/
theorem align {f g a b : ℝ → ℂ} (h : Core f g) (h' : Core a b) (n m : ℤ) (o o' : ℝ ≃o ℝ) (hf : f = deck n ∘ a ∘ o)
    (hg : g = deck m ∘ b ∘ o') : m = n := by
  have h1 := (h.trans (-n)).time o.symm o'.symm
  rw [hf, hg] at h1
  have e1 : (deck (-n) ∘ deck n ∘ a ∘ o) ∘ o.symm = a := funext fun t => by simp [deck]
  have e2 : (deck (-n) ∘ deck m ∘ b ∘ o') ∘ o'.symm = deck (m - n) ∘ b := funext fun t => by simp [deck]; ring
  rw [e1, e2] at h1
  have := h'.sheet h1
  omega

/-- The other order of the same pair. -/
theorem core_swap {f g : ℝ → ℂ} (h : Core f g) : Core g (deck 1 ∘ f) := by
  have h1 := h.trans 1
  exact ⟨h.lg, h1.lf, h.hi, h1.lo, h.n2, h1.n1⟩

theorem not_FBad {A B : Curve} {s : ℝ} {a b : Passage} (hab : Core a.pos b.pos) (ha : a.lifts A) (hb : b.lifts B)
    (hL : Lined A) (hF : ∀ z ∈ range b.pos, Complex.exp z = (coordinateRay' A).η s →
      z ∈ range a.pos ∧ z - 2 * π * Complex.I ∈ range a.pos) : ¬FBad ((A, B), s) := by
  rintro ⟨⟨⟨f, g⟩, y, t⟩, ⟨hfg, hA, hB⟩, hy, hrun, hbad⟩
  dsimp only at hfg hA hB hy hrun hbad
  obtain ⟨κ, hκ, hg, hp, -⟩ := hL.kap
  have hyk := (cap_iff hκ hg hp s y).1 hy
  have hA' : (passOf f).lifts A := by rw [hA]; exact pass_lifts hfg.lf
  have hB' : (passOf g).lifts B := by rw [hB]; exact pass_lifts hfg.lg
  obtain ⟨n, o, ho⟩ := lift_unique ha hA'
  obtain ⟨m, o', ho'⟩ := lift_unique hb hB'
  change ⇑f = deck n ∘ a.pos ∘ o at ho
  change ⇑g = deck m ∘ b.pos ∘ o' at ho'
  have hmn := align hfg hab n m o o' ho ho'
  subst hmn
  have hz : g t = deck m (b.pos (o' t)) := by rw [ho']; rfl
  have hr : A.run y = pt ((coordinateRay' A).η s) := by
    have := hκ.run s
    rw [hp] at this
    rw [hyk, this]
  have hexp : Complex.exp (b.pos (o' t)) = (coordinateRay' A).η s := by
    rw [← show Complex.exp (deck m (b.pos (o' t))) = Complex.exp (b.pos (o' t)) from
      Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by simp [deck, fullTurn]; ring⟩, ← hz]
    exact OnePoint.coe_injective (hrun.trans hr)
  obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩ := hF _ (mem_range_self _) hexp
  refine hbad ⟨⟨o.symm r1, ?_⟩, ⟨o.symm r2, ?_⟩⟩
  · rw [ho, hz]
    simp [h1]
  · rw [ho, hz]
    simp [h2, deck]
    ring

theorem not_GBad {A B : Curve} {s : ℝ} {a b : Passage} (hab : Core a.pos b.pos) (ha : a.lifts A) (hb : b.lifts B)
    {κ : ℝ → ℝ} (hκ : Kap (coordinateRay' A) κ) (hg : (coordinateRay' A).generated) (hp : (coordinateRay' A).path = A)
    (c : ℝ ≃o ℝ) (hc : ∀ t, (coordinateRay' A).η t = Complex.exp (a.pos (c t)))
    (hG : ∀ u, s < u → (coordinateRay' A).η u = (coordinateRay' A).η s →
      a.pos (c u) ∈ range b.pos ∧ a.pos (c u) + 2 * π * Complex.I ∈ range b.pos) : ¬GBad ((A, B), s) := by
  rintro ⟨⟨⟨f, g, h⟩, y, v⟩, ⟨hfg, hA, hB⟩, hh, hy, hlt, hrv, hbad⟩
  dsimp only at hfg hA hB hh hy hlt hrv hbad
  have hyk := (cap_iff hκ hg hp s y).1 hy
  have hA' : (passOf f).lifts A := by rw [hA]; exact pass_lifts hfg.lf
  have hB' : (passOf g).lifts B := by rw [hB]; exact pass_lifts hfg.lg
  obtain ⟨n, o, ho⟩ := lift_unique ha hA'
  obtain ⟨m, o', ho'⟩ := lift_unique hb hB'
  change ⇑f = deck n ∘ a.pos ∘ o at ho
  change ⇑g = deck m ∘ b.pos ∘ o' at ho'
  have hmn := align hfg hab n m o o' ho ho'
  subst hmn
  have hrun (t : ℝ) : A.run (κ t) = pt ((coordinateRay' A).η t) := by have := hκ.run t; rwa [hp] at this
  -- the lift of the run through the line `a`
  let κ' : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (fun t => ⟨κ t, hκ.mem t⟩) (fun _ _ h => hκ.mono h)
    (fun ⟨x, hx⟩ => by obtain ⟨t, ht⟩ := hκ.onto x hx; exact ⟨t, Subtype.ext ht⟩)
  let tm (v : ℝ) : ℝ := κ'.symm ⟨sig' v, sig_mem v⟩
  have htm (v : ℝ) : κ (tm v) = sig' v := congrArg Subtype.val (κ'.apply_symm_apply ⟨sig' v, sig_mem v⟩)
  have htmc : Continuous tm := κ'.symm.continuous.comp (sig_continuous.subtype_mk _)
  let h0 (v : ℝ) : ℂ := a.pos (c (tm v))
  have h0c : Continuous h0 := hab.lf.cont.comp (c.continuous.comp htmc)
  have hrun0 (v : ℝ) : pt (Complex.exp (h0 v)) = A.run (sig' v) := by rw [← htm v, hrun, hc]
  have hAc : Continuous fun v => A.run (sig' v) := by
    have : (fun v => A.run (sig' v)) = fun v => pt (Complex.exp (h0 v)) := funext fun v => (hrun0 v).symm
    rw [this]
    exact OnePoint.continuous_coe.comp (Complex.continuous_exp.comp h0c)
  have hexp : ∀ v : ℝ, Complex.exp (h v) = Complex.exp (h0 v) := by
    have : (fun v => pt (Complex.exp (h v))) = fun v => A.run (sig' v) :=
      Continuous.ext_on Rat.denseRange_cast (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp h.continuous)) hAc
        (by rintro _ ⟨q, rfl⟩; exact (hh q).1)
    exact fun v => OnePoint.coe_injective ((congrFun this v).trans (hrun0 v).symm)
  -- the lift `h` differs from it by one turn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ v, h v = deck k (h0 v) := by
    have hd : Continuous fun v => (h v - h0 v) / (2 * π * Complex.I) := (h.continuous.sub h0c).div_const _
    have hint (v : ℝ) : ∃ j : ℤ, (h v - h0 v) / (2 * π * Complex.I) = j := by
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp v)
      exact ⟨j, by rw [hj, add_sub_cancel_left, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one]⟩
    choose j hj using hint
    have hjc : Continuous j := by
      have h1 : Continuous fun v => (j v : ℝ) := by
        have : (fun v => (j v : ℝ)) = fun v => ((h v - h0 v) / (2 * π * Complex.I)).re :=
          funext fun v => by rw [hj]; simp
        rw [this]
        exact Complex.continuous_re.comp hd
      exact (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff).2 h1
    refine ⟨j 0, fun v => ?_⟩
    have h1 : j v = j 0 := PreconnectedSpace.constant inferInstance hjc
    have h2 := hj v
    rw [h1, div_eq_iff Complex.two_pi_I_ne_zero] at h2
    show h v = h0 v + fullTurn * (j 0) * Complex.I
    have h3 : (fullTurn : ℂ) = 2 * π := by simp [fullTurn]
    rw [h3]
    linear_combination h2
  have h0on : ∀ r, ∃ v, h0 v = a.pos r := by
    intro r
    obtain ⟨v, hv⟩ := sig_onto (hκ.mem (c.symm r))
    refine ⟨v, ?_⟩
    have : tm v = c.symm r := hκ.mono.injective ((htm v).trans hv)
    show a.pos (c (tm v)) = a.pos r
    rw [this, c.apply_symm_apply]
  have hkm : k = m := by
    have hcl : IsClosed {v | h v ∈ range f} := by
      refine IsClosed.preimage h.continuous (line_closed hfg.lf)
    have hall : ∀ v, h v ∈ range f := by
      intro v
      have : closure (range (Rat.cast : ℚ → ℝ)) ⊆ {v | h v ∈ range f} :=
        closure_minimal (by rintro _ ⟨q, rfl⟩; exact (hh q).2) hcl
      exact this (by rw [Rat.denseRange_cast.closure_range]; trivial)
    have := turn_zero hab.lf (m := k - m) (by
      rintro _ ⟨r, rfl⟩
      obtain ⟨v, hv⟩ := h0on r
      obtain ⟨t, ht⟩ := hall v
      rw [ho, hk v, hv] at ht
      refine ⟨o t, ?_⟩
      have e : deck m (a.pos (o t)) = deck k (a.pos r) := ht
      unfold deck at e ⊢
      push_cast
      linear_combination e)
    omega
  -- the later visit
  set u := tm v with hu
  have hsu : s < u := hκ.mono.lt_iff_lt.1 (by rw [← hyk, htm]; exact hlt)
  have hus : (coordinateRay' A).η u = (coordinateRay' A).η s := by
    have h1 := hrun u
    rw [htm, hrv, hyk, hrun] at h1
    exact (OnePoint.coe_injective h1).symm
  obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩ := hG u hsu hus
  have hz : h v = deck m (a.pos (c u)) := by rw [hk v, hkm]
  refine hbad ⟨⟨o'.symm r1, ?_⟩, ⟨o'.symm r2, ?_⟩⟩
  · rw [ho', hz]
    simp [h1]
  · rw [ho', hz]
    simp [h2, deck]
    ring

/-! ### The two fibre statements -/

/-- **(F), in the conditional law of the second curve.** For almost every time, almost every second curve with the law
`M` passes the tip of the first curve only where the lifts of the first curve pinch it. -/
def XtwoFibre (A : Curve) (M : Measure Curve) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ B ∂M, ∀ z ∈ range (relativeLift (heldLift' A) B).pos,
    Complex.exp z = (coordinateRay' A).η s →
      z ∈ range (heldLift' A).pos ∧ z - 2 * π * Complex.I ∈ range (heldLift' A).pos

/-- **(G), in the conditional law `M` of the first curve given the second curve `B`.** At every later visit of the tip
the lift of the first curve has lifts of `B` through the same point on both sides of it. -/
def XoneFibre (B : Curve) (M : Measure Curve) : Prop :=
  ∀ᵐ A ∂M, ∃ c : ℝ ≃o ℝ,
    (∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t))) ∧
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → (coordinateRay' A).η u = (coordinateRay' A).η s →
      (relativeLift (heldLift' B) A).pos (c u) ∈ range (heldLift' B).pos ∧
        (relativeLift (heldLift' B) A).pos (c u) - 2 * π * Complex.I ∈ range (heldLift' B).pos

theorem lined_of_components {p : PairParameters} {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents' p A M) : Lined A := by
  obtain ⟨B, hB⟩ := partner h
  exact ⟨_, (cuts_of_ordered hB).1, hB.1⟩

/-- **Single tips at a generic level**, from the two fibre statements. -/
theorem singleTips_of_fibre {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P)
    (hF : ∀ q : PairParameters, q.good → ∀ A M, IsProbabilityMeasure M → pairComponents' q A M → XtwoFibre A M)
    (hG : ∀ q : PairParameters, q.good → ∀ B M, IsProbabilityMeasure M → pairComponents' q.swap B M → XoneFibre B M) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ x ∂P, ∀ r : ℚ,
      singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r) := by
  have key : ∀ (q : PairParameters) (Q : Measure DirectedPair), q.good → OrderedResampling' q Q →
      XtwoForced Q ∧ LaterXoneForced Q := by
    intro q Q hq hQ
    have := hQ.1
    have hl := lifts_ordered q Q hQ
    constructor
    · obtain ⟨K0, hK0, hR⟩ := hQ.2.2.1
      obtain ⟨K, hKm, hKp, hK, hKe⟩ := given_borel hK0
      have hR' : ∀ᵐ x ∂Q, pairComponents' q x.1 (K x.1) := by
        filter_upwards [hKe, ae_of_ae_map measurable_fst.aemeasurable hR] with x h1 h2
        rwa [h1]
      have h1 : ∀ᵐ x ∂Q, ∀ᵐ s ∂(volume : Measure ℝ), ¬FBad (x, s) := by
        refine joint_ae (F := Prod.fst) (G := Prod.snd) (join := id) measurable_fst measurable_snd measurable_id
          (fun _ => rfl) hKm hK ana_fbad ?_
        filter_upwards [hR'] with x hx
        have := hKp x.1
        have hL := lined_of_components hx
        have hgood := hF q hq _ _ (hKp x.1) hx
        have h2 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ B ∂K x.1, ¬FBad ((x.1, B), s) := by
          filter_upwards [hgood] with s hs
          filter_upwards [hs, hx.2.2.2] with B hB hB'
          have ho := hB'.1
          exact not_FBad (core_of_ordered ho) ho.1 ho.2.1 hL hB
        have hn : NullMeasurableSet {z : Curve × ℝ | ¬FBad ((x.1, z.1), z.2)}
            ((K x.1).prod volume) := by
          have := (ana_fbad.comp (f := fun z : Curve × ℝ => ((x.1, z.1), z.2))
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
          have hf : NullMeasurableSet {z : Curve × ℝ | FBad ((x.1, z.1), z.2)} ((K x.1).prod volume) :=
            (this.null ((K x.1).prod (volume : Measure ℝ).toFinite)).mono_ac
              (Measure.AbsolutelyContinuous.prod .rfl (absolutelyContinuous_toFinite _))
          exact hf.compl
        exact swap_null (μ := volume) (ν := K x.1) (S := {z : ℝ × Curve | ¬FBad ((x.1, z.2), z.1)})
          (hn.preimage Measure.measurePreserving_swap.quasiMeasurePreserving) h2
      filter_upwards [h1, hl] with x hx hlx
      have hc := core_of_ordered hlx
      obtain ⟨κ, hκ, hg, hp', -⟩ := Lined.kap (A := x.1) ⟨_, (cuts_of_ordered hlx).1, hlx.1⟩
      filter_upwards [hx] with s hs z hz hexp
      by_contra hbad
      obtain ⟨t, rfl⟩ := hz
      have hrun := hκ.run s
      rw [hp'] at hrun
      refine hs ⟨⟨(⟨(heldLift' x.1).pos, hc.lf.cont⟩, ⟨(relativeLift (heldLift' x.1) x.2).pos, hc.lg.cont⟩),
        κ s, t⟩, ⟨hc, ?_, ?_⟩, (cap_iff hκ hg hp' s (κ s)).2 rfl, ?_, hbad⟩
      · exact (pack_eq hlx.1 (OrderIso.refl ℝ)).symm
      · exact (pack_eq hlx.2.1 (OrderIso.refl ℝ)).symm
      · exact (congrArg pt hexp).trans hrun.symm
    · obtain ⟨K0, hK0, hR⟩ := hQ.2.2.2
      obtain ⟨K, hKm, hKp, hK, hKe⟩ := given_borel hK0
      have hR' : ∀ᵐ x ∂Q, pairComponents' q.swap x.2 (K x.2) := by
        filter_upwards [hKe, ae_of_ae_map measurable_snd.aemeasurable hR] with x h1 h2
        rwa [h1]
      have h1 : ∀ᵐ x ∂Q, ∀ᵐ s ∂(volume : Measure ℝ), ¬GBad (x, s) := by
        refine joint_ae (F := Prod.snd) (G := Prod.fst) (join := Prod.swap) measurable_snd measurable_fst measurable_swap
          (fun _ => rfl) hKm hK ana_gbad ?_
        filter_upwards [hR'] with x hx
        have := hKp x.2
        have hgood := hG q hq _ _ (hKp x.2) hx
        filter_upwards [hgood, hx.2.2.2] with A hA hA'
        obtain ⟨c, hc, hA⟩ := hA
        have ho := hA'.1
        have hcore := core_of_ordered ho
        have hsw := core_swap hcore
        have hb : ((heldLift' x.2).translate 1).lifts x.2 := N77_2Fin.trans_lifts ho.1 1
        obtain ⟨κ, hκ, hg, hp', -⟩ := Lined.kap (A := A) ⟨_, (cuts_of_ordered ho).2, ho.2.1⟩
        filter_upwards [hA] with s hs
        refine not_GBad (A := A) (B := x.2) (a := relativeLift (heldLift' x.2) A) (b := (heldLift' x.2).translate 1)
          hsw ho.2.1 hb hκ hg hp' c hc fun u hu he => ?_
        obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩ := hs u hu he
        refine ⟨⟨r2, ?_⟩, ⟨r1, ?_⟩⟩
        · show deck 1 ((heldLift' x.2).pos r2) = _
          rw [h2]
          simp [deck, fullTurn]
        · show deck 1 ((heldLift' x.2).pos r1) = _
          rw [h1]
          simp [deck, fullTurn]
      filter_upwards [h1, hl] with x hx hlx
      have hc := core_of_ordered hlx
      obtain ⟨e, c, he, -, hη, hpe⟩ := stub_of_lift (cuts_of_ordered hlx).1 hlx.1
      obtain ⟨κ, hκ, hg, hp', -⟩ := Lined.kap (A := x.1) ⟨_, (cuts_of_ordered hlx).1, hlx.1⟩
      obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hpe
      have hηe : (coordinateRay' x.1).η = e.η := eta_unique hEg he.gen hEt he.top (hEp.trans hpe.symm)
      have hcη : ∀ t, (coordinateRay' x.1).η t = Complex.exp ((heldLift' x.1).pos (c t)) := fun t => by rw [hηe, hη]
      refine ⟨c, hcη, ?_⟩
      filter_upwards [hx] with s hs u hu hus
      by_contra hbad
      let κ' : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (fun t => ⟨κ t, hκ.mem t⟩) (fun _ _ h => hκ.mono h)
        (fun ⟨x, hx⟩ => by obtain ⟨t, ht⟩ := hκ.onto x hx; exact ⟨t, Subtype.ext ht⟩)
      let tm (v : ℝ) : ℝ := κ'.symm ⟨sig' v, sig_mem v⟩
      have htm (v : ℝ) : κ (tm v) = sig' v := congrArg Subtype.val (κ'.apply_symm_apply ⟨sig' v, sig_mem v⟩)
      have htmc : Continuous tm := κ'.symm.continuous.comp (sig_continuous.subtype_mk _)
      let h0 : Ln := ⟨fun v => (heldLift' x.1).pos (c (tm v)), hc.lf.cont.comp (c.continuous.comp htmc)⟩
      have hrun (t : ℝ) : x.1.run (κ t) = pt ((coordinateRay' x.1).η t) := by
        have := hκ.run t; rwa [hp'] at this
      obtain ⟨v, hv⟩ := sig_onto (hκ.mem u)
      have htv : tm v = u := hκ.mono.injective ((htm v).trans hv)
      refine hs ⟨⟨(⟨(heldLift' x.1).pos, hc.lf.cont⟩, ⟨(relativeLift (heldLift' x.1) x.2).pos, hc.lg.cont⟩, h0),
        κ s, v⟩, ⟨hc, ?_, ?_⟩, fun q => ⟨?_, ⟨c (tm q), rfl⟩⟩, (cap_iff hκ hg hp' s (κ s)).2 rfl, ?_, ?_, ?_⟩
      · exact (pack_eq hlx.1 (OrderIso.refl ℝ)).symm
      · exact (pack_eq hlx.2.1 (OrderIso.refl ℝ)).symm
      · show pt (Complex.exp ((heldLift' x.1).pos (c (tm q)))) = x.1.run (sig' q)
        rw [← htm q, hrun, hcη]
      · show κ s < sig' v
        rw [hv]
        exact hκ.mono hu
      · show x.1.run (sig' v) = x.1.run (κ s)
        rw [hv, hrun, hrun, hus]
      · show ¬((heldLift' x.1).pos (c (tm v)) ∈ range (relativeLift (heldLift' x.1) x.2).pos ∧
          (heldLift' x.1).pos (c (tm v)) + 2 * π * Complex.I ∈ range (relativeLift (heldLift' x.1) x.2).pos)
        rw [htv]
        exact hbad
  have h1 := key p P hp h
  have h2 := key p.swap _ (good_swap hp) (resampling_rev hp h)
  exact singleTips_of_forced hp h h1.1 h1.2 h2.1 h2.2

/-! ### (F): the second curve passes the tip only at pinches -/

section Pinch

open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open InteractingSLE.WangWu (jordanIn)

/-- A point of exactly one of the two lines lies on the boundary of a cell. -/
theorem gap_cell {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : N29_5Fin.Below f g) {w : ℂ}
    (hw : w ∈ range f ∨ w ∈ range g) (hw' : ¬(w ∈ range f ∧ w ∈ range g)) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ pk w ∈ N29_5Fin.loop f g s₀ s₁ t₀ t₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the maximal interval of one line away from the other
  have max (u v : ℝ → ℂ) (hu : ProperLine u) (hv : ProperLine v) (hwu : w ∈ range u) (hwv : w ∉ range v) :
      ∃ σ s₀ s₁, lineArc u σ = pk w ∧ 0 ≤ s₀ ∧ s₀ < σ ∧ σ < s₁ ∧ s₁ ≤ 1 ∧ lineArc u s₀ ∈ lineArc v '' Icc 0 1 ∧
        lineArc u s₁ ∈ lineArc v '' Icc 0 1 ∧ ∀ s ∈ Ioo s₀ s₁, lineArc u s ∉ lineArc v '' Icc 0 1 := by
    obtain ⟨σ, hσ, he⟩ : pk w ∈ lineArc u '' Ioo 0 1 := by
      rw [lineArc_range]; exact mem_image_of_mem _ hwu
    set P := Icc (0 : ℝ) 1 ∩ lineArc u ⁻¹' (lineArc v '' Icc 0 1) with hP
    have hPc : IsClosed P := (lineArc_continuousOn hu).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (lineArc_continuousOn hv)).isClosed
    have hσP : lineArc u σ ∉ lineArc v '' Icc 0 1 := by
      rintro ⟨t, ht, e⟩
      have htI : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (e ▸ lineArc_mem hσ)
      rw [he, lineArc_mid htI] at e
      exact hwv ⟨lt t, pk_injective e⟩
    have m0 : (0 : ℝ) ∈ P := ⟨h01, 0, h01, by rw [lineArc_zero, lineArc_zero]⟩
    have m1 : (1 : ℝ) ∈ P := ⟨h11, 1, h11, by rw [lineArc_one, lineArc_one]⟩
    have k0 : IsCompact (P ∩ Icc 0 σ) := (isCompact_Icc.of_isClosed_subset (hPc.inter isClosed_Icc) inter_subset_right)
    have k1 : IsCompact (P ∩ Icc σ 1) := (isCompact_Icc.of_isClosed_subset (hPc.inter isClosed_Icc) inter_subset_right)
    have a0 := k0.sSup_mem ⟨0, m0, le_rfl, hσ.1.le⟩
    have a1 := k1.sInf_mem ⟨1, m1, hσ.2.le, le_rfl⟩
    refine ⟨σ, sSup (P ∩ Icc 0 σ), sInf (P ∩ Icc σ 1), he, a0.2.1, ?_, ?_, a1.2.2, a0.1.2, a1.1.2, fun s hs h => ?_⟩
    · exact lt_of_le_of_ne a0.2.2 fun e => hσP (e ▸ a0.1.2)
    · exact lt_of_le_of_ne a1.2.1 fun e => hσP (e.symm ▸ a1.1.2)
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨a0.2.1.trans hs.1.le, hs.2.le.trans a1.2.2⟩
    rcases le_total s σ with hc | hc
    · exact not_lt.2 (le_csSup k0.bddAbove ⟨⟨hsI, h⟩, hsI.1, hc⟩) hs.1
    · exact not_lt.2 (csInf_le k1.bddBelow ⟨⟨hsI, h⟩, hc, hsI.2⟩) hs.2
  rcases hw with hwf | hwg
  · obtain ⟨σ, s₀, s₁, he, h0, hl, hr, h1, ⟨t₀, ht₀, e0⟩, ⟨t₁, ht₁, e1⟩, hfree⟩ :=
      max f g hf hg hwf fun h => hw' ⟨hwf, h⟩
    have hsI0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, (hl.trans hr).le.trans h1⟩
    have hsI1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans (hl.trans hr).le, h1⟩
    have htt := contact_lt hf hg hfg hsI0 ht₀ hsI1 ht₁ e0.symm e1.symm (hl.trans hr)
    refine ⟨s₀, s₁, t₀, t₁, ⟨h0, hl.trans hr, h1, ht₀.1, htt, ht₁.2, e0.symm, e1.symm,
      fun s hs t ht e => hfree s hs ⟨t, ht, e.symm⟩⟩, Or.inl ⟨σ, ⟨hl.le, hr.le⟩, he⟩⟩
  · obtain ⟨τ, t₀, t₁, he, h0, hl, hr, h1, ⟨s₀, hs₀, e0⟩, ⟨s₁, hs₁, e1⟩, hfree⟩ :=
      max g f hg hf hwg fun h => hw' ⟨h, hwg⟩
    have htI0 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, (hl.trans hr).le.trans h1⟩
    have htI1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans (hl.trans hr).le, h1⟩
    have hss : s₀ < s₁ := by
      rcases lt_trichotomy s₀ s₁ with h | h | h
      · exact h
      · exact absurd (lineArc_injOn hg htI0 htI1 (by rw [← e0, ← e1, h])) (hl.trans hr).ne
      · exact absurd (contact_lt hf hg hfg hs₁ htI1 hs₀ htI0 e1 e0 h) (not_lt.2 (hl.trans hr).le)
    refine ⟨s₀, s₁, t₀, t₁, ⟨hs₀.1, hss, hs₁.2, h0, hl.trans hr, h1, e0, e1, fun s hs t ht e => ?_⟩,
      Or.inr ⟨τ, ⟨hl.le, hr.le⟩, he⟩⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.trans hs.1.le, hs.2.le.trans hs₁.2⟩
    have h2 := contact_lt hf hg hfg hs₀ htI0 hsI ht e0 e hs.1
    have h3 := contact_lt hf hg hfg hsI ht hs₁ htI1 e e1 hs.2
    exact hfree t ⟨h2, h3⟩ ⟨s, hsI, e⟩

/-- A point of exactly one wall of the gap is a boundary point, not an end, of the lenses of one component. -/
theorem gap_lens {a c : Passage} (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hac : N29_5Fin.Below a.pos c.pos) {w : ℂ} (hw : w ∈ range a.pos ∨ w ∈ range c.pos)
    (hw' : ¬(w ∈ range a.pos ∧ w ∈ range c.pos)) :
    ∃ U, IsComp (a.gapRegion c) U ∧ ∀ l : Lens, l.incident a c → points l.dom = U →
      packed w ∈ closure l.room ∧ packed w ≠ l.entry ∧ packed w ≠ l.exit := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  obtain ⟨s₀, s₁, t₀, t₁, h, hmem⟩ := gap_cell ha hC hac hw hw'
  have hJ := h.jordan ha hC
  have hcl : pk w ∈ closure (jordanIn (N29_5Fin.loop a.pos c.pos s₀ s₁ t₀ t₁)) :=
    InteractingSLE.WangWu.mem_closure_jordanIn hJ hmem
  obtain ⟨u, hu⟩ := closure_nonempty_iff.1 ⟨_, hcl⟩
  obtain ⟨z, hz, rfl⟩ := h.inside_gap ha hC hac hu
  have hcomp := h.comp_eq ha hC hac hu
  refine ⟨connectedComponentIn (a.gapRegion c) z, ⟨z, hz, rfl⟩, fun l hl hd => ?_⟩
  have hroom : l.room = pt '' jordanIn (N29_5Fin.loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    change packed '' points l.dom = _
    rw [hd]
    change (pt ∘ pk) '' connectedComponentIn (Gap a.pos c.pos) z = _
    rw [hcomp, image_comp, image_preimage_eq_of_subset]
    exact (h.inside_gap ha hC hac).trans (image_subset_range _ _)
  refine ⟨?_, ?_⟩
  · rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn hJ)]
    exact mem_image_of_mem _ hcl
  obtain ⟨σ₀, σ₁, τ₀, τ₁, h', hen, hex, -⟩ := cell_of_incident ha hc hac hl
  have key (σ τ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (e : lineArc a.pos σ = lineArc c.pos τ) :
      packed w ≠ pt (lineArc a.pos σ) := by
    intro he
    have h1 : lineArc a.pos σ = pk w := (OnePoint.coe_injective he).symm
    have h2 : σ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hσ (h1 ▸ pk_mem w)
    have h3 : τ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hτ (e ▸ h1 ▸ pk_mem w)
    refine hw' ⟨⟨lt σ, ?_⟩, ⟨lt τ, ?_⟩⟩
    · rw [lineArc_mid h2] at h1; exact pk_injective h1
    · rw [e, lineArc_mid h3] at h1; exact pk_injective h1
  rw [hen, hex]
  exact ⟨key σ₀ τ₀ h'.s0I h'.t0I h'.opening, key σ₁ τ₁ h'.s1I h'.t1I h'.closing⟩

/-- The trace of the lens traversal contains the chart preimage of every point of the curve in the room. -/
theorem mem_traversal {l : Lens} (hv : l.valid) {q : Curve} (hq : l.crosses q) {y : Sph} (hy : y ∈ q.trace)
    (hyr : y ∈ closure l.room) : InverseOn l.chart (closure half) y ∈ (l.traversal q).trace := by
  set K := closure l.room with hK
  have hKc : IsCompact K := isClosed_closure.isCompact
  have hbij : BijOn l.chart (closure half) K := hv.2.2.2.1
  have hinv : ∀ y ∈ K, InverseOn l.chart (closure half) y ∈ closure half ∧
      l.chart (InverseOn l.chart (closure half) y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) (hbij.surjOn hy)
  have hcont : ContinuousOn (InverseOn l.chart (closure half)) K := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨l.chart '' (closure half ∩ C), ?_, ?_⟩
    · exact ((isClosed_closure.inter hC).isCompact.image_of_continuousOn
        (hv.2.2.1.mono inter_subset_left)).isClosed
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨(hinv y h2).1, h1⟩, (hinv y h2).2⟩, h2⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have : InverseOn l.chart (closure half) (l.chart x) = x := hbij.injOn (hinv _ h2).1 hx (hinv _ h2).2
      show InverseOn l.chart (closure half) (l.chart x) ∈ C
      rwa [this]
  have htr : (q.between l.entry l.exit).trace = q.trace ∩ K := hq.2.1
  have hsub : (q.between l.entry l.exit).trace ⊆ K := htr ▸ inter_subset_right
  have hmem : y ∈ (q.between l.entry l.exit).trace := htr ▸ ⟨hy, hyr⟩
  change _ ∈ ((q.between l.entry l.exit).map (InverseOn l.chart (closure half))).trace
  rw [N17_2Chart.map_eq hKc hsub hcont, N19_2.trace_ofRaw]
  rw [N7_1C.trace_eq_range] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, congrArg (InverseOn l.chart (closure half)) hu⟩

/-- A point of the closed half plane off the open one, other than `0` and `∞`, is a nonzero real. -/
theorem real_of_boundary {x : Sph} (hx : x ∈ closure half) (h : x ∉ half) (h0 : x ≠ pt 0) (h1 : x ≠ pole) :
    ∃ r : ℝ, r ≠ 0 ∧ x = realPt r := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z =>
    have hz : z ∈ closure H := by
      have := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage
        OnePoint.continuous_coe half
      have e : (fun w : ℂ => (w : OnePoint ℂ)) ⁻¹' half = H := OnePoint.coe_injective.preimage_image H
      have h' : z ∈ (fun w : ℂ => (w : OnePoint ℂ)) ⁻¹' closure half := hx
      rwa [this, e] at h'
    have him : z.im = 0 := le_antisymm (not_lt.1 fun hp => h ⟨z, hp, rfl⟩) (mem_Hbar_of_closure hz)
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [him])
    refine ⟨z.re, fun hr => h0 ?_, ?_⟩
    · show (pt z) = pt 0
      rw [← hz', hr, Complex.ofReal_zero]
    · show pt z = pt (z.re : ℂ)
      rw [hz']

theorem xtwo_fibre (p : PairParameters) (hp : p.good) (A : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p A M) : XtwoFibre A M := by
  have hL := lined_of_components h
  set a := heldLift' A with haa
  set c := a.translate 1 with hcc
  obtain ⟨B0, hB0⟩ := partner h
  have hcore := core_of_ordered hB0
  have ha : ProperLine a.pos := hcore.lf
  have hc : c.pos = deck 1 ∘ a.pos := rfl
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  have hac : N29_5Fin.Below a.pos c.pos := hcore.lo.trans hcore.hi
  obtain ⟨e, cc, he, -, hη, hpe⟩ := stub_of_lift (cuts_of_ordered hB0).1 hB0.1
  obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hpe
  have hηe : (coordinateRay' A).η = e.η := eta_unique hEg he.gen hEt he.top (hEp.trans hpe.symm)
  refine ae_of_all _ fun s => ?_
  have hηs : (coordinateRay' A).η s = Complex.exp (a.pos (cc s)) := by rw [hηe, hη]
  set w0 := a.pos (cc s) with hw0
  have key : ∀ᵐ B ∂M, ∀ k : ℤ, deck k w0 ∈ range (relativeLift a B).pos →
      deck k w0 ∈ range a.pos ∧ deck k w0 - 2 * π * Complex.I ∈ range a.pos := by
    rw [ae_all_iff]
    intro k
    set w := deck k w0 with hwk
    have hca : w ∈ range c.pos → w - 2 * π * Complex.I ∈ range a.pos := by
      rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [← ht, hc]
      simp [deck, fullTurn]
    by_cases hboth : w ∈ range a.pos ∧ w ∈ range c.pos
    · exact ae_of_all _ fun B _ => ⟨hboth.1, hca hboth.2⟩
    -- a point of the second lift is in the gap or on one of the walls
    have hwall : ∀ B, orderedLifts a (relativeLift a B) (A, B) → w ∈ range (relativeLift a B).pos →
        w ∈ range a.pos ∨ w ∈ range c.pos := by
      intro B ho hwb
      have hco := core_of_ordered ho
      obtain ⟨t, ht⟩ := hwb
      by_contra hn
      rw [not_or] at hn
      have h1 : w ∈ closure (upSet a.pos) := by
        have := hco.lo.up (hco.lg) t
        rw [ht] at this
        rw [N29_5Fin.mem_closure_upSet ha]
        exact this
      have h2 : w ∈ closure (downSet c.pos) := by
        have := hco.hi.down (hco.lg) t
        rw [ht] at this
        rw [N29_5Fin.mem_closure_downSet hC]
        exact this
      have h3 : w ∈ a.gapRegion c := by
        have m1 : w ∈ upSet a.pos := by
          by_contra hu
          have hd : w ∈ downSet a.pos := by
            have := ha.sides.2.2.2.1 ▸ (show w ∈ (range a.pos)ᶜ from hn.1)
            exact this.resolve_left hu
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ ha.sides.2.1 hd
          exact Set.disjoint_left.1 ha.sides.2.2.1 hy2 hy1
        have m2 : w ∈ downSet c.pos := by
          by_contra hd
          have hu : w ∈ upSet c.pos := by
            have := hC.sides.2.2.2.1 ▸ (show w ∈ (range c.pos)ᶜ from hn.2)
            exact this.resolve_right hd
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h2 _ hC.sides.1 hu
          exact Set.disjoint_left.1 hC.sides.2.2.1 hy1 hy2
        exact ⟨m1, m2⟩
      have hfg : N29_5Fin.Below a.pos (deck 1 ∘ a.pos) := hc ▸ hac
      have h4 := (bijOn_gap ha hfg).mapsTo (show w ∈ Gap a.pos (deck 1 ∘ a.pos) from h3)
      refine h4 (mem_insert_of_mem _ ⟨w0, mem_range_self _, ?_⟩)
      rw [hwk]
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by simp [deck, fullTurn]; ring⟩
    by_cases hon : w ∈ range a.pos ∨ w ∈ range c.pos
    swap
    · filter_upwards [h.2.2.2] with B hB hwb
      exact absurd (hwall B hB.1 hwb) hon
    obtain ⟨U, hU, hlens⟩ := gap_lens ha hc hac hon hboth
    obtain ⟨l, hl, hd⟩ := h.1 U hU
    have hv : l.valid := hl.1.1
    obtain ⟨hcl, hen, hex⟩ := hlens l hl.1 hd
    set x := InverseOn l.chart (closure half) (packed w) with hx
    have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
    have hx' : x ∈ closure half ∧ l.chart x = packed w :=
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = packed w) (hbij.surjOn hcl)
    have hnot : x ∉ half := by
      intro hxh
      have h1 : packed w ∈ packed '' points l.dom := hx'.2 ▸ hv.2.1 hxh
      obtain ⟨y, hy, e⟩ := h1
      have hyw : y = w := pk_injective (OnePoint.coe_injective e)
      rw [hyw, hd] at hy
      obtain ⟨z, -, rfl⟩ := hU
      have h2 := connectedComponentIn_subset _ _ hy
      rcases hon with h3 | h3
      · obtain ⟨t, ht⟩ := h3
        exact (range_notMem_sides ha t).1 (ht ▸ h2.1)
      · obtain ⟨t, ht⟩ := h3
        exact (range_notMem_sides hC t).2 (ht ▸ h2.2)
    obtain ⟨r, hr, hxr⟩ := real_of_boundary hx'.1 hnot (fun e => hen (by rw [← hx'.2, e]; rfl))
      (fun e => hex (by rw [← hx'.2, e]; rfl))
    have hlaw := h.2.1 l hl
    have hnull : ∀ᵐ B ∂M, realPt r ∉ (l.traversal (relativeLift a B).packedLine).trace :=
      ae_of_ae_map (p := fun c : Curve => realPt r ∉ c.trace) hlaw.1 (hlaw.2.symm ▸ N77_5Tips.word_null p hp hr)
    filter_upwards [hnull, h.2.2.2] with B hn hB hwb
    have hco := core_of_ordered hB.1
    refine absurd ?_ hn
    rw [← hxr]
    refine mem_traversal hv (hB.2.1 l hl) ?_ hcl
    rw [packed_trace (a := relativeLift a B) hco.lg]
    obtain ⟨t, ht⟩ := hwb
    obtain ⟨τ, hτ, e⟩ : pk w ∈ lineArc (relativeLift a B).pos '' Ioo 0 1 := by
      rw [lineArc_range]; exact mem_image_of_mem _ ⟨t, ht⟩
    exact ⟨pk w, ⟨τ, Ioo_subset_Icc_self hτ, e⟩, rfl⟩
  filter_upwards [key] with B hB z hz hexp
  rw [hηs] at hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hzk : z = deck k w0 := by
    rw [hk]; simp [deck, fullTurn]; ring
  rw [hzk] at hz ⊢
  exact hB k hz

end Pinch

/-- **Single tips at a generic level**, with only the statement about the first curve left open. -/
theorem singleTips_of_xone {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P)
    (hG : ∀ q : PairParameters, q.good → ∀ B M, IsProbabilityMeasure M → pairComponents' q.swap B M → XoneFibre B M) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ x ∂P, ∀ r : ℚ,
      singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r) :=
  singleTips_of_fibre hp h (fun q hq A M _ hc => xtwo_fibre q hq A M hc) hG

end IGBlueprint.Lib.N78_Tips
