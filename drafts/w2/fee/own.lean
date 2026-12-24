
/-! # FirstEndExists of node 81.1 (igx-w2)

From one pair of levels `(s,t)` at which the two paths have single tips almost surely, with the trials of 78.1
at these levels (`T781H`: 78.1 under the hypothesis `H(u)` at one generic `u`), and nodes 79.1, 80.1, 80.4, 80.5. -/

namespace IGBlueprint.Root811

open IGBlueprint.SelSupplier3
open IGBlueprint.Root812I (GrowthAlong)
open IGBlueprint.Root811.Germ

attribute [-instance] curveTopology

/-- `FirstEndExists`, word for word as in the node file. -/
def FirstEndExists : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∃ c : ℝ, firstEnd p x.1 c

/-! ## Hypotheses: node statements -/

/-- 78.1 at one pair of levels with almost surely single tips. -/
def T781H : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∃ s t : ℝ, (∀ᵐ x ∂P, singleEnds x.1 s t) ∧
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
      (∀ n, (R n).map OuterTrial.full = P ∧ OuterTrial.observationKernel p (R n) ∧
        Given (R n) (fun x => retainedPair x.full.1 s t) id (L n) ∧
        ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
      ∀ᵐ z ∂P.map (fun x => retainedPair x.1 s t), ∃ n, 0 < L n z {x | x.test = true}

/-- The words of node 80.4. -/
def T804 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst)

/-- The words of node 80.5, with the measurability of the kernel added (the frozen text lacks it). -/
def T805 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), selectedTransitions p M s μ →
    ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
    ∀ (ζ : Measure ℝ), gaussianSteps p s ζ (R.map Prod.fst) →
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)

/-- The first clause of 77.2 which is used: the first path is a Loewner curve. -/
def StubGeom : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, stubGeometry x.1

/-! ## Open pieces (curves and rays) -/

/-- The whole-plane rays of the canonical law are generated and have the first end. -/
def WpFirst : Prop := ∀ (p : PairParameters), p.good → ∀ c : ℝ,
  ∀ᵐ e ∂wpLaw p.q p.ρ (-c/Real.sqrt p.q), e.generated ∧ germEnd p (e.prefixTo 0) c

def EndMeas : Prop := ∀ (p : PairParameters), p.good → MeasurableSet {A : Curve | ∃ c, germEnd p A c}

theorem endMeas : EndMeas := fun p _ => Germ.meas_germ p

/-- The first path goes from zero to infinity and does not come back to either. -/
def ProperPair : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, x.1.run 0 = pt 0 ∧ x.1.start ≠ x.1.finish ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, x.1.run t ≠ pole ∧ x.1.run t ≠ pt 0

theorem properPair : ProperPair := by
  intro p P _ hP
  filter_upwards [hP.2.1] with x hx
  obtain ⟨h0, h1, h2⟩ := hx.1
  refine ⟨h0, ?_, fun t ht => ?_⟩
  · rw [h0, h1]
    exact OnePoint.coe_ne_infty _
  · have hm : x.1.run t ∈ x.1.openTrace := mem_image_of_mem _ ht
    exact ⟨fun h => disjoint_left.1 h2 hm (Or.inr h), fun h => disjoint_left.1 h2 hm (Or.inl h)⟩

/-- What is used of one path. -/
def Geo (A : Curve) : Prop := stubGeometry A ∧ A.start ≠ A.finish

/-- The prefixes of the coordinate ray are prefixes of the curve. -/
theorem prefix_of_geom {A : Curve} (h : stubGeometry A) (s : ℝ) :
    Curve.Prefix ((coordinateRay A).prefixTo s) A := by
  have hm := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u => Real.sInf_nonneg fun t ht => ht.1.1
  have hne : {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
    by_contra hn
    have he : (coordinateRay A).capTime A s = 0 := by
      rw [PlaneRay.capTime, Set.not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty]
    have := hm (show s - 1 < s by linarith)
    rw [he] at this
    exact (not_lt.2 (h0 (s-1))) this
  obtain ⟨t, ht⟩ := hne
  exact ⟨t, ht.1, ht.2⟩

theorem germ_full (p : PairParameters) {A : Curve} (h : Geo A) (s c : ℝ) :
    germEnd p ((coordinateRay A).prefixTo s) c ↔ germEnd p A c :=
  germ_of_prefix p (h.1.2.1 s) (IGBlueprint.Lib.N81_1Fin.rep_nc h.2) (prefix_of_geom h.1 s) c

/-- An earlier prefix is a Borel function of a later one. -/
def StubRead : Prop := ∀ t : ℝ, ∃ g : Curve → Curve, Measurable g ∧
  ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → t ≤ T → g (e.prefixTo T) = e.prefixTo t

theorem stubRead : StubRead := Germ.stub_read

/-! ## Adapter to the words of 78.1(u) (w1, `frontier-audit/tasks/78.1/PiecesE3.lean`) -/

def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

/-- A part of `ExperimentsEndWell`. -/
def T781u : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair),
    p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ (∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D)) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-- Single tips at some level (from `singleTips_of_xone`, which gives almost every level). -/
def HasSingleTips : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∃ u : ℝ, SingleTips P u

/-- The words of `ends_ae`. -/
def EndsAeW : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
  OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ s t : ℚ, u + s ≤ -2 → u + t ≤ -2 →
    ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t)

/-- The words of `retained_measurable`. -/
def RetainedMeasW : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
  OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ s t : ℚ,
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
      AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
        (P.restrict {x | singleEnds x.1 (u + s) (u + t)})

theorem t781h (h781 : T781u) (hST : HasSingleTips) (hEA : EndsAeW) (hRM : RetainedMeasW) : T781H := by
  intro p P hp hP
  obtain ⟨u, hu⟩ := hST p P hp hP
  obtain ⟨N, h⟩ := h781 p P hp hP u hu
  set M := max N ⌈u + 2⌉₊ with hM
  set q : ℚ := -(M : ℚ) with hq
  have hN : q ≤ -(N : ℚ) := neg_le_neg (by exact_mod_cast le_max_left N ⌈u + 2⌉₊)
  have h2 : u + (q : ℝ) ≤ -2 := by
    have h2 : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    have h1 : (q : ℝ) = -(M : ℝ) := by rw [hq]; push_cast; rfl
    linarith
  have hends := hEA p P hp hP u hu q q h2 h2
  have hJ : P.restrict {x | singleEnds x.1 (u + q) (u + q)} = P := Measure.restrict_eq_self_of_ae_mem hends
  have hFm := (hRM p P hp hP u hu q q).2
  rw [hJ] at hFm
  obtain ⟨R, L, hR, hae⟩ := h q q hN hN
  rw [hJ] at hae
  exact ⟨u + q, u + q, hends, hFm, R, L,
    fun n => ⟨(hR n).1.trans hJ, (hR n).2.1, (hR n).2.2.1, (hR n).2.2.2⟩, hae⟩

/-- The initial piece of the stationary ray is a random curve. -/
theorem aemeasurable_prefix_wp {p : PairParameters} (hp : p.good) (μ s : ℝ) :
    AEMeasurable (fun a : PlaneRay => a.prefixTo s) (wpLaw p.q p.ρ μ) := by
  obtain ⟨⟨hq, -⟩, h3, h4⟩ := hp
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := by
      unfold lam
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have : 0 < p.r / lam p.q := div_pos (h3.trans h4) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      ring
    rw [e]
    linarith
  refine ⟨Lib.N26_1Fin.prefCurve (fun _ => s), Lib.N26_1Fin.measurable_prefCurve measurable_const, ?_⟩
  have hP := Lib.N38_6Fin.wp_law' μ hq hρ
  filter_upwards [hP.2.1] with e he
  have hg : e.generated := he.1
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  exact (Lib.N26_1Fin.prefCurve_eq (fun _ => s) (Lib.N22_1Fin.starts_of
    ⟨hU, Lib.N24_5.continuous_η_of_generated hg, he.2.1⟩ (hg 0).1)).symm

/-! ## The entrance: the longest marked stub has a first end -/

theorem stub_ae (p : PairParameters) (hp : p.good) (h801 : T801) (h804 : T804) (h805 : T805)
    (hGP : GaussianProb p) (hwp : WpFirst) (hem : EndMeas)
    (hsr : StubRead) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₁ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₁ ≤ s 0 → selectedTransitions p M s μ →
      ∀ᵐ J ∂μ 0, J.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
  obtain ⟨s₀, h4⟩ := h804 p M hp hM hm
  obtain ⟨⟨c₁, s₂, hc₁, hb⟩, -⟩ := h801 p hp M hM hm
  refine ⟨max s₀ s₂, fun s μ hs0 hs => ?_⟩
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  obtain ⟨R, hR, ζ, ⟨-, hζ⟩, -⟩ := h4 s μ (le_trans (le_max_left _ _) hs0) hs
  obtain ⟨L, hLae, hbind, hL⟩ := h805 p M hp hM hm s μ hs R hR ζ hζ
  obtain ⟨h1, -, -, h4'⟩ := hR
  have hμ0 := hs.2.2.1 0
  have := hμ0.1
  have hx0 : Measurable (fun x : markedHistory M => x.1 0) := (measurable_pi_apply 0).comp measurable_fst
  have hstubm : Measurable (fun I : AnnularCut => I.stub) := cut_tuple.snd.fst
  have hS : MeasurableSet {J : AnnularCut | J.stub ∈ Φ} := hstubm (hem p hp)
  have hQ : ∀ᵐ x ∂ R, (x.1 0).marked ∧ (x.1 0).outer = M ∧ (x.1 0).modulus = s 0 := by
    have h : ∀ᵐ J ∂ R.map (fun x => x.1 0), J.marked ∧ J.outer = M ∧ J.modulus = s 0 := by
      have e : R.map (fun x => x.1 0) = removeSelection p (μ 0) := (h1 0).1
      rw [e]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hμ0.2] with J hJ using ⟨hJ.1, hJ.2.2.1, hJ.2.2.2.1⟩
    exact ae_of_ae_map hx0.aemeasurable h
  have hQL := Measure.ae_ae_of_ae_bind hLae (hbind ▸ hQ)
  have key : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, (x.1 0).stub ∈ Φ := by
    filter_upwards [hL, hQL] with c hc hq
    obtain ⟨hprob, -, -, t₀, ht⟩ := hc
    set r : ℝ := ‖deriv (localCoord M.diskChart) 0‖ with hr
    set t : ℝ := min t₀ (min 0 (Real.log r - s 0 - c₁ - 1)) with htd
    have htime : ∀ᵐ x ∂L c, t ≤ (x.1 0).time := by
      filter_upwards [hq] with x hx
      obtain ⟨hmk, ho, hmod⟩ := hx
      have h := (hb (x.1 0) hmk ho (by rw [hmod]; exact le_trans (le_max_right _ _) hs0)).1
      have hrad : (x.1 0).radius = r :=
        congrArg (fun N : OuterObservation => ‖deriv (localCoord N.diskChart) 0‖) ho
      rw [hrad, hmod] at h
      by_contra hlt
      push Not at hlt
      have ht0 : t ≤ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      have ht1 : t ≤ Real.log r - s 0 - c₁ - 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have he : Real.exp (x.1 0).time ≤ 1 := Real.exp_le_one_iff.2 (le_of_lt (lt_of_lt_of_le hlt ht0))
      have h' := (abs_le.1 h).1
      have : c₁ * Real.exp (x.1 0).time ≤ c₁ := by
        simpa using mul_le_mul_of_nonneg_left he hc₁.le
      linarith
    have hray : ∀ᵐ x ∂L c, ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := by
      filter_upwards [hq] with x hx
      obtain ⟨e, he, hst, -⟩ := hx.1.2.2.2.2.2.2.2.1
      exact Classical.epsilon_spec (p := fun e : PlaneRay =>
        e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time) ⟨e, he _, hst⟩
    have hdur := (ht t (min_le_left _ _)).1
    obtain ⟨g, hg, hgr⟩ := hsr t
    set G := fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t with hGd
    have hG : AEMeasurable G (L c) := by
      refine (hg.comp (hstubm.comp hx0)).aemeasurable.congr ?_
      filter_upwards [htime, hray] with x a b
      change g (x.1 0).stub = G x
      rw [b.2]
      exact hgr _ _ b.1 a
    have hmap : (L c).map G ≪ (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t) := hdur.2
    have hpre : AEMeasurable (fun e : PlaneRay => e.prefixTo t) (wpLaw p.q p.ρ (-c/Real.sqrt p.q)) :=
      aemeasurable_prefix_wp hp _ t
    have hwpΦ : ∀ᵐ A ∂(wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t), A ∈ Φ := by
      refine (ae_map_iff hpre (hem p hp)).2 ?_
      filter_upwards [hwp p hp c] with e he
      exact ⟨c, (germ_ray p (le_trans (min_le_right _ _) (min_le_left _ _)) (he.1 0) c).2 he.2⟩
    have hGΦ : ∀ᵐ x ∂L c, G x ∈ Φ := ae_of_ae_map hG (hmap.ae_le hwpΦ)
    filter_upwards [hGΦ, htime, hray] with x a b d
    obtain ⟨c', hc'⟩ := a
    refine ⟨c', ?_⟩
    rw [d.2]
    exact (germ_ray p b d.1 c').1 hc'
  have hRΦ : ∀ᵐ x ∂ R, (x.1 0).stub ∈ Φ := by
    have hbad : MeasurableSet {x : markedHistory M | ¬ (x.1 0).stub ∈ Φ} := (hx0 hS).compl
    rw [ae_iff, hbind, Measure.bind_apply hbad hLae]
    exact lintegral_eq_zero_of_ae_eq_zero (key.mono fun c hc => ae_iff.1 hc)
  have h : ∀ᵐ J ∂(R.withDensity (fun x => (x.1 0).successProbability p)).map (fun x => x.1 0),
      J.stub ∈ Φ :=
    (ae_map_iff hx0.aemeasurable hS).2 ((withDensity_absolutelyContinuous _ _).ae_le hRΦ)
  have e : (R.withDensity (fun x => (x.1 0).successProbability p)).map (fun x => x.1 0) = μ 0 := h4' 0
  rwa [e] at h

/-! ## From a grown cut back to the data cut -/

theorem grown_stub (p : PairParameters) (hp : p.good) (h791 : T791) (hGB : GoodBorelAE p)
    (hCB : CrossingBorel) (hGP : GaussianProb p) {I : AnnularCut} (hI : Good p I) {s : ℝ}
    (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s)
    (h : ∀ᵐ J ∂selectedGrowth p I s, J.stub ∈ {A : Curve | ∃ c, germEnd p A c}) :
    I.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
  have hgr := ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1
  have := hGP I hI.1
  have hf : AEMeasurable (fun J => J.successProbability p / I.successProbability p) (I.growthLaw p s) := by
    have h := (success_on hp h791 hGB hCB hGP hI hs hsep).1
    simp only [div_eq_mul_inv]
    exact h.mul_const _
  have hItop : I.successProbability p ≠ ⊤ := measure_ne_top _ _
  have hg : ∀ᵐ J ∂I.growthLaw p s, J.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
    filter_upwards [(ae_withDensity_iff' hf).1 h, grown_good hp h791 hGB hGP hI hs hsep] with J a b
    exact a (ENNReal.div_ne_zero.2 ⟨(sp_pos hp h791 b.1).ne', hItop⟩)
  have h2 : ∀ᵐ x ∂I.gaussian p, (I.unselectedGrowth p s x).stub ∈ {A : Curve | ∃ c, germEnd p A c} :=
    ae_of_ae_map hgr.1 hg
  have : (ae (I.gaussian p)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, ⟨c, hc⟩, A, -, hG⟩ := (h2.and hgr.2.1).exists
  have hmk : (I.unselectedGrowth p s x).marked := hG.2.1
  have hpref : I.stub.StrictPrefix (I.unselectedGrowth p s x).stub := hG.2.2.2.2.1
  obtain ⟨e, he, hst, -⟩ := hI.1.2.2.2.2.2.2.2.1
  obtain ⟨e', he', hst', -⟩ := hmk.2.2.2.2.2.2.2.1
  refine ⟨c, ?_⟩
  have hB : IGBlueprint.Lib.N81_1Fin.NC (I.unselectedGrowth p s x).stub.run := by
    rw [hst']
    exact prefix_nc (he' _)
  rw [hst]
  exact (germ_of_prefix p (he _) hB (hst ▸ hpref.1) c).2 hc

/-! ## Deep trials: the first path has a first end -/

theorem deep_first (p : PairParameters) (hp : p.good) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hGB : GoodBorelAE p) (hCB : CrossingBorel) (hGP : GaussianProb p) (hgb : GrowthAlong p)
    (hwp : WpFirst) (hem : EndMeas) (hsr : StubRead)
    (ν : Measure (OuterObservation × DirectedPair)) (hD : DeepTrials p ν)
    (hQ : ∀ᵐ z ∂ν, Geo z.2.1) (hQn : ∀ᵐ z ∂ν, IGBlueprint.Lib.N15_3R.NoReturn z.2.1) :
    ∀ᵐ z ∂ν, z.2.1 ∈ {A : Curve | ∃ c, germEnd p A c} := by
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  have hν : IsProbabilityMeasure ν := hD.1
  obtain ⟨κ, hκ⟩ := disint ν
  choose T hTf hTok hTmod hTlaw using fun n : ℕ => hD.2 (n : ℝ)
  have hofm : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have htransfer : ∀ (Q : DirectedPair → Prop), (∀ᵐ z ∂ν, Q z.2) → ∀ n, ∀ᵐ x ∂T n, x.success → Q x.full := by
    intro Q h n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), Q x.full :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  obtain ⟨Ψ, cutAt, hΨ, hcut, halong⟩ := hgb T hTf hTok
    (htransfer (fun y => stubGeometry y.1) (hQ.mono fun z h => h.1))
    (htransfer (fun y => IGBlueprint.Lib.N15_3R.NoReturn y.1) hQn)
  have F : ∀ N : ℕ, Family p ν Ψ cutAt N := fun N =>
    (family p hp h791 ν hν Ψ cutAt (N : ℝ) (T N) (hTf N) (hTok N) (hTmod N) (hTlaw N)
      (fun s => (halong s N).mono fun x h a b => (h a b).1)
      (fun s => (halong s N).mono fun x h a b => (h a b).2.1)).some
  set m := ν.map Prod.fst with hmd
  have hZ := fun Z : ℕ => levels hp h791 h801 hGB hD (Z : ℝ) F
  choose s hmono htop hs0 hpos hsep using hZ
  let N : ℕ → ℕ → ℕ := fun Z n => ⌈s Z n⌉₊ + 1
  have hNgt : ∀ Z n, s Z n ≤ (N Z n : ℝ) := fun Z n => by
    have := Nat.le_ceil (s Z n)
    push_cast [N]; linarith
  have hsepN : ∀ Z n i, i ≤ n → ∀ᵐ x ∂(F (N Z n)).P, Sep p x.data (s Z i) := by
    intro Z n i hin
    filter_upwards [hsep Z i (N Z n), (F (N Z n)).facts] with x a b
    refine a ⟨hpos Z i, ?_⟩
    exact lt_of_le_of_lt (((hmono Z).monotone hin).trans (hNgt Z n)) b.2.2.2.2
  have hid : ∀ Z n i, i < n →
      (∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
        Good p J ∧ J.outer = M ∧ J.modulus = s Z n ∧ Sep p J (s Z i)) ∧
      ∀ᵐ M ∂m, cutKernel hκ hcut (s Z i) M =
        Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) :=
    fun Z n i hin => identity hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z i)
      (hmono Z hin) (hNgt Z n) (hsepN Z n n le_rfl) (hsepN Z n i hin.le)
  have hgood : ∀ Z n, ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n :=
    fun Z n => fibres hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z n) (hNgt Z n)
      (hsepN Z n n le_rfl)
  have hall : ∀ᵐ M ∂m, ∀ Z n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n) ∧
      ∀ i < n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, Sep p J (s Z i)) ∧
        cutKernel hκ hcut (s Z i) M =
          Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) := by
    refine ae_all_iff.2 fun Z => ae_all_iff.2 fun n => (hgood Z n).and ?_
    refine ae_all_iff.2 fun i => ?_
    by_cases hin : i < n
    · filter_upwards [(hid Z n i hin).1, (hid Z n i hin).2] with M a b _
      exact ⟨by filter_upwards [a] with J hJ using hJ.2.2.2, b⟩
    · exact Filter.Eventually.of_forall fun M h => absurd h hin
  have htr : ∀ᵐ M ∂m, M.good ∧ M.matched p ∧
      ∀ Z, selectedTransitions p M (s Z) (fun n => cutKernel hκ hcut (s Z n) M) := by
    filter_upwards [hall] with M hx
    have hex : M.good ∧ M.matched p := by
      have := cutKernel_markov hκ hcut (s 0 0)
      have : (ae (cutKernel hκ hcut (s 0 0) M)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
      obtain ⟨J, hJ⟩ := (hx 0 0).1.exists
      exact ⟨hJ.2.1 ▸ hJ.1.1.1, hJ.2.1 ▸ hJ.1.2.2⟩
    refine ⟨hex.1, hex.2, fun Z => ⟨hmono Z, htop Z, fun n => ?_, fun i n hin => ((hx Z n).2 i hin).2⟩⟩
    have := cutKernel_markov hκ hcut (s Z n)
    refine ⟨inferInstance, ?_⟩
    have hsepall : ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, ∀ i < n, Sep p J (s Z i) := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hin : i < n
      · filter_upwards [((hx Z n).2 i hin).1] with J hJ _ using hJ
      · exact Filter.Eventually.of_forall fun J h => absurd h hin
    filter_upwards [(hx Z n).1, hsepall] with J a b
    refine ⟨a.1.1, a.1.2.1, a.2.1, a.2.2, sp_pos hp h791 a.1, fun i hin => ?_⟩
    have hmod : s Z i ∈ Ioo 0 J.modulus := ⟨hpos Z i, a.2.2 ▸ hmono Z hin⟩
    filter_upwards [grown_good hp h791 hGB hGP a.1 hmod (b i hin)] with J' hJ'
    exact ⟨hJ'.1.1, hJ'.1.2.1⟩
  have hstubm : Measurable (fun I : AnnularCut => I.stub) := cut_tuple.snd.fst
  have hS : MeasurableSet {J : AnnularCut | ¬ J.stub ∈ Φ} := (hstubm (hem p hp)).compl
  -- the outer data at which the cut of level `s Z 0` has a first end
  set GZ : ℕ → Set OuterObservation := fun Z =>
    {M | cutKernel hκ hcut (s Z 0) M {J | ¬ J.stub ∈ Φ} = 0} with hGZ
  have hGZm : ∀ Z, MeasurableSet (GZ Z) := fun Z =>
    ((cutKernel hκ hcut (s Z 0)).measurable_coe hS) (measurableSet_singleton 0)
  have hexZ : ∀ᵐ M ∂m, ∃ Z, M ∈ GZ Z := by
    filter_upwards [htr] with M hM
    obtain ⟨s₁, hs₁⟩ := stub_ae p hp h801 h804 h805 hGP hwp hem hsr M hM.1 hM.2.1
    obtain ⟨Z, hZ⟩ := exists_nat_ge s₁
    exact ⟨Z, ae_iff.1 (hs₁ (s Z) _ (le_trans hZ (hs0 Z)) (hM.2.2 Z))⟩
  have htrans : ∀ Z, ∀ᵐ z ∂ν, z.1 ∈ GZ Z → z.2.1 ∈ Φ := by
    intro Z
    set G := F (N Z 0) with hGd
    have := G.prob
    have hsepG := hsepN Z 0 0 le_rfl
    set f : OuterObservation × AnnularCut → ℝ≥0∞ :=
      (GZ Z ×ˢ {J | ¬ J.stub ∈ Φ}).indicator 1 with hfd
    have hf : Measurable f := measurable_one.indicator ((hGZm Z).prod hS)
    have h0 : ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut (s Z 0) M ∂m = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun M => ?_)
      by_cases hM : M ∈ GZ Z
      · refine lintegral_eq_zero_of_ae_eq_zero ?_
        have : ∀ᵐ J ∂cutKernel hκ hcut (s Z 0) M, J.stub ∈ Φ := ae_iff.2 hM
        filter_upwards [this] with J hJ
        exact indicator_of_notMem (fun h => h.2 hJ) _
      · refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun J => ?_)
        exact indicator_of_notMem (fun h => hM h.1) _
    have h1 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut G (hpos Z 0) (hNgt Z 0) hsepG hf
    rw [h0] at h1
    have hmsel : ∀ᵐ x ∂G.P, x.data.outer ∈ GZ Z → x.full.1 ∈ Φ ∨ ¬ Geo x.full.1 := by
      have hfin : ∀ᵐ x ∂G.P, ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data (s Z 0) = 0 := by
        have hmeas : AEMeasurable
            (fun x : OuterTrial => ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data (s Z 0)) G.P := by
          have hQm : Measurable fun w : AnnularCut × DirectedPair => f (w.1.outer, Ψ (s Z 0) w) :=
            hf.comp ((meas_outer.comp measurable_fst).prodMk (hΨ (s Z 0)))
          have hk : Measurable fun d : AnnularCut => ∫⁻ y, f (d.outer, Ψ (s Z 0) (d, y)) ∂G.κ d := by
            have := G.markov
            exact Measurable.lintegral_kernel_prod_right (κ := G.κ)
              (f := fun d y => f (d.outer, Ψ (s Z 0) (d, y))) hQm
          refine (hk.comp_aemeasurable G.data_aemeas).congr ?_
          filter_upwards [G.facts, G.sel, hsepG, G.psiae (s Z 0)] with x hx hk' hsx hpsi
          have hsm : s Z 0 ∈ Ioo 0 x.data.modulus := ⟨hpos Z 0, lt_of_le_of_lt (hNgt Z 0) hx.2.2.2.2⟩
          change ∫⁻ y, f (x.data.outer, Ψ (s Z 0) (x.data, y)) ∂G.κ x.data = _
          rw [hk', ← selected_map hp h791 hGB hCB hGP (hΨ (s Z 0)) hx.2.1 hsm hsx
            (hpsi hsm)]
          exact (lintegral_map (hf.comp (measurable_const.prodMk measurable_id))
            ((hΨ (s Z 0)).comp measurable_prodMk_left)).symm
        exact (lintegral_eq_zero_iff' hmeas).1 h1.symm
      filter_upwards [hfin, G.facts, hsepG] with x hx hfx hsx hmem
      by_cases hsg : Geo x.full.1
      swap
      · exact Or.inr hsg
      refine Or.inl ?_
      have hsm : s Z 0 ∈ Ioo 0 x.data.modulus := ⟨hpos Z 0, lt_of_le_of_lt (hNgt Z 0) hfx.2.2.2.2⟩
      have hae : ∀ᵐ J ∂selectedGrowth p x.data (s Z 0), J.stub ∈ Φ := by
        have hfm : Measurable fun J => f (x.data.outer, J) :=
          hf.comp (measurable_const.prodMk measurable_id)
        filter_upwards [(lintegral_eq_zero_iff hfm).1 hx] with J hJ
        by_contra hn
        have : f (x.data.outer, J) = 1 := indicator_of_mem (s := GZ Z ×ˢ {J : AnnularCut | ¬ J.stub ∈ Φ})
          (a := (x.data.outer, J)) ⟨hmem, hn⟩ 1
        rw [this] at hJ
        exact one_ne_zero hJ
      have hd := grown_stub p hp h791 hGB hCB hGP hfx.2.1 hsm hsx hae
      have hsu := hfx.1
      have hmp : markedPrefix x.data x.full.1 := hsu.2.2.2.2.1
      obtain ⟨c, hc⟩ := hd
      rw [hmp.1] at hc
      exact ⟨c, (germ_full p hsg x.data.time c).1 hc⟩
    have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
      trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
    have hsgG : ∀ᵐ x ∂G.P, Geo x.full.1 := by
      have h : ∀ᵐ z ∂G.P.map (fun x => (x.observation, x.full)), Geo z.2.1 := by
        rw [G.law]; exact hQ
      exact ae_of_ae_map hmeas.aemeasurable h
    have hfin : ∀ᵐ z ∂G.P.map (fun x => (x.observation, x.full)), z.1 ∈ GZ Z → z.2.1 ∈ Φ := by
      have hset : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z → z.2.1 ∈ Φ} := by
        have h1 : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z} :=
          measurable_fst (hGZm Z)
        have h2 : MeasurableSet {z : OuterObservation × DirectedPair | z.2.1 ∈ Φ} :=
          (measurable_fst.comp measurable_snd) (hem p hp)
        have e : {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z → z.2.1 ∈ Φ} =
            {z | z.1 ∈ GZ Z}ᶜ ∪ {z | z.2.1 ∈ Φ} := by
          ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
        rw [e]; exact h1.compl.union h2
      refine (ae_map_iff hmeas.aemeasurable hset).2 ?_
      filter_upwards [hmsel, hsgG, G.facts] with x a b d hmem
      rw [← d.2.2.2.1] at hmem
      exact (a hmem).resolve_right (not_not_intro b)
    rw [G.law] at hfin
    exact hfin
  have hex' : ∀ᵐ z ∂ν, ∃ Z, z.1 ∈ GZ Z := ae_of_ae_map measurable_fst.aemeasurable hexZ
  filter_upwards [hex', ae_all_iff.2 htrans] with z ⟨Z, hz⟩ h
  exact h Z hz

/-! ## FirstEndExists -/

theorem firstEndExists (h781 : T781H) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hsg : StubGeom) (hGB : ∀ p : PairParameters, p.good → GoodBorelAE p) (hCB : CrossingBorel)
    (hGP : ∀ p : PairParameters, p.good → GaussianProb p)
    (hgb : ∀ p : PairParameters, p.good → GrowthAlong p)
    (hwp : WpFirst) :
    FirstEndExists := by
  intro p hp P hP
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  have hPp : IsProbabilityMeasure P := hP.1
  obtain ⟨s, t, hends, hFm, R, L, hR, hae⟩ := h781 p P hp hP
  have hpr := properPair p P hp hP
  have hsgP : ∀ᵐ x ∂P, Geo x.1 := by
    filter_upwards [hsg p P hp hP, hpr] with x a b using ⟨a, b.2.1⟩
  have hnrP : ∀ᵐ y ∂P, IGBlueprint.Lib.N15_3R.NoReturn y.1 := by
    refine hpr.mono fun y hy t ht ht0 hrun => ?_
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (hy.2.2 t ⟨ht0, h1⟩).2 hrun
    · rw [h1] at hrun
      exact hy.2.1 (hy.1.trans hrun.symm)
  set F := fun x : DirectedPair => retainedPair x.1 s t with hFd
  have hfm : Measurable (fun x : OuterTrial => x.full) := trial_tuple.snd.snd.snd.snd.fst
  set T := {x : OuterTrial | x.test = true} with hT
  have hfull1 : Measurable (fun x : OuterTrial => x.full.1) := measurable_fst.comp hfm
  have hbad : MeasurableSet {x : OuterTrial | ¬ x.full.1 ∈ Φ} := (hfull1 (endMeas p hp)).compl
  have hbad1 : MeasurableSet {z : Curve × Curve × ℤ | ¬ z.1 ∈ Φ} := (measurable_fst (endMeas p hp)).compl
  -- successful trials
  have hsucc : ∀ n, ∀ᵐ x ∂(R n), x.test = true → x.full.1 ∈ Φ := by
    intro n
    obtain ⟨hfull, hok, -, hdeep⟩ := hR n
    have hfin : IsFiniteMeasure (R n) := by
      refine ⟨?_⟩
      have : (R n) univ = P univ := by
        rw [← hfull, Measure.map_apply hfm MeasurableSet.univ, preimage_univ]
      rw [this]
      exact measure_lt_top P univ
    by_cases h0 : R n T = 0
    · have : ∀ᵐ x ∂(R n), x ∉ T := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [this] with x hx hxt using absurd hxt hx
    set f := fun x : OuterTrial => (x.observation, x.full) with hf
    have hfmeas : Measurable f := trial_tuple.fst.prodMk hfm
    set S := (R n).restrict T with hS
    have hS0 : S univ ≠ 0 := by rwa [hS, Measure.restrict_apply_univ]
    have hStop : S univ ≠ ⊤ := measure_ne_top S univ
    have hprob : IsProbabilityMeasure (normalize S) := by
      refine ⟨?_⟩
      change (S univ)⁻¹ * S univ = 1
      exact ENNReal.inv_mul_cancel hS0 hStop
    have hD : DeepTrials p ((normalize S).map f) := by
      refine ⟨(Measure.isProbabilityMeasure_map_iff hfmeas.aemeasurable).2 hprob, fun D => ?_⟩
      obtain ⟨R', h1, h2, h3, h4⟩ := hdeep D
      refine ⟨R', h1, h2, h3, ?_⟩
      have hu : (R'.restrict T) univ = S univ := by
        have e : ∀ μ : Measure OuterTrial, μ univ = (μ.map f) univ := fun μ => by
          rw [Measure.map_apply hfmeas MeasurableSet.univ, preimage_univ]
        rw [e, e S]
        exact congrArg (fun m : Measure (OuterObservation × DirectedPair) => m univ) h4
      unfold normalize
      rw [hu, Measure.map_smul, Measure.map_smul]
      · exact congrArg _ h4
      all_goals exact hfmeas.aemeasurable
    have hac : normalize S ≪ R n := by
      unfold normalize
      exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
    have hQ : ∀ᵐ z ∂(normalize S).map f, Geo z.2.1 := by
      have h1 : ∀ᵐ y ∂(R n).map OuterTrial.full, Geo y.1 := by rw [hfull]; exact hsgP
      have h2 : ∀ᵐ x ∂(R n), Geo x.full.1 := ae_of_ae_map hfm.aemeasurable h1
      have h3 : ((normalize S).map f).map Prod.snd = (normalize S).map OuterTrial.full := by
        rw [Measure.map_map measurable_snd hfmeas]; rfl
      have h4 : ∀ᵐ y ∂((normalize S).map f).map Prod.snd, Geo y.1 := by
        rw [h3]
        refine (hac.map hfm).ae_le ?_
        rw [hfull]; exact hsgP
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    have hQn : ∀ᵐ z ∂(normalize S).map f, IGBlueprint.Lib.N15_3R.NoReturn z.2.1 := by
      have h3 : ((normalize S).map f).map Prod.snd = (normalize S).map OuterTrial.full := by
        rw [Measure.map_map measurable_snd hfmeas]; rfl
      have h4 : ∀ᵐ y ∂((normalize S).map f).map Prod.snd, IGBlueprint.Lib.N15_3R.NoReturn y.1 := by
        rw [h3]
        refine (hac.map hfm).ae_le ?_
        rw [hfull]; exact hnrP
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    have h := deep_first p hp h791 h801 h804 h805 (hGB p hp) hCB (hGP p hp) (hgb p hp) hwp endMeas
      stubRead _ hD hQ hQn
    have h' : ∀ᵐ x ∂normalize S, x.full.1 ∈ Φ := ae_of_ae_map hfmeas.aemeasurable h
    have hS' : ∀ᵐ x ∂S, x.full.1 ∈ Φ := by
      have e : normalize S = (S univ)⁻¹ • S := rfl
      rw [e] at h'
      exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hStop)).1 h'
    exact (ae_restrict_iff' test_set).1 hS'
  -- through the retained data
  have hret : ∀ᵐ x ∂P, (F x).1 ∈ Φ ↔ x.1 ∈ Φ := by
    filter_upwards [hsgP] with x hx
    have e : (F x).1 = (coordinateRay x.1).prefixTo s := rfl
    rw [e]
    exact exists_congr fun c => germ_full p hx s c
  have hz : ∀ n, ∀ᵐ z ∂P.map F, 0 < L n z T → z.1 ∈ Φ := by
    intro n
    obtain ⟨hfull, -, ⟨hG, -, hK, -, hdis⟩, -⟩ := hR n
    have hFR : AEMeasurable F ((R n).map OuterTrial.full) := by rw [hfull]; exact hFm
    have e : (R n).map (fun x => F x.full) = P.map F := by
      rw [← hfull]
      exact (AEMeasurable.map_map_of_aemeasurable hFR hfm.aemeasurable).symm
    have h2 : ∀ᵐ x ∂(R n), x.test = true → (F x.full).1 ∈ Φ := by
      have h1 : ∀ᵐ y ∂(R n).map OuterTrial.full, (F y).1 ∈ Φ ↔ y.1 ∈ Φ := by rw [hfull]; exact hret
      filter_upwards [hsucc n, ae_of_ae_map hfm.aemeasurable h1] with x a b ht
      exact b.2 (a ht)
    set B := {z : Curve × Curve × ℤ | ¬ z.1 ∈ Φ} with hB
    have h3 := hdis B T hbad1 test_set
    have h4 : (R n) ((fun x => F x.full) ⁻¹' B ∩ id ⁻¹' T) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
      exact fun h => hx.1 (h hx.2)
    replace h3 := h4.symm.trans (show (R n) ((fun x => F x.full) ⁻¹' B ∩ id ⁻¹' T) = _ from h3)
    have h5 : AEMeasurable (fun z => L n z T) ((R n).map (fun x => F x.full)) :=
      (Measure.measurable_coe test_set).comp_aemeasurable hK
    have hF' : AEMeasurable (fun x => F x.full) (R n) := hFR.comp_aemeasurable hfm.aemeasurable
    have h3' : ∫⁻ z in B, L n z T ∂(R n).map (fun x => F x.full) = 0 := by
      have h7 : AEMeasurable (fun z => L n z T) (Measure.map (fun x => F x.full)
          ((R n).restrict ((fun x => F x.full) ⁻¹' B))) := by
        rw [← Measure.restrict_map_of_aemeasurable hF' hbad1]; exact h5.restrict
      rw [Measure.restrict_map_of_aemeasurable hF' hbad1, lintegral_map' h7 hF'.restrict]
      exact h3.symm
    have h6 := (lintegral_eq_zero_iff' h5.restrict).1 h3'
    rw [e] at h6
    have h7 := (ae_restrict_iff' hbad1).1 h6
    filter_upwards [h7] with z hz hpos
    by_contra hn
    exact hpos.ne' (hz hn)
  have hF1 : ∀ᵐ x ∂P, (F x).1 ∈ Φ := by
    have h : ∀ᵐ z ∂P.map F, z.1 ∈ Φ := by
      filter_upwards [hae, ae_all_iff.2 hz] with z ⟨n, hn⟩ h using h n hn
    exact ae_of_ae_map hFm h
  filter_upwards [hF1, hret, hpr] with x a b d
  obtain ⟨c, hc⟩ := b.1 a
  exact ⟨c, argLift_of_germ p hc d.1 d.2.2⟩

/-- The same from the words of 78.1(u). -/
theorem firstEndExists_of_78u (h781 : T781u) (hST : HasSingleTips) (hEA : EndsAeW) (hRM : RetainedMeasW)
    (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hsg : StubGeom) (hGB : ∀ p : PairParameters, p.good → GoodBorelAE p) (hCB : CrossingBorel)
    (hGP : ∀ p : PairParameters, p.good → GaussianProb p)
    (hgb : ∀ p : PairParameters, p.good → GrowthAlong p)
    (hwp : WpFirst) :
    FirstEndExists :=
  firstEndExists (t781h h781 hST hEA hRM) h791 h801 h804 h805 hsg hGB hCB hGP hgb hwp

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.firstEndExists
#print axioms IGBlueprint.Root811.firstEndExists_of_78u
