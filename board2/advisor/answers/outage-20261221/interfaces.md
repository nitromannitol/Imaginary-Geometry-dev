# Frozen proof interfaces at the 2026-12-21 handoff

Source reference only. Each header is copied verbatim from the active Q009 frozen commit `1f79c7a09ea5d82f68fe9396865114e9536e41f6` through the last character before the final ` := by`. Interpret it with the enclosing context and definitions of its source file. The declared inputs come from `lead/nodes.tsv`, cross-checked against the blueprint. They describe the original dependencies. A proof still needs actual verification.

All 367 headers match the direct Q012 and prospective Q017 headers byte for byte. For 25.6 the definition of `Aimed` changes under Q012. For 76.1 the module changes under Q017. Both revisions were pending at handoff. See [the handoff](../RESUME-20261226.md) for the decision order.

## 1.1 · `IGBlueprint.n1_1`

`IGBlueprint/S01.lean` · Declared inputs 1.4

```lean
theorem n1_1 (s : Side) (F : ℝ → Measure Curve) (h : MarkedFamily s F) :
    ∃ q ρ, OneForceConclusion s F q ρ
```

## 1.2 · `IGBlueprint.n1_2`

`IGBlueprint/S01.lean` · Declared inputs none

```lean
theorem n1_2 (s : Side) :
    MarkedFamily s (fun _ => geodesic) ∧
    OneForceConclusion s (fun _ => geodesic) 0 0 ∧
    (∀ x : ℝ, 0 ≤ x → ∃ ν, IsStageLaw 0 (.one s (s.sign*x) 0) ν ∧
      HasLawOn ν Stage.path geodesic ∧ (∀ᵐ a ∂ν, ∀ t, a.W t = 0)) ∧
    ¬ ∃ q ρ, 0 < q ∧ OneForceConclusion s (fun _ => geodesic) q ρ
```

## 1.3 · `IGBlueprint.n1_3`

`IGBlueprint/S01.lean` · Declared inputs 1.1 1.2 1.4

```lean
theorem n1_3 (s : Side) :
    (∀ μ, TargetFamily μ → FirstAtEnd μ ∧ ∃ q, TargetConclusion μ q) ∧
    (∀ F, MarkedFamily s F → ∀ x, 0 ≤ x → FirstAtEnd (F x)) ∧
    (let G := fun _ : ℝ => chordal 2 .bare
     MarkedFamily s G ∧ OneForceConclusion s G 2 0 ∧
       TargetFamily geodesic ∧ TargetConclusion geodesic 0)
```

## 1.4 · `IGBlueprint.n1_4`

`IGBlueprint/S01.lean` · Declared inputs none

```lean
theorem n1_4 (F U : Region) (h : IsContinuum F) (g : IsComp Fᶜ U) :
    (∃ f, Extended f disc U) ∧
    ∀ f, Extended f disc U →
      (∀ p ∈ F, (componentsOf (F \ {p})).Finite →
        (accesses f p).encard ≤ (componentsOf (F \ {p})).encard) ∧
      (∀ p q, p ≠ q → ¬ Interlaced (accesses f p) (accesses f q)) ∧
      {p | 3 ≤ (accesses f p).encard}.Countable
```

## 2.1 · `IGBlueprint.n2_1`

`IGBlueprint/S02Path.lean` · Declared inputs 1.1 1.4

```lean
theorem n2_1 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ordered) :
    (∃! ν, IsDrivingLaw q w ν) ∧
    ∀ (e : Experiment) (X : e.space → Drive) F B, Evolves q w e.law F X B →
      AEMeasurable (fun ω => (X ω).killed w) e.law ∧
      (∀ᵐ ω ∂e.law, (X ω).reciprocal w ∧ (X ω).transports w)
```

## 2.2 · `IGBlueprint.n2_2`

`IGBlueprint/S02Field.lean` · Declared inputs 1.1 2.1 2.6

```lean
theorem n2_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (q : ℝ) (w : Word) (hq : 0 < q)
    (hw : w.ordered) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField)
    (hC : SignedCoupling q w P F X B h) :
    (∀ᵐ ω ∂P, (X ω).toDrive.finiteLimits w) ∧
    ∃ r : RecordedDrive w X,
      (w.ready → Announced P (driveInfo P w X r) (fun ω => (X ω).life)) ∧
      ∀ (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime (driveInfo P w X r) τ),
        (∀ᵐ ω ∂P, τ ω < (X ω).life) →
          AtChordStop P hτ.measurableSpace q w X h B τ
```

## 2.3 · `IGBlueprint.n2_3`

`IGBlueprint/S02Field.lean` · Declared inputs 1.1 2.2

```lean
theorem n2_3 :
    (∀ q : ℝ, 0 < q → ∀ w : Word, w.ordered →
      (∃! μ, IsCoupledLaw q w μ) ∧ (∃! ν, IsStageLaw q w ν)) ∧
    ProbKernelOn {p : ChartExperiment | p.valid} (fun p => p.law.map p.fullObs) ∧
    (∀ S : PrefixStop, S.Valid →
      ProbKernelOn {p : ChartExperiment × Window | p.1.valid}
        (fun p => p.1.law.map (p.1.stopObs S p.2)) ∧
      ∀ U : Window, UniformGraph (fun p x => (p.stopObs S U x).2.2)
        (fun p x => (p.stopObs S U x).1)) ∧
    UniformGraph (fun _ x => x.2) (fun _ x => x.1) ∧
    (∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z]
      (F : ChartExperiment → Raw → Y) (G : ChartExperiment → Raw → Z),
      Measurable (Function.uncurry F) → Measurable (Function.uncurry G) →
      UniformGraph F G)
```

## 2.4 · `IGBlueprint.n2_4`

`IGBlueprint/S02Path.lean` · Declared inputs 2.1 2.2

```lean
theorem n2_4 (q ρ x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    let μ := stageLaw q (.one .right x ρ)
    (avoid q ≤ ρ → ∀ᵐ a ∂μ, ¬ ∃ t, a.toDrive.contact .right 0 t) ∧
    (ρ < avoid q → ∀ᵐ a ∂μ, ∃ t, a.toDrive.contact .right 0 t ∧
      a.toDrive.swallows x t ∧ (a.η t).im = 0) ∧
    (ρ ≤ crit q → ∀ᵐ a ∂μ, landing .right 0 a = x) ∧
    (crit q < ρ → ρ < avoid q → PositiveDensity (μ.map (landing .right 0)) (Ioi x))
```

## 2.5 · `IGBlueprint.n2_5`

`IGBlueprint/S02Path.lean` · Declared inputs 2.2 2.4

```lean
theorem n2_5 (q : ℝ) (w : Word) (s : Side) (x : ℝ) (hq : 0 < q) (hw : w.ordered)
    (hx : x ∈ w.sites s) (hsep : x ∈ s.ray) (hprev : w.nearerLegal s x)
    (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ)
```

## 2.6 · `IGBlueprint.n2_6`

`IGBlueprint/S02Path.lean` · Declared inputs 2.1

```lean
theorem n2_6 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready)
    (hr : w.total .right < avoid q) (hl : -2 < w.total .left)
    (x : ℝ) (hx : IsGreatest (w.sites .right) x) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal)
```

## 2.7 · `IGBlueprint.n2_7`

`IGBlueprint/S02Path.lean` · Declared inputs 2.1 2.5

```lean
theorem n2_7 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw q w, ∀ (x t), lastSwallowed a.toDrive w .right x t →
      w.nearerLegal .right x → w.cum .right x < avoid q
```

## 2.8 · `IGBlueprint.n2_8`

`IGBlueprint/S02Path.lean` · Declared inputs 2.1 2.2 2.5 2.7

```lean
theorem n2_8 (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, SimpleStage a
```

## 2.9 · `IGBlueprint.n2_9`

`IGBlueprint/S02Path.lean` · Declared inputs 2.1 2.4 2.5 6.1

```lean
theorem n2_9 :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ ∀ ε : ℝ, ε ∈ Ioo 0 (r/4) →
      Positive (stageLaw 6 ⟨[],[(1,-3),(1+ε,3)]⟩)
        {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.toDrive.swallows 1 t ∧
          a.toDrive.swallows (1+ε) t ∧ ∀ u, u ≤ t → r < ‖a.η u - 1‖}
```

## 3.1 · `IGBlueprint.n3_1`

`IGBlueprint/S03.lean` · Declared inputs none

```lean
theorem n3_1 (μ ν μ' ν' : Measure DiscSelf)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hμ' : IsProbabilityMeasure μ') (hν' : IsProbabilityMeasure ν')
    (h : compositionLaw μ ν = compositionLaw μ' ν') :
    (μ = μ' → ν = ν') ∧ (ν = ν' → μ = μ')
```

## 3.2 · `IGBlueprint.n3_2`

`IGBlueprint/S03.lean` · Declared inputs 2.5 2.7 2.8 3.1

```lean
theorem n3_2 (k a b : ℝ) (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    AdjacentReversal k a b
```

## 4.1 · `IGBlueprint.n4_1`

`IGBlueprint/S04Local.lean` · Declared inputs 2.1 2.2 2.3

```lean
theorem n4_1 (q : ℝ) (hq : 0 < q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m)
```

## 4.2 · `IGBlueprint.n4_2`

`IGBlueprint/S04Path.lean` · Declared inputs none

```lean
theorem n4_2 (U : Set ℂ) (F : SphereMap) (p q : ℝ) (c : Curve)
    (hU : IsRegion U) (hu : U ⊆ H) (hF : DifferentiableOn ℂ (localCoord F) U)
    (hI : InjOn F (pt '' U)) (hH : MapsTo F (pt '' U) half)
    (hp : UpperCollar U F p) (hq : UpperCollar U F q)
    (hc : Crosscut half c) (h0 : c.start = realPt p) (h1 : c.finish = realPt q)
    (hin : c.openTrace ⊆ pt '' U) (himage : Crosscut half (c.map F))
    (a : ℝ → ℝ) (ha : ContinuousOn a unitInterval) (hn : a 1 = 0)
    (hd : ∀ t ∈ Ioo 0 1, ArgOf (a t) (deriv (localCoord F) (value (c.run t)))) :
    let r := (q-p) * ((value (F (realPt q))).re - (value (F (realPt p))).re)
    (0 < r → a 0 = 0) ∧ (r < 0 → |a 0| = 2*π)
```

## 4.3 · `IGBlueprint.n4_3`

`IGBlueprint/S04Path.lean` · Declared inputs 2.6 4.1

```lean
theorem n4_3 (k x : ℝ) (w : Word) (hk : ordinary k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, FreshLanding c x →
      jump w k x ≤ -2 ∧ avoid k ≤ terminalLeft w k x ∧ avoid k ≤ terminalRight w k x
```

## 4.4 · `IGBlueprint.n4_4`

`IGBlueprint/S04Path.lean` · Declared inputs 2.1 2.5 2.8 4.3

```lean
theorem n4_4 (k : ℝ) (w : Word) (s : Side) (x : ℝ) (hk : ordinary k)
    (hw : w.ready) (hx : x ∈ w.sites s) (hs : x ∈ s.ray) (hc : crit k < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw k w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ)
```

## 4.5 · `IGBlueprint.n4_5`

`IGBlueprint/S04Path.lean` · Declared inputs 2.2 2.8 4.4

```lean
theorem n4_5 (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    (∀ᵐ a ∂stageLaw k w, SimpleStage a) ∧
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) ∧
    (w.legal → ∀ᵐ c ∂chordal k w, ∀ A, IsComp (H \ c.finiteTrace) A →
      ∃ p : Pocket, p.ofChord c ∧ A = points p.dom)
```

## 4.6 · `IGBlueprint.n4_6`

`IGBlueprint/S04Local.lean` · Declared inputs 2.1 2.2 2.3 4.1 4.5

```lean
theorem n4_6 (k : ℝ) (hk : ordinary k) (s : Side) (v : ℝ) (hv : -2 < v) :
    (∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s) ∧
    (∀ (C : Cap) (A B : BankView), C.valid → A.good C v s → B.good C v s →
      (∀ x ∈ Ioo C.l C.r, ∃ l,
        Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l)) →
      ∀ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J →
        J.map Prod.fst ≪ paired k A.w → J.map Prod.snd ≪ paired k B.w →
        ∀ᵐ p ∂J, A.read C k p.1.2 = B.read C k p.2.2 →
          BankView.agreesPast C A B p.1.1 p.2.1)
```

## 4.7 · `IGBlueprint.n4_7`

`IGBlueprint/S04Path.lean` · Declared inputs 2.1

```lean
theorem n4_7 :
    (∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
      (∀ᵐ c ∂chordal k w, dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1+k/8)) ∧
      (∀ᵐ p ∂paired k w, ∀ s : ℝ, 0 < s → NegSobolev s p.2)) ∧
    (∀ (s : ℝ) (U : Window), 0 < s → s < 1 →
      ∃ R : Patch → Fld U, Measurable R ∧
        ∀ K ⊆ points U, IsOpen (points U \ K) → dimH K < ENNReal.ofReal (2-2*s) →
          ∀ h : Fld U, NegSobolev s h → R (slitRecord K h) = h)
```

## 5.1 · `IGBlueprint.n5_1`

`IGBlueprint/S05.lean` · Declared inputs 2.4 2.8 4.3 4.5 6.1

```lean
theorem n5_1 (k : ℝ) (w : Word) (s : Side) (J : Set ℝ) (r : ℝ)
    (hk : ordinary k) (hw : w.ready) (hJ : OpenReading w s J r) (hr : avoid k ≤ r) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J
```

## 5.2 · `IGBlueprint.n5_2`

`IGBlueprint/S05.lean` · Declared inputs 1.1 2.5 2.6 2.8 4.1 4.5

```lean
theorem n5_2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k u v θ : ℝ) (hk : flowing k) (huv : u ≠ v) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ((b.word k u θ).legal → (b.word k v θ).legal →
      ∀ᵐ ω ∂P, NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω)) ∧
    (∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p)
```

## 5.3 · `IGBlueprint.n5_3`

`IGBlueprint/S05.lean` · Declared inputs 4.2 4.5 4.7

```lean
theorem n5_3 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h4 : k = 4 → Raywise wL ∧ Raywise wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2))
```

## 5.4 · `IGBlueprint.n5_4`

`IGBlueprint/S05.lean` · Declared inputs 2.4 4.2 4.3

```lean
theorem n5_4 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1 : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)}
```

## 6.1 · `IGBlueprint.n6_1`

`IGBlueprint/S06.lean` · Declared inputs 2.1 2.2 4.5

```lean
theorem n6_1 (q : ℝ) (hq : 0 < q) :
    (∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v)) ∧
    ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
        tv (L.stopped q w) (L.stopped q v) ≤ C*δ
```

## 6.2 · `IGBlueprint.n6_2`

`IGBlueprint/S06.lean` · Declared inputs 2.1 2.2 2.6

```lean
theorem n6_2 (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay
```

## 6.3 · `IGBlueprint.n6_3`

`IGBlueprint/S06.lean` · Declared inputs 2.1 3.2 4.1 4.5 5.1 5.2 5.4

```lean
theorem n6_3 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w)
```

## 6.4 · `IGBlueprint.n6_4`

`IGBlueprint/S06.lean` · Declared inputs 2.5 4.1 4.2 4.5 4.6 5.1

```lean
theorem n6_4 (k : ℝ) (s : Side) (w : Word) (b : ℝ) (hk : flowing k)
    (hw : w.ordered) (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b)
    (c d : Curve) (hc : Holder c s w) (hd : Holder d s w) (hm : SameEndsOff s c d) :
    HolderLaw k w s b c (holderDraw k w s b c) ∧
    HolderLaw k w s b d (holderDraw k w s b d) ∧
    CommonPart (holderDraw k w s b c) (holderDraw k w s b d)
```

## 6.5 · `IGBlueprint.n6_5`

`IGBlueprint/S06.lean` · Declared inputs 2.5 3.2 4.1 5.1 6.2 6.3 6.4 6.6

```lean
theorem n6_5 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (h : w.atMostOne) :
    ReversalByPowers k w
```

## 6.6 · `IGBlueprint.n6_6`

`IGBlueprint/S06.lean` · Declared inputs none

```lean
theorem n6_6 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ordered)
    (C Y : Curve) (hc : Holder C .right w) (hp : Pasted C Y .right)
    (hy : Holder Y .right w) :
    componentProduct k (changeEnds C) (changeEnds Y) w.right =
      sideTilt k w.right (changeEnds Y) / sideTilt k w.right (changeEnds C)
```

## 7.1 · `IGBlueprint.n7_1`

`IGBlueprint/S07.lean` · Declared inputs 2.8 3.2 6.5

```lean
theorem n7_1 :
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b) ∧
    (∀ w : Word, w.legal → w.atMostOne →
      ReversalByPowers 4 w ∧ reverseLaw (chordal 4 w) = chordal 4 w.check) ∧
    ∀ b, reversalExponent 4 b = 0
```

## 7.2 · `IGBlueprint.n7_2`

`IGBlueprint/S07.lean` · Declared inputs 2.1 2.5 2.8 4.1 4.5 5.1 5.3 6.1 6.5 7.1

```lean
theorem n7_2 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k))
```

## 7.3 · `IGBlueprint.n7_3`

`IGBlueprint/S07.lean` · Declared inputs 2.2 2.8 4.4 4.5 5.1 7.2

```lean
theorem n7_3 (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)
```

## 7.4 · `IGBlueprint.n7_4`

`IGBlueprint/S07.lean` · Declared inputs 3.2 4.1 4.5 4.6 4.7 5.3 7.1 7.2 7.3

```lean
theorem n7_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k)
```

## 8.1 · `IGBlueprint.n8_1`

`IGBlueprint/S08.lean` · Declared inputs 2.5 4.4 6.1 7.3

```lean
theorem n8_1 (k : ℝ) (hk : ordinary k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), u.moving v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → u.shieldLimit v k s c)
```

## 8.2 · `IGBlueprint.n8_2`

`IGBlueprint/S08.lean` · Declared inputs 2.1 2.6 6.1 7.3 8.1 9.2

```lean
theorem n8_2 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M
```

## 8.3 · `IGBlueprint.n8_3`

`IGBlueprint/S08.lean` · Declared inputs 2.2 6.1 8.1 8.2 9.2 10.1

```lean
theorem n8_3 (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w (fun n => (v n).lastLeft (L n)) J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      ∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)
```

## 8.4 · `IGBlueprint.n8_4`

`IGBlueprint/S08.lean` · Declared inputs 2.6 8.1 8.2 8.3

```lean
theorem n8_4 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.bottom < 0) (a : ℕ → ℝ)
    (hc : ∀ n, 0 < a n ∧ ∀ i, a n < u.pos i) (ha : Tendsto a atTop (𝓝 0)) :
    u.shieldLimit (fun n => u.changeBottom (a n)) k .left M
```

## 9.1 · `IGBlueprint.n9_1`

`IGBlueprint/S09.lean` · Declared inputs 6.3 7.1 7.2

```lean
theorem n9_1 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k)
```

## 9.2 · `IGBlueprint.n9_2`

`IGBlueprint/S09.lean` · Declared inputs 2.1 10.1

```lean
theorem n9_2 (k : ℝ) (hk : ordinary k) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      CapPower k B (avoid k) (avoid k) a C
```

## 9.3 · `IGBlueprint.n9_3`

`IGBlueprint/S09.lean` · Declared inputs 7.2 7.3 9.2 10.2

```lean
theorem n9_3 (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        (∀ h ∈ Ioo 0 δ, μ.real (approaches x h) < ε) ∧
        μ.real {c | M < sideD c x} < ε
```

## 9.4 · `IGBlueprint.n9_4`

`IGBlueprint/S09.lean` · Declared inputs 2.6 3.1 3.2 5.1 6.2 7.2 7.4 8.1 8.2 8.4 9.1 9.2 9.3

```lean
theorem n9_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hb : p.one = none) :
    p.finiteTilt k ∧ p.stationary k (p.Q k) ∧
    p.ordinaryCriterion k ∧ p.transports k ∧
    BijOn reverseLaw {μ | p.stationary k μ} {ν | p.turned.stationary k ν} ∧
    p.limitOrdinary k
```

## 9.5 · `IGBlueprint.n9_5`

`IGBlueprint/S09Tilt.lean` · Declared inputs 3.2 4.7 7.4

```lean
theorem n9_5 (k a b : ℝ) (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b)
    (f : Test Vstrip) :
    IsProbabilityMeasure (shiftedUp k a b f) ∧ IsProbabilityMeasure (shiftedDown k a b f) ∧
    shiftedUp k a b f = weight (shiftedDown k a b f) (response k a b f)
```

## 9.6 · `IGBlueprint.n9_6`

`IGBlueprint/S09.lean` · Declared inputs 2.6 6.3 7.2 7.4 9.1 9.2 9.3 9.4

```lean
theorem n9_6 (k : ℝ) (u : Wall) (r : ℝ) (hk : ordinary k) (hu : u.valid) (hr : -2 < r) :
    let p := oneWall .left u r
    p.finiteTilt k ∧ p.ordinaryCriterion k ∧ p.limitOrdinary k ∧ p.transports k
```

## 9.7 · `IGBlueprint.n9_7`

`IGBlueprint/S09.lean` · Declared inputs 2.1 3.2 5.1 7.2 9.4

```lean
theorem n9_7 :
    (∀ x : ℝ, 0 ≤ x → reverseLaw (adjLaw 2 0 1) ≠ chordal 2 (.one .right x 1)) ∧
    (∀ k a : ℝ, flowing k → 0 < a → a < k/2 →
      let u : Wall := ⟨a,[(1,-2*a)]⟩
      let p := twoWalls (.constant 0) u
      let v := twoWalls u.reverse (.constant 0)
      reverseLaw (p.Q k) ≠ v.Q k)
```

## 9.8 · `IGBlueprint.n9_8`

`IGBlueprint/S09Tilt.lean` · Declared inputs 9.5

```lean
theorem n9_8 (k : ℝ) (hk : flowing k) :
    let a := lp k
    (∃ f : Test Vstrip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧
      tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1/2} ∧
      shiftedUp k a a f ≠ weight (shiftedDown k a a f)
        (fun c => Real.exp (against (fieldDifference k a a c) f))) ∧
    ∀ (n : ℕ) (f : Fin n → Test Vstrip) (s : Fin n → Side),
      sameConditional (shiftedUp k a a (∑ i, f i)) (shiftedDown k a a (∑ i, f i)) (assigned f s)
```

## 10.1 · `IGBlueprint.n10_1`

`IGBlueprint/S10Estimates.lean` · Declared inputs 2.1

```lean
theorem n10_1 (k B r m : ℝ) (hk : ordinary k) (hB : 0 ≤ B) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ CapPower k B r m a C
```

## 10.2 · `IGBlueprint.n10_2`

`IGBlueprint/S10Estimates.lean` · Declared inputs none

```lean
theorem n10_2 (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (k : ℝ) (w : Word), ordinary k → w.ready →
    ∀ {ι : Type} [Countable ι] (R : ι → StripTest) (E : ℝ),
    0 ≤ E → E ≤ 1 → (∀ i, (R i).valid ∧ (R i).disks (chordal k w) C a) →
    (∀ i j, i ≠ j → Disjoint (R i).support (R j).support) →
    (∀ F : Finset ι, ∑ i ∈ F, (R i).cost ≤ E) →
    (E = 0 → ∀ i, (R i).area = ∅) ∧
    (0 < E → (chordal k w).real {γ | ∃ i, enters γ (R i).area} ≤ K * Real.exp (-c/E))
```

## 10.3 · `IGBlueprint.n10_3`

`IGBlueprint/S10Estimates.lean` · Declared inputs 2.8 4.4 5.1 6.1 8.1 8.2 10.1 10.2

```lean
theorem n10_3 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (ε : ℝ) (he : 0 < ε) :
    (∃ K, compactCurves K ∧ (∀ c ∈ K, halfChord c ∧ c.Simple) ∧
      ∀ w : Word, w.single l r → (chordal k w).real Kᶜ < ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (w : Word) (s : Side) (h : ℝ),
      w.single l r → w.protects k s → (chordal k w).real (nearUnit s h δ) < ε)
```

## 10.4 · `IGBlueprint.n10_4`

`IGBlueprint/S10Estimates.lean` · Declared inputs 10.1 10.2 10.3

```lean
theorem n10_4 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (b d ε : ℝ) (hb : 0 < b) (hd : 0 < d) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (w : Word) (s : Side) (h : ℝ) (f : SphereMap), w.single l r → w.protects k s →
      ContinuationChart f → (chordal k w).real {c | CloseToBank f s h b d δ c} < ε
```

## 10.5 · `IGBlueprint.n10_5`

`IGBlueprint/S10Estimates.lean` · Declared inputs 2.2 2.6 6.1 8.3 9.2 10.1

```lean
theorem n10_5 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
      (stageLaw k w).real {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧
        R*b < ‖a.η t‖} ≤ C*R^(-c)
```

## 10.6 · `IGBlueprint.n10_6`

`IGBlueprint/S10Last.lean` · Declared inputs 6.5 7.1 8.3 10.1 10.2 10.5

```lean
theorem n10_6 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ ε C c δ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    -2 < w.total .right →
      ReverseCost k (w.total .left) (w.total .right) ε C δ ∧
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        FreshComparison k w b R ε (C*R^(-c))
```

## 10.7 · `IGBlueprint.n10_7`

`IGBlueprint/S10End.lean` · Declared inputs 2.6 7.3 9.4 10.1 10.2 10.5 10.6

```lean
theorem n10_7 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid) :
    ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom → v.steps.map Prod.snd = u.steps.map Prod.snd →
      e.markFree v → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d)
```

## 10.8 · `IGBlueprint.n10_8`

`IGBlueprint/S10Cross.lean` · Declared inputs 3.2 7.1 10.2 10.3 10.6 10.7

```lean
theorem n10_8 (k l r ε : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (he : 0 < ε) (p : ℝ) (hp : 0 < p) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D D₀ : ℝ, D₁ ≤ D → 0 ≤ D₀ →
    ∀ (x y : ℝ) (rev : Bool), (x = 0 ∧ y = 0) ∨ comparableGaps ε x y →
    ∀ (f : SphereMap) {n : ℕ} (V : Fin n → LevelCut), CrossingSetup f V D₀ D →
      let μ := singleLaw k l r x y rev
      ((∀ i, (V i).horizontal f D₀) → ∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) ∧
      ((∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) →
        Sparse μ p (fun i c => ¬ (V i).test f D₀ D c))
```

## 10.9 · `IGBlueprint.n10_9`

`IGBlueprint/S10Test.lean` · Declared inputs 7.3 10.1 10.3 10.4 10.7 10.8

```lean
theorem n10_9 (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (e : End) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ L₀ R : ℝ, 0 < L₀ ∧ 0 < R ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : Fin n → ℝ,
      (∀ i, |a i| ≤ B*L) → ∃ T : BandTests, T.view ≤ R*L ∧
        T.valid p e b L a ∧ T.works p k e L q
```

## 10.10 · `IGBlueprint.n10_10`

`IGBlueprint/S10Cuts.lean` · Declared inputs 10.7 10.9

```lean
theorem n10_10 (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ)
    (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (ht : T.works p k e L q)
    (hL : 0 < L) (hq : 0 < q) (hsmall : 2 * Real.sqrt q < 1/16) :
    Measurable BadMask.cut ∧
    (∀ (b : BadMask) i j, (b.shift i).cut j = b.cut (j+i) ∧ b.reflect.cut j = b.cut (-j)) ∧
    (∀ D v, T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P (T.mask p k e L D full) C c) ∧
    ∀ P, StripChain p k P → ∀ J : Finset ℤ,
      Tendsto (fun D => P.real {X | ∃ j ∈ J,
        (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j}) atTop (𝓝 0)
```

## 11.1 · `IGBlueprint.n11_1`

`IGBlueprint/S11Compare.lean` · Declared inputs 4.1 4.2 4.3 4.4 4.5 4.6 7.3

```lean
theorem n11_1 (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
          |g C c - g E e| < ε
```

## 11.2 · `IGBlueprint.n11_2`

`IGBlueprint/S11Tube.lean` · Declared inputs 2.5 4.3 5.1 8.1 10.2 10.4 10.9 11.1

```lean
theorem n11_2 (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) :
    ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube),
      d.good → d.bounded N B → T.valid → T.n ≤ N → T.room d r δ →
        p ≤ (T.complete d k).real univ
```

## 11.3 · `IGBlueprint.n11_3`

`IGBlueprint/S11Box.lean` · Declared inputs 10.6 11.1 11.2

```lean
theorem n11_3 (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      F.arrivals k r N B δ H p M ∧ F.departures k r N B δ H p M
```

## 11.4 · `IGBlueprint.n11_4`

`IGBlueprint/S11Factor.lean` · Declared inputs 2.1 2.3 4.4 7.2 7.3 8.1 9.4 10.7 10.9 10.10 11.1 11.3

```lean
theorem n11_4 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L
```

## 12.1 · `IGBlueprint.n12_1`

`IGBlueprint/S12.lean` · Declared inputs 4.1 6.3 9.1 10.7

```lean
theorem n12_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∀ x y, Middle x → Middle y → SameStubs x y →
      GermAndLimit (p.K k x) (p.K k y) jWalk ∧
      ∀ n, GermAndLimit (p.runLaw k n x) (p.runLaw k n y) jRun) ∧
    ∀ s t, usable s → usable t → SameStubs s.1 t.1 → SameStubs s.2 t.2 →
      GermAndLimit (p.redraw k s) (p.redraw k t) J
```

## 12.2 · `IGBlueprint.n12_2`

`IGBlueprint/S12.lean` · Declared inputs 8.1 9.4 10.7 10.8 10.10 11.4 12.1

```lean
theorem n12_2 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields)
```

## 13.1 · `IGBlueprint.n13_1`

`IGBlueprint/S13.lean` · Declared inputs 7.2 8.2 9.4

```lean
theorem n13_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (G : Channel) (hg : G.good) :
    G.conditioned p k n (G.input p k) ∧
    ∀ e, StubPair.inside e G.region n →
      IsProbabilityMeasure (G.U p k e) ∧ IsProbabilityMeasure (G.base k e) ∧
      (∀ᵐ x ∂G.base k e, G.admitted e n x) ∧
      0 < G.R p k e univ ∧ Equivalent (G.R p k e) (G.base k e) ∧
      proportional (G.R p k e) (weight (G.base k e) (G.density p k e)) ∧
      ∀ x, G.admitted e n x → 0 < G.density p k e x ∧
        ∀ (U : ℕ → Channel) (f : ℕ → StubPair) (y : ℕ → Curve),
          (∀ i, (U i).admitted (f i) n (y i)) → G.approaches U →
          Tendsto (fun i => (f i).dist e) atTop (𝓝 0) → directedLimit atTop y x →
          Tendsto (fun i => (U i).density p k (f i) (y i)) atTop
            (𝓝 (G.density p k e x))
```

## 13.2 · `IGBlueprint.n13_2`

`IGBlueprint/S13.lean` · Declared inputs 4.3 11.1 13.1

```lean
theorem n13_2 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (e : StubPair) (he : e.inside half n) :
    (∀ x y, whole.admitted e n x → whole.admitted e n y →
      CommonPart (p.K k x) (p.K k y) ∧
      CommonPart ((p.K k x).map shields) ((p.K k y).map shields)) ∧
    (∀ s : Shields, let G : Channel := some s
                    usable s → e.inside G.region n → G.R p k e ≪ whole.R p k e) ∧
    ∀ ε : ℝ, 0 < ε → 0 < ((p.Q k).map (takeStubs n)) {f | e.dist f < ε}
```

## 13.3 · `IGBlueprint.n13_3`

`IGBlueprint/S13.lean` · Declared inputs 8.1 9.4 13.1 13.2

```lean
theorem n13_3 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (ν : Measure Curve) (J : Measure (Curve × Shields))
    (hj : IsProbabilityMeasure J) (hx : J.map Prod.fst = ν) (hm : ∀ᵐ x ∂ν, Middle x)
    (hK : Given J Prod.fst Prod.snd (fun x => (p.K k x).map shields))
    (hH : Given J Prod.snd Prod.fst (p.redraw k)) :
    whole.conditioned p k n ν
```

## 13.4 · `IGBlueprint.n13_4`

`IGBlueprint/S13.lean` · Declared inputs 7.2 9.4 10.1 10.3 10.6 10.9 13.1

```lean
theorem n13_4 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∃ μ, IsProbabilityMeasure μ ∧ Equivalent μ (p.Q k) ∧ ∀ f : ℝ → StubPair,
       (∀ᶠ n : ℝ in atTop, (f n).inside half n) →
       WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) μ) ∧
    ∀ ν, p.stationary k ν → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n : ℝ in atTop, 1-ε ≤ ν.real {x | let e := takeStubs n x
        whole.W p k e x ≤ B ∧ ENNReal.ofReal (1/B) ≤ whole.R p k e univ}
```

## 13.5 · `IGBlueprint.n13_5`

`IGBlueprint/S13.lean` · Declared inputs 9.1 9.4 12.2 13.3 13.4

```lean
theorem n13_5 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k
```

## 14.1 · `IGBlueprint.n14_1`

`IGBlueprint/S14.lean` · Declared inputs 4.1 4.5 4.6 5.1 5.3 7.1 7.4 10.4 10.6 10.7 10.8 10.9 11.2 11.3 11.4 13.2

```lean
theorem n14_1 (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0)
```

## 14.2 · `IGBlueprint.n14_2`

`IGBlueprint/S14.lean` · Declared inputs 1.1 2.1 3.2 7.1

```lean
theorem n14_2 (k : ℝ) (hk : ordinary k) :
    (∀ (U : Region) (x y : Sph) (f : SphereMap), ChordChart f U x y →
      backwards (chordIn f k .bare) = chordIn (f ∘ exchange) k .bare) ∧
    (∀ (s : Side) (r : ℝ), -2 < r → r ≤ 0 →
      ∃ F, MarkedFamily s.opp F ∧ F 0 = reverseLaw (chordal k (.one s 0 r)) ∧
        ∀ x, 0 ≤ x → F x = chordal k (.one s.opp (s.opp.sign*x) r)) ∧
    ∀ l r, -2 < l → -2 < r → ∀ μ, AlternatingPlaneChords k l r μ →
      (∀ ν, AlternatingPlaneChords k l r ν → ν = μ) →
        μ.map (Prod.map reciprocalReverse reciprocalReverse) = μ
```

## 14.3 · `IGBlueprint.n14_3`

`IGBlueprint/S14.lean` · Declared inputs 2.1 14.1

```lean
theorem n14_3 :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd
```

## 14.4 · `IGBlueprint.n14_4`

`IGBlueprint/S14.lean` · Declared inputs 5.1 5.3 14.1

```lean
theorem n14_4 (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b)
    (n : ℕ) (hn : 2 ≤ n) :
    (∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin n → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2*(n-1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin n, PathOf k (w.stack i) P (fun h => shift h (-2*i.val*lam k))
        (fun h => stackGraph k w h i))
```

## 15.1 · `IGBlueprint.n15_1`

`IGBlueprint/S15Shore.lean` · Declared inputs 2.1 4.3 6.2

```lean
theorem n15_1 (K : ℝ) (hK : 4 < K) :
    (∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      NoSimplePiece c ∧ ((∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
        RayStart c ∧ EndScreen c ∧ c.times (pt 0) = {0})) ∧
    FrontierCase K
```

## 15.2 · `IGBlueprint.n15_2`

`IGBlueprint/S15Shore.lean` · Declared inputs 2.1 2.2 2.5 6.2 15.1

```lean
theorem n15_2 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b) :
    ∀ s : Side, let r := s.select a b
      (r ≤ crit K → ∀ᵐ c ∂adjLaw K a b, s.physicalRay ⊆ c.trace) ∧
      (crit K < r → ∀ z ∈ s.physicalRay, ∀ᵐ c ∂adjLaw K a b, z ∉ c.trace)
```

## 15.3 · `IGBlueprint.n15_3`

`IGBlueprint/S15Shore.lean` · Declared inputs 1.1 2.5 15.1 15.2

```lean
theorem n15_3 (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hJ : IsOpen J) (hI : IsConnected J) (hs : J ⊆ s.ray)
    (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ soleAccess c (realPt x)
```

## 15.4 · `IGBlueprint.n15_4`

`IGBlueprint/S15Shore.lean` · Declared inputs 4.1 4.5 5.2 5.4

```lean
theorem n15_4 (k b x r : ℝ) (hk : flowing k) (hw : 0 < x) (hr : 0 < r)
    (w : Word) (hlegal : w.legal) (hb : b ∈ Ioo 0 (2*lam k))
    (hd : Disjoint (Icc (x-r) (x+r)) (insert 0 w.marks))
    (hh : ∀ y ∈ Icc (x-r) (x+r), w.heights k y = b - lam k)
    (E : Set ℝ) (he : IsCompact E) (hs : E ⊆ Ioo x (x+r))
    (hit : 0 < inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2))
      {c | hitsWithin E (Metric.closedBall (x : ℂ) r) c}) :
    ∀ H₀ : ℝ, r < H₀ → 0 < chordal k w {c | hitsWithin E {z | z.im < H₀} c}
```

## 15.5 · `IGBlueprint.n15_5`

`IGBlueprint/S15Arms.lean` · Declared inputs 2.1 2.5 3.2 4.1 5.2 6.2 15.1 15.4

```lean
theorem n15_5 (K : ℝ) (hK : narrow K) (r : ℝ) (hr : r ∈ Ioc (-2) (-dual K/2)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k/2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k/2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k/2 ∧ r' = r
```

## 15.6 · `IGBlueprint.n15_6`

`IGBlueprint/S15Arms.lean` · Declared inputs 2.2 2.5 2.6

```lean
theorem n15_6 (K : ℝ) (hK : narrow K) (z : ℝ) :
    let k := dual K
    HasLawOn (stripGff k) (stripFlow k z) (chordal k (outgoing k)) ∧
    ∀ᵐ c ∂chordal k (outgoing k), landed c
```

## 15.7 · `IGBlueprint.n15_7`

`IGBlueprint/S15Arms.lean` · Declared inputs 2.5 6.2 6.4 15.5

```lean
theorem n15_7 (K : ℝ) (hK : narrow K) (μ : Measure Arms)
    (h : PlaneArms (dual K) (-dual K/2) μ) :
    (∀ᵐ z ∂μ, overOne z.2) ∧ Positive μ {z | overOne z.2 ∧ freeArc z}
```

## 15.8 · `IGBlueprint.n15_8`

`IGBlueprint/S15Arms.lean` · Declared inputs 2.5 4.1 4.5 4.6 5.2 6.2 15.5 15.6 15.7

```lean
theorem n15_8 (K : ℝ) (hK : narrow K) (z : ℝ) :
    let k := dual K
    HasLawOn (stripGff k) (stripGraphPair k z) (stripArms k) ∧
    (stripArms k).map reflectArms = stripArms k ∧
    ∀ᵐ a ∂stripArms k, reflectionPockets a
```

## 16.1 · `IGBlueprint.n16_1`

`IGBlueprint/S16.lean` · Declared inputs 2.1 2.2 2.3 2.5 3.2 4.1 4.3 6.2 6.3 12.1 15.1 15.2 15.3 15.5

```lean
theorem n16_1 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (h : min a b < crit K) :
    ∀ w : Word, w.ordered → reverseLaw (adjLaw K a b) ≠ chordal K w
```

## 16.2 · `IGBlueprint.n16_2`

`IGBlueprint/S16.lean` · Declared inputs 16.1

```lean
theorem n16_2 :
    -2 < (-3/2 : ℝ) ∧ (-3/2 : ℝ) < crit 6 ∧ crit 6 = -1 ∧
    ∀ w : Word, w.ordered →
      reverseLaw (adjLaw 6 (-3/2) 0) ≠ chordal 6 w ∧
      inChart antiExchange ((adjLaw 6 (-3/2) 0).map Curve.rev) ≠ chordal 6 w
```

## 17.1 · `IGBlueprint.n17_1`

`IGBlueprint/S17Cut.lean` · Declared inputs 2.1 2.2 4.1 4.5 15.1 15.2 15.6 15.8 16.1

```lean
theorem n17_1 (K : ℝ) (hK : narrow K) :
    let P := stripCounter K
    ∃ F : Curve → Arms, HasLawOn P F (stripArms (dual K)) ∧
      Recovers P beforeZero (Prod.fst ∘ F) ∧
      (∀ᵐ c ∂P, critSplit c (F c)) ∧
      Given P (fun c => (beforeZero c,(F c).1)) afterZero (residual K ∘ Prod.snd) ∧
      Conditional P F id (fun a μ => independentPieces μ (pastGaps a ∪ actualFuture a)
        (fun C => inChart C.chart (critical K)))
```

## 17.2 · `IGBlueprint.n17_2`

`IGBlueprint/S17Refine.lean` · Declared inputs none

```lean
theorem n17_2 (P : Measure Curve) (hp : InvariantChord P)
    (cuts : ∀ z ∈ frontier half \ {pt 0,pole}, ∃ ν,
      HasCut P z false ν ∧ HasCut (reverseLaw P) z true ν) :
    reverseLaw P = P
```

## 17.3 · `IGBlueprint.n17_3`

`IGBlueprint/S17Reversal.lean` · Declared inputs 3.2 5.3 15.1 15.2 15.8 16.1 17.1 17.2

```lean
theorem n17_3 (K a b : ℝ) (hK : narrow K) (ha : crit K ≤ a) (hb : crit K ≤ b) :
    AdjacentReversal K a b ∧ AdjacentReversal K 0 0 ∧
      reverseLaw (chordal K .bare) = chordal K .bare
```

## 18.1 · `IGBlueprint.n18_1`

`IGBlueprint/S18.lean` · Declared inputs 1.1 2.1 2.2 2.5 3.2 4.7 9.5 15.1 15.2 15.3 17.3

```lean
theorem n18_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    SideChance (adjLaw k (avoid k) (avoid k)) (fun z => (1-z.re)/2) ∧
    SideChance (adjLaw K (crit K) (crit K)) (fun z => 1/2 + (k/4-1/2)*z.re) ∧
    HasStripCoupling k (avoid k) (lp k) (-2*lp k) false ∧
    HasStripCoupling K (crit K) (2*lp k - lam k) (2*lam k) true
```

## 19.1 · `IGBlueprint.n19_1`

`IGBlueprint/S19.lean` · Declared inputs 2.1 2.2 2.6 4.1 4.4 5.1 15.1 16.1

```lean
theorem n19_1 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (s : Side)
    (x : ℝ) (hx : x ∈ s.ray) (hfree : x ∉ w.marks) :
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => a.childLaws w K P)
```

## 19.2 · `IGBlueprint.n19_2`

`IGBlueprint/S19.lean` · Declared inputs 17.2 19.1

```lean
theorem n19_2 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U
```

## 19.3 · `IGBlueprint.n19_3`

`IGBlueprint/S19.lean` · Declared inputs 4.1 17.2 19.1

```lean
theorem n19_3 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (hn : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K)
```

## 19.4 · `IGBlueprint.n19_4`

`IGBlueprint/S19.lean` · Declared inputs 2.1 3.2 5.1 5.3 6.2 15.1 15.3 15.5 16.1 17.3 19.1 19.2 19.3

```lean
theorem n19_4 (K a b : ℝ) (hK : 8 < K) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw K a b) ↔ a = K/4-2 ∧ b = K/4-2
```

## 19.5 · `IGBlueprint.n19_5`

`IGBlueprint/S19.lean` · Declared inputs 19.4

```lean
theorem n19_5 (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw 8 a b) ↔ 0 ≤ a ∧ 0 ≤ b
```

## 20.0 · `IGBlueprint.n20_0`

`IGBlueprint/S20.lean` · Declared inputs 1.1 1.4 2.1

```lean
theorem n20_0 (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    GapContraction q ρ μ ∧ Nonmerger μ ∧ LevelBounds q ρ μ ∧
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn →
      let a := CircleWord.one w (w+x) ρ
      (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid) ∧
    (∃! P, PlaneLaw q ρ μ P) ∧
    (∀ᵐ a ∂wpLaw q ρ μ, a.radiusEstimate) ∧
    ∀ τ, RecordStop (wpLaw q ρ μ) PlaneRay.past τ → PlaneRestart q ρ μ (wpLaw q ρ μ) τ
```

## 20.1 · `IGBlueprint.n20_1`

`IGBlueprint/S20.lean` · Declared inputs 1.1 2.1 20.0 20.2

```lean
theorem n20_1 (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) ∧
        (ρ < avoid q → ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D)) ∧
    ∀ᵐ a ∂wpLaw q ρ μ, Tendsto (pt ∘ a.η) atTop (𝓝 pole)
```

## 20.2 · `IGBlueprint.n20_2`

`IGBlueprint/S20.lean` · Declared inputs 1.1 2.1 2.4 15.1 20.0

```lean
theorem n20_2 (q ρ μ w : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ N ∈ 𝓝 (cis (w+π)),
      (∀ᶠ t in atTop, r.tip t ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t)))
```

## 21.1 · `IGBlueprint.n21_1`

`IGBlueprint/S21Radial.lean` · Declared inputs 1.1 2.1 2.2 20.0

```lean
theorem n21_1 (q b C : ℝ) (hq : 0 < q) :
    (∀ a : CircleWord, a.ordered →
      let μ := b/Real.sqrt q
      a.boundary q C ∧ (∃! ν, RadialLaw q μ a ν) ∧
      RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed)) ∧
    ∃ L, DiskKernels q b C L
```

## 21.2 · `IGBlueprint.n21_2`

`IGBlueprint/S21Entrance.lean` · Declared inputs 1.1 2.2 2.3 20.0 20.1 21.1

```lean
theorem n21_2 (p : Seed) (hp : p.good) :
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
    ∃ J, IsEntrance p J
```

## 21.3 · `IGBlueprint.n21_3`

`IGBlueprint/S21Entrance.lean` · Declared inputs 2.1 2.2 20.0 20.1 21.1 21.2

```lean
theorem n21_3 (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) :
    J.map (markless p) = (entrance p).map (markless p) ∧
    (p.ρ ≠ 0 ∨ (∀ᵐ x ∂J, x.1.canonical) → J = entrance p) ∧
    (∀ t, Recovers p.rayLaw (fun e => e.unmarked t) (fun e => e.past t))
```

## 22.1 · `IGBlueprint.n22_1`

`IGBlueprint/S22.lean` · Declared inputs 4.1 4.7 20.0 20.1 21.2 21.3

```lean
theorem n22_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hp : p.good) (hU : properData U m) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m)
```

## 23.1 · `IGBlueprint.n23_1`

`IGBlueprint/S23.lean` · Declared inputs 1.1 1.4 2.1 2.2 4.5 5.1 20.0 20.1 22.1

```lean
theorem n23_1 (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip
```

## 24.1 · `IGBlueprint.n24_1`

`IGBlueprint/S24Window.lean` · Declared inputs 2.1 2.2 2.3 4.1 20.0 21.1 21.2 22.1

```lean
theorem n24_1 :
    (∀ p : Seed, p.good → PlaneWindows p) ∧
    ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      o.graph q b C (diskK q b C o.a) ∧
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J
```

## 24.2 · `IGBlueprint.n24_2`

`IGBlueprint/S24Window.lean` · Declared inputs 2.2 2.3 21.1 24.1

```lean
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a
```

## 24.3 · `IGBlueprint.n24_3`

`IGBlueprint/S24Coordinate.lean` · Declared inputs 2.2 4.3 21.1 21.2 21.3 22.1

```lean
theorem n24_3 (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (hk : flowing k)
    (hc : c.good) (hm : properData c.U m) :
    ∀ B, exitWindow B c.U → c.pair k m B ∧
      ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O
```

## 24.4 · `IGBlueprint.n24_4`

`IGBlueprint/S24Order.lean` · Declared inputs 2.2 20.1 21.2 21.3

```lean
theorem n24_4 (p : Seed) (hp : p.good) :
    Mixing (entrance p) (dyadicJoint p)
```

## 24.5 · `IGBlueprint.n24_5`

`IGBlueprint/S24Order.lean` · Declared inputs 24.4

```lean
theorem n24_5 (p : Seed) (hp : p.good) (lt : TailOrder p) (hlt : Ranks p lt) :
    PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst
```

## 25.1 · `IGBlueprint.n25_1`

`IGBlueprint/S25Germ.lean` · Declared inputs 2.3 21.2 22.1

```lean
theorem n25_1 (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : OrdinaryFamily b k P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all) :
    ∀ d : Disclosure, SurveyKernel b P h z γ s d
```

## 25.2 · `IGBlueprint.n25_2`

`IGBlueprint/S25Fields.lean` · Declared inputs 4.1

```lean
theorem n25_2 (g : Gauge) (hg : g.plane) :
    (∀ U V m, Greenian U → Harmonic (points U) m → insideCompactly V U →
      Equivalent (g.properLaw U m V) (g.planeLaw V)) ∧
    ∀ z : ℂ, ∀ r : ℝ, 0 < r → ∀ (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ),
      (∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧
        Metric.ball z (R n) ⊆ points (U n)) →
      Tendsto R atTop atTop → (∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C) →
        Tendsto (fun n => tv (g.properLaw (U n) (m n) (ballWin z r))
          (g.planeLaw (ballWin z r))) atTop (𝓝 0)
```

## 25.3 · `IGBlueprint.n25_3`

`IGBlueprint/S25Fields.lean` · Declared inputs 25.1

```lean
theorem n25_3 (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (hb : b.valid) (hp : IsProbabilityMeasure P) (hh : HasLawOn P h b.law) :
    (∀ A : Ω → Window, AEMeasurable A P → (∀ᵐ x ∂P, b.allowed (A x)) →
      (LocalExperiment b P h A ↔ Containment b P h A)) ∧
    ∀ (n : ℕ) (A : Ω → Fin n → Window), IndependentOver P h A →
      (∀ i, (∀ᵐ x ∂P, b.allowed (A x i)) ∧ Containment b P h (fun x => A x i)) →
        Containment b P h (fun x => leaveOpen b.U (A x))
```

## 25.4 · `IGBlueprint.n25_4`

`IGBlueprint/S25Fields.lean` · Declared inputs 24.4 25.3

```lean
theorem n25_4 (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (A : Ω → Fin 2 → Window) (M M₂ : Ω → Fld b.U)
    (hb : b.valid) (hU : b.U = ⊤) (hp : IsProbabilityMeasure P)
    (hh : HasLawOn P h b.law) (hi : IndependentOver P h A)
    (hs : ∀ i, ∀ᵐ x ∂P, singleWall b (A x i))
    (hl : ∀ i, LocalExperiment b P h (fun x => A x i))
    (hm : LocalMean b P h (fun x => leaveOpen b.U (A x)) M)
    (hm₂ : LocalMean b P h (fun x => A x 1) M₂) :
    ∀ᵐ x ∂P, ∀ z ∈ b.wall (A x 1),
      z ∉ closure (b.wall (A x 0) \ b.wall (A x 1)) →
        Tendsto (hvalue (M x - M₂ x)) (𝓝[points (leaveOpen b.U (A x))] z) (𝓝 0)
```

## 25.5 · `IGBlueprint.n25_5`

`IGBlueprint/S25Bank.lean` · Declared inputs 4.1 25.1

```lean
theorem n25_5 {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (h M₁ M : Ω → Fld b.U) (A B : Ω → Window)
    (f : Ω → ℂ → ℂ) (r : ℝ)
    (hp : IsProbabilityMeasure P) (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) (hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x)
```

## 25.6 · `IGBlueprint.n25_6`

`IGBlueprint/S25Interior.lean` · Declared inputs 4.1 4.3 22.1 23.1 24.1 25.5

```lean
theorem n25_6 (k : ℝ) (hk : flowing k) :
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed k z y.1 x s F α) ∧
        ∀ s F α, Aimed k z y.1 x s F α → terminalTest k d x α
```

## 25.7 · `IGBlueprint.n25_7`

`IGBlueprint/S25Fields.lean` · Declared inputs 21.2 25.1 25.2

```lean
theorem n25_7 (p : Seed) (hp : p.good) (τ : PlaneRay → ℝ)
    (hs : RecordStop p.rayLaw PlaneRay.past τ) :
    Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun _ μ => Tendsto (fun R : ℝ =>
        tv (μ.map (fun h => h.part (remote R)))
          ((wpField p.r).map (fun h => h.part (remote R)))) atTop (𝓝 0))
```

## 26.1 · `IGBlueprint.n26_1`

`IGBlueprint/S26Inverse.lean` · Declared inputs 21.2 22.1 24.4

```lean
theorem n26_1 (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i)))
```

## 26.2 · `IGBlueprint.n26_2`

`IGBlueprint/S26Reflection.lean` · Declared inputs none

```lean
theorem n26_2 :
    (∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
      (U : Window) (P : Measure Ω) (h M : Ω → Fld U) (K : Ω → Set ℂ)
      (m : ℂ → ℝ), Greenian U → Harmonic (points U) m → GFF P h m →
      ConditionalField G P h M →
      (∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧
        HarmonicDist (M x) (points U \ K x)) →
      ∀ᵐ x ∂P, let f := hvalue (M x);
        (∀ L ⊆ points U, IsCompact L → logBound f L (K x) ∧
          ∀ g r, bankChart (points U \ K x) r g → MapsTo g (halfDisk r) L →
            chartBound (f ∘ g) r) ∧
        (Bornology.IsBounded (points U) → bddMean (points U) m →
          logBound f (points U) (K x ∪ frontier (points U)) ∧
          chartBounds f (points U \ K x)) ∧
        (U = hWin → bddMean H m →
          logBound (f ∘ invCayley) D (invCayley ⁻¹' K x ∪ circle) ∧
          chartBounds (f ∘ invCayley) (D \ invCayley ⁻¹' K x))) ∧
    ∀ r : ℝ, 0 < r → ∀ f, Harmonic (halfDisk r) f → chartBound f r →
      ∀ a ∈ Ioo (-r) r,
        (∀ x ∈ Ioo (-r) r, x ≠ a → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) →
          Tendsto f (𝓝[H] (a : ℂ)) (𝓝 0) ∧ oddAcross r f
```

## 26.3 · `IGBlueprint.n26_3`

`IGBlueprint/S26Inverse.lean` · Declared inputs 20.1 26.1

```lean
theorem n26_3 {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → Recovers P Z h) ∧
    (b.U ≠ ⊤ → ((scDomain b.U → thickBoundary b.U) ∧
      (thickBoundary b.U → large)))
```

## 26.4 · `IGBlueprint.n26_4`

`IGBlueprint/S26Counterexample.lean` · Declared inputs 22.1 25.1 26.1

```lean
theorem n26_4 (k : ℝ) (hk : flowing k) :
    let p := Seed.flow k 0 0
    HiddenIndex p false ∧ selectZero p ∧
    TrivialAt (halfExit p) (germ (.proper dWin 0) (halfExit p) Prod.snd
      (fun _ => ()) (fun _ => punctured))
```

## 26.5 · `IGBlueprint.n26_5`

`IGBlueprint/S26Counterexample.lean` · Declared inputs 21.2 22.1 25.1 26.1 26.4

```lean
theorem n26_5 :
    let p := Seed.counter 6 (-2*chi (dual 6)) 0
    p.ρ = 0 ∧ p.r = 2*lam 6 ∧ HiddenIndex p true
```

## 26.6 · `IGBlueprint.n26_6`

`IGBlueprint/S26Reflection.lean` · Declared inputs 25.5

```lean
theorem n26_6 (f : ℂ → ℝ) (r : ℝ) (hr : 0 < r) (hf : Harmonic (halfDisk r) f)
    (hb : chartBound f r) (hw : weakZero r f) : oddAcross r f
```

## 27.1 · `IGBlueprint.n27_1`

`IGBlueprint/S27Arrival.lean` · Declared inputs 2.4 4.5 5.4 21.2 22.1 23.1 24.3 25.6 26.1

```lean
theorem n27_1 (k : ℝ) (hk : flowing k) :
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
    ShrinkingTrials k
```

## 27.2 · `IGBlueprint.n27_2`

`IGBlueprint/S27Secant.lean` · Declared inputs none

```lean
theorem n27_2 (k : ℝ) (hk : flowing k) (e : Side) (a b : Passage) (s t : ℝ)
    (hp : a.pairedAt b s t) (F : Flattening) (hf : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) (m n : ℤ)
    (hl : F.branches e a b s t m n) :
    (∃ V : Sector, ∃ x y, V.realizes e a b s t x y) ∧
    ∀ (V : Sector) x y, V.realizes e a b s t x y →
      ∀ᶠ u in 𝓝[>] s, ∀ᶠ v in 𝓝[<] t,
        V.difference e a b k s t x y u v = b.offset-a.offset + ((n-m : ℤ) : ℝ)*period k
```

## 27.3 · `IGBlueprint.n27_3`

`IGBlueprint/S27Arrival.lean` · Declared inputs 2.3 2.4 4.1 5.4 21.2 24.1 25.1 25.5 27.1 27.4

```lean
theorem n27_3 (k : ℝ) (hk : flowing k) :
    ShortHelpers k ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t
```

## 27.4 · `IGBlueprint.n27_4`

`IGBlueprint/S27Order.lean` · Declared inputs 2.5 4.1 4.6 5.3 21.2 24.1 25.1 25.5 27.2

```lean
theorem n27_4 (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K
```

## 27.5 · `IGBlueprint.n27_5`

`IGBlueprint/S27Common.lean` · Declared inputs 4.1 21.2 22.1 24.1 25.1 25.2 25.5 27.1 27.3 27.4

```lean
theorem n27_5 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          LocalRule k T (l.field O p (h x)) A B s t
```

## 27.6 · `IGBlueprint.n27_6`

`IGBlueprint/WallArrival.lean` · Declared inputs 2.4 4.1 4.5 22.1 25.6 26.1 26.3 27.1

```lean
theorem n27_6 (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar)
    (hp : p.good) (hk : p.q < 4) (hu : properData U m) (hw : W.good p U m) :
    Conditional (maximal p U m) Prod.fst Prod.snd (W.landingRule p)
```

## 28.1 · `IGBlueprint.n28_1`

`IGBlueprint/S28Loops.lean` · Declared inputs 1.1 4.5 5.4 20.0 23.1

```lean
theorem n28_1 (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    (∃ Z : ℕ → PlaneRay → ℝ, (∀ n, RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a ∂p.rayLaw, (∀ n, a.clean (Z n a)) ∧
        Tendsto (fun n => Z n a) atTop atBot) ∧
    ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      (∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a)) ∧
      ∀ t, Known p.rayLaw (observed (fun a : PlaneRay => a.past t))
        {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)}
```

## 28.2 · `IGBlueprint.n28_2`

`IGBlueprint/S28Returns.lean` · Declared inputs 4.1 4.6 21.1 23.1 24.1 25.5 27.1 27.3 27.4 27.5 28.1

```lean
theorem n28_2 (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    representsReturns p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b p P (fun _ => 0) θ h γ →
      ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.«over» O →
      ∀ T, Typical p.q T →
      ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
        let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
        let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
        a.pairedAt c s t → a.pos s ∈ points O →
        l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
          LocalRule p.q T (l.field O p (h x)) a c s t
```

## 28.3 · `IGBlueprint.n28_3`

`IGBlueprint/S28Graph.lean` · Declared inputs 20.1 21.2 22.1 23.1 24.5 27.5 28.2

```lean
theorem n28_3 (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U
```

## 28.4 · `IGBlueprint.n28_4`

`IGBlueprint/S28Graph.lean` · Declared inputs 20.1 23.1 24.5 26.3 27.1 27.5 28.2 28.3

```lean
theorem n28_4 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ)
    (b : Background) (P : Measure Ω) (z : ι → ℂ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hf : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    Recovers P h Z ∧
    (b.U = ⊤ →
      (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      (denseList b.U z → Recovers P Z h))
```

## 29.1 · `IGBlueprint.n29_1`

`IGBlueprint/S29Lifts.lean` · Declared inputs 21.2 23.1 24.5 27.5 28.3

```lean
theorem n29_1 (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1))
```

## 29.2 · `IGBlueprint.n29_2`

`IGBlueprint/S29Lifts.lean` · Declared inputs 21.2 24.4 28.3 29.1

```lean
theorem n29_2 (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      (a 0).between (b 0) (a 1)
```

## 29.3 · `IGBlueprint.n29_3`

`IGBlueprint/S29Support.lean` · Declared inputs none

```lean
theorem n29_3 (a : HalfPath) (ha : a.valid) :
    (∀ t, a.hydro t (a.cap t) (a.f t)) ∧ a.cap 0 = 0 ∧
    Continuous a.cap ∧ Monotone a.cap ∧
    (∀ t u, a.cap t = a.cap u → a.exterior t = a.exterior u) ∧
    (∀ s, a.edge s 0 = 0 ∧ a.capContinuous (a.edge s) ∧
      Monotone (fun t => s.sign*a.edge s t) ∧
      ∀ x, 0 ≤ s.sign*x → a.mark s x 0 = x ∧ a.capContinuous (a.mark s x) ∧
        Monotone (fun t => s.sign*a.mark s x t)) ∧
    (∀ t, 0 < a.cap t → a.edge .left t < a.edge .right t) ∧
    (Function.Injective a.η → StrictMono a.cap ∧ ∃ W, a.driven W)
```

## 29.4 · `IGBlueprint.n29_4`

`IGBlueprint/S29Forces.lean` · Declared inputs 1.1 2.1 2.2 29.3

```lean
theorem n29_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (hF : F.IsRightContinuous)
    (X : Ω → HalfPath) (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    (q : ℝ) (hq : 0 < q) (hq' : q ≠ 4) (w : Word) (hw : w.legal)
    (d : Steps) (hd : d.valid) (b : ℝ) (hb : ∀ᶠ r in atTop, d.value r = b)
    (h : Ω → HField) (hh : GFF P h d.mean)
    (M : ChordMeans Ω) (hm : IsMeanProcess P F X h M)
    (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ) (n : Ω → ℝ≥0 → ℤ) (p : ℝ)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t * p) (M x t))
    (hp : AllowedShifts P F X w S W n p)
    (hc : GreenBrackets P F X M ∨
      (p = 0 ∧ ExteriorCovariance P F X h M ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∃ N : ChordMeans Ω, IsMeanProcess P F X h N ∧
        ∀ᵐ x ∂P, (X x).collapse (Y x) ∧
          (∀ t ∈ S x, W x t = (Y x).W ((X x).cap t) ∧
            (0 < (X x).cap t → n x t = 0)) ∧
          ∀ t, (X x).formula q w b t ((Y x).W ((X x).cap t)) 0 (N x t)
```

## 29.5 · `IGBlueprint.n29_5`

`IGBlueprint/S29Banks.lean` · Declared inputs 28.1 29.1 29.2

```lean
theorem n29_5 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1)
```

## 29.6 · `IGBlueprint.n29_6`

`IGBlueprint/S29Banks.lean` · Declared inputs 22.1 23.1 28.1 28.2

```lean
theorem n29_6 (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t
```

## 29.7 · `IGBlueprint.n29_7`

`IGBlueprint/S29Cones.lean` · Declared inputs 21.2 23.1 25.1 25.5 26.2 27.2 29.5 29.6

```lean
theorem n29_7 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))
```

## 29.8 · `IGBlueprint.n29_8`

`IGBlueprint/S29Cones.lean` · Declared inputs 1.1 2.2 22.1 24.1 25.1 25.5 26.2 28.3 29.2 29.3 29.4 29.5 29.7

```lean
theorem n29_8 {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (ha : -chi k < α) (hl : 0 ≤ θ 0) (ho : θ 0 < θ 1)
    (hr : θ 1 < (Seed.flow k α β).r/chi k) :
    let p := Seed.flow k α β
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    let B := fun x => (X x).companion (γ x 1)
    (∀ h, conicPair p P θ h γ →
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
    (∀ (U : Window) m (h : Ω → Fld U), properData U m →
      RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
        ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1))
```

## 29.9 · `IGBlueprint.n29_9`

`IGBlueprint/S29Three.lean` · Declared inputs 5.3 29.5 29.8

```lean
theorem n29_9 (p : Seed) (P : Measure Ω)
    (θ : Fin 3 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hp : p.good) (hk : p.q < 4) (hl : 0 ≤ θ 0)
    (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r/p.σ)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    let X := fun x => γ x 0
    let Z := fun x => ((X x).ground,(X x).companion (γ x 2))
    let C := fun x => (Ray.geometry ⊤ 0 (γ x 0),Ray.geometry ⊤ 0 (γ x 2))
    Recovers P C Z ∧ Recovers P Z C ∧
    Conditional P Z (fun x => (X x).companion (γ x 1)) (MiddleLaw p θ)
```

## 29.10 · `IGBlueprint.n29_10`

`IGBlueprint/S29Three.lean` · Declared inputs 28.1 28.2 29.5 29.8 76.6

```lean
theorem n29_10 (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hg : conicPair (.flow 3 0 0) P ![0,π] h γ) :
    ∀ e : Side, Positive P {x |
      let a := γ x 0
      ∃ l : Lens, l.based (.flow 3 0 0) 0 a ∧
        l.physicalError (Ray.limitPath ⊤ 0 a) e ∧
        l.crosses (sheets (.flow 3 0 0) π (γ x 1) 0).packedLine}
```

## 29.11 · `IGBlueprint.n29_11`

`IGBlueprint/S29Three.lean` · Declared inputs 22.1 23.1 27.5 28.2 28.4 29.1 29.2

```lean
theorem n29_11 (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (A.crossPairs B).encard ≤ 1
```

## 29.12 · `IGBlueprint.n29_12`

`IGBlueprint/S29Off.lean` · Declared inputs 22.1 24.5 27.1 27.3 27.5 28.2 28.3 28.4 29.1 29.2 29.11

```lean
theorem n29_12 (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hw : Complex.exp u ∈ points b.U) :
    let F := offGraph b p u v
    OffGraph b p u v F ∧
    (∀ᵐ h ∂b.law, (F h).allowedCrossings p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
      (θ : ℝ) (γ : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
      RaySample b p P 0 θ h γ →
        ∀ᵐ x ∂P, let a := Passage.fromRay b.U 0 (γ x) p θ
          a.selfCrossings = ∅ ∧
          (a.crossPairs (F (h x)).passage).encard ≤ ((2+⌈period p.q/p.r⌉₊ : ℕ) : ℕ∞)
```

## 29.13 · `IGBlueprint.n29_13`

`IGBlueprint/S29Off.lean` · Declared inputs 23.1 27.2 27.5 29.1 29.12

```lean
theorem n29_13 (k α : ℝ) (hk : flowing k) (ha : -chi k < α) :
    ∀ (β : ℝ) (b : Background) (u : ℂ) (v : ℝ),
      let p := Seed.flow k α β
      b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
        ∀ᵐ h ∂b.law,
          (offGraph b p u v h).passage.selfCrossings.encard ≤ (crossingBound k α : ℕ∞)
```

## 29.14 · `IGBlueprint.n29_14`

`IGBlueprint/S29Spacing.lean` · Declared inputs 5.1 23.1 29.8 29.9

```lean
theorem n29_14 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hg : RayFamily (.plane (Seed.flow 2 (chi 2) 0).r) (.flow 2 (chi 2) 0)
      P (fun _ => 0) ![0,π,2*π] h γ) :
    let p := Seed.flow 2 (chi 2) 0
    p.ρ = 2 ∧ p.r = 4*lam 2 ∧ coneWord p (2*π*p.σ) = .adjacent 0 0 ∧
    ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x 0)).Simple ∧
      ∃ l : Lens, l.based p 0 (γ x 0) ∧
      (∀ j : Lens, j.based p 0 (γ x 0) → j.dom = l.dom) ∧
      twoRegions (l.transit p (2*π) (γ x 2)) (l.transit p π (γ x 1))
```

## 29.15 · `IGBlueprint.n29_15`

`IGBlueprint/S29Spacing.lean` · Declared inputs 2.1 4.3 15.2 23.1 28.1 29.8

```lean
theorem n29_15 (n : ℕ) (hn : 1 ≤ n) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (k α β t : ℝ) (h : Ω → PlaneField) (γ : Ω → Fin n → Ray),
      flowing k → -chi k < α →
      let p := Seed.flow k α β
      let θ := fun i : Fin n => t + i.val*p.r/(n*chi k)
      RayFamily (.plane p.r) p P (fun _ => 0) θ h γ →
        (∀ᵐ x ∂P, separatedRays (γ x) ↔ k*lam k/2 ≤ p.r/n) ∧
        (p.r/n = k*lam k/2 ↔ α = spacingValue n k)) ∧
    StrictMonoOn (spacingValue n) (Ioo 0 4) ∧
    (∀ α, (∃ k, flowing k ∧ α = spacingValue n k) ↔ α < (n : ℝ)/2) ∧
    spacingValue n (8/((n : ℝ)+2)) = 0
```

## 29.16 · `IGBlueprint.n29_16`

`IGBlueprint/S29Phase.lean` · Declared inputs 29.12

```lean
theorem n29_16 (p : Seed) (b : Background) (u : ℂ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hw : Complex.exp u ∈ points b.U) :
    let P := period p.q
    (∃! μ, HaarPhases P p.r μ) ∧
    (∀ μ, HaarPhases P p.r μ → PhaseRule b p u μ) ∧
    (p.A = p.σ → p.r = 2*P ∧ PhaseRule b p u (Measure.dirac 0)) ∧
    (p.A = -p.σ/2 → p.r = P/2 ∧ generatedPhases p.r P = {0} ∧
      ∀ v, ∀ᵐ h ∂b.law, ¬(offGraph b p u v h).startsTogether (offGraph b p u (v+p.r) h)) ∧
    ((¬∃ q : ℚ, p.r/P = q) →
      HaarPhases P p.r (uniformHeight P) ∧
      let ν := (uniformHeight p.r).map (modHeight P)
      ν.map (fun v => modHeight P (v+p.r)) ≠ ν ∧
        (∫ v, cis (fullTurn*v/P) ∂ν) =
          (cis (fullTurn*p.r/P)-1)/((fullTurn*p.r/P : ℝ)*Complex.I))
```

## 30.1 · `IGBlueprint.n30_1`

`IGBlueprint/S30Access.lean` · Declared inputs 22.1 23.1 27.5 28.1 28.2 28.4 29.1 29.8 29.11

```lean
theorem n30_1 (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ (l : ℕ) (s : Schedule n l), d.cutsFit (γ x) s →
      (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z (γ x) s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc (γ x) ∘ s) V A
```

## 30.2 · `IGBlueprint.n30_2`

`IGBlueprint/S30Marked.lean` · Declared inputs 2.2 4.1 22.1 25.1 25.5 26.1 26.2 26.3 28.4 29.7 29.8 30.1

```lean
theorem n30_2 {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M) ∧ r.commonSeed P
```

## 30.3 · `IGBlueprint.n30_3`

`IGBlueprint/S30Lattice.lean` · Declared inputs 22.1 26.1 30.2

```lean
theorem n30_3 (P : Measure Ω) (r : SurveyRun d m Ω) (hf : d.samples P r.h r.γ)
    (ho : d.ordinary) (ha : r.geometric P) (hc : r.compact P)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hr : r.relativeKnown P) :
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧
    ∀ g : Advances r, g.beforeJoin P → g.limitLaw P
```

## 30.4 · `IGBlueprint.n30_4`

`IGBlueprint/S30Observation.lean` · Declared inputs 2.2 2.3 4.1 4.7 21.2 22.1 24.1 25.1 25.3 28.2 30.2 30.3

```lean
theorem n30_4 (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P)
```

## 30.5 · `IGBlueprint.n30_5`

`IGBlueprint/S30Observation.lean` · Declared inputs 22.1 25.1 30.2 30.3 30.4

```lean
theorem n30_5 (hr : r.legal P) (he : r.escapes P) : r.terminal P
```

## 31.1 · `IGBlueprint.n31_1`

`IGBlueprint/S31Nets.lean` · Declared inputs 2.4 2.6 21.2 22.1 23.1 24.3 27.1 27.5 28.4 30.2

```lean
theorem n31_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hs : SameField b k P z (fun _ => θ) h γ) (hz : range z = dyadicSeeds b.U) :
    (b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)) ∧
    ∀ o s, 0 < s → insideCompactly (ballWin o (6*s)) b.U →
      ∀ᵐ x ∂P, finiteExits b.U z (γ x) o s
```

## 31.2 · `IGBlueprint.n31_2`

`IGBlueprint/S31Nets.lean` · Declared inputs 23.1 27.1 28.2 30.5 31.1

```lean
theorem n31_2 :
    (∀ (U : Window) m k, properMean U m → flowing k →
      ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k),
          Ray.escapes U z x.1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
      (r : SurveyRun d l Ω), d.b.U ≠ ⊤ → d.ordinary → r.legal P → r.terminal P
```

## 31.3 · `IGBlueprint.n31_3`

`IGBlueprint/S31Samples.lean` · Declared inputs 22.1 25.2 26.1 26.3 28.4 30.4

```lean
theorem n31_3 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a : TreeSample U Ω) (ha : a.valid P m k θ z w) :
    Recovers P (a.observedAt z) (a.additional w) ∧
    (range w = dyadicSeeds U → ∀ b : TreeSample U Ω, b.valid P m k θ z w →
      a.observedAt z =ᵐ[P] b.observedAt z → ∀ᵐ x ∂P, a.heightTest b w k x)
```

## 31.4 · `IGBlueprint.n31_4`

`IGBlueprint/S31Samples.lean` · Declared inputs none

```lean
theorem n31_4 (P : Measure Ω) (m : ℂ → ℝ) (hu : properMean U m)
    (h g : Ω → Fld U) (hh : GFF P h m) (hg : GFF P g m)
    (hc : ∀ᵐ x ∂P, ∃ c, h x = shift (g x) c) :
    h =ᵐ[P] g
```

## 31.5 · `IGBlueprint.n31_5`

`IGBlueprint/S31Banks.lean` · Declared inputs 25.5 27.2 27.5 28.2 29.7 30.1 31.2

```lean
theorem n31_5 (P : Measure Ω) (hp : IsProbabilityMeasure P) (k θ φ : ℝ) (hk : flowing k)
    (b c : Background) (z w : ℂ) (h : Ω → Fld b.U) (g : Ω → Fld c.U)
    (a f : Ω → Ray)
    (h₁ : ordinarySample P b k z θ h a) (h₂ : ordinarySample P c k w φ g f) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U z (a x) k θ
      let B := Passage.ray c.U w (f x) k φ
      let V := b.U ⊓ c.U
      let F := restrictField V (h x) - restrictField V (g x)
      A.bankDeltas B F k θ φ ∧
      (F = 0 → differentAngles θ φ → ¬ A.sharedAny B)
```

## 31.6 · `IGBlueprint.n31_6`

`IGBlueprint/S31Winding.lean` · Declared inputs 28.4 29.2 29.11 31.5

```lean
theorem n31_6 [Countable ι] (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (L R : Ω → ι → Ray)
    (hl : planeSamples k θ P z h L) (hr : planeSamples k (θ+π) P z h R) :
    ∀ᵐ x ∂P,
      (∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e) ∧
      ∀ i j a, z i ≠ z j → z i ≠ z a → z j ≠ z a →
        let e := fun u => port k θ z (L x) u a
        (walkAround z (L x) (R x) i j).winds (z a) (((e i).val : ℤ) - (e j).val)
```

## 31.7 · `IGBlueprint.n31_7`

`IGBlueprint/S31Inverse.lean` · Declared inputs 4.1 22.1 25.2 27.1 28.2 28.4 30.1 30.4 31.1 31.3 31.6

```lean
theorem n31_7 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a b : TreeSample U Ω) (ha : a.valid P m k θ z w) (hb : b.valid P m k θ z w)
    (hw : range w = dyadicSeeds U) (he : a.observedAt z =ᵐ[P] b.observedAt z)
    (o : ℂ) (s : ℝ) (hs : 0 < s) (ho : insideCompactly (ballWin o (6*s)) U) :
    let V := ballWin o (4*s)
    let r := period k
    ∃ K, Given (wpField r) (fun f => f.part V) id K ∧
      ∀ᵐ x ∂P, ∀ e : Side,
        let H₀ := e.select (a.field x) (b.field x)
        let g := reduceField r (restrictField V H₀)
        ∀ᵐ f ∂K g, f.part V = g ∧ a.interfaces b w k θ x o s f.rep
```

## 31.8 · `IGBlueprint.n31_8`

`IGBlueprint/S31Inverse.lean` · Declared inputs 30.1 31.2 31.4 31.5 31.7

```lean
theorem n31_8 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ) :
    let Y := fun x => geometries U z (γ x)
    ((¬∃ i : ℤ, 2/(4-k) = i) → Recovers P Y h) ∧
    ∀ φ w δ, differentAngles θ φ → denseRays P m k φ w h δ →
      Recovers P (fun x => (Y x,geometries U w (δ x))) h
```

## 31.9 · `IGBlueprint.n31_9`

`IGBlueprint/S31Inverse.lean` · Declared inputs 26.3 30.3 30.4 31.1 31.3 31.4 31.5 31.7 31.8

```lean
theorem n31_9 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ)
    (hk : k ≠ 2) :
    Recovers P (fun x => geometries U z (γ x)) h
```

## 32.1 · `IGBlueprint.n32_1`

`IGBlueprint/S32Order.lean` · Declared inputs 27.1 27.5 28.2 28.4 31.1 31.3 31.5 31.6 31.7

```lean
theorem n32_1 {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree) (ht : WholeTrees k P z h L R) :
    (∀ᵐ x ∂P, orderedCells k z (L x) (R x)) ∧
    Recovers P (fun x => geometries ⊤ z (L x)) (fun x => orderCode (leftOrder k z (L x))) ∧
    Recovers P (fun x => geometries ⊤ z (R x)) (fun x => orderCode (leftOrder k z (L x)))
```

## 32.2 · `IGBlueprint.n32_2`

`IGBlueprint/S32Contour.lean` · Declared inputs 28.4 31.1 32.1

```lean
theorem n32_2 (k : ℝ) (hk : flowing k) :
    ContourVersion k (planeContour k) ∧
    ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered
```

## 32.3 · `IGBlueprint.n32_3`

`IGBlueprint/S32Walls.lean` · Declared inputs 2.2 22.1 26.3 29.2 29.5 30.5 31.5 31.6 32.1 32.2

```lean
theorem n32_3 {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray) (hk : flowing k)
    (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let H₀ := reduceField (period k) ∘ h
    let c := planeContour k ∘ H₀
    let Z := fun x => ((L x).ground,(L x).companion (R x))
    let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
    (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
    Recovers P (fun x => (c x).side z .left)
      (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
    Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z
```

## 33.1 · `IGBlueprint.n33_1`

`IGBlueprint/S33Area.lean` · Declared inputs 2.1 2.2 16.1 19.2 19.3 29.3

```lean
theorem n33_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K)
    (U : Window) (x y : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) :
    filledTargets K w ∧ mutualChord (paired K w) K f U ∧
    AEMeasurable (areaPath U) (chordIn f K w) ∧
    (∀ᵐ c ∂chordIn f K w, c.fillsByArea U ∧
      (w.nonneg → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U-t))) ∧
    (w.nonneg → HasLawOn (chordIn f K w)
      (fun c t => areaPath U c (areaLength U-t))
      ((chordIn (f ∘ exchange) K (w.complement K)).map (areaPath U)))
```

## 33.2 · `IGBlueprint.n33_2`

`IGBlueprint/S33Visits.lean` · Declared inputs 2.2 21.1 30.5

```lean
theorem n33_2 (U : Window) (m : ℂ → ℝ) (hu : scDomain U) (hm : Harmonic (points U) m)
    (P : Measure Ω) (h : Ω → Fld U) (hh : GFF P h m)
    (e : Visits Ω Y) (he : e.valid U P) (ht : e.tested P h m)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F)
    (S : Ω → ℝ≥0∞) (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) ∧
    ∃ M, SplitMean (.proper U m) P hs.measurableSpace h (e.atTime S) M
```

## 34.1 · `IGBlueprint.n34_1`

`IGBlueprint/S34Arc.lean` · Declared inputs none

```lean
theorem n34_1 (I : Set ℝ) (w v : ℝ → ℝ) (hI : OrdConnected I)
    (hs : separatorODE I w v) (T : Set ℝ) (hd : T ⊆ I) (hc : I ⊆ closure T)
    (hl : ∀ u ∈ I, ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ N ∈ 𝓝 u, ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → backwardArc w v s t e) :
    LocallyBoundedVariationOn v I
```

## 34.2 · `IGBlueprint.n34_2`

`IGBlueprint/S34Inward.lean` · Declared inputs 2.2 20.0 20.1 21.1 21.2 21.3 24.2 33.2

```lean
theorem n34_2 (P : Measure Ω) (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) :
    d.restarts P ∧ ∃ X : Ω → PlaneRay,
      HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) ∧
      ∀ᵐ x ∂P, (d.e x).inverts (X x)
```

## 34.3 · `IGBlueprint.n34_3`

`IGBlueprint/S34Cells.lean` · Declared inputs 4.5 29.7 29.8 32.2 32.3

```lean
theorem n34_3 (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ (c x).singleDisk k (d x) z) ∧
    cellLaw P k z d (wallSection k L h) c
```

## 34.4 · `IGBlueprint.n34_4`

`IGBlueprint/S34Cells.lean` · Declared inputs 4.5 15.2 27.2 27.5 28.1 28.4 29.5 29.7 29.8 32.1 32.3

```lean
theorem n34_4 (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ ∀ e, (c x).onDisks k (d x) z e) ∧
    cellLaw P k z d (wallSection k L h) c
```

## 34.5 · `IGBlueprint.n34_5`

`IGBlueprint/S34Projection.lean` · Declared inputs 1.1 2.2 21.1 24.3 28.4 29.4 30.5 31.5 32.1 32.2 32.3 33.2 34.1 34.2 34.3 34.4

```lean
theorem n34_5 (k : ℝ) (P : Measure Ω) (z u : ℕ → ℂ) (h : Ω → PlaneField)
    (L R : ℕ → Ω → Ray) (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ∀ i, ordinarySample P (.plane (period k)) k (z i) (π/2) h (L i))
    (hr : ∀ i, ordinarySample P (.plane (period k)) k (z i) (-π/2) h (R i)) :
    (∀ᵐ x ∂P, ∀ i, (ordinaryContour k (h x)).atMark (z i)) ∧
    ∀ j, ordinaryProjection P k (u j) h z L R
```

## 35.1 · `IGBlueprint.n35_1`

`IGBlueprint/S35Fusion.lean` · Declared inputs 20.1 22.1 26.1 26.3 28.3 28.4 30.4 31.2 31.3 32.1 32.2 32.3 34.5

```lean
theorem n35_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : ℂ) (R m θ : ℝ)
    (hr : 0 < R) (z : ℕ → ℂ) (h : Ω → Fld (win {v | R < ‖v-a‖}))
    (γ : Ω → ℕ → Ray) (hd : denseRays P (fun _ => m) 2 θ z h γ) :
    Recovers P (fun x => geometries (win {v | R < ‖v-a‖}) z (γ x)) h
```

## 35.2 · `IGBlueprint.n35_2`

`IGBlueprint/S35Fusion.lean` · Declared inputs 2.1 20.0 20.1 21.1 29.3

```lean
theorem n35_2 (K b C : ℝ) (a : CircleWord) (hK : 0 < K)
    (ha : a.legal) (hc : -2 < a.total) :
    (∀ᵐ r ∂radial K (b/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
    (a.total < K/2-2 → lastFusion K b C a)
```

## 35.3 · `IGBlueprint.n35_3`

`IGBlueprint/S35Targets.lean` · Declared inputs 16.1 21.1 24.1 24.2 33.1 35.2

```lean
theorem n35_3 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    FieldGraph K w (graphPath K w) ∧
    (∀ u ∈ H, interiorGraph K w u ∧
      (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
        Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u)))) ∧
    (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
    ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
      ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u)
        ((targetBranch K w v h).map f) ((targetBranch K w u h).map f)
```

## 35.4 · `IGBlueprint.n35_4`

`IGBlueprint/S35Targets.lean` · Declared inputs 2.2 21.1 33.1 35.2 35.3

```lean
theorem n35_4 (q : ℝ) (hl : 0 < q) (hu : q < 8) :
    (∀ w : Word, w.ordered →
      (∀ z ∈ H, ∀ᵐ c ∂chordal q w, pt z ∉ c.trace) ∧
      ∀ᵐ c ∂chordal q w, volume c.finiteTrace = 0) ∧
    ∀ (a : CircleWord) (b : ℝ), a.legal → -2 < a.total →
      let P := radial q (b/Real.sqrt q) a
      (∀ z ∈ D, z ≠ 0 → ∀ᵐ r ∂P, pt z ∉ r.path.trace) ∧
      ∀ᵐ r ∂P, volume r.path.finiteTrace = 0
```

## 36.1 · `IGBlueprint.n36_1`

`IGBlueprint/S36Incident.lean` · Declared inputs 4.1 4.6 25.5 26.2 27.4 27.5 28.2 29.7 30.4 30.5 34.4

```lean
theorem n36_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (d c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld d.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k d p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GraphTest) (ht : usualGraph k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ) (e : Side),
        let A := Passage.fromRay d.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked d.U (γ x) s m → j.marked c.U (δ x) t n →
        A.onSide B s t e → atOpenBank k T (l.field O p (h x)) A B s t e
```

## 36.2 · `IGBlueprint.n36_2`

`IGBlueprint/S36Jordan.lean` · Declared inputs 19.3 22.1 24.3 27.1 27.3 28.2 28.4 29.12 31.3 31.4 32.1 32.2 32.3 33.1 34.3 34.4 34.5 35.3 35.4 36.1

```lean
theorem n36_2 (K : ℝ) (hK : 4 < K) :
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K)
```

## 36.3 · `IGBlueprint.n36_3`

`IGBlueprint/S36CLE.lean` · Declared inputs 2.1 17.3 21.1 35.2 35.3 35.4 36.2

```lean
theorem n36_3 (K : ℝ) (hK : narrow K) (U : Window) (x y : Sph)
    (f : SphereMap) (hf : StripChart f (onSphere U) x y)
    (hb : Bornology.IsBounded (points U)) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K,
      (∀ a : Excursion, a.occurs K z h → ∃! l, a.completes K z h l) ∧
      ∀ ε : ℝ, 0 < ε →
        {c ∈ fullCLE K z f h | ε ≤ Metric.diam c.finiteTrace}.Finite
```

## 37.1 · `IGBlueprint.n37_1`

`IGBlueprint/S37Two.lean` · Declared inputs 22.1 23.1 27.5 28.2 28.3 28.4 29.1 29.12 32.2 32.3

```lean
theorem n37_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hk : flowing p.q)
    (hp : p.good) (hu : properData U m) :
    ∀ᵐ x ∂maximal p U m, Ray.escapes U 0 x.1
```

## 37.2 · `IGBlueprint.n37_2`

`IGBlueprint/S37Two.lean` · Declared inputs 4.1 4.6 22.1 23.1 24.1 25.5 27.5 28.3 29.8 30.2 30.5 34.5 37.1

```lean
theorem n37_2 (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω)
    (hd : d.valid P m) (S : Ω → RayCut) (hs : d.stop P S) :
    Recovers P (d.Z S) (fun x => (S x).sample (d.second x)) ∧
    ∃ M : Ω → Fld U, Recovers P (d.Z S) M ∧
      GreenGiven P (readSigma P (d.Z S)) d.h M (points ∘ d.remains S) ∧
      ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) ∧
        ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x)
```

## 37.3 · `IGBlueprint.n37_3`

`IGBlueprint/S37Inherited.lean` · Declared inputs 2.1 2.2 2.3 4.1

```lean
theorem n37_3 (d : RootData) (u : ℂ → ℝ) (hd : d.valid u) :
    d.graph u (d.version u) ∧
    ∀ (N : Nest) (e : RootData) (v : ℂ → ℝ), N.valid →
      N.outer.flat ⊆ d.I → N.outer.flat ⊆ e.I → e.valid v →
      d.k = e.k → d.l = e.l → d.r = e.r →
      ∃ G, atOpening N d.k d.word G ∧
        (∀ᵐ h ∂gffLaw hWin u, G (restrictField N.middle.inside h) =
          d.edge (d.version u h) N.inner) ∧
        ∀ᵐ h ∂gffLaw hWin v, G (restrictField N.middle.inside h) =
          e.edge (e.version v h) N.inner
```

## 37.4 · `IGBlueprint.n37_4`

`IGBlueprint/S37Responses.lean` · Declared inputs 1.1 4.1 4.6 5.4 21.2 22.1 23.1 25.1 25.5 27.3 27.5 28.1 28.2 28.3 29.5 29.6 29.7 29.8 30.5 36.1 37.1 37.2 37.3

```lean
theorem n37_4 {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
    (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    let Y := fun x => (d.second x,d.h x)
    ∃ (L : OpenPath → Measure Ray) (K : Ray → Measure (MaxPair U)),
      Given P d.seen d.first L ∧ Given P d.first Y K ∧
      (∀ᵐ a ∂P.map d.first, SlitFace.system p (d.θ 0) (d.θ 1) a (K a)) ∧
      Given P d.seen Y (fun z => (L z).bind K)
```

## 38.1 · `IGBlueprint.n38_1`

`IGBlueprint/S38Chord.lean` · Declared inputs 15.1 17.2 19.1 19.3

```lean
theorem n38_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    (∀ z ∈ frontier U, ∀ᵐ c ∂chordIn f K w, c.visits z = 1) ∧
    ∀ᵐ c ∂chordIn f K w, c.chordCounts U f ∧
      x ∉ c.multiple ∧ y ∉ c.multiple
```

## 38.2 · `IGBlueprint.n38_2`

`IGBlueprint/S38Chord.lean` · Declared inputs 6.1 19.1 38.1

```lean
theorem n38_2 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    {Y : Type} [MeasurableSpace Y] (P : Measure Y) (F : Y → SphereMap)
    (U A : Y → Region) (h : ∀ᵐ z ∂P, (∃ x y, StripChart (F z) (U z) x y) ∧
      A z ⊆ frontier (U z) ∧ nullShore (F z) (A z)) :
    ∀ᵐ z ∂P, ∀ᵐ c ∂chordIn (F z) K w, Disjoint (A z) c.multiple
```

## 38.3 · `IGBlueprint.n38_3`

`IGBlueprint/S38Circle.lean` · Declared inputs 2.1 2.2 2.6 20.0 38.1

```lean
theorem n38_3 (K ρ μ w : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z))
```

## 38.4 · `IGBlueprint.n38_4`

`IGBlueprint/S38Chord.lean` · Declared inputs 15.2 15.3 17.3 38.1

```lean
theorem n38_4 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ e : Side, let B := c.repetitions e.physicalRay
      B.Nonempty ∧ B.Countable
```

## 38.5 · `IGBlueprint.n38_5`

`IGBlueprint/S38Chord.lean` · Declared inputs 4.5 15.1 15.8 17.1 17.2 38.4

```lean
theorem n38_5 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ z ∈ closure half, c.visits z ≤ 2
```

## 38.6 · `IGBlueprint.n38_6`

`IGBlueprint/S38Circle.lean` · Declared inputs 1.1 2.1 20.0 20.1 24.4 38.3

```lean
theorem n38_6 (K ρ μ : ℝ) (M : ℕ) (hK : 4 < K) (hr : crit K < ρ)
    (hm : ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a M) :
    (∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn,
      ∀ᵐ r ∂OneRadial K ρ (-μ) w v, diskMultiplicity r M) ∧
    ∀ s, ∀ᵐ a ∂wpLaw K ρ μ,
      a.freshTip s ∧ accesses (a.inv s) (pt (a.η s)) = {cpt (a.w s)}
```

## 39.1 · `IGBlueprint.n39_1`

`IGBlueprint/S39Ends.lean` · Declared inputs 10.2

```lean
theorem n39_1 :
    (∀ (U : Window), IsConnected (points U) → Bornology.IsBounded (points U) →
      ∀ z ∈ points U, thinBoundary U z) ∧
    ∀ A O : RingDomain, A.fits O → ∃ C : ℝ, 0 < C ∧ ringEstimate A O C
```

## 39.2 · `IGBlueprint.n39_2`

`IGBlueprint/S39Trial.lean` · Declared inputs 2.5 2.6 5.1 21.2 22.1 27.3 27.5 28.3 29.8 31.5

```lean
theorem n39_2 (θ : ℝ) :
    ∃ d : AnnularTrial, d.setup θ ∧ d.onePoint
```

## 39.3 · `IGBlueprint.n39_3`

`IGBlueprint/S39Trial.lean` · Declared inputs 22.1 30.4 39.2

```lean
theorem n39_3 (θ : ℝ) (d : AnnularTrial) (hd : d.setup θ) (h : d.onePoint) :
    d.stable
```

## 39.4 · `IGBlueprint.n39_4`

`IGBlueprint/S39Trial.lean` · Declared inputs 22.1 26.3 30.2 31.1 31.2 39.1 39.2 39.3

```lean
theorem n39_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hb : Bornology.IsBounded (points U)) (hu : properMean U m)
    (hm : ∃ C, ∀ z ∈ points U, |m z| ≤ C) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, Tendsto (fun i => capacity U
        (Ray.geometry U z (γ x) i).finiteTrace) atTop atTop) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h
```

## 40.1 · `IGBlueprint.n40_1`

`IGBlueprint/S40Dictionary.lean` · Declared inputs 4.1 4.4 4.5 4.6 5.1 5.2 5.3 24.1 29.3

```lean
theorem n40_1 (k x α : ℝ) (b : Steps) (C : Set (List Switch))
    (A : Set ℝ) (D : ChordDictionary) (hk : flowing k) (hb : b.valid)
    (hc : C.Countable) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hs : ∀ p ∈ C, p ≠ [] ∧ ∀ i ∈ p, i.1 ∈ A ∧ OwnTest.valid i.2)
    (hd : D.valid A)
    (hr : ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      D.dense c k A ∧ ∀ p ∈ C, c.interior k p ∧ c.protects k p) :
    ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      let Y := ordinaryRanges c k C
      let Z := ordinaryRanges c k (D.programs A)
      Y ⊆ Z ∧ ∀ (old : Region) (f : SphereMap), ContinuousOn f (closure half) →
                    closure (old ∪ f '' Y) ⊆ closure (old ∪ f '' Z)
```

## 40.2 · `IGBlueprint.n40_2`

`IGBlueprint/S40Programs.lean` · Declared inputs 1.1 2.5 2.8 4.1 5.1 21.1 21.2 22.1 23.1 24.2 25.1 28.3 29.2 35.2

```lean
theorem n40_2 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    (∀ u ∈ C, u.localGraph p) ∧ strictGerm p C ∧
    (∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (originRay p u.first h.rep).aligned p (shift h.rep (u.first*p.σ)) ∧
      (u.run p h.rep).proper p u.first) ∧
    ∀ q : ℕ → ℚ, Function.Surjective q → ∀ A ⊆ strictAngles,
      (PlaneDictionary.rational q).dense p A
```

## 40.3 · `IGBlueprint.n40_3`

`IGBlueprint/S40Programs.lean` · Declared inputs 1.1 4.2 4.6 5.1 21.1 23.1 24.1 25.5 27.3 27.4 27.5 28.2 28.3 29.1 29.2 29.6 29.7 40.1 40.2

```lean
theorem n40_3 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    ∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (lowLine p h.rep).between (u.line p h.rep) (highLine p h.rep)
```

## 40.4 · `IGBlueprint.n40_4`

`IGBlueprint/S40Gaps.lean` · Declared inputs 4.5 15.2 20.1 23.1 25.1 25.5 26.2 28.1 29.2 29.4 29.5 29.7 29.8 29.9 34.4 40.2 40.3

```lean
theorem n40_4 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    let k := p.q
    let X := sectorField p
    let W := sectorWalls p ∘ X
    (∀ θ ∈ strictAngles,
      let a := (gapHeights k).word k 0 θ
      a.ready ∧ ∀ e, ∀ v : ℝ, 0 ≤ v → a.cum e v = (gapWeights k θ).cum e v) ∧
    (∀ᵐ h ∂wpField p.r, sectorShape K p (W h) ∧
      ∀ u ∈ C, visitsGaps p (W h) (u.line p (X h)).packedLine) ∧
    Conditional (wpField p.r) W X (gapGraphs p C)
```

## 41.1 · `IGBlueprint.n41_1`

`IGBlueprint/S41Collision.lean` · Declared inputs 20.0 20.1 21.2 34.2

```lean
theorem n41_1 (p : Seed) (hp : p.colliding) :
    p.ρ ∈ Ico (crit p.q) (avoid p.q) ∧
    (∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)) ∧
    ExteriorRestart p (entrance p) ∧
    (∀ᵐ x ∂entrance p, ∀ s, x.1.lateCollisions p s) ∧
    ∀ z, p.logOffset (deck 1 z) = p.logOffset z - p.r
```

## 42.1 · `IGBlueprint.n42_1`

`IGBlueprint/S42Continuation.lean` · Declared inputs 2.2 2.8 4.1 4.4 5.1

```lean
theorem n42_1 (k : ℝ) (b : Steps) (u : BoundaryPlan)
    (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    Sampler sampleStage ∧ (∀ᵐ h ∂b.law, Outward.works k b u h) ∧
    Outward.cutLaw k b (Outward.result k b u) ∧
    ∀ n, Outward.cutLaw k b (fun h => Outward.atStage k b u h n)
```

## 42.2 · `IGBlueprint.n42_2`

`IGBlueprint/S42First.lean` · Declared inputs 2.2 2.7 4.1 35.3 42.1

```lean
theorem n42_2 (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap)
    (x : ℝ) (u : BoundaryPlan) (hK : 4 < K) (hw : w.legal)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0)
    (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hu : u.strict) :
    tipComparison K w e x u f
```

## 42.3 · `IGBlueprint.n42_3`

`IGBlueprint/S42First.lean` · Declared inputs 2.2 40.1 42.1 42.2

```lean
theorem n42_3 (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary)
    (hK : 4 < K) (hw : w.legal) (ha : A.Countable) (hi : A ⊆ ordinaryAngles)
    (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law,
      D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    (∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h) ∧
    extraStarts K w A φ D
```

## 42.4 · `IGBlueprint.n42_4`

`IGBlueprint/S42Occupied.lean` · Declared inputs 15.2 19.2 40.2 40.4 42.2 42.3

```lean
theorem n42_4 (K : ℝ) (p : Seed) (D : PlaneDictionary)
    (hp : p.sector K) (hd : D.dense p rationalAngles) :
    ∀ᵐ x ∂wpField p.r,
      let h := sectorField p x
      let R := gapRanges K p h
      strictRanges D p h = R ∧ strictPhysical D p h = expPacked '' R ∧
      (8 ≤ K → R = packedSector p (sectorWalls p h))
```

## 43.1 · `IGBlueprint.n43_1`

`IGBlueprint/S43Landing.lean` · Declared inputs 4.1 4.5 22.1 24.3 25.1 25.5 27.1 27.3 27.5 28.3

```lean
theorem n43_1 (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hz : denseList hWin z) :
    (∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n))) ∧
    (∀ᵐ h ∂b.law, (boundarySample k θ b h).interiorPieces id
      (geometries hWin z (fun n => halfRay k θ b (z n) h))) ∧
    conditionalHelpers k θ
```

## 43.2 · `IGBlueprint.n43_2`

`IGBlueprint/S43Landing.lean` · Declared inputs 2.4 4.5 23.1 25.6 27.5 27.6 28.2 31.2 31.5 43.1

```lean
theorem n43_2 (k θ : ℝ) (b : Steps) (z : ℂ) (hk : flowing k) (hb : b.valid)
    (hz : z ∈ H) :
    let R := halfRay k θ b z
    let c := halfPath k θ b z
    HalfVersion k θ b z R ∧ (∀ᵐ h ∂b.law, Ray.closedAt hWin z (R h) (c h)) ∧
    (∀ U a d f, StripChart f U a d →
      (∀ᵐ h ∂b.law, directedLimit atTop (fun n => (Ray.geometry hWin z (R h) n).map f)
        ((c h).map f)) ∧
      ∀ A : Set ℝ, Disjoint A (b.changes : Set ℝ) → volume A = 0 →
        ∀ᵐ h ∂b.law, f (c h).finish ∉ f '' (realPt '' A)) ∧
    (2 < k → b.level → ∀ᵐ h ∂b.law, (c h).finish ≠ pole)
```

## 43.3 · `IGBlueprint.n43_3`

`IGBlueprint/S43Matching.lean` · Declared inputs 2.2 2.6 4.3 4.4 4.5 5.1 6.2 21.2 22.1 23.1 24.3 25.5 26.2 27.6 29.6 30.5 31.2 43.2

```lean
theorem n43_3 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap) (z : ℂ)
    (extra : Finset ℝ) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) :
    let P := w.field K
    let j := w.complement K
    j.twoEnded K ∧ HasLawOn P (exchangeSigned K) (j.field K) ∧
    Recovers P id (matchingPair K w z) ∧
    (∀ s : Side, HalfVersion (dual K) s.θ (w.unsigned K) z
      (halfRay (dual K) s.θ (w.unsigned K) z)) ∧
    ∀ᵐ g ∂P, ∀ s : Side,
      let d := atLabel K w z g
      let c := (d.arm s).path.map f
      d.matchesShore s extra ∧ d.exchangesCode s ∧
        c.Simple ∧ c.start = f (pt z) ∧ c.finish ∈ bank f s
```

## 43.4 · `IGBlueprint.n43_4`

`IGBlueprint/S43Matching.lean` · Declared inputs 4.1 4.3 4.4 4.5 4.6 5.1 22.1 25.6 27.3 27.5 27.6 28.4 31.2 35.4 43.1 43.2 43.3

```lean
theorem n43_4 (K : ℝ) (w : Word) (z u : ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ s : Side,
      let a := ((atLabel K w z g).arm s).path
      let b := ((atLabel K w u g).arm s).path
      let c := ((atLabel K w u g).arm s.opp).path
      a.trace ∩ c.trace = (if z = u then {pt z} else ∅) ∧
        a.meetsLikeTree b s
```

## 43.5 · `IGBlueprint.n43_5`

`IGBlueprint/S43Kernel.lean` · Declared inputs 2.2 25.5 26.2 26.6 27.6 28.3 33.2 43.3 43.4

```lean
theorem n43_5 (K : ℝ) (w : Word) (z : ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) : jointArms K w z
```

## 43.6 · `IGBlueprint.n43_6`

`IGBlueprint/S43Kernel.lean` · Declared inputs 2.4 26.1 27.1 43.3

```lean
theorem n43_6 (K : ℝ) (w : Word) (z : ℕ → ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : denseList hWin z) :
    ∀ᵐ h ∂w.field K, ∀ s : Side,
      s.physicalRay ⊆ closure (range fun i => ((atLabel K w (z i) h).arm s).path.finish)
```

## 44.1 · `IGBlueprint.n44_1`

`IGBlueprint/S44Order.lean` · Declared inputs 22.1 26.3 27.5 28.3 28.4 31.1 32.2 32.3 43.3 43.4 43.6

```lean
theorem n44_1 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : highConclusion K w U f
```

## 44.2 · `IGBlueprint.n44_2`

`IGBlueprint/S44Order.lean` · Declared inputs 2.2 19.2 29.3 29.4 33.1 33.2 35.3 43.3 43.4 43.5 44.1

```lean
theorem n44_2 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    highProjections K w U f ∧ highConclusion K w U f ∧
      highProjections K (w.complement K) U (f ∘ exchange)
```

## 44.3 · `IGBlueprint.n44_3`

`IGBlueprint/S44Order.lean` · Declared inputs 43.3 43.4 44.1 44.2

```lean
theorem n44_3 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    let B := fun j F => highConclusion K j U F ∧ highProjections K j U F ∧
      ∀ z ∈ H, ∀ᵐ h ∂j.field K, betweenArms K j z h
    B w f ∧ B (w.complement K) (f ∘ exchange)
```

## 45.1 · `IGBlueprint.n45_1`

`IGBlueprint/S45Driver.lean` · Declared inputs 1.1 29.3 34.1 34.5

```lean
theorem n45_1 (d : InwardLift) (hd : d.valid) :
    d.clock ∧ (∃! w, d.drives w) ∧
      ∀ w, d.drives w → d.readFromPast w ∧
        (d.openEnd ∨ d.boundedCase w → ∃! v, d.separator w v)
```

## 46.1 · `IGBlueprint.n46_1`

`IGBlueprint/S46Strip.lean` · Declared inputs 2.1 2.5 4.3 19.2 23.1 27.3 27.5 29.7 29.8 29.12 40.4 42.4 43.2 43.4 44.3

```lean
theorem n46_1 (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep
```

## 46.2 · `IGBlueprint.n46_2`

`IGBlueprint/S46Visits.lean` · Declared inputs 2.2 22.1 26.2 29.12 33.2 34.2 43.5

```lean
theorem n46_2 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (p : Seed)
    (P : Measure Ω) (d : ConeVisits p Ω) (hp : p.sector K)
    (ha : d.admissible P) (ht : d.tested P) :
    (∀ᵐ x ∂P, (d.path x).areaRegular) ∧ ∀ i, d.freshDomain P i
```

## 46.3 · `IGBlueprint.n46_3`

`IGBlueprint/S46Dual.lean` · Declared inputs 21.2 22.1 25.5 26.2 26.6 29.7 29.12 34.2 34.3 42.4 44.3 45.1 46.1 46.2

```lean
theorem n46_3 (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    inwardGraph K p (highStrip K p) ∧
    ∀ D : PlaneDictionary, D.dense p rationalAngles →
      ∀ᵐ x ∂wpField p.r,
        let a := highStrip K p x.rep
        let d := sectorWalls p x.rep
        let L := lowLine p x.rep
        let R := highLine p x.rep
        a.trace = packedSector p d ∧
        frontier a.trace = L.packedLine.trace ∪ R.packedLine.trace ∧
        a.trace = strictRanges D p x.rep ∧
        (a.map expPacked).trace = strictPhysical D p x.rep
```

## 47.1 · `IGBlueprint.n47_1`

`IGBlueprint/S47Hits.lean` · Declared inputs none

```lean
theorem n47_1 (d : HitBook) (hd : d.valid) (X : ℝ → ℂ) (a b : ℝ)
    (hx : HitBook.roundWalk X a b) :
    (Set.univ : Set (List HitName)).Countable ∧
    (∀ i, IsClosed (d.tests i)) ∧
    (∀ Y : ℝ → ℂ, ∀ c ∈ Icc a b, EqOn X Y (Icc a c) →
      ∀ l, d.requests X a c l ↔ d.requests Y a c l) ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ l : HitLog, d.requests X s t l ∧ HitBook.small X s t ε l) ∧
    d.implements X a b
```

## 47.2 · `IGBlueprint.n47_2`

`IGBlueprint/S47Radial.lean` · Declared inputs 1.1 1.4 2.7 15.1 19.2 20.1 35.2 35.3 42.1 42.2 43.1

```lean
theorem n47_2 (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (E : Set Candidate)
    (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z)
    (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w) :
    (∀ᵐ g ∂w.field K, preFusion K w u z g) ∧
    ∃ B, comparisons K w u B ∧ beforeSelection K w u z (E ∪ B)
```

## 47.3 · `IGBlueprint.n47_3`

`IGBlueprint/S47Tips.lean` · Declared inputs 4.1 4.6 5.1 22.1 32.2 35.3 35.4 36.2 42.1 42.2 43.1 47.1 47.2

```lean
theorem n47_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate)
    (A : Set HitProgram) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H)
    (hd : D.forProfile w u) (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w)
    (ha : A.Countable) (hp : ∀ p ∈ A, p.offered D) :
    comparisons K w u (radialComparisons K w u) ∧ tippedWords D K w u E A
```

## 47.4 · `IGBlueprint.n47_4`

`IGBlueprint/S47High.lean` · Declared inputs 2.2 4.1 19.2 25.5 26.2 27.5 29.7 31.5 35.3 42.1 42.2 42.3 43.1 43.3 47.1 47.2 47.3

```lean
theorem n47_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : D.forProfile w u) :
    upperProper D K w u
```

## 48.1 · `IGBlueprint.n48_1`

`IGBlueprint/S48Block.lean` · Declared inputs 2.4 2.5 4.5 6.2 23.1 29.2 29.8 32.1 32.3 34.4 36.1 36.2

```lean
theorem n48_1 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : narrow K) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L)
    (hr : ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R) :
    realCritical K ∧
    lowerLaw K P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h)
```

## 48.2 · `IGBlueprint.n48_2`

`IGBlueprint/S48Closing.lean` · Declared inputs 25.5 26.2 30.5 32.3 34.4 43.4 43.5 48.1

```lean
theorem n48_2 (K : ℝ) (hK : narrow K) : ∃ z, lowerLabels K z
```

## 48.3 · `IGBlueprint.n48_3`

`IGBlueprint/S48Closing.lean` · Declared inputs 2.2 15.2 29.3 29.4 31.5 33.2 34.4 34.5 36.2 44.2 48.1 48.2

```lean
theorem n48_3 (K : ℝ) (hK : narrow K) : lowerClosing K
```

## 48.4 · `IGBlueprint.n48_4`

`IGBlueprint/S48Concat.lean` · Declared inputs 15.2 32.3 34.4 34.5 48.1 48.3

```lean
theorem n48_4 (K : ℝ) (u : ℂ) (hK : narrow K) : ordinaryCells K u
```

## 48.5 · `IGBlueprint.n48_5`

`IGBlueprint/S48Reverse.lean` · Declared inputs 36.2 42.2 48.1 49.4 63.5 68.2 68.3

```lean
theorem n48_5 (K : ℝ) (hK : narrow K) :
    realCritical K ∧ stoppedFilling K (criticalPair K) (pairedFill K) ∧
    stoppedFilling K .bare (plainFill K) ∧
    (∀ᵐ g ∂Word.bare.field K,
      ((plainFill K g).rev.map exchange) = pairedFill K (reverseSigned K g)) ∧
    (∀ᵐ g ∂(criticalPair K).field K,
      ((pairedFill K g).rev.map exchange) = plainFill K (reverseSigned K g))
```

## 48.6 · `IGBlueprint.n48_6`

`IGBlueprint/S48Concat.lean` · Declared inputs 15.2 29.5 29.8 40.4 42.4 46.1

```lean
theorem n48_6 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) :
    occupiedLow K p ∧ lowWordClosure K p
```

## 49.1 · `IGBlueprint.n49_1`

`IGBlueprint/S49Separated.lean` · Declared inputs 2.1 2.2 32.3 33.2 34.4 34.5 36.2

```lean
theorem n49_1 (K : ℝ) (u : ℂ) (T : HField → ℝ≥0)
    (hK : narrow K) (hu : u ∈ H)
    (ht : radialStop (Word.bare.field K) (radialTarget K .bare u) 1 T) :
    remainingPlain K .bare u 1 T (plainFill K)
```

## 49.2 · `IGBlueprint.n49_2`

`IGBlueprint/S49Root.lean` · Declared inputs 2.1 21.1 35.2 35.3 36.2 49.1

```lean
theorem n49_2 (K : ℝ) (s : Side) (hK : narrow K) :
    (Side.left.rootHeight K = Side.right.rootHeight K ↔ K = 6) ∧
    rooted K s (rootFill K s) ∧
    ∀ U f, Bornology.IsBounded (points U) → Extended f half (onSphere U) →
      rootedPhysical K s U f
```

## 49.3 · `IGBlueprint.n49_3`

`IGBlueprint/S49Split.lean` · Declared inputs 2.1 21.1 35.2 43.4 47.2

```lean
theorem n49_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.branching K) :
    (∀ v ∈ closure half, ∀ᵐ g ∂w.field K, (targetBranch K w v g).splitLaw) ∧
    ∀ u ∈ H, ∀ v ∈ H, ∀ᵐ g ∂w.field K,
      let c : Fusion := ⟨K,w,u,g⟩
      let d : Fusion := ⟨K,w,v,g⟩
      c.valid ∧ d.valid ∧ (c.past = d.past → c.cell = d.cell)
```

## 49.4 · `IGBlueprint.n49_4`

`IGBlueprint/S49Fill.lean` · Declared inputs 35.3 35.4 42.1 42.2 48.3 49.3 51.1 51.3

```lean
theorem n49_4 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.filling K) :
    insertsInChord K w (insertedFill K w) ∧
    (∀ G, insertsInChord K w G → G =ᵐ[w.field K] insertedFill K w) ∧
    (∀ v ∈ frontier half, ∀ᵐ g ∂w.field K,
      targetBranch K w v g = (graphPath K w g).through {v})
```

## 49.5 · `IGBlueprint.n49_5`

`IGBlueprint/S50Proper.lean` · Declared inputs 22.1 23.1 27.5 27.6 28.4 31.5 34.4 35.4 36.2 49.2 49.4

```lean
theorem n49_5 (K : ℝ) (w : Word) (z : SeedList) (u : ℂ)
    (hK : narrow K) (hw : w = .bare ∨ w = criticalPair K)
    (hz : inHalf z) (hu : u ∈ H)
    (hBanks : ∀ i, lowerProper K w (z i))
    (hTail : ∀ᵐ g ∂w.field K, sameReturnTails K w z u g) :
    lowerProper K w u
```

## 50.1 · `IGBlueprint.n50_1`

`IGBlueprint/S50Proper.lean` · Declared inputs 42.2 65.4 66.1 66.3

```lean
theorem n50_1 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    lowerProper K (criticalPair K) u ∧ criticalProduct K (criticalPair K) u
```

## 50.2 · `IGBlueprint.n50_2`

`IGBlueprint/S50Proper.lean` · Declared inputs 2.1 2.2 22.1 25.5 26.2 27.2 27.5 28.2 29.3 32.2 32.3 33.2 34.4 35.4 36.1 36.2 42.2 47.2 48.1 48.3 48.4 49.5

```lean
theorem n50_2 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    lowerProper K .bare u ∧
    (∀ᵐ g ∂Word.bare.field K, ∃ B : IntersectionHost, B.actual K u g)
```

## 51.1 · `IGBlueprint.n51_1`

`IGBlueprint/S51Boundary.lean` · Declared inputs 2.1 2.2 20.1 21.1 35.3 35.4 47.2 49.2 49.3

```lean
theorem n51_1 (K : ℝ) (w : Word) (e : BoundaryList)
    (hK : narrow K) (hw : w.branching K) (he : e.good) :
    boundaryDisks K w e ∧
    ∀ U a b f, StripChart f U a b →
      ∀ᵐ g ∂w.field K,
        volume (pt ⁻¹' (U ∩ f '' (boundaryTree K w e g).skeleton)) = 0
```

## 51.2 · `IGBlueprint.n51_2`

`IGBlueprint/S51Tour.lean` · Declared inputs 22.1 28.4 31.1 43.1 43.4 51.1

```lean
theorem n51_2 (K : ℝ) (w : Word) (e : BoundaryList) (U : Window) (a b : Sph)
    (f : SphereMap) (hK : narrow K) (hw : w.twoEnded K) (he : e.good)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) :
    ∀ᵐ g ∂w.field K, (boundaryTree K w e g).smallSuffixes (onSphere U) f
```

## 51.3 · `IGBlueprint.n51_3`

`IGBlueprint/S51Tour.lean` · Declared inputs 2.1 2.6 15.1 35.4 43.4 49.2 49.3 51.1 51.2

```lean
theorem n51_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.twoEnded K) :
    toursBoundary K w (treeFill K w) ∧
    (∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w) ∧
    (w.filling K → treeFill K w =ᵐ[w.field K] insertedFill K w)
```

## 51.4 · `IGBlueprint.n51_4`

`IGBlueprint/S57Rooted.lean` · Declared inputs 21.1 22.1 28.3 29.2 35.2 35.3 40.4 49.2 50.2 51.1

```lean
theorem n51_4 (K : ℝ) (w : Word) (e : BoundaryList) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (he : e.good) (hu : u ∈ H) :
    let d := fun g => fusedAt K w g u
    let c := Fusion.piCut ∘ d
    let field := fun g => (c g).field K g
    let Z := fun g => geometricBanks K .bare (c g).v (field g)
    Conditional (w.field K)
      (fun g => ((d g).code,oneMark (d g).r (c g).index (c g).t,Z g)) id
      (fun z M => ∃ D, coverGraphs K .bare (cis (π/2)) z.2.2 D
         (M.map field) ∧ ∀ B ∈ z.2.2.disks, criticalDisk K (D B)) ∧
    ∀ᵐ g ∂w.field K, (d g).targetGerm (c g)
```

## 52.1 · `IGBlueprint.n52_1`

`IGBlueprint/S52Dimension.lean` · Declared inputs 2.1 2.2 2.4 2.5 5.3 23.1 25.5 26.2 27.2 27.3 27.4 27.5 28.2 29.1 29.2 29.3 29.4 29.5 29.7 29.8 34.4 43.5 47.2

```lean
theorem n52_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, θ 0*p.σ+i*p.r < θ 1*p.σ+j*p.r →
      dimensionLaw p.q (sheets p (θ 0) (γ x 0) i) (sheets p (θ 1) (γ x 1) j)
```

## 53.1 · `IGBlueprint.n53_1`

`IGBlueprint/S53Past.lean` · Declared inputs 4.6 27.1 27.3 27.5 28.2 28.4 29.5 29.12 32.1 33.2 34.4 36.1 36.2 38.4 40.4 46.1 46.2 48.1 48.4 48.5 48.6 49.4 50.1 52.1 63.5 67.2

```lean
theorem n53_1 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    filledCone K p z
```

## 53.2 · `IGBlueprint.n53_2`

`IGBlueprint/S53Readings.lean` · Declared inputs 15.2 35.4 38.4 38.5 45.1 52.1 53.1

```lean
theorem n53_2 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    let d := lowVisits K p z
    ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n,
      ∃ o : OuterView, o.valid (d.thinAt K h i n)
```

## 53.3 · `IGBlueprint.n53_3`

`IGBlueprint/S53Readings.lean` · Declared inputs 21.2 25.5 26.2 27.5 28.2 29.7 34.2 46.2 46.3 48.3 50.2 53.1 53.2

```lean
theorem n53_3 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    ∀ i, lowReadings K p z i
```

## 53.4 · `IGBlueprint.n53_4`

`IGBlueprint/S53Dual.lean` · Declared inputs 21.2 26.6 34.2 45.1 46.2 48.6 53.1 53.2 53.3

```lean
theorem n53_4 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) :
    occupiedLow K p ∧ inwardGraph K p (lowStrip K p) ∧
    conicalTraceLaw K p (lowStrip K p)
```

## 53.5 · `IGBlueprint.n53_5`

`IGBlueprint/S53Dual.lean` · Declared inputs 15.2 26.6 40.4 42.4 46.3 48.6 53.4

```lean
theorem n53_5 (K : ℝ) (p : Seed) (hp : p.sector K) :
    conicalConclusion K p
```

## 54.1 · `IGBlueprint.n54_1`

`IGBlueprint/S54Outer.lean` · Declared inputs 2.1 2.5 4.1 4.5 5.3 27.4 52.1

```lean
theorem n54_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (b : ℝ)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hb : 0 < b) :
    ∀ᵐ x ∂P, ∀ (i l : ℤ) (e : Side) (s t v : ℝ × ℝ),
      let a := sheets p (θ 0) (γ x 0) i
      let c := sheets p (θ 1) (γ x 1) l
      let D := e.sign*(c.offset-a.offset)
      let j : PostGate := ⟨a,c,s,t,v⟩
      0 < D → D+b < 2*lp p.q → j.valid → j.reaches p.q b e
```

## 54.2 · `IGBlueprint.n54_2`

`IGBlueprint/S54Source.lean` · Declared inputs 15.4 20.0 20.1 24.4 28.1 29.5 52.1 54.1

```lean
theorem n54_2 (k r μ : ℝ) (hk : flowing k) (hr : r ∈ Ioo 0 (2*lp k)) :
    ∀ᵐ a ∂wpLaw k (r/lam k-2) μ, planeMultiplicity a (sourceMax k r)
```

## 54.3 · `IGBlueprint.n54_3`

`IGBlueprint/S54Source.lean` · Declared inputs 15.4 24.4 28.3 29.8 52.1 54.1 54.2

```lean
theorem n54_3 (p : Seed) (hk : flowing p.q) (hp : p.good)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lp p.q))
    (hm : sourceMax p.q p.r * p.r - period p.q/2 < 2*lp p.q) :
    ∀ᵐ h ∂wpField p.r, mixedContact p (sectorWalls p h.rep)
```

## 55.1 · `IGBlueprint.n55_1`

`IGBlueprint/S55Levels.lean` · Declared inputs 15.1 15.2 19.2 29.2 38.1 38.2 38.4 38.5 38.6 46.1 48.6 52.1 53.1 53.5 54.2 54.3

```lean
theorem n55_1 (K ρ μ : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    counterSpectrum K ρ μ
```

## 56.1 · `IGBlueprint.n56_1`

`IGBlueprint/S56Circle.lean` · Declared inputs 20.1 34.1 38.1 38.3 38.6 45.1 46.1 46.3 55.1

```lean
theorem n56_1 (K ρ μ : ℝ) (hK : 8 ≤ K) (hr : crit K < ρ) :
    highCircle K ρ μ
```

## 56.2 · `IGBlueprint.n56_2`

`IGBlueprint/S56Order.lean` · Declared inputs 53.1 55.1

```lean
theorem n56_2 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lam K)) :
    ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep)
```

## 56.3 · `IGBlueprint.n56_3`

`IGBlueprint/S56Banks.lean` · Declared inputs 27.4 52.1

```lean
theorem n56_3 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      a.chartLaw p.q b ∧ b.chartLaw p.q a
```

## 56.4 · `IGBlueprint.n56_4`

`IGBlueprint/S56Circle.lean` · Declared inputs 20.1 27.5 34.1 38.3 38.6 45.1 52.1 53.4 55.1 56.1 56.2 56.3

```lean
theorem n56_4 (K r μ : ℝ) (hK : narrow K)
    (hr : r ∈ Ioo (period (dual K)/2) (2*lam K)) :
    lowCircle K (r/lam K-2) μ
```

## 56.5 · `IGBlueprint.n56_5`

`IGBlueprint/S56Circle.lean` · Declared inputs 22.1 38.3 46.3 53.4 55.1 56.1 56.4

```lean
theorem n56_5 (K α β : ℝ) (hK : 4 < K) (ha : α ≤ -3*chi (dual K)/2) :
    let p := Seed.counter K α β
    p.good ∧ p.r = -fullTurn*(chi (dual K)+α) ∧
    crit K ≤ p.ρ ∧ p.μ = β/Real.sqrt K ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    (∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U) ∧
    (crit K < p.ρ → counterAllSpectra K p.ρ p.μ)
```

## 56.6 · `IGBlueprint.n56_6`

`IGBlueprint/S56Ordinary.lean` · Declared inputs 20.0 20.1 23.1 24.4 28.1 28.4 38.6 52.1 54.2 56.2 56.3 56.4

```lean
theorem n56_6 (k ρ μ : ℝ) (hk : flowing k) (hr : -2 < ρ) :
    let r := (ρ+2)*lam k
    let M := sourceMax k r
    (∀ᵐ a ∂wpLaw k ρ μ, planeLevels k r a) ∧
    (∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial k ρ (-μ) w v, diskMultiplicity a M) ∧
    ordinaryCircle k ρ (-μ) M
```

## 56.7 · `IGBlueprint.n56_7`

`IGBlueprint/S56Ordinary.lean` · Declared inputs 2.5 15.1 15.2 17.3 20.0 20.1 23.1 38.3 38.5

```lean
theorem n56_7 (q ρ μ w v : ℝ) (hv : sidedStart v)
    (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) :
    0 < OneRadial q ρ μ w v {a | a.circleBound 1}
```

## 56.8 · `IGBlueprint.n56_8`

`IGBlueprint/S56Examples.lean` · Declared inputs 2.2 2.5 2.8 4.1 4.5 25.5 27.5 31.5 43.1 43.5 52.1 54.1 56.6

```lean
theorem n56_8 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (x y θ φ : ℝ) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine 2 b x θ P h A) (hB : BoundaryLine 2 b y φ P h B) :
    period 2 = 2*lam 2 ∧ twoDistance (θ-φ) ∈ Icc 0 (lam 2) ∧
    ∀ᵐ ω ∂P,
      let E := H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace
      (twoDistance (θ-φ) = lam 2 → E = ∅) ∧
      (E.Nonempty → dimH E = ENNReal.ofReal (twoAngle (θ-φ)))
```

## 56.9 · `IGBlueprint.n56_9`

`IGBlueprint/S48Reverse.lean` · Declared inputs 26.3 51.3

```lean
theorem n56_9 (K : ℝ) (w : Word) (z : SeedList)
    (hK : narrow K) (hw : w.stoppedProfile K) (hz : inHalf z) :
    Recovers (w.field K) (interiorCode K w z) (treeFill K w) ∧
    Recovers (w.field K) (stoppedCode K w z) (treeFill K w) ∧
    ∀ v ∈ closure half, Recovers (w.field K) (interiorCode K w z) (tourTargets K w v)
```

## 56.10 · `IGBlueprint.n56_10`

`IGBlueprint/S56Ordinary.lean` · Declared inputs 38.3 56.4 56.6 56.7

```lean
theorem n56_10 (w v : ℝ) (hv : sidedStart v) :
    sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧
    bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧ twoPeaks 5 (-4/3) w v 3
```

## 56.11 · `IGBlueprint.n56_11`

`IGBlueprint/S56Examples.lean` · Declared inputs 20.1 23.1 38.3 55.1

```lean
theorem n56_11 (μ w : ℝ) :
    (∀ q ρ : ℝ, ordinary q → avoid q ≤ ρ → ∀ v ∈ Icc 0 fullTurn,
      ∀ᵐ a ∂OneRadial q ρ μ w v,
        a.openGap ∧ a.path.Simple ∧ a.path.openTrace ⊆ disc) ∧
    ∀ v, sidedStart v → ∀ᵐ a ∂OneRadial 6 2 μ w v,
      a.openGap ∧ dimH (a.path.finiteTrace ∩ a.original) = ENNReal.ofReal (2/3) ∧
      (a.path.exactLevel (D \ {0}) 2).Nonempty
```

## 56.12 · `IGBlueprint.n56_12`

`IGBlueprint/S56Examples.lean` · Declared inputs 21.1 23.1 56.6

```lean
theorem n56_12 (k a β w v : ℝ) (hk : flowing k) (hv : sidedStart v) :
    let p := diskFlow k a β
    p.a = a ∧ p.r = fullTurn*(a-chi k) ∧ (p.good ↔ chi k < a) ∧
    (diskFlow k 0 β).ρ = k-6 ∧ k-6 < -2 ∧
    let x := 3*chi 3/2
    let s := diskFlow 3 x β
    s.ρ = -3/2 ∧ s.r/chi 3 = π ∧ (Seed.flow 3 x β).r/chi 3 = 5*π ∧
    2*lp 3/chi 3 = 3*π ∧ 5*π*chi 3/lam 3-2 = 1/2 ∧
    (∀ᵐ a ∂OneRadial 3 s.ρ (-s.μ) w v,
      dimH (a.originalLevel 1) = ENNReal.ofReal (5/6)) ∧
    ∀ᵐ c ∂adjLaw 3 0 (1/2), c.openTrace ⊆ half
```

## 56.13 · `IGBlueprint.n56_13`

`IGBlueprint/S56Examples.lean` · Declared inputs 21.1 38.3 55.1 56.1 56.3 56.6 56.8

```lean
theorem n56_13 (μ w v : ℝ) (hv : sidedStart v) :
    twoAngle π = 1 ∧ lam 2 / chi 2 = π ∧
    ((2+2)*lam 8-period 2/2)/chi 2 = π ∧
    (∀ᵐ a ∂wpLaw 2 (-1) μ,
      let E := a.path.exactLevel ({0}ᶜ) 2
      E = ∅ ∧ dimH E = 0) ∧
    (let p := counterSource 8 2 μ
     ∀ᵐ h ∂wpField p.r,
       let X := (conicalPath 8 p h.rep).map expPacked
       let E := X.exactLevel (bankUnion p (sectorWalls p h.rep)) 2
       E.Nonempty ∧ E.Countable ∧ dimH E = 0) ∧
    ∀ᵐ a ∂OneRadial 8 2 (-μ) w v, a.firstCircle true = ∅ ∧
      (a.typeLevel false 2).Nonempty
```

## 56.14 · `IGBlueprint.n56_14`

`IGBlueprint/S56Banks.lean` · Declared inputs 21.1 38.3 56.1 56.3 56.4

```lean
theorem n56_14 (K ρ β : ℝ) (j : ℕ) (hK : 4 < K) (hr : crit K < ρ) (hj : 1 ≤ j) :
    let μ := -(inwardSeed K ((ρ+2)*lam K) (-β)).μ
    let k := dual K
    let Δ := forcedHeight K ρ j
    μ = -β/Real.sqrt K ∧ K*μ = -Real.sqrt K*β ∧
    (K = 8 → β = 1 → K*μ = -Real.sqrt 8 ∧ K*β = 8) ∧
    Δ = j*((ρ+2)*lam K) - period k/2 ∧
    (Δ ∈ Ioo 0 (2*lam K) → oneSidedDimension k Δ = circleDimension K ρ j) ∧
    (K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K) ∧
      oneSidedDimension k (otherHeight K ρ 1) = 2-8/K) ∧
    otherHeight 8 2 2 = 4*lam 8
```

## 57.1 · `IGBlueprint.n57_1`

`IGBlueprint/S57Cuts.lean` · Declared inputs 2.1 5.3 15.1 15.2 35.3 42.2 49.2

```lean
theorem n57_1 (K : ℝ) (s : Side) (x : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    ∀ᵐ h ∂s.rootLaw K, (rootBranch K s x (pt u) h).rootCuts
```

## 57.2 · `IGBlueprint.n57_2`

`IGBlueprint/S57Rooted.lean` · Declared inputs 2.5 34.4 35.4 47.2 49.2 50.2 51.1 51.4 57.1

```lean
theorem n57_2 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, rootedComponents K s u ∧
      (s.rootWord K).branching K) ∧
    ∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s h =>
        rootedComponents K s Complex.I ∧
        (rootBanks K s Complex.I h).occupiedAt (-Complex.I⁻¹)
          (fullLift K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h)))
```

## 58.1 · `IGBlueprint.n58_1`

`IGBlueprint/S57Cuts.lean` · Declared inputs 2.1 2.5 35.3 43.4 47.2 49.3 51.1

```lean
theorem n58_1 (K : ℝ) (w : Word) (e : BoundaryList) (hK : narrow K)
    (hw : w.branching K) (he : e.original) :
    (∀ u ∈ H, ∀ᵐ g ∂w.field K, (fusedAt K w g u).witnessInterval e) ∧
    (e.good → ∀ᵐ g ∂w.field K,
      ∀ U ∈ componentsOf (half \ (boundaryTree K w e g).skeleton),
        ∃ u ∈ H, let d := fusedAt K w g u
                 d.cell = U ∧ d.witnessInterval e)
```

## 59.1 · `IGBlueprint.n59_1`

`IGBlueprint/S59Side.lean` · Declared inputs 4.1 4.2 4.6 25.5 42.1 42.2 47.2 47.3

```lean
theorem n59_1 (K : ℝ) (w : Word) (L : Set Candidate)
    (hK : 4 < K) (hw : w.branching K)
    (hc : L.Countable) (hl : ∀ d ∈ L, d.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s
```

## 59.2 · `IGBlueprint.n59_2`

`IGBlueprint/S59Deck.lean` · Declared inputs 4.2 25.5

```lean
theorem n59_2 (k φ : ℝ) (u : ℂ) (h : HField) (A : Curve)
    (hk : flowing k) (hu : u ∈ H) (ha : A.liftedStem u) :
    Lift H (localCoord (coverOut u)) coverArgument ∧
    (A.openTrace ⊆ half →
      (∀ n : ℤ, ∀ b, A.coverRead k u h b →
        (A.map (coverShift n)).coverRead k u h (fun s => b s-n*period k)) ∧
      {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton ∧
      (A.calibratedAt k φ u h → firstLandingDirection A)) ∧
    ∀ (n : ℤ) (B Y : Curve), (A.map (coverShift n)).joinedWord B Y u →
      B.trueRead k h (flankHeights k φ) →
        (A.map (coverShift n)).calibratedAt k φ u h
```

## 60.1 · `IGBlueprint.n60_1`

`IGBlueprint/S60Shore.lean` · Declared inputs 2.5 4.4 34.4 42.2 47.2 51.1

```lean
theorem n60_1 (K : ℝ) (w : Word) (z : SeedList) (hK : narrow K)
    (hw : w.branching K) (hz : range z ⊆ H) :
    ∀ᵐ g ∂w.field K, ∀ i,
      (fusedAt K w g (z i)).exposedShore (radialComparisons K w (z i))
```

## 60.2 · `IGBlueprint.n60_2`

`IGBlueprint/S60Shore.lean` · Declared inputs 47.2 58.1 60.1

```lean
theorem n60_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneTurn
```

## 60.3 · `IGBlueprint.n60_3`

`IGBlueprint/S60Lap.lean` · Declared inputs 4.6 31.5 47.2 59.1 60.1 60.2

```lean
theorem n60_3 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∃ s T, (fusedAt K w g u).perimeterWord s T
```

## 60.4 · `IGBlueprint.n60_4`

`IGBlueprint/S60Lap.lean` · Declared inputs 47.2 60.1 60.2 60.3

```lean
theorem n60_4 (K : ℝ) (w : Word) (u : ℂ) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H)
    (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∃ s I T, d.oldLap s I T) ∧
        d.lateSides (L ∪ radialComparisons K w u)
```

## 61.1 · `IGBlueprint.n61_1`

`IGBlueprint/S61Jump.lean` · Declared inputs 2.1 4.4 6.1

```lean
theorem n61_1 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.legal) :
    jumpNull w (chordal q w) ∧ ∀ J, IsChordal q w J → jumpNull w J
```

## 61.2 · `IGBlueprint.n61_2`

`IGBlueprint/S61Jump.lean` · Declared inputs 47.2 51.1 58.1 60.1 61.1

```lean
theorem n61_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    let P := w.field K
    let D := fun g => fusedAt K w g u
    (∀ᵐ g ∂P, (D g).past.finish ∈ half ∧ ∃ q : ℚ, (D g).lastChart (q : ℝ).toNNReal) ∧
    ∀ q : ℚ, let t := (q : ℝ).toNNReal
             Conditional P (fun g => (D g).r.past t) id (fun _ J =>
               ∀ N, circleNull N → ∀ᵐ g ∂J,
                 (D g).lastChart t → ((D g).closingSegment t).finish ∉ N)
```

## 61.3 · `IGBlueprint.n61_3`

`IGBlueprint/S61Compare.lean` · Declared inputs 4.1 21.1 35.2 35.3 47.2 50.2 51.1 58.1 61.2

```lean
theorem n61_3 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∃ G, lateComparison K w u G
```

## 61.4 · `IGBlueprint.n61_4`

`IGBlueprint/S61Jump.lean` · Declared inputs 25.5 27.3 27.4 27.5 31.5 47.2 52.1

```lean
theorem n61_4 (K : ℝ) (w : Word) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ L, c.available K w g →
      nullPinches (c.originalArm K w g)
```

## 62.1 · `IGBlueprint.n62_1`

`IGBlueprint/S62Jumps.lean` · Declared inputs 27.6 29.7 51.1 57.2

```lean
theorem n62_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    (∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
      circleNull ((radialPath K w u g).trace ∩ unitCircle)) ∧
    ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
      let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw
```

## 62.2 · `IGBlueprint.n62_2`

`IGBlueprint/S62Jumps.lean` · Declared inputs 5.4 22.1 26.1 27.1 27.6 31.2 43.2 62.1

```lean
theorem n62_2 (k θ : ℝ) (z : ℂ) (b : Steps) (hk : k ∈ Ioo 2 4)
    (hz : z ∈ H) (hb : b.valid) :
    let A := fun h => (⟨k,θ,b,z,h⟩ : Arrival)
    (b.level → ∀ᵐ h ∂b.law, (A h).landed) ∧
    ∀ (l r c : ℝ) (n : ℤ), l < r → Disjoint (Ioo l r) (b.changes : Set ℝ) →
      (∀ x ∈ Ioo l r, b.value x + θ*chi k = c) → jumpWindow k c n →
      0 < b.law {h | (A h).x ∈ Ioo l r ∧ (A h).marked n}
```

## 62.3 · `IGBlueprint.n62_3`

`IGBlueprint/S62Corner.lean` · Declared inputs 22.1 28.3 29.7 43.2 57.2 62.1 62.2

```lean
theorem n62_3 :
    bothHalves ∧
    ∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let X := rootBranch (16/3) .right 0 (pt Complex.I) h
      a.c = lam 3 ∧ a.jumpLaw ∧
      (a.jumps = (0,lam 3) ∨ a.jumps = (lam 3,0)) ∧
      (a.jumps = (lam 3,0) → ¬ succeeds h .right) ∧
      ∀ e, (a.jump e = 0 → a.forwardWeight e = -2 ∧
          ∃ l r : ℝ, l < r ∧ realPt '' Ioo l r ⊆ (a.singleArc e).trace) ∧
        ((a.singleCompletion e).trace ⊆ X.trace → a.jump e = lam 3)
```

## 62.4 · `IGBlueprint.n62_4`

`IGBlueprint/S62Terminal.lean` · Declared inputs 2.1 2.6 2.8 4.1 4.4 4.5 4.6 5.2

```lean
theorem n62_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage)
    (hk : flowing k) (hP : IsProbabilityMeasure P) (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∀ᵐ x ∂P, ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      ∀ r F G, sharedSector k r s (A x) (B x) F G →
        commonTerminal r (A x) (B x) F G
```

## 62.5 · `IGBlueprint.n62_5`

`IGBlueprint/S62Chords.lean` · Declared inputs 2.5 4.5 5.1 21.2 22.1 23.1 25.5 26.2 27.6 29.7 30.5 31.2 43.3 62.1

```lean
theorem n62_5 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    returnLaw K w u θ
```

## 62.6 · `IGBlueprint.n62_6`

`IGBlueprint/S62Witness.lean` · Declared inputs 4.1 4.5 4.6 5.2 5.3 27.6 62.1 62.4 62.5

```lean
theorem n62_6 (K : ℝ) (hK : narrow K) :
    continuationRule (dual K) ∧
    ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ θ ∈ Icc (π/2) (3*π/2),
      ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
                     a.regularHit → a.throughCopies
```

## 62.7 · `IGBlueprint.n62_7`

`IGBlueprint/S62Old.lean` · Declared inputs 2.1 2.5 5.1 23.1 29.5 29.6 62.5

```lean
theorem n62_7 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    ∀ᵐ g ∂w.field K,
      let a := outwardArrival K w u θ g
      a.regularHit → a.oldCollars ∧ a.oldLifts ∧
        (w.returnRange K → ∀ j ≤ a.turns, a.oldFacing j)
```

## 62.8 · `IGBlueprint.n62_8`

`IGBlueprint/S62Receiver.lean` · Declared inputs 4.2 4.6 27.4 27.5 43.1 59.1

```lean
theorem n62_8 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage)
    (hf : SameField B k P z θ h γ) (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      let X := (Y x).X.path
      ∀ d : Receiver, ∀ q, -2 < q → d.meets a (Y x).w q →
        d.transports k (θ j) (h x) (Y x) →
        ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ realPt '' d.base →
          q < avoid k ∧ ∀ u ∈ b.I, b.localArc u →
            d.F (X.run t) = pt (b.pos u) → d.continues X b t u
```

## 63.1 · `IGBlueprint.n63_1`

`IGBlueprint/S63Host.lean` · Declared inputs 2.5 28.2 34.4 47.2 50.2 62.8

```lean
theorem n63_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    (∃ i j, 0 < P {x | (Host.mk K (B x) i j).clean}) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → d.resolved ∧ ∀ s, d.twoShores s
```

## 63.2 · `IGBlueprint.n63_2`

`IGBlueprint/S63Gap.lean` · Declared inputs 4.5 25.5 27.3 27.5 28.2 29.7 62.1 62.8 63.1

```lean
theorem n63_2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    recordRead (dual K) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → ∀ s e l, d.receives s e l
```

## 63.3 · `IGBlueprint.n63_3`

`IGBlueprint/S63Graphs.lean` · Declared inputs 4.1 4.6 5.1 22.1 25.6 27.4 27.5 28.1 28.2 28.3 31.2 43.1 43.2 49.5 50.2 62.1 62.5 62.6 62.7 62.8 63.1 63.2

```lean
theorem n63_3 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    liftedGeometry K .bare u ∧ ∀ s, byReturns K .bare u s ∧
    (6 ≤ K → ∀ᵐ g ∂Word.bare.field K,
      (outwardArrival K .bare u (s.θ+π) g).index = s.select 1 0)
```

## 63.4 · `IGBlueprint.n63_4`

`IGBlueprint/S63Graphs.lean` · Declared inputs 2.5 2.6 15.1 35.3 47.2 56.3 62.1 62.2 62.4 62.5

```lean
theorem n63_4 :
    0 < Word.bare.field 5 {g | noDirectCorner (π/2) g} ∧
    0 < Word.bare.field 5 {g | noDirectCorner 2 g}
```

## 63.5 · `IGBlueprint.n63_5`

`IGBlueprint/LowStops.lean` · Declared inputs 32.3 36.2 48.1 50.2 62.1 62.4 63.1 63.2 63.3 67.1

```lean
theorem n63_5 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    (∀ u ∈ H, ∀ᵐ g ∂Word.bare.field K, stoppingLaw K .bare u g ∧
      stopsExchange K .bare u g) ∧
    ∀ᵐ x ∂P, ∀ i j,
      let d := Host.mk K (B x) i j
      d.clean → ∀ s : Side,
        let A := (stoppedArm K .bare d.q d.g s).map d.inC
        A.Prefix (d.actualArm s) ∧ A.finish = d.attachment s ∧
          A.Prefix (d.b.arm d.j s) ∧
          (matchingAccess K .bare d.q d.g s).vertex = exchange (d.common (d.foot s)) ∧
          ∀ h : ℕ, pt (d.b.label h) ∈ d.D → h ≠ j →
            let v := value (InverseOn d.inC half (pt (d.b.label h)))
            let g := exchangeSigned K d.g
            (stoppedPrecedes K .bare d.g v d.q ↔
              stoppedPrecedes K (criticalPair K) g (localCoord exchange d.q) (localCoord exchange v))
```

## 63.6 · `IGBlueprint.n63_6`

`IGBlueprint/S63End.lean` · Declared inputs 4.1 4.2 4.6 22.1 62.1 62.5 62.7

```lean
theorem n63_6 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ)
    (w v : Word) (p q : ℂ) (θ φ : ℝ) (g h : Ω → HField)
    (hK : narrow K) (hw : w.returnRange K) (hv : v.returnRange K)
    (hp : p ∈ H) (hq : q ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2))
    (hf : φ ∈ Icc (π/2) (3*π/2)) (hg : HasLawOn P g (w.field K))
    (hh : HasLawOn P h (v.field K)) :
    ∀ᵐ x ∂P, ∀ (E F : SharedEnd) (O : Region),
      let a := outwardArrival K w p θ (g x)
      let b := outwardArrival K v q φ (h x)
      E.compatible F O a b → E.agrees F O a b
```

## 63.7 · `IGBlueprint.n63_7`

`IGBlueprint/S63Graphs.lean` · Declared inputs 49.2 57.1 57.2 61.1 62.2 62.5 63.1 63.3 63.6

```lean
theorem n63_7 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h) ∧
    (∀ s : Side, ∀ u ∈ H, ∀ e, byReturns K (s.rootWord K) u e) ∧
    (∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s => rootReturns K s Complex.I)) ∧
    ∀ (k c : ℝ) (n m : ℤ), k = dual K →
      genuineJump k (c+m*period k) (n+m) = genuineJump k c n
```

## 63.8 · `IGBlueprint.n63_8`

`IGBlueprint/S62Corner.lean` · Declared inputs 62.3 62.5 63.7

```lean
theorem n63_8 :
    bothHalves ∧ cornerLaw {h | ¬ succeeds h .right} = 1/2 ∧
    (∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let b := rootNative (16/3) .right Complex.I .right h
      b.jumpLaw ∧ b.c = 0 ∧ b.index = a.index-1 ∧ b.jumps = a.jumps ∧
      (succeeds h .right ↔ a.jumps = (0,lam 3)) ∧
      (succeeds h .left ↔ a.jumps = (lam 3,0)) ∧
      (∀ e, succeeds h e ↔ a.jump e = lam 3) ∧
      b.turns = 0 ∧ b.forwardWeight b.chosen = -1 ∧
      b.completed = rootPhysical (16/3) .right Complex.I h .right)
```

## 63.9 · `IGBlueprint.n63_9`

`IGBlueprint/S62Corner.lean` · Declared inputs 2.5 4.5 62.2 62.5 63.7

```lean
theorem n63_9 :
    ∀ e, 0 < Side.right.rootLaw 5 {h | fiveRootTest e h}
```

## 64.1 · `IGBlueprint.n64_1`

`IGBlueprint/S64Turn.lean` · Declared inputs 35.3 58.1 60.2 63.7

```lean
theorem n64_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).turned
```

## 64.2 · `IGBlueprint.n64_2`

`IGBlueprint/S64Cell.lean` · Declared inputs 15.1 25.5 35.3 35.4 42.2 49.2 49.4 51.1 58.1 60.2 60.3 64.1

```lean
theorem n64_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    (∀ e ∈ frontier half \ {pt 0}, ∀ᵐ g ∂w.field K,
      (TargetFrame.mk K w e g).reduction u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K,
      ∃ i, let d := TargetFrame.mk K w (E i) g
           (fusedAt K w g u).witness (E i) ∧ d.reduction u ∧
           ∃ C, d.surrounds C u
```

## 64.3 · `IGBlueprint.n64_3`

`IGBlueprint/S64Turn.lean` · Declared inputs 22.1 43.2 49.2 51.1 60.1 63.7

```lean
theorem n64_3 (K : ℝ) (w : Word) (z : SeedList) (θ : ℝ)
    (hK : narrow K) (hw : w.branching K) (hz : range z ⊆ H) (ht : θ ∈ strictAngles) :
    ∀ᵐ g ∂w.field K, ∀ i,
      let d := fusedAt K w g (z i)
      d.firstLanding θ ∧ ∀ s : Side, d.firstLanding (s.θ+π)
```

## 64.4 · `IGBlueprint.n64_4`

`IGBlueprint/S64Records.lean` · Declared inputs 2.5 2.6 5.1 27.3 27.5 28.1 47.2 60.1 60.3 60.4 61.1 61.2 62.1 62.5 62.6 62.7 62.8 63.2 63.7 64.1 64.3

```lean
theorem n64_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).footRecord
```

## 64.5 · `IGBlueprint.n64_5`

`IGBlueprint/Joining.lean` · Declared inputs 34.4 47.2 57.2 60.4 64.4

```lean
theorem n64_5 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).glue
```

## 64.6 · `IGBlueprint.n64_6`

`IGBlueprint/S64Disk.lean` · Declared inputs 15.1 47.2 57.2 60.2 60.3 60.4 61.1 61.2 61.4 64.4 64.5

```lean
theorem n64_6 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneJoin
```

## 64.7 · `IGBlueprint.n64_7`

`IGBlueprint/S64Disk.lean` · Declared inputs 32.3 34.4 36.2 47.2 49.2 49.5 50.2 57.2 60.4 63.1 63.5 63.7 64.1 64.4 64.5 64.6

```lean
theorem n64_7 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).rootedPast
```

## 64.8 · `IGBlueprint.n64_8`

`IGBlueprint/Transit.lean` · Declared inputs 1.1 15.1 29.3 35.3 47.2 64.5 64.6 64.7

```lean
theorem n64_8 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn d.X (d.joined s)) ∧
      d.betweenJoins d.J ∧ d.joined.ordered d.X ∧
      ∀ C F, let j := Transit.mk d C F
             j.valid → j.growth
```

## 65.1 · `IGBlueprint.n65_1`

`IGBlueprint/S65Original.lean` · Declared inputs 2.5 4.1 4.6 5.1 5.2 5.3 27.4 42.1 47.2 60.1 60.3 61.1 61.2 62.4 62.5 62.8 63.7 64.3 64.4

```lean
theorem n65_1 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ e : Side, ∀ t ∈ (d.rootedArm e).lapContacts ∩ Iio (d.beforeFoot e),
        coverOut u (d.up ((d.rootedArm e).run t)) ∈ range realPt → d.parentWitness e t
```

## 65.2 · `IGBlueprint.n65_2`

`IGBlueprint/S65Original.lean` · Declared inputs 4.2 4.6 42.2 47.2 59.2 60.4 64.4 65.1

```lean
theorem n65_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).genuineSheets
```

## 65.3 · `IGBlueprint.n65_3`

`IGBlueprint/S65Original.lean` · Declared inputs 4.2 50.2 57.2 60.2 60.4 61.2 61.3 62.4 62.8 63.3 64.4 64.5 64.6

```lean
theorem n65_3 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).originalPassages
```

## 65.4 · `IGBlueprint.n65_4`

`IGBlueprint/S65Original.lean` · Declared inputs 4.1 4.2 4.4 4.6 5.1 22.1 27.3 27.4 28.2 31.5 42.2 43.1 47.2 59.2 60.4 62.6 62.7 62.8 64.4 64.5 65.1 65.2 65.3

```lean
theorem n65_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    (∀ᵐ g ∂w.field K, (fusedAt K w g u).actualParentBanks) ∧
    ∀ (U : Window) s, pt (-u⁻¹) ∈ onSphere U →
      Recovers (w.field K) (fun g => restrictField U (centeredOut (dual K) g))
        (parentExitCode K w u s U)
```

## 66.1 · `IGBlueprint.n66_1`

`IGBlueprint/CoverKernels.lean` · Declared inputs 4.5 22.1 25.1 25.5 26.2 26.6 29.7 47.2 59.2 62.5 64.7 65.2 65.3 65.4

```lean
theorem n66_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    Conditional (w.field K) (geometricBanks K w u) id
      (fun Z J => ∃ d, coverFields K w u Z d J)
```

## 66.2 · `IGBlueprint.n66_2`

`IGBlueprint/S66Carried.lean` · Declared inputs 29.3 35.2 35.3 47.2 64.8

```lean
theorem n66_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ C F,
      let j := Transit.mk (fusedAt K w g u) C F
      j.valid → j.globalTime 0 < j.d.time → ∀ t > 0, j.untouched t
```

## 66.3 · `IGBlueprint.n66_3`

`IGBlueprint/S66Proper.lean` · Declared inputs 2.2 21.1 26.2 26.6 29.4 33.2 35.3 43.5 47.2 64.5 64.6 64.7 64.8 65.4 66.1 66.2

```lean
theorem n66_3 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    lowerProper K w u
```

## 67.1 · `IGBlueprint.n67_1`

`IGBlueprint/LowStops.lean` · Declared inputs 2.6 4.2 4.4 4.6 24.3 35.3 35.4 59.2 60.4 62.1 65.1 65.2 65.4

```lean
theorem n67_1 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    (w.complement K).stoppedProfile K ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K, stoppingLaw K w u g ∧ stopsExchange K w u g
```

## 67.2 · `IGBlueprint.n67_2`

`IGBlueprint/LowStops.lean` · Declared inputs 35.4 49.4 51.1 60.4 64.5 64.7 65.4 67.1

```lean
theorem n67_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.filling K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let A := insertedFill K w g
      let X := targetBranch K w (pt u) g
      let t := A.firstTime {pt u}
      (∀ s,
        let B := (stoppedBank K w u g s).after (stoppedArm K w u g s)
        B.start = (stoppedArm K w u g s).finish ∧
        B.finish = pt 0 ∧ B.trace ⊆ closure s.physicalRay ∧
        ∀ y ∈ X.trace ∩ s.physicalRay, y ∈ B.trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ z ∈ H,
        let Y := stoppedLoop K w u g E
        pt z ∉ Y.trace → ∀ v ∈ A.times (pt z),
          Y.winds z (if v < t then 1 else 0)
```

## 68.1 · `IGBlueprint.n68_1`

`IGBlueprint/S68Order.lean` · Declared inputs 15.1 47.2 51.1 60.4 61.2 64.2 64.4 65.1 65.2 65.4 67.1 67.2

```lean
theorem n68_1 (K : ℝ) (w : Word) (u : ℂ) (e : Sph)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H)
    (he : e ∈ frontier half) :
    ∀ᵐ g ∂w.field K, ∀ C D₀,
      let d : TargetFrame := ⟨K,w,e,g⟩
      (fusedAt K w g u).witness e → d.surrounds C u → d.reduces u C D₀ →
        WitnessStops d u C D₀
```

## 68.2 · `IGBlueprint.n68_2`

`IGBlueprint/S68Order.lean` · Declared inputs 31.5 47.2 64.5 64.7 65.4 67.1

```lean
theorem n68_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, regularFlanks K w u g
```

## 68.3 · `IGBlueprint.n68_3`

`IGBlueprint/S68Order.lean` · Declared inputs 2.5 35.4 36.2 42.2 43.4 47.2 49.2 49.3 51.1 51.3 56.9 64.2 64.5 67.1 67.2 68.1 68.2

```lean
theorem n68_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g)
```

## 68.4 · `IGBlueprint.n68_4`

`IGBlueprint/S68Order.lean` · Declared inputs 44.1 44.3 51.3 60.4 64.7 67.1 68.1 68.3

```lean
theorem n68_4 (K : ℝ) (w : Word) (G : HGraph) (hK : 4 < K)
    (hG : jordanFilling K w G) :
    ∀ U a b f, Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f
```

## 69.1 · `IGBlueprint.n69_1`

`IGBlueprint/S69Copies.lean` · Declared inputs 2.1 15.1 15.2 22.1 25.5 29.2 35.3 40.2 40.3 40.4 42.4 47.1 51.4 57.1 59.2 65.4 66.3

```lean
theorem n69_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, reachCommon D K w u g
```

## 69.2 · `IGBlueprint.n69_2`

`IGBlueprint/S69Copies.lean` · Declared inputs 4.4 4.5 29.5 42.1 42.2 47.1 62.1 62.5 62.7 65.1 65.4 67.1 69.1

```lean
theorem n69_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g
```

## 69.3 · `IGBlueprint.n69_3`

`IGBlueprint/S69Copies.lean` · Declared inputs 2.6 4.4 27.6 47.1 62.1 62.6 69.2

```lean
theorem n69_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g →
      ∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme, J.junctions D K w u p g
```

## 69.4 · `IGBlueprint.n69_4`

`IGBlueprint/S69Copies.lean` · Declared inputs 4.1 25.5 28.1 28.3 29.2 29.5 29.7 29.8 40.3 40.4 69.1 69.2

```lean
theorem n69_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g →
      J.seedSeam D K w u g
```

## 70.1 · `IGBlueprint.n70_1`

`IGBlueprint/S70Range.lean` · Declared inputs 4.1 4.2 4.4 4.6 5.1 27.3 27.4 27.5 28.2 29.5 40.2 40.3 43.1 47.1 59.2 62.7 62.8 65.4 69.2 69.3 69.4

```lean
theorem n70_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g →
      (∀ s, J.assemble D K w u g (HitProgram.extreme s) = geometricBanks K w u g s) ∧
      (∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme,
        let A := J.assemble D K w u g p
        A.Simple ∧ programLift u (fromCenter D K w u p g) A)
```

## 70.2 · `IGBlueprint.n70_2`

`IGBlueprint/S70Range.lean` · Declared inputs 25.5 42.3 42.4 47.1 66.3 69.1 69.2 69.3 69.4 70.1

```lean
theorem n70_2 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    lowProgramRange D K w u
```

## 71.1 · `IGBlueprint.n71_1`

`IGBlueprint/S71Summary.lean` · Declared inputs 35.3 42.2 44.1 44.2 47.1 47.4 53.5 62.5 65.4 66.3 68.3 68.4 70.2

```lean
theorem n71_1 (K : ℝ) (hK : 4 < K) :
    (∀ (w : Word) (u : ℂ) (D : HitBook), w.branching K → u ∈ H →
      D.forProfile w u →
      (K < 8 → lowerProper K w u ∧ lowProgramRange D K w u) ∧
      (8 ≤ K → upperProper D K w u)) ∧
    (∀ p : Seed, p.sector K → conicalConclusion K p) ∧
    ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
      w.stoppedProfile K → Bornology.IsBounded (points U) →
      StripChart f (onSphere U) a b →
      physicalFilling K w (correctedFill K w) f U ∧ actualAreaReverse K w U f ∧
      (∀ᵐ g ∂w.field K,
        noRectangleCrossing ((correctedFill K w g).map f) ∧ noCrossingIntervals (correctedFill K w g) f) ∧
      (K < 8 → stoppedFilling K w (treeFill K w) ∧
        ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
      (8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
        (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w))
```

## 71.2 · `IGBlueprint.n71_2`

`IGBlueprint/S71Summary.lean` · Declared inputs 2.1 21.1 35.3 44.2 71.1

```lean
theorem n71_2 (K : ℝ) (w : Word) (U : Window) (f : SphereMap) (a b : Sph)
    (hK : 4 < K) (hw : w.stoppedProfile K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    ∀ u ∈ closure half, u ≠ pt 0 → ∀ᵐ g ∂w.field K,
      let A := correctedFill K w g
      let T := sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u}
      let C := fun t => projectionValue (areaPrefix U f A t) u
      (∀ t ∈ Ioo 0 T, ∃ F : StieltjesFunction ℝ, EqOn F C (Icc 0 t) ∧
        (F.measure.restrict (Ioo 0 t)).MutuallySingular volume) ∧
      (K = 8 → w = .bare → u = pole → StrictMonoOn C (Ioo 0 T))
```

## 71.3 · `IGBlueprint.n71_3`

`IGBlueprint/S71Summary.lean` · Declared inputs 22.1 28.3 29.2 32.3 34.4 51.4 70.2 71.1

```lean
theorem n71_3 (u : ℂ) (hu : u ∈ H) :
    (let w := Word.adjacent (-3/π) (3/π)
     w.branching 6 ∧ (3 : ℝ) ∈ rationalAngles) ∧
    ∀ᵐ g ∂(Word.bare.field 6),
      let Z := geometricBanks 6 .bare u g
      let Y := oppositeBank Z
      let X := radialPath 6 .bare u g
      let A := (Ray.geometry hWin u
        (halfRay (dual 6) 0 (Word.bare.unsigned 6) u (-g)) 0)
      ∀ ε > 0, ∃ C ∈ Y.disks,
        let V := coverIn u '' C.U
        V ⊆ pt '' Metric.ball u ε ∧ V.Nonempty ∧
        InjOn (coverIn u) C.U ∧ Disjoint C.U Z.occupied ∧
        IsComp (half \ (coverIn u '' Z.rim)) V ∧
        Disjoint V ((X.map (diskToHalf u)).trace) ∧ (V ∩ A.trace).Nonempty
```

## 71.4 · `IGBlueprint.n71_4`

`IGBlueprint/S71Summary.lean` · Declared inputs 29.1 29.2 53.5 71.1

```lean
theorem n71_4 :
    let p := doublePeriodSeed
    ∀ᵐ x ∂wpField p.r,
      let d := sectorWalls p x.rep
      let b := wallLines p d
      let L := sheets p (π/2) d.1 1
      let V := b.2.gapRegion L
      ∀ θ ∈ ({7*π/2,4*π} : Set ℝ), ∀ s : ℝ, ∃ z ∈ V,
        z.re < s ∧ z ∈ range (sheets p θ (originRay p θ x.rep).sequence 0).pos
```

## 71.5 · `IGBlueprint.n71_5`

`IGBlueprint/S71Summary.lean` · Declared inputs 43.4 44.3 71.1

```lean
theorem n71_5 (z : SeedList) (hz : inHalf z) :
    let w := Word.bare
    let P := w.field 8
    (∀ u ∈ H, ∀ᵐ g ∂P, betweenArms 8 w u g) ∧
    ∀ s : Side,
      let A := fun g i => let p := matchingPair 8 w (z i) g
                          (s.select p.1 p.2).path
      (∀ᵐ g ∂P, ∃ i j, i ≠ j ∧ Disjoint (A g i).trace (A g j).trace) ∧
      ∃ i j, i ≠ j ∧ 0 < P {g | Disjoint (A g i).trace (A g j).trace}
```

## 71.6 · `IGBlueprint.n71_6`

`IGBlueprint/S71Summary.lean` · Declared inputs 2.1 71.1

```lean
theorem n71_6 :
    backwards (chordal 12 (.adjacent 0 2)) = inChart exchange (chordal 12 (.adjacent 0 2)) ∧
    chordal 12 (.adjacent 0 2) ≠ chordal 12 (.adjacent 2 0)
```

## 71.7 · `IGBlueprint.n71_7`

`IGBlueprint/S71Summary.lean` · Declared inputs 2.7 71.1

```lean
theorem n71_7 :
    let w := Word.adjacent 3 3
    chordal 8 withZeroJumps = chordal 8 w ∧
    ∀ᵐ g ∂w.field 8, ¬∃ A : Curve, A.start = pt 0 ∧ A.finish = pole ∧
      A.times pole = {1} ∧ A.trace = closure half ∧
      A.projectsTo half pole (graphPath 8 w g)
```

## 72.0 · `IGBlueprint.n72_0`

`IGBlueprint/S72Cone.lean` · Declared inputs 2.6 4.6 21.1 21.2 22.1 27.3 28.3 29.5 31.5 34.2 35.2 47.4 52.1 53.5 55.1 60.4 61.3 65.2 72.2

```lean
theorem n72_0 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : avoid p.K ≤ p.c) :
    ∀ᵐ x ∂p.law, p.shape x (p.banks x) ∧ p.sourceGerms x ∧ p.lateComparisons x
```

## 72.1 · `IGBlueprint.n72_1`

`IGBlueprint/S72Cone.lean` · Declared inputs 21.1 26.2 26.6 29.4 42.2 45.1 47.2 64.7 64.8 66.1 66.2 66.3 71.1 72.0 72.2 72.3 72.4 72.5 72.6 72.7 72.8

```lean
theorem n72_1 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    AEMeasurable p.banks p.law ∧
      (∀ᵐ x ∂p.law, p.completed x) ∧
      Conditional p.law p.banks id p.componentLaw
```

## 72.2 · `IGBlueprint.n72_2`

`IGBlueprint/S72Cone.lean` · Declared inputs 4.1 4.6 24.1 27.3 31.5 35.2 35.3 42.2 47.2 47.4 61.3 65.2

```lean
theorem n72_2 (p : ConeProfile) (hp : p.good) :
    ∀ᵐ x ∂p.law, p.before x
```

## 72.3 · `IGBlueprint.n72_3`

`IGBlueprint/S72Collision.lean` · Declared inputs 15.1 15.3 19.3 29.3 34.1 38.1 38.2 38.4 38.5 41.1 45.1 46.1 52.1 53.1 53.2 53.5 55.1

```lean
theorem _root_.IGBlueprint.n72_3 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, (atCut p x).atFusion p x ∧ (atCut p x).atRecords p
```

## 72.4 · `IGBlueprint.n72_4`

`IGBlueprint/S72Collision.lean` · Declared inputs 2.4 4.1 4.6 5.2 21.1 22.1 27.3 27.4 27.6 28.2 29.7 43.2 52.1 55.1 59.1 72.3

```lean
theorem _root_.IGBlueprint.n72_4 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) (z : ℕ → ℝ) (hz : DenseRange z) (E : Region) :
    ∀ᵐ x ∂p.law, let d := atCut p x
      (∀ s j, 1 ≤ j → (d.trueVisits s j).Nonempty →
        gap p s j ∈ Ioo 0 (2*lam p.K) ∧ StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
      (p.a₀ < p.r →
        (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 | d.reading .right t ∈ Ioo 0 (1+d.foot)}) ∧
      (harmonicNullIn d.chart E → d.chart (realPt d.foot) ∉ E ∧
        ∀ s j t, d.excursionRecord s j t → d.projection ((d.walls s).run t) ∉ E) ∧
      (∀ s j t, d.excursionRecord s j t → d.ordinaryRecord p s j t) ∧
      d.denseProbes p z
```

## 72.5 · `IGBlueprint.n72_5`

`IGBlueprint/S72Collision.lean` · Declared inputs 2.1 2.5 4.4 15.1 21.1 47.2 49.3 60.1 60.2 60.3 60.4 61.1 61.2 65.1 72.2 72.3

```lean
theorem _root_.IGBlueprint.n72_5 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, (atCut p x).oldLap p x
```

## 72.6 · `IGBlueprint.n72_6`

`IGBlueprint/S72Collision.lean` · Declared inputs 15.1 19.2 53.5 61.4 64.5 64.7 72.2 72.3 72.4 72.5

```lean
theorem _root_.IGBlueprint.n72_6 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    (∀ᵐ x ∂p.law, let d := atCut p x
      d.glued p x ∧ ∃! C, C ∈ (p.banks x).disks ∧
        ∃ t ∈ C.inside (p.lift x), coneProjection ((p.lift x).run t) = pt (x.1.tip d.cut)) ∧
    Conditional p.law (fun x => (p.banks x,(atCut p x).disk)) id
      (fun z J => p.componentLaw z.1 J ∧
        ∀ C ∈ z.1.disks,
          (∀ᵐ x ∂J, z.2.prior C (p.lift x)) →
          ∃ f : RoundCell, CriticalComponentLaw p z.1 C f J)
```

## 72.7 · `IGBlueprint.n72_7`

`IGBlueprint/S72Collision.lean` · Declared inputs 2.5 4.1 4.2 4.6 5.2 15.1 27.1 27.3 27.5 43.1 62.8 65.3 72.2 72.3 72.4 72.5 72.6

```lean
theorem _root_.IGBlueprint.n72_7 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, let d := atCut p x
      let Z := p.banks x
      let F := coverDisk Complex.I
      (∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = realPt d.foot ∧
        (Z .left).throughVisit t F ((p.bankGraph x .left).map F)) ∧
      (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
        F d.lap.start ∈ disc ∧ (Z s).throughVisit t F ((p.bankGraph x s).map F)) ∧
      (p.c = crit p.K →
        ∃ v ∈ (Z .right).trace, F v = F (realPt d.foot) ∧
          ∃ y ∈ (Z .right).trace, F y = F d.lap.finish ∧
            ((Z .right).between v y).map F = (d.lap.between (realPt d.foot) d.lap.finish).map F)
```

## 72.8 · `IGBlueprint.n72_8`

`IGBlueprint/S72Collision.lean` · Declared inputs 4.6 27.6 59.2 62.8 65.1 65.2 65.4 66.1 72.0 72.2 72.3 72.4 72.5 72.6 72.7

```lean
theorem _root_.IGBlueprint.n72_8 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    (∀ᵐ x ∂p.law, ∀ s, p.banks x s = p.bankGraph x s) ∧
    ∀ (U : Window) (s : Side), let F := coverDisk Complex.I
      Recovers p.law (fun x => restrictField U (p.signed x))
        (fun x => ((p.banks x s).map F).through (onSphere U)ᶜ)
```

## 72.9 · `IGBlueprint.n72_9`

`IGBlueprint/S72Threshold.lean` · Declared inputs 71.4 72.1 72.5 72.8

```lean
theorem n72_9 :
    (∀ᵐ x ∂upperConeExample.law,
      let p := upperConeExample
      let Z := p.banks x
      let field := coordField hWin (localCoord (coverDisk Complex.I))
        coverArgument (chi (dual p.K)) (-p.signed x)
      let A := (Outward.result (dual 8) ⟨fun _ => 0,{0}⟩
        [foreverTurn (-π/2) .right] field).state.past
      ∀ ε > 0, ∃ y ∈ A.trace, 0 < ‖value (coverDisk Complex.I y)‖ ∧
        ‖value (coverDisk Complex.I y)‖ < ε ∧ y ∉ Z.closed) ∧
    (∀ᵐ x ∂boundaryConeExample.law,
      let Z := boundaryConeExample.banks x
      let F := coverDisk Complex.I
      ∃ t ∈ Ioo (0 : ℝ) 1,
        ((Z .left).part 0 t).map F = ((Z .right).part 0 t).map F ∧
        F ((Z .left).run t) ∈ frontier disc \ {pt 1} ∧
        ((Z .left).map F).trace ≠ ((Z .right).map F).trace)
```

## 72.10 · `IGBlueprint.n72_10`

`IGBlueprint/S72Threshold.lean` · Declared inputs 21.1 35.2

```lean
theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular
```

## 72.11 · `IGBlueprint.n72_11`

`IGBlueprint/S72Threshold.lean` · Declared inputs 2.5 2.7 35.2 72.2

```lean
theorem n72_11 (p : ConeProfile) (hp : p.good) (hc : -2 < p.c) :
    ∀ᵐ x ∂p.law, ∀ (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ),
      B.valid → p.bankPass x t B s a b →
      let S := B.chart '' (realPt '' Ioo a b)
      let A := x.1.path.trace
      (p.c ≤ crit p.K → S ⊆ A) ∧
      (crit p.K < p.c → ∀ u v, a ≤ u → u < v → v ≤ b →
        ¬ B.chart '' (realPt '' Ioo u v) ⊆ A) ∧
      (avoid p.K ≤ p.c → Disjoint S A)
```

## 73.1 · `IGBlueprint.n73_1`

`IGBlueprint/S73Changes.lean` · Declared inputs 20.0 20.1 23.1

```lean
theorem n73_1 (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (hq : 0 < q ∧ q < 4)
    (h₀ : -2 < ρ₀) (h₁ : -2 < ρ₁)
    (h : (avoid q ≤ ρ₀ ∧ avoid q ≤ ρ₁) ∨ (ρ₀ < avoid q ∧ ρ₁ < avoid q)) :
    ∃ P : ℕ → Measure PlaneRay, (∀ n, switchedPlaneLaw q ρ₀ μ₀ ρ₁ μ₁ n (P n)) ∧
      let H := fun n => (P n).map PlaneRay.path
      let A := if avoid q ≤ ρ₀ then properCurves ∩ {c | c.Simple} else properCurves
      curveTightOn H properCurves ∧
      (∀ (f : ℕ → ℕ) (R : Measure Curve), StrictMono f → curveWeakLimit (H ∘ f) R →
        R ≪ wpTrace q ρ₁ μ₁) ∧
      (∀ s : Bool, curveTightOn
        (fun n => (H n).map (fun c => c.map (dilation (Real.exp (if s then n else -(n : ℝ)))))) A) ∧
      ∀ Q : ℕ → Measure Curve, (∀ n, IsProbabilityMeasure (Q n) ∧
        (Q n).map invertedReverse = Q n) → uniformlyL2 Q H →
          (wpTrace q ρ₁ μ₁).map invertedReverse = wpTrace q ρ₁ μ₁
```

## 74.0 · `IGBlueprint.n74_0`

`IGBlueprint/S77Ordered.lean` · Declared inputs 3.2 21.2 29.5 29.8 77.0 77.1

```lean
theorem n74_0 (p : PairParameters) (hp : p.good) (β : ℝ) :
    let M := canonicalPair p β
    let P := wpTrace p.q p.ρ (-β/Real.sqrt p.q)
    Coupling M P P ∧ M.map swapReversed = M ∧
      P.map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q)
```

## 74.1 · `IGBlueprint.n74_1`

`IGBlueprint/S74Reversal.lean` · Declared inputs none

```lean
theorem n74_1 (B : Set Curve) (hB : IsCompact B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      let s : ℝ := -(n : ℝ)
      let t : ℝ := n
      (∀ u ∈ ({s,t} : Set ℝ), C⁻¹ ≤ ‖cis (e.w u)-e.seedAccess u‖) ∧
      (N ≤ n → ∃ R : ℝ, slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
          AnalyticAt ℂ φ (e.seedAccess s) ∧
          C⁻¹*‖deriv φ (e.seedAccess s)‖ ≤ R ∧ R ≤ C*‖deriv φ (e.seedAccess s)‖)
```

## 74.2 · `IGBlueprint.n74_2`

`IGBlueprint/S74Reversal.lean` · Declared inputs 74.0

```lean
theorem n74_2 (q ρ μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : avoid q ≤ ρ) :
    ordinaryReverse q ρ μ
```

## 74.3 · `IGBlueprint.n74_3`

`IGBlueprint/S74Reversal.lean` · Declared inputs 17.3 19.3 21.2 46.1 53.5 74.0 74.2

```lean
theorem n74_3 (K ρ μ : ℝ) (hK : 4 < K ∧ K ≤ 8) :
    (0 ≤ ρ → ordinaryReverse K ρ μ) ∧
    (K < 8 → K/2-4 ≤ ρ → ρ < 0 →
      let r := (ρ+2)*lam K
      ordinaryReverse (dual K) (r/lam (dual K)-2)
        (Real.sqrt K * μ / Real.sqrt (dual K)) → ordinaryReverse K ρ μ)
```

## 75.0 · `IGBlueprint.n75_0`

`IGBlueprint/S75Winding.lean` · Declared inputs 1.4 20.0 20.1 45.1 47.2

```lean
theorem n75_0 (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    let P := wpLaw q ρ μ
    (∀ s : ℝ, ∃ N : Measure (ℝ≥0 → ℝ),
      IsBrownianReal (fun t B => B t) N ∧
      HasLawOn N (fun B t => -2*(Real.sqrt q*B t+q*μ*t)/(ρ+2))
        (P.map (fun x t => x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s))) ∧
    ∃ C > (0 : ℝ), ∀ᵐ e ∂P,
      (∀ t, |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2)) ∧
      ∀ θ, negativeAngle e θ → ∃ b₀,
        (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
        ∀ R > 0, let T := e.firstRadius R
          Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧
            |θ T-e.reciprocalU T-b₀| ≤ C
```

## 75.1 · `IGBlueprint.n75_1`

`IGBlueprint/S75Winding.lean` · Declared inputs 74.0

```lean
theorem n75_1 (q ρ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ ∧ ρ < avoid q)
    (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) :
    ∀ μ : ℝ, (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ
```

## 76.1 · `IGBlueprint.n76_1`

`IGBlueprint/S76Quantum.lean` · Declared inputs none

```lean
theorem n76_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    QuantumReadingsMeasurable γ ∧
    (∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0,
        let μ := areaLimit γ h
        CirclePatch h (points U) ∧ AreaLimit γ h μ ∧ diffuseSupport (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          let g := pullAdd V F
            (fun z => v (F z)+quantumQ γ*Real.log ‖deriv F z‖) h
          let ν := areaLimit γ g
          CirclePatch g (points V) ∧ AreaLimit γ g ν ∧ diffuseSupport (points V) ν ∧
          ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
            (F '' points V)) ∧
    (∀ᵐ h ∂gffLaw dWin 0,
      let G := reflectedDisk h
      let I := Ioo (-1 : ℝ) 1
      let ν := lengthLimit γ I G
      CirclePatch G (Complex.ofReal '' I) ∧ LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ I →
          let V := win (points W ∩ F ⁻¹' points dWin)
          let h' := pullAdd V F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
          let ν' := lengthLimit γ J h'
          CirclePatch h' (Complex.ofReal '' J) ∧ LengthLimit γ J h' ν' ∧ diffuseSupport J ν' ∧
          ν'.map f = ν.restrict (f '' J))
```

## 76.2 · `IGBlueprint.n76_2`

`IGBlueprint/S76Quantum.lean` · Declared inputs 28.1 29.5 76.1 76.3

```lean
theorem n76_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure PlaneField) (hP : planeUnitPinned γ W P) :
    ∀ᵐ x ∂(thinInwardLaw γ W).prod P,
      (∀ B : QuantumBead, B.pullsField γ x.1 x.2 → StripReadings γ B.field) ∧
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧
      ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D →
        (∀ n s, StripLengthLimit γ ((D n).shoreField s) ((D n).length γ s) ∧
          ∀ y : ℝ, (D n).length γ s {y} = 0) →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0
```

## 76.3 · `IGBlueprint.n76_3`

`IGBlueprint/S76Welding.lean` · Declared inputs 2.1 20.0 23.1 29.5 74.0 74.2 76.1

```lean
theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) :
    DiskReadings γ W ∧
    (∀ M : Measure BeadSequence, quantumWedge γ W M →
      wedgeReadings γ M ∧ ∃ q, hasBeadDensities γ M q) ∧
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂R, weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z)
```

## 76.4 · `IGBlueprint.n76_4`

`IGBlueprint/S76Welding.lean` · Declared inputs 4.7 20.0 20.1 76.1 76.3

```lean
theorem n76_4 (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    (∀ t, Measurable (bridgeConfiguration t)) ∧
    (∀ R, bridgeBeads γ T ℓ P q R →
      (∀ᵐ D ∂R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) ∧
      ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
        AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A) ∧
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A ∧
      (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A
```

## 76.5 · `IGBlueprint.n76_5`

`IGBlueprint/S76Limit.lean` · Declared inputs 76.1 76.3 76.4

```lean
theorem n76_5 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P)
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve)
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D))
    (hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q)
    (hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
      ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
        K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂R, diagonalWeld γ ℓ X T (A X))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1) :
    let J := ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc 1 2)))
    let E := fun r => {x : MarkedConeSample | smallBead γ r (D x.1) x.2}
    let R := fun r => normalize (J.restrict (E r))
    let δ := fun r => Real.exp (-γ*r/2)
    let p := 2*W/γ^2
    let B := normalize (weight (volume.restrict (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2))
      (fun u => q u.1 (u.2,u.2)))
    let Q := Measure.bind B K
    ProbKernelOn (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) K ∧ AEMeasurable K B ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(δ r)^(1+p) ≤ (J (E r)).toReal ∧ (J (E r)).toReal ≤ C*(δ r)^(1+p)) ∧
    WeakFor Curve.fd atTop
      (fun r => (R r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2)) Q ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ R r {x | beadBounds γ r C φ (D x.1) x}
```

## 76.6 · `IGBlueprint.n76_6`

`IGBlueprint/S76Limit.lean` · Declared inputs 74.0 74.2 74.3

```lean
theorem n76_6 (q ρ μ : ℝ)
    (h : (0 < q ∧ q < 4 ∧ -2 < ρ) ∨ (4 < q ∧ q ≤ 8 ∧ q/2-4 ≤ ρ)) :
    ordinaryReverse q ρ μ
```

## 76.7 · `IGBlueprint.n76_7`

`IGBlueprint/S76Limit.lean` · Declared inputs 45.1 75.0 76.6 76.9

```lean
theorem n76_7 (q ρ μ : ℝ) (hq : q ∈ Ioo 0 4) (hr : -2 < ρ) :
    ∀ᵐ A ∂wpTrace q ρ μ, ∀ B ∈ ({A,invertedReverse A} : Set Curve),
      ∀ θ, B.argLift θ → ∀ j > 0,
        (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
        Tendsto (fun k : ℝ => (ρ+2)*lam q*(roundedTurns B θ j k : ℝ)/Real.log k)
          atTop (𝓝 (Real.sqrt q*μ))
```

## 76.8 · `IGBlueprint.n76_8`

`IGBlueprint/S76Limit.lean` · Declared inputs 19.3 19.4 46.1 46.3 74.2 74.3 75.0

```lean
theorem n76_8 (K ρ μ : ℝ) (hK : 8 < K) (hρ : K/2-4 ≤ ρ) :
    (∀ r > -2, ∀ b : ℝ, (wpTrace K ρ μ).map invertedReverse ≠ wpTrace K r b) ∧
    (∀ r > -2, ∀ b : ℝ, (∀ᵐ A ∂wpTrace K r b, A ∈ properCurves) →
      ∃ N : Measure ℝ, NormalAt N 0 (4*K/(r+2)^2) ∧
        WeakFor dist atTop
          (fun n : ℕ => (wpTrace K r b).map (fun A =>
            (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n))) N) ∧
    let p : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩
    let P := wpField p.r
    let Z := fun x : WPField p.r => wallLines p (sectorWalls p x.rep)
    let B := fun x => ((Z x).1.packedLine,(Z x).2.packedLine)
    let T := fun x => (logReverse (B x).2,logReverse (B x).1)
    (P.map T = P.map B) ∧
    Conditional P T (fun x => logReverse (highStrip K p x.rep))
      (fun z J => ∃ f, occupiedBetween f z.1 z.2 ∧ J = inChart f (chordal K .bare))
```

## 76.9 · `IGBlueprint.n76_9`

`IGBlueprint/S76Limit.lean` · Declared inputs 20.0 21.2 75.0

```lean
theorem n76_9 (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ θ, e.physicalArg θ →
      Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop
        (𝓝 (-(2*Real.sqrt p.q*p.b)/(p.ρ+2))) ∧
      -(2*Real.sqrt p.q*p.b)/(p.ρ+2) = -p.b/(chi p.q+p.A)) ∧
    (p.b ≠ 0 → wpTrace p.q p.ρ p.μ ≠ wpTrace p.q p.ρ (-p.μ)) ∧
    ∀ (a : CircleWord) (z : ℝ≥0),
      a.total = 2-p.q → 0 < z →
      let R := radial p.q 0 a
      let m := fun (X : Radial) (t : ℝ≥0) =>
        -(X.W t-X.V 0 t)/Real.sqrt p.q - chi p.q*X.V 0 t
      let f := fun X => Real.exp (-p.b*(m X z-m X 0)-p.b^2*z/2)
      HasLawOn (weight R f) (fun X => X.past z)
        ((radial p.q (p.b/Real.sqrt p.q) a).map (fun X => X.past z))
```

## 76.10 · `IGBlueprint.n76_10`

`IGBlueprint/S76Limit.lean` · Declared inputs 45.1 75.0

```lean
theorem n76_10 :
    ∃ C > (0 : ℝ), ∀ X : Radial, X.valid → X.life = ⊤ →
      Tendsto X.tip atTop (𝓝 0) → Continuous X.W →
      ∀ θ : ℝ≥0 → ℝ, Continuous θ →
        (∀ t, X.tip t ≠ 0 ∧ cis (θ t) = X.tip t/‖X.tip t‖) →
        θ 0-X.W 0 ∈ Ico (-fullTurn) fullTurn →
        (∀ t, ContinuousOn (X.inv t) (closure D)) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, let T := X.firstRadius r
          |(⌊(θ T-θ 0)/fullTurn⌋ : ℝ) - (X.W T-X.W 0)/fullTurn| ≤ C
```

## 76.11 · `IGBlueprint.n76_11`

`IGBlueprint/S76Limit.lean` · Declared inputs none

```lean
theorem n76_11 (d : ℝ) (hd : d ∈ Ioo 0 (1/3)) :
    let b := slitConstant d
    let g := localCoord (InverseOn (normalizedSlit d 0) (closure disc))
    (∀ z ∈ D \ slitFrom d 0, g z / (1+g z)^2 = b*z/(1+z)^2) ∧
    let w := fun u => value (InverseOn (normalizedSlit d u) (closure disc) (pt (movedSlit u d)))
    let v := fun u => movedSlit u d
    Tendsto (fun u => (w u).arg/u) (𝓝[>] 0) (𝓝 (6*b-4)) ∧
    Tendsto (fun u => (v u).arg/u) (𝓝[>] 0) (𝓝 (4*b-2)) ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), StrictMonoOn (fun x : ℝ => ‖movedSlit u x‖) (Icc d 1) ∧
      ‖v u‖ < 1/2 ∧ w u ≠ cis (v u).arg
```

## 77.0 · `IGBlueprint.n77_0`

`IGBlueprint/S81Ends.lean` · Declared inputs 77.5 81.1 81.2 81.3

```lean
theorem n77_0 (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β))
```

## 77.1 · `IGBlueprint.n77_1`

`IGBlueprint/S77Ordered.lean` · Declared inputs 2.3 20.0 21.2 28.3 29.8 77.0 77.5 81.1

```lean
theorem n77_1 (p : PairParameters) (hp : p.good) :
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)
```

## 77.2 · `IGBlueprint.n77_2`

`IGBlueprint/S77Ordered.lean` · Declared inputs 1.4 2.3 2.8 3.2 21.2 28.3 29.5 29.7 29.8 54.2

```lean
theorem n77_2 (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) :
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M)
```

## 77.3 · `IGBlueprint.n77_3`

`IGBlueprint/S77Support.lean` · Declared inputs 2.4 2.5 3.2 4.2 4.5 5.1 6.5 11.1 13.2 27.2 29.7

```lean
theorem n77_3 (q l r : ℝ) (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r) :
    let P := chordal q (.adjacent l r)
    (∀ A, A.Simple → IsChord half (pt 0) pole A → supportAt P A) ∧
    (∀ S T : PrefixStop, S.Valid → T.Valid →
      let R := P.restrict {A | A ∈ S.hits ∧ (A.after (S.cut A)).rev ∈ T.hits ∧
        (twoStopped A S T).1.finish ∈ half ∧ (twoStopped A S T).2.finish ∈ half}
      Conditional R (fun A => twoStopped A S T) (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, B.valid → B.entry = z.1.finish → B.exit = z.2.finish →
          B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) →
          supportAt M B.model ∧
            Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)) ∧
    ∀ (B : Ribbon) (U I : Region) (w v : Word),
      B.valid → w.legal → v.legal → IsOpen I → trueLanding U I B.model →
      (∀ s t, B.chart (realPt t) ∈ B.endFlanks →
        w.cum s |t| = v.cum s |t|) →
      let E := fun A => B.confined A ∧ trueLanding U I A
      let J := fun z => (inChart B.chart (chordal q z)).restrict {A | E A}
      supportAt (J w) B.model ∧ Equivalent (J w) (J v)
```

## 77.4 · `IGBlueprint.n77_4`

`IGBlueprint/S77Support.lean` · Declared inputs 2.5 2.8 3.2 29.5 77.2 77.3

```lean
theorem n77_4 (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters)
    (hp : p.good) (hP : IsProbabilityMeasure P)
    (h : twoRibbonSupport P A D j p.q)
    (hS : ∀ᵐ x ∂P, A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧
      middleTurns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
      orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x) :
    (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
      ∀ B C, ribbonsCompatible B C A D j → Positive P {x | inRibbons B C x}
```

## 77.5 · `IGBlueprint.n77_5`

`IGBlueprint/S77Ordered.lean` · Declared inputs 77.4

```lean
theorem n77_5 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (F : DirectedPair → ℝ) (hf : commonVariable P F) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F
```

## 78.1 · `IGBlueprint.n78_1`

`IGBlueprint/S78Annulus.lean` · Declared inputs 2.2 2.3 4.1 4.5 4.6 22.1 24.3 25.5 26.2 26.6 27.1 27.3 27.4 27.5 28.3 29.5 29.6 29.7 29.8 30.1 37.3 43.5 77.2 77.4 77.5

```lean
theorem n78_1 (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ R : ℕ → Measure OuterTrial,
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n)) ∧
        ∀ᵐ z ∂J.map F, ∃ n, ∃ L : (Curve × Curve × ℤ) → Measure OuterTrial,
          Given (R n) (fun x => F x.full) id L ∧ 0 < L z {x | x.success}
```

## 78.2 · `IGBlueprint.n78_2`

`IGBlueprint/S78Annulus.lean` · Declared inputs 2.1 4.2 27.2 29.5 29.7 77.3 77.4 78.1

```lean
theorem n78_2 (I : AnnularCut) (p : PairParameters) (hp : p.good)
    (hI : I.marked) (hs : I.separated) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q
```

## 79.1 · `IGBlueprint.n79_1`

`IGBlueprint/S79Gaussian.lean` · Declared inputs 2.5 4.1 4.6 4.7 20.1 21.1 21.2 22.1 23.1 24.1 25.5 26.6 27.3 28.2 29.5 29.6 29.7 29.8 30.1 36.1 37.3 37.4 43.5 77.2 77.3 78.1 78.2

```lean
theorem n79_1 (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) :
    I.twoGraphs p (I.experiment p) ∧ 0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.success})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)
```

## 80.1 · `IGBlueprint.n80_1`

`IGBlueprint/S80Clock.lean` · Declared inputs 20.1 21.2 77.2 78.1 79.1

```lean
theorem n80_1 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          let B := (I.experiment p h).1.map (I.logPoint ∘ value)
          J.separated ∧ J.stub.finish ∉ I.fill ∧ (B.times J.stub.finish).encard = 1
```

## 80.2 · `IGBlueprint.n80_2`

`IGBlueprint/S80Clock.lean` · Declared inputs 79.1 80.1

```lean
theorem n80_2 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good)
    (a : ℝ) (ha : a ∈ Ioo 0 1) :
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.growthCut (I.experiment p h).1 (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹
```

## 80.3 · `IGBlueprint.n80_3`

`IGBlueprint/S80Clock.lean` · Declared inputs 20.0 20.1 21.2 77.3 79.1 80.1 80.2

```lean
theorem n80_3 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p
```

## 80.4 · `IGBlueprint.n80_4`

`IGBlueprint/S80Entrance.lean` · Declared inputs 79.1 80.1 80.2 80.3

```lean
theorem n80_4 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut)
    (h : selectedTransitions p M s μ) :
    ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
      ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
        gaussianSteps p s ζ (R.map Prod.fst)
```

## 80.5 · `IGBlueprint.n80_5`

`IGBlueprint/S80Entrance.lean` · Declared inputs 20.0 20.1 21.2 21.3 22.1 29.6 79.1 80.1 80.2 80.3 80.4

```lean
theorem n80_5 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (R : Measure (markedHistory M))
    (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    ∃ L : ℝ → Measure (markedHistory M), R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (M.diskFieldAtZero p ∘ Prod.snd) (M.regularDisk p c) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)
```

## 81.1 · `IGBlueprint.n81_1`

`IGBlueprint/S81Ends.lean` · Declared inputs 3.2 75.0 77.2 77.5 78.1 80.5

```lean
theorem n81_1 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)
```

## 81.2 · `IGBlueprint.n81_2`

`IGBlueprint/S81Ends.lean` · Declared inputs 77.2 77.5 78.1 80.5 81.1

```lean
theorem n81_2 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))
```

## 81.3 · `IGBlueprint.n81_3`

`IGBlueprint/S81Ends.lean` · Declared inputs 20.0 20.1 21.2 75.0

```lean
theorem n81_3 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c
```

## 25.6 · Definition contexts

### Active Q009 · `1f79c7a09ea5d82f68fe9396865114e9536e41f6`

```lean
def Aimed (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ IsComp (half \ c.trace) A ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))
```

### Pending direct Q012 · `ca585b100364ff75e214fcdc9ff195b9279cb4ea`

```lean
def Aimed (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ A ⊆ half \ c.trace ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), F (realPt u) ∈ c.trace) ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), ∃ v : ℝ, F (exchange (realPt u)) = realPt v) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))
```

## 6.3 · Additive lemma from Q010

The original [Q010 answer](../010.md) gives the argument and scope. This is a proof obligation outside the frozen headers.

```lean
theorem conditional_completed_pocket {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.ready) :
    Conditional (paired k w) Prod.fst Prod.snd (fun c Q =>
      c.finish = pole → ∀ p : Pocket, p.ofChord c →
        InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
          (p.pocketHeights w k) (p.changes w))
```
