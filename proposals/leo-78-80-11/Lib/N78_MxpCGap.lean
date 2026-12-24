import IGBlueprint.Lib.N78_MxpCGeo

/-!
# Node 78.1, `chambers_exist`: the gap between the two lifts

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`gap_facts`, `pieces_off`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 AnnularCut

attribute [-instance] IGBlueprint.curveTopology

/-! The held paths of the strip (copied from `N78_LastCore`, whose imports bring the old records). -/

/-- A held path of the strip which starts at the point of height `σ` of the left edge. -/
structure CrossPath (m σ : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((σ : ℂ) * Complex.I)
  finish : c.finish ∈ pt '' {z : ℂ | z.re = m}
  cl : c.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})
  first : c.firstTime (pt '' {z : ℂ | z.re = m}) = 1
  finite : pole ∉ c.trace

theorem CrossPath.cross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : CrossPath m σ c) :
    IGBlueprint.Lib.N77_4.Cross m σ (IGBlueprint.Lib.N77_4.uc c) :=
  IGBlueprint.Lib.N77_4.cross_uc hm h.simple h.finite h.start h.finish h.cl

/-- The lift of a held path by `k` turns. -/
noncomputable def lifted (c : Curve) (k : ℤ) (t : ℝ) : ℂ :=
  IGBlueprint.Lib.N77_4.uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I

theorem lifted_re (c : Curve) (k : ℤ) (t : ℝ) :
    (lifted c k t).re = (IGBlueprint.Lib.N77_4.uc c t).re := by
  simp [lifted]

theorem CrossPath.liftedCross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : CrossPath m σ c) (k : ℤ) :
    IGBlueprint.Lib.N77_4.Cross m (σ + 2 * Real.pi * k) (lifted c k) := by
  have P := h.cross hm
  refine
    { cont := P.cont.add continuousOn_const
      inj := fun s hs t ht e => P.inj hs ht (add_right_cancel e)
      zero := ?_
      re := fun t ht => by rw [lifted_re]; exact P.re t ht
      one := by rw [lifted_re]; exact P.one }
  show IGBlueprint.Lib.N77_4.uc c 0 + _ = _
  rw [P.zero]
  push_cast
  ring

/-- The closures of the two sides of a line which leaves the strip once, on the far edge. -/
theorem edge_sides {β : ℝ → ℂ} (L : IGBlueprint.Lib.N29_1.ProperLine β) {m c M : ℝ} (one : (β 1).re = m)
    (only : ∀ t, (β t).re = m → t = 1) (high : ∀ z : ℂ, c + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β)
    (low : ∀ z : ℂ, z.im < c - M → z ∈ IGBlueprint.Lib.N29_1.downSet β) (y : ℂ) (hy : y.re = m) :
    (y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ↔ (β 1).im ≤ y.im) ∧
      (y ∈ closure (IGBlueprint.Lib.N29_1.downSet β) ↔ y.im ≤ (β 1).im) := by
  have S := L.sides
  have cov := S.2.2.2.1
  have up : ∀ z : ℂ, z.re = m → (β 1).im < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | z.im ≤ w.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_ge z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.upSet β ∪ IGBlueprint.Lib.N29_1.downSet β := by
      rw [cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : z.im ≤ (β t).im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.1 S.2.1 S.2.2.1 sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := max z.im (c + M + 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show z.im ≤ h0 from le_max_left _ _⟩, high _ ?_⟩
    have : c + M + 1 ≤ h0 := le_max_right _ _
    show c + M < h0
    linarith
  have dn : ∀ z : ℂ, z.re = m → z.im < (β 1).im → z ∈ IGBlueprint.Lib.N29_1.downSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | w.im ≤ z.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_le z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.downSet β ∪ IGBlueprint.Lib.N29_1.upSet β := by
      rw [union_comm, cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : (β t).im ≤ z.im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.2.1 S.1 S.2.2.1.symm sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := min z.im (c - M - 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show h0 ≤ z.im from min_le_left _ _⟩, low _ ?_⟩
    have : h0 ≤ c - M - 1 := min_le_right _ _
    show h0 < c - M
    linarith
  have on : y.im = (β 1).im → y ∈ range β := fun h => ⟨1, Complex.ext (one.trans hy.symm) h.symm⟩
  constructor
  · constructor
    · intro h
      by_contra hn
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.2.1 (dn y hy (not_le.1 hn))
      exact Set.disjoint_left.1 S.2.2.1 w2 w1
    · intro h
      rcases h.lt_or_eq with h | h
      · exact subset_closure (up y hy h)
      · exact (L.subset_closure_sides (on h.symm)).1
  · constructor
    · intro h
      by_contra hn
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.1 (up y hy (not_le.1 hn))
      exact Set.disjoint_left.1 S.2.2.1 w1 w2
    · intro h
      rcases h.lt_or_eq with h | h
      · exact subset_closure (dn y hy h)
      · exact (L.subset_closure_sides (on h)).2

theorem gap_facts (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.ordered (if s then (A, B) else (B, A))) : GapFacts I A s := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pos : ∀ (Y : Curve) (k : ℤ),
      ((I.extendedLine Y).translate k).pos = IGBlueprint.Lib.N77_4.extPath (lifted Y k) := by
    intro Y k
    have e : (I.extendedLine Y).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc Y) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck k ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  -- both members of an ordered pair are held paths
  have held : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
      (∃ σ, CrossPath I.modulus σ A) ∧ (∃ σ, CrossPath I.modulus σ B) := by
    intro B hB
    have poles : pole ∉ (if s then (A, B) else (B, A)).1.trace ∧
        pole ∉ (if s then (A, B) else (B, A)).2.trace :=
      IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
        ⟨(hB.1 false).1, (hB.1 false).2.1, (hB.1 false).2.2.1, (hB.1 false).2.2.2.1⟩
        ⟨(hB.1 true).1, (hB.1 true).2.1, (hB.1 true).2.2.1, (hB.1 true).2.2.2.1⟩
        (fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩)
    have mk : ∀ (Y : Curve) (e : Bool),
        (Y = if e then (if s then (A, B) else (B, A)).2 else (if s then (A, B) else (B, A)).1) →
        pole ∉ Y.trace → CrossPath I.modulus (if e then I.force else I.driver) Y := by
      intro Y e hY hp
      have q := hB.1 e
      rw [← hY] at q
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
      exact ⟨q1, q2, q3, q4, q5, hp⟩
    cases s
    · exact ⟨⟨_, mk A true rfl poles.2⟩, ⟨_, mk B false rfl poles.1⟩⟩
    · exact ⟨⟨_, mk A false rfl poles.1⟩, ⟨_, mk B true rfl poles.2⟩⟩
  obtain ⟨B₀, hB₀⟩ := hA
  obtain ⟨⟨σ, HA⟩, ⟨τ, HB⟩⟩ := held B₀ hB₀
  set P : ℤ → ℝ → ℂ := fun k => IGBlueprint.Lib.N77_4.extPath (lifted A k) with hP
  have PL : ∀ (Y : Curve) (ρ : ℝ), CrossPath I.modulus ρ Y → ∀ k,
      IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath (lifted Y k)) :=
    fun Y ρ h k => (h.liftedCross hm k).properLine hm
  have L : ∀ k, IGBlueprint.Lib.N29_1.ProperLine (P k) := PL A σ HA
  have step : ∀ k : ℤ, IGBlueprint.Lib.N29_5Fin.Below (P k) (P (k + 1)) := by
    intro k
    have low : ∀ (Y Z : Curve) (ρ ρ' : ℝ), CrossPath I.modulus ρ Y → CrossPath I.modulus ρ' Z → ∀ i j : ℤ,
        ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
        IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
          (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
      intro Y Z ρ ρ' hY hZ i j h
      have q := h.2.2.1
      change range ((I.extendedLine Y).translate i).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
      rw [pos, pos] at q
      exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
    cases s
    · have o : I.ordered (B₀, A) := hB₀
      exact (low A B₀ σ τ HA HB k (k + 1) (o.2.2 k).2.1).trans
        (low B₀ A τ σ HB HA (k + 1) (k + 1) (o.2.2 (k + 1)).1)
    · have o : I.ordered (A, B₀) := hB₀
      exact (low A B₀ σ τ HA HB k k (o.2.2 k).1).trans (low B₀ A τ σ HB HA k (k + 1) (o.2.2 k).2.1)
  have mono : ∀ j k : ℤ, j ≤ k → IGBlueprint.Lib.N29_5Fin.Below (P j) (P k) := by
    intro j k h
    induction k, h using Int.le_induction with
    | base => exact ⟨Subset.rfl, Subset.rfl⟩
    | succ k _ ih => exact ih.trans (step k)
  have sd := fun k => (L k).sides
  have noBoth : ∀ k z, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) → z ∈ IGBlueprint.Lib.N29_1.downSet (P k) → False :=
    fun k z a b => Set.disjoint_left.1 (sd k).2.2.1 a b
  have shift : ∀ (j k : ℤ) (z : ℂ),
      (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.upSet (P (j + k)) ↔
          z ∈ IGBlueprint.Lib.N29_1.upSet (P j)) ∧
        (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (j + k)) ↔
          z ∈ IGBlueprint.Lib.N29_1.downSet (P j)) := by
    intro j k z
    refine IGBlueprint.Lib.N29_1.sides_translate (L j) (L (j + k)) ?_ z
    have e : P (j + k) = (fun z => z + (k : ℂ) * (2 * Real.pi * Complex.I)) ∘ P j := by
      funext t
      simp only [hP, Function.comp, IGBlueprint.Lib.N77_4.extPath, lifted]
      push_cast
      ring
    rw [e, range_comp]
  -- a bound on the heights of the held path
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k t, |(P k t).im - 2 * Real.pi * k| ≤ M := by
    have c : ContinuousOn (IGBlueprint.Lib.N77_4.uc A) (Icc 0 1) := (HA.cross hm).cont
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    have b : ∀ u ∈ Icc (0 : ℝ) 1, |(IGBlueprint.Lib.N77_4.uc A u).im| ≤ M :=
      fun u hu => (Complex.abs_im_le_norm _).trans (hM u hu)
    refine ⟨M, fun k t => ?_⟩
    have key : ∃ u ∈ Icc (0 : ℝ) 1, (P k t).im = (IGBlueprint.Lib.N77_4.uc A u).im + 2 * Real.pi * k := by
      simp only [hP]
      rcases le_total t 0 with h0 | h0
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_left _ h0]; simp [lifted]⟩
      rcases le_total 1 t with h1 | h1
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_right _ h1]; simp [lifted]⟩
      exact ⟨t, ⟨h0, h1⟩, by
        rw [IGBlueprint.Lib.N77_4.extPath_mid _ ⟨h0, h1⟩]; simp [lifted]⟩
    obtain ⟨u, hu, e⟩ := key
    rw [e, add_sub_cancel_right]
    exact b u hu
  have high : ∀ (k : ℤ) (z : ℂ), 2 * Real.pi * k + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | z.im ≤ w.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).2
      have hw' : z.im ≤ (P k t).im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | z.im ≤ w.im} := (convex_halfSpace_im_ge z.im).isPreconnected
    refine eventually_atTop.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | z.im ≤ w.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | z.im ≤ w.im} from le_refl z.im)
  have low : ∀ (k : ℤ) (z : ℂ), z.im < 2 * Real.pi * k - M → z ∈ IGBlueprint.Lib.N29_1.downSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | w.im ≤ z.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).1
      have hw' : (P k t).im ≤ z.im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | w.im ≤ z.im} := (convex_halfSpace_im_le z.im).isPreconnected
    refine eventually_atBot.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | w.im ≤ z.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | w.im ≤ z.im} from le_refl z.im)
  set k0 : ℤ := if s then 0 else -1 with hk0
  have gapeq : I.gap A s = IGBlueprint.Lib.N29_1.upSet (P k0) ∩ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) := by
    have t0 : I.extendedLine A = (I.extendedLine A).translate 0 := by
      have : deck 0 = id := by funext w; simp [deck]
      show _ = ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage)
      rw [this]; rfl
    have up : ∀ k : ℤ, ((I.extendedLine A).translate k).above = IGBlueprint.Lib.N29_1.upSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have dn : ∀ k : ℤ, ((I.extendedLine A).translate k).below = IGBlueprint.Lib.N29_1.downSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have up0 : (I.extendedLine A).above = IGBlueprint.Lib.N29_1.upSet (P 0) := by rw [t0]; exact up 0
    have dn0 : (I.extendedLine A).below = IGBlueprint.Lib.N29_1.downSet (P 0) := by rw [t0]; exact dn 0
    unfold AnnularCut.gap
    cases s
    · simp only [hk0, Bool.false_eq_true, if_false]
      rw [up (-1), dn0]; rfl
    · simp only [hk0, if_true]
      rw [up0, dn 1]; rfl
  have inStrip : ∀ (Y : Curve) (ρ : ℝ), CrossPath I.modulus ρ Y →
      ∀ a ∈ Y.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus := by
    intro Y ρ h a ha
    have c := h.cl ha
    induction a using OnePoint.rec with
    | infty => exact absurd ha h.finite
    | coe v =>
      refine ⟨v, rfl, ?_⟩
      have : v ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact c
      have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rwa [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at this
  -- a point of the open strip which is on a lifted line is a point of the path, moved
  have onLine : ∀ (k : ℤ) (z : ℂ), z.re ∈ Ioo 0 I.modulus → z ∈ range (P k) →
      ∃ a ∈ A.trace, z = value a + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rintro k z hz ⟨t, rfl⟩
    have C := HA.cross hm
    have t01 : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨not_lt.1 fun h0 => ?_, not_lt.1 fun h1 => ?_⟩
      · rw [show P k t = lifted A k 0 + (t : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_left _ h0.le] at hz
        have : (lifted A k 0).re = 0 := by
          rw [lifted_re, C.zero]; simp
        rw [Complex.add_re, this, Complex.ofReal_re] at hz
        exact absurd hz.1 (by linarith)
      · rw [show P k t = lifted A k 1 + ((t - 1 : ℝ) : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_right _ h1.le] at hz
        have : (lifted A k 1).re = I.modulus := by
          rw [lifted_re]; exact C.one
        rw [Complex.add_re, this, Complex.ofReal_re] at hz
        exact absurd hz.2 (by linarith)
    refine ⟨A.run t, ⟨t, t01, rfl⟩, ?_⟩
    rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ t01]
    simp only [lifted, IGBlueprint.Lib.N77_4.uc]
    push_cast
    ring
  have inn : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1,
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.upSet (P k0)) ∧
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.downSet (P (k0 + 1))) := by
    intro B hB t ht
    obtain ⟨τ', HB'⟩ := (held B hB).2
    set Q : ℝ → ℂ := IGBlueprint.Lib.N77_4.extPath (lifted B 0) with hQ
    have QL := PL B τ' HB' 0
    have zr : IGBlueprint.Lib.N77_4.uc B t ∈ range Q := by
      refine ⟨t, ?_⟩
      rw [hQ, IGBlueprint.Lib.N77_4.extPath_mid _ ht]
      simp [lifted]
    have low' : ∀ (Y Z : Curve) (ρ ρ' : ℝ), CrossPath I.modulus ρ Y → CrossPath I.modulus ρ' Z → ∀ i j : ℤ,
        ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
        IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
          (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
      intro Y Z ρ ρ' hY hZ i j h
      have q := h.2.2.1
      change range ((I.extendedLine Y).translate i).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
      rw [pos, pos] at q
      exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
    have between : IGBlueprint.Lib.N29_5Fin.Below (P k0) Q ∧
        IGBlueprint.Lib.N29_5Fin.Below Q (P (k0 + 1)) := by
      rw [hk0]
      cases s
      · have o : I.ordered (B, A) := hB
        exact ⟨low' A B σ τ' HA HB' (-1) 0 (o.2.2 (-1)).2.1, low' B A τ' σ HB' HA 0 0 (o.2.2 0).1⟩
      · have o : I.ordered (A, B) := hB
        exact ⟨low' A B σ τ' HA HB' 0 0 (o.2.2 0).1, low' B A τ' σ HB' HA 0 1 (o.2.2 0).2.1⟩
    have cl := QL.subset_closure_sides zr
    exact ⟨closure_mono between.1.2 cl.1, closure_mono between.2.1 cl.2⟩
  refine
    { isOpen := ?_
      fund := ?_
      inside := inStrip A σ HA
      other := fun B hB b hb => ?_
      off := ?_
      cover := ?_
      bounded := ?_
      path := fun B hB => ?_
      lines := ?_
      apart := ?_ }
  · rw [gapeq]; exact (sd k0).1.inter (sd (k0 + 1)).2.1
  · intro z hz k hk
    rw [gapeq] at hz hk
    have no : ∀ (z : ℂ) (k : ℤ), 1 ≤ k → z ∈ IGBlueprint.Lib.N29_1.upSet (P k0) →
        z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) → False := by
      intro z k k1 u d
      have e : k0 + 1 = (k0 + 1 - k) + k := by ring
      rw [e] at d
      have d' := (shift (k0 + 1 - k) k z).2.1 d
      exact noBoth k0 z u ((mono (k0 + 1 - k) k0 (by omega)).1 d')
    rcases lt_trichotomy k 0 with h | h | h
    · refine (no (z + (k : ℂ) * (2 * Real.pi * Complex.I)) (-k) (by omega) hk.1 ?_).elim
      have : z + (k : ℂ) * (2 * Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = z := by
        push_cast; ring
      rw [this]; exact hz.2
    · exact h
    · exact (no z k (by omega) hz.1 hk.2).elim
  · obtain ⟨ρ, h⟩ := (held B hB).2
    exact inStrip B ρ h b hb
  · intro z hz hzr a ha k e
    rw [gapeq] at hz
    obtain ⟨t, ht, ea⟩ := ha
    have zr : z ∈ range (P k) := by
      refine ⟨t, ?_⟩
      rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ ht, e, ← ea]
      simp only [lifted, IGBlueprint.Lib.N77_4.uc]
      push_cast
      ring
    rcases le_or_gt k k0 with h | h
    · have c : z ∈ closure (IGBlueprint.Lib.N29_1.downSet (P k0)) :=
        closure_mono (mono k k0 h).1 ((L k).subset_closure_sides zr).2
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd k0).1 hz.1
      exact noBoth k0 w w1 w2
    · have c : z ∈ closure (IGBlueprint.Lib.N29_1.upSet (P (k0 + 1))) :=
        closure_mono (mono (k0 + 1) k (by omega)).2 ((L k).subset_closure_sides zr).1
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd (k0 + 1)).2.1 hz.2
      exact noBoth (k0 + 1) w w2 w1
  · intro z hz off
    have notOn : ∀ k, z ∉ range (P k) := by
      intro k h
      obtain ⟨a, ha, e⟩ := onLine k z hz h
      exact off a ha k e
    have pi0 : 0 < 2 * Real.pi := Real.two_pi_pos
    have ex : ∃ k : ℤ, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) := by
      obtain ⟨n, hn⟩ := exists_int_lt ((z.im - M) / (2 * Real.pi))
      refine ⟨n, high n z ?_⟩
      have := (lt_div_iff₀ pi0).1 hn
      linarith
    have bd : ∃ b : ℤ, ∀ k, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) → k ≤ b := by
      obtain ⟨n, hn⟩ := exists_int_gt ((z.im + M) / (2 * Real.pi))
      refine ⟨n, fun k hk => ?_⟩
      by_contra h
      have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P n) := by
        refine low n z ?_
        have := (div_lt_iff₀ pi0).1 hn
        linarith
      exact noBoth k z hk ((mono n k (by omega)).1 d)
    obtain ⟨k, hk, top⟩ := Int.exists_greatest_of_bdd bd ex
    have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P (k + 1)) := by
      have c : z ∈ IGBlueprint.Lib.N29_1.upSet (P (k + 1)) ∪ IGBlueprint.Lib.N29_1.downSet (P (k + 1)) := by
        rw [(sd (k + 1)).2.2.2.1]; exact notOn (k + 1)
      exact c.resolve_left fun u => by have := top _ u; omega
    refine ⟨k0 - k, ?_⟩
    rw [gapeq]
    have e1 : k0 = k + (k0 - k) := by ring
    have e2 : k0 + 1 = (k + 1) + (k0 - k) := by ring
    constructor
    · have := (shift k (k0 - k) z).1.2 hk
      rwa [← e1] at this
    · have := (shift (k + 1) (k0 - k) z).2.2 d
      rwa [← e2] at this
  · rw [gapeq]
    have box : IsCompact (Icc (0 : ℝ) I.modulus ×ℂ
        Icc (2 * Real.pi * k0 - M) (2 * Real.pi * (k0 + 1 : ℤ) + M)) := isCompact_Icc.reProdIm isCompact_Icc
    refine box.isBounded.subset ?_
    rintro z ⟨⟨u, d⟩, hz⟩
    have hz' : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨Ioo_subset_Icc_self hz', ?_, ?_⟩
    · refine not_lt.1 fun h => noBoth k0 z u (low k0 z h)
    · refine not_lt.1 fun h => noBoth (k0 + 1) z (high (k0 + 1) z h) d
  · obtain ⟨ρ, h⟩ := (held B hB).2
    exact ⟨h.simple, h.finite, h.first, ρ, h.cross hm⟩
  · have one : ∀ k, (P k 1).re = I.modulus := by
      intro k
      rw [show P k 1 = lifted A k 1 from
        IGBlueprint.Lib.N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one), lifted_re]
      exact (HA.cross hm).one
    have only : ∀ k t, (P k t).re = I.modulus → t = 1 := by
      intro k t h
      have C := HA.cross hm
      rcases lt_trichotomy t 1 with t1 | t1 | t1
      · exfalso
        rcases le_total t 0 with h0 | h0
        · rw [show P k t = lifted A k 0 + (t : ℂ) from
            IGBlueprint.Lib.N77_4.extPath_left _ h0] at h
          have : (lifted A k 0).re = 0 := by
            rw [lifted_re, C.zero]; simp
          rw [Complex.add_re, this, Complex.ofReal_re] at h
          linarith
        have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨h0, t1.le⟩
        rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ t01, lifted_re] at h
        have mem : A.run t ∈ pt '' {z : ℂ | z.re = I.modulus} := by
          rw [IGBlueprint.Lib.N77_4.run_eq_pt HA.finite t01]
          exact ⟨_, h, rfl⟩
        have : A.firstTime (pt '' {z : ℂ | z.re = I.modulus}) ≤ t :=
          csInf_le ⟨0, by
            rintro x (rfl | hx)
            · exact zero_le_one
            · exact hx.1.1⟩ (Or.inr ⟨t01, mem⟩)
        rw [HA.first] at this
        linarith
      · exact t1
      · exfalso
        rw [show P k t = lifted A k 1 + ((t - 1 : ℝ) : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_right _ t1.le] at h
        have : (lifted A k 1).re = I.modulus := by rw [lifted_re]; exact C.one
        rw [Complex.add_re, this, Complex.ofReal_re] at h
        linarith
    have es := fun k => edge_sides (L k) (one k) (only k) (c := 2 * Real.pi * k) (M := M) (high k) (low k)
    refine ⟨P k0, P (k0 + 1), L k0, L (k0 + 1), gapeq, ?_, (P k0 1).im, (P (k0 + 1) 1).im,
      fun y hy => ⟨(es k0 y hy).1, (es (k0 + 1) y hy).2⟩⟩
    exact inn
  · intro B hB t ht k hk
    rw [gapeq] at hk
    have c := inn B hB t ht
    set z := IGBlueprint.Lib.N77_4.uc B t
    rcases lt_trichotomy k 0 with h | h | h
    · have u : z ∈ IGBlueprint.Lib.N29_1.upSet (P (k0 - k)) :=
        (shift (k0 - k) k z).1.1 (by rw [show k0 - k + k = k0 by ring]; exact hk.1)
      have u' := (mono (k0 + 1) (k0 - k) (by omega)).2 u
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c.2 _ (sd (k0 + 1)).1 u'
      exact (noBoth (k0 + 1) w w1 w2).elim
    · exact h
    · have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1 - k)) :=
        (shift (k0 + 1 - k) k z).2.1 (by rw [show k0 + 1 - k + k = k0 + 1 by ring]; exact hk.2)
      have d' := (mono (k0 + 1 - k) k0 (by omega)).1 d
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c.1 _ (sd k0).2.1 d'
      exact (noBoth k0 w w2 w1).elim

/-- The inner arcs of the pieces lie on the left edge and the other parts on lifts of the held path, so neither piece
meets the open strip inside the gap. -/
theorem pieces_off (I : AnnularCut) (hs : I.separated) (A : Curve) (s : Bool) (G : GapFacts I A s)
    (hA : ∃ B, I.ordered (if s then (A, B) else (B, A))) :
    ∀ w ∈ I.gap A s, w.re ∈ Ioo 0 I.modulus →
      pt w ∉ (I.pieces A s).1.trace ∧ pt w ∉ (I.pieces A s).2.trace := by
  intro w wg ws
  have cont : ∀ (f : ℂ → ℂ) (hf : Continuous (OnePoint.map f)) (c : Curve),
      ContinuousOn (atInfinity f ∘ c.run) unitInterval := fun f hf c =>
    (hf.comp (IGBlueprint.Lib.N17_2Window.continuous_run c)).continuousOn
  have mul : Continuous (OnePoint.map fun z : ℂ => z * Complex.I) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have dk : ∀ k : ℤ, Continuous (OnePoint.map (deck k)) := fun k =>
    (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).onePointCongr.continuous
  have arc : ∀ a b : ℝ, ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) ∧
      pt w ∉ ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace := by
    intro a b
    have lc : Continuous fun t : ℝ => realPt (a + t * (b - a)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    refine ⟨?_, ?_⟩
    · show (Curve.ofFun _).finish = _
      rw [IGBlueprint.Lib.N27_5.finish_ofFun' (cont _ mul _)]
      have : (linePiece a b).run 1 = realPt (a + 1 * (b - a)) :=
        IGBlueprint.Lib.N27_5.finish_ofFun' lc.continuousOn
      show atInfinity _ ((linePiece a b).run 1) = _
      rw [this, one_mul, add_sub_cancel]
      rfl
    · rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity fun z => z * Complex.I) mul]
      unfold linePiece
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn]
      rintro ⟨-, ⟨t, -, rfl⟩, q⟩
      have q' : ((a + t * (b - a) : ℝ) : ℂ) * Complex.I = w := OnePoint.coe_injective q
      have := congrArg Complex.re q'
      simp at this
      exact ws.1.ne this
  have runmem : ∀ (c : Curve) (x : ℝ), c.run x ∈ c.trace := by
    intro c x
    by_cases h : x ∈ unitInterval
    · exact ⟨x, h, rfl⟩
    by_cases h0 : x < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [Curve.run, h, h0]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [Curve.run, h, h0]
  have part : ∀ (c : Curve) (a b : ℝ), (c.part a b).trace ⊆ c.trace := by
    intro c a b
    have pc : Continuous fun t : ℝ => c.run (a + (b - a) * t) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
    unfold Curve.part
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn]
    rintro - ⟨t, -, rfl⟩
    exact runmem c _
  have off0 : pt w ∉ A.trace := fun h => G.off w wg ws (pt w) h 0 (by simp <;> rfl)
  have off : ∀ k : ℤ, pt w ∉ (liftShift A k).trace := by
    intro k h
    unfold liftShift at h
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity (deck k)) (dk k)] at h
    obtain ⟨a, ha, q⟩ := h
    obtain ⟨v, rfl, -⟩ := G.inside a ha
    have q' : deck k v = w := OnePoint.coe_injective q
    exact G.off w wg ws _ ha k (by
      rw [← q']
      show deck k v = v + (k : ℂ) * (2 * Real.pi * Complex.I)
      simp [deck, fullTurn]
      ring)
  have joined : ∀ a b : ℝ, ∀ X : Curve, X.start = pt (b * Complex.I) → pt w ∉ X.trace →
      pt w ∉ (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).join X).trace := by
    intro a b X st hX h
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join ((arc a b).1.trans st.symm)] at h
    exact h.elim (arc a b).2 hX
  have st : ∀ k : ℤ, (liftShift A k).start = atInfinity (deck k) A.start := by
    intro k
    show (Curve.ofFun _).start = _
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun (cont _ (dk k) _)]
    rfl
  obtain ⟨B, hB⟩ := hA
  unfold AnnularCut.pieces
  cases s
  · have As : A.start = pt ((I.force : ℂ) * Complex.I) := (hB.1 true).2.1
    have force := hs
    have s1 : (liftShift A (-1)).start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [st, As]
      show ((deck (-1) ((I.force : ℂ) * Complex.I) : ℂ) : Sph) = _
      congr 1
      simp [deck]
      ring
    have closed : ∀ X : Curve, IsClosed {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ X.trace} := fun X =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)).isClosed.preimage
        (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const))
    have startMem : ∀ X : Curve, X.start ∈ X.trace := by
      exact fun X => runmem X 0
    have mem : ∀ (X : Curve) (y : ℝ), pt ((y : ℂ) * Complex.I) ∈ X.trace → ∀ d : ℝ,
        X.between (pt ((y : ℂ) * Complex.I)) X.finish =
          X.part (X.firstTime {pt ((y : ℂ) * Complex.I)}) d →
        (X.between (pt ((y : ℂ) * Complex.I)) X.finish).start = pt ((y : ℂ) * Complex.I) := by
      intro X y hy d e
      rw [e, IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec hy).2
    have u : pt (((I.nearestBase A .right : ℝ) : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace := by
      have e : I.nearestBase A .right = sSup (Icc (I.force - fullTurn) I.driver ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace}) := if_pos rfl
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sSup_mem ⟨I.force - fullTurn, ⟨le_rfl, ?_⟩, ?_⟩).2
      · linarith [force.2]
      · change pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace
        rw [← s1]; exact startMem _
    have v : pt (((I.nearestBase A .left : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
      have e : I.nearestBase A .left = sInf (Icc I.driver I.force ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ A.trace}) := if_neg (by decide)
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sInf_mem ⟨I.force, ⟨?_, le_rfl⟩, ?_⟩).2
      · linarith [force.1]
      · change pt ((I.force : ℂ) * Complex.I) ∈ A.trace
        rw [← As]; exact startMem _
    simp only [Bool.false_eq_true, if_false]
    refine ⟨joined _ _ _ (mem _ _ u _ rfl) fun h => off (-1) (part _ _ _ h),
      joined _ _ _ (mem _ _ v _ rfl) fun h => off0 (part _ _ _ h)⟩
  · have As : A.start = pt ((I.driver : ℂ) * Complex.I) := (hB.1 false).2.1
    simp only [if_true]
    refine ⟨joined _ _ _ As off0, joined _ _ _ ?_ (off 1)⟩
    rw [st, As]
    show ((deck 1 ((I.driver : ℂ) * Complex.I) : ℂ) : Sph) = _
    congr 1
    simp [deck]
    ring


end IGBlueprint.Lib.N78_MxpB
