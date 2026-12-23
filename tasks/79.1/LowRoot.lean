import LemmaOBoth

/-! # Node 79.1: `LemmaO` and `PocketSample` with both arcs of the old edge (igx-s4)

`LemmaO` and `PocketTransfer` of `PocketRoot` treat the case where `J.force` reads at a point `i tp` with
`tp ∈ (force, driver+2π)`. Here is the other case, `tp ∈ (driver, force)`, where line 1 is at `i (tp-2π)`. Line 1 moved
up one turn is then the edge line of angle `r/χ` through `i tp`, above line 2, of angle `d/χ`. The half disc is at `tp`,
the root `x` is above `tp`, the pocket is right of the moved line 1, and line 2 is the usual sample in it (the first
conclusion of `n5_3`, with gap `r-d`).

Stated: `OneCutLow`, `PocketUsualLow`, `PocketTransferLow`. Proved: `lemmaOB_of`, `pocketSample_of2`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- The angle of line 1 moved up one turn. -/
def lowAngle (p : PairParameters) : ℝ := p.r / chi p.q

theorem chi_ne (p : PairParameters) (hp : p.good) : chi p.q ≠ 0 := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hs2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hp.1.1.le
  have : 0 < 2/Real.sqrt p.q - Real.sqrt p.q/2 := by
    rw [sub_pos, div_lt_div_iff₀ two_pos hs]
    nlinarith [hp.1.2]
  exact ne_of_gt this

theorem lowAngle_chi (p : PairParameters) (hp : p.good) : lowAngle p * chi p.q = p.r := by
  unfold lowAngle; rw [div_mul_cancel₀ _ (chi_ne p hp)]

theorem pathAngle_true_chi (p : PairParameters) (hp : p.good) : pathAngle p true * chi p.q = p.d := by
  unfold pathAngle; rw [if_pos rfl, div_mul_cancel₀ _ (chi_ne p hp)]

/-- `EdgeVersion` at any angle. -/
def EdgeVersionAt (p : PairParameters) (I : AnnularCut) (θ c ε y : ℝ) (F : Fld (halfDisc c ε) → Curve) : Prop :=
  Measurable F ∧ ∀ᵐ h ∂(I.edgeSteps p c ε).law, F (restrictField (halfDisc c ε) h) =
    ((I.edgeSteps p c ε).line p.q (-y) θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+c‖ < ε})ᶜ

/-- The edge line of angle `θ` from height `y` in the half disc at `c`; `edgeLine` at the two angles of the lines. -/
def edgeLineAt (p : PairParameters) (I : AnnularCut) (θ c ε y : ℝ) (h : Fld I.window) : Curve :=
  (Classical.epsilon (EdgeVersionAt p I θ c ε y) (I.edgeField p h c ε)).map (fun x => pt (-Complex.I*value x))

theorem lineOf_true_eq (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε x : ℚ) :
    lineOf p I h true (.inr (c,ε,(x:ℝ))) = edgeLineAt p I (pathAngle p true) c ε x h := rfl

/-- `E` runs along `f` around the time `t`. -/
def Along (E : Curve) (f : ℝ → Sph) (t : ℝ) : Prop :=
  E.Simple ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) ∧
    StrictMonoOn σ (Icc a b) ∧ MapsTo σ (Icc a b) (Icc 0 1) ∧ ∀ u ∈ Icc a b, E.run (σ u) = f u

/-- **Stated lemma** (`OneCut` on the lower arc; contacts from above; line 1 is taken one turn up). -/
def OneCutLow (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, p.r < 2*lam p.q → ∀ tp ∈ Ioo I.driver I.force,
    (∀ A : Curve, I.lineBefore p h false A → ∀ t ∈ Ioo (0:ℝ) 1,
      A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) → ContactsAbove A t (tp - fullTurn) →
      ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo tp (tp+δ0) ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          Along (edgeLineAt p I (lowAngle p) c ε x h) (fun u => atInfinity (deck 1) (A.run u)) t) ∧
    (∀ B : Curve, I.lineBefore p h true B → ∀ T₀ ∈ Ioo (0:ℝ) 1, B.run T₀ = pt ((tp:ℂ)*Complex.I) →
      ContactsAbove B T₀ tp →
      ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo tp (tp+δ0) ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          Along (lineOf p I h true (.inr (c,ε,(x:ℝ)))) B.run T₀)

/-- The word of the edge line of angle `r/χ` from the rational root `x`. -/
def yword (p : PairParameters) (I : AnnularCut) (c ε x : ℚ) : Word :=
  (I.edgeSteps p c ε).word p.q (-(x:ℝ)) (lowAngle p)

/-- The half-plane field read at the root `x`, at the angle of the moved line 1. -/
def yfield (p : PairParameters) (x : ℚ) (g : HField) : HField :=
  pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => lowAngle p * chi p.q) g

/-- A rational edge datum of the lower arc with root `x`, both edge words legal. -/
def XDatumLow (p : PairParameters) (I : AnnularCut) (c ε x : ℚ) : Prop :=
  EdgeOk p I true (c,ε,(x:ℝ)) ∧ (xword p I c ε x true).legal ∧ (yword p I c ε x).legal

/-- At every rational point right of the root there is a pocket of the line of `wL`, and in it the line of `wR` is a
usual sample. -/
def PocketAtLow (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  (graphPath k wL g).Simple ∧ (graphPath k wR (shift g (-d))).Simple ∧
  ∀ q : ℚ, 0 < (q:ℝ) → pt (q:ℂ) ∉ (graphPath k wL g).trace ∧
    ∃ P : Pocket, P.ofChord (graphPath k wL g) ∧ P.side = .right ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wR v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k (shift g (-d))) ∧
        P.branch (graphPath k wR (shift g (-d))) = a.path

/-- **Stated lemma** (half plane only; the first conclusion of `n5_3`). -/
def PocketUsualLow : Prop :=
  ∀ k d : ℝ, flowing k → 0 < d → ∀ wL wR : Word, wL.legal → wR.legal → DiffBy k d wL wR →
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) →
    ∀ᵐ g ∂wL.field k, PocketAtLow U k d wL wR g

/-- What `LemmaO` says about the datum `(c,ε,x)` at the point `i tp` of the lower arc: the moved line 1 passes once
through it and leaves it downwards along an excursion off the edge; line 2 passes once through it. -/
def AtPointLow (p : PairParameters) (I J : AnnularCut) (h : Fld I.window) (Φc : ℂ → ℂ) (A B C : Curve) (c ε x : ℚ)
    (tp : ℝ) : Prop :=
  XDatumLow p I c ε x ∧ Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧ tp < (x:ℝ) ∧ |tp - c| < ε ∧
  (∃ s1 ∈ Icc (0:ℝ) 1, (edgeLineAt p I (lowAngle p) c ε x h).run s1 = pt ((tp:ℂ)*Complex.I) ∧
    ∀ t ∈ Icc (0:ℝ) 1, (edgeLineAt p I (lowAngle p) c ε x h).run t = pt ((tp:ℂ)*Complex.I) → t = s1) ∧
  (∃ q0 < tp, ∀ y ∈ Ico q0 tp, pt ((y:ℂ)*Complex.I) ∉ (edgeLineAt p I (lowAngle p) c ε x h).trace) ∧
  (∃ t ∈ Ioo (0:ℝ) 1, A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) ∧
    Along (edgeLineAt p I (lowAngle p) c ε x h) (fun u => atInfinity (deck 1) (A.run u)) t) ∧
  ∃ s2 ∈ Ico (0:ℝ) 1, (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run s2 = pt ((tp:ℂ)*Complex.I) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run t = pt ((tp:ℂ)*Complex.I) → t = s2) ∧
    ∀ T₀ ∈ Ico (0:ℝ) 1, B.part T₀ 1 = C.map (fun q => pt (Φc (value q))) → ∀ δ > (0:ℝ),
      ∃ δ1 ∈ Ioc (0:ℝ) δ, ∃ δ2 ∈ Ioc (0:ℝ) δ,
        B.run '' Icc T₀ (T₀+δ1) = (lineOf p I h true (.inr (c,ε,(x:ℝ)))).run '' Icc s2 (s2+δ2)

/-- **`LemmaO` with both cases.** -/
def LemmaOB (p : PairParameters) : Prop :=
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (Φc ((J.force:ℂ)*Complex.I)).im ∈ Ioo I.driver (I.driver+fullTurn) →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C →
      ∃ (c ε x : ℚ) (tp : ℝ), AtPoint p I J h Φc A B C c ε x tp ∨ AtPointLow p I J h Φc A B C c ε x tp

/-- The germ of line 2 at `T₀` is a germ of the edge line. -/
theorem germ_of_clock {B E : Curve} {a b T₀ : ℝ} (haT : a < T₀) (hTb : T₀ < b) {τ : ℝ → ℝ}
    (hτc : ContinuousOn τ (Icc a b)) (hτm : StrictMonoOn τ (Icc a b)) (hτ : ∀ t ∈ Icc a b, E.run (τ t) = B.run t)
    (δ : ℝ) (hδ : 0 < δ) : ∃ δ1 ∈ Ioc (0:ℝ) δ, ∃ δ2 ∈ Ioc (0:ℝ) δ,
      B.run '' Icc T₀ (T₀+δ1) = E.run '' Icc (τ T₀) (τ T₀+δ2) := by
  have hTab : T₀ ∈ Icc a b := ⟨haT.le, hTb.le⟩
  have hca : ContinuousWithinAt τ (Icc a b) T₀ := hτc T₀ hTab
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.1 hca δ hδ
  set d := min (min δ (ρ/2)) (b - T₀) with hd
  have hd0 : 0 < d := lt_min (lt_min hδ (by linarith)) (by linarith)
  have hdb : d ≤ b - T₀ := min_le_right _ _
  have hTd : T₀ + d ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hlt : τ T₀ < τ (T₀+d) := hτm hTab hTd (by linarith)
  have hsmall : τ (T₀+d) - τ T₀ < δ := by
    have h3 : d ≤ ρ/2 := (min_le_left _ _).trans (min_le_right _ _)
    have := hρ' hTd (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; linarith)
    rw [Real.dist_eq, abs_lt] at this
    exact this.2
  refine ⟨d, ⟨hd0, (min_le_left _ _).trans (min_le_left _ _)⟩, τ (T₀+d) - τ T₀, ⟨by linarith, hsmall.le⟩, ?_⟩
  rw [add_sub_cancel]
  have hI' : Icc T₀ (T₀+d) ⊆ Icc a b := Icc_subset_Icc haT.le hTd.2
  have himg : τ '' Icc T₀ (T₀+d) = Icc (τ T₀) (τ (T₀+d)) := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hτm.monotoneOn hTab (hI' hu) hu.1, hτm.monotoneOn (hI' hu) hTd hu.2⟩
    · exact intermediate_value_Icc (by linarith) (hτc.mono hI')
  rw [← himg, image_image]
  exact image_congr fun u hu => (hτ u (hI' hu)).symm

/-- An edge word from a root whose window lies on the lower arc is legal. -/
theorem word_legal_low (p : PairParameters) (hp : p.good) (hr2 : p.r < 2*lam p.q) (I : AnnularCut) (hm : I.marked)
    (c ε x : ℚ) (hε : (0:ℚ) < ε) (h1 : I.driver < (c:ℝ)-2*ε) (h2 : (c:ℝ)+2*ε < I.force) (θ : ℝ)
    (hθ0 : 0 < θ * chi p.q) (hθr : θ * chi p.q ≤ p.r) :
    ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) θ).legal := by
  have hk : 0 < p.q := hp.1.1
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hfd := hm.2.2.2.2.2.2.1
  have hl : 0 < lam p.q := by
    change 0 < InteractingSLE.sleLambda p.q
    unfold InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  obtain ⟨hb, hval⟩ := edgeSteps_spec p I c hε'
  set b := I.edgeSteps p c ε with hbdef
  have hv : ∀ z, z ∉ b.changes → b.value z = -lam p.q := by
    intro z hz
    rw [hval z hz]
    set y := max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-z)) with hy
    have y1 : I.driver < y := lt_of_lt_of_le h1 (le_max_left _ _)
    have y2 : y < I.force := lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) h2
    unfold leftHeight fullTurn
    simp only [fullTurn, mem_Icc] at hfd
    dsimp only
    have hπ := Real.pi_pos
    have n0 : ⌊(y - I.driver)/(2*π)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith [hfd.2])⟩
    rw [n0]
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, if_pos y2]
    ring
  refine ⟨IGBlueprint.Lib.N5_2.word_ordered b p.q (-(x:ℝ)) θ, fun side r hr => ?_⟩
  change -2 < (b.word p.q (-(x:ℝ)) θ).cum side r
  cases side
  · have h := IGBlueprint.Lib.N5_2Fin.cum_left_lim hk hb (-(x:ℝ)) θ hr
    have hL : IGBlueprint.Lib.N5_2Fin.limL b.value (-r + -(x:ℝ)) = -lam p.q := by
      obtain ⟨z, h3, -⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limL hb (-r + -(x:ℝ))).and self_mem_nhdsWithin).exists
      rw [← h3.2]
      exact hv z h3.1
    rw [hL] at h
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-(x:ℝ)) θ).cum .left r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le (show (0:ℝ) ≤ -2 - (b.word p.q (-(x:ℝ)) θ).cum .left r by linarith)]
    linarith
  · have h := IGBlueprint.Lib.N5_2Fin.cum_right_lim hk hb (-(x:ℝ)) θ hr
    have hR : IGBlueprint.Lib.N5_2Fin.limR b.value (r + -(x:ℝ)) = -lam p.q := by
      obtain ⟨z, h3, -⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limR hb (r + -(x:ℝ))).and self_mem_nhdsWithin).exists
      rw [← h3.2]
      exact hv z h3.1
    rw [hR] at h
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-(x:ℝ)) θ).cum .right r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le (show (0:ℝ) ≤ -2 - (b.word p.q (-(x:ℝ)) θ).cum .right r by linarith)]
    linarith

/-- The datum of the lower case from the two one-cut statements and the geometry. -/
theorem atPointLow_of (p : PairParameters) (hp : p.good) (hr2 : p.r < 2*lam p.q) (I J : AnnularCut) (hmk : I.marked)
    (h : Fld I.window) (Φc : ℂ → ℂ) (A B C : Curve) (hAs : A.Simple) (hBs : B.Simple) (t T₀ tp : ℝ)
    (hΦ : Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) (G : GeomLow I B C A Φc t T₀ tp)
    (o1 : ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo tp (tp+δ0) ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          Along (edgeLineAt p I (lowAngle p) c ε x h) (fun u => atInfinity (deck 1) (A.run u)) t)
    (o2 : ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo tp (tp+δ0) ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          Along (lineOf p I h true (.inr (c,ε,(x:ℝ)))) B.run T₀) :
    ∃ c ε x : ℚ, AtPointLow p I J h Φc A B C c ε x tp := by
  obtain ⟨htp, ht, hAt, -, hT₀, hBt, -, huniq, q0, hq0, η, hη, haway⟩ := G
  obtain ⟨η1, hη1, o1⟩ := o1
  obtain ⟨η2, hη2, o2⟩ := o2
  have hmod : 0 < I.modulus := hmk.2.2.2.1
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0:ℝ) < min (min η1 η2)
      (min (min ((tp - I.driver)/4) ((I.force - tp)/4)) (min π I.modulus/2)) from
    lt_min (lt_min hη1 hη2) (lt_min (lt_min (by linarith [htp.1]) (by linarith [htp.2]))
      (by have := lt_min Real.pi_pos hmod; linarith)))
  simp only [lt_min_iff] at hε
  obtain ⟨⟨hεa, hεb⟩, ⟨hεc, hεd⟩, hεe⟩ := hε
  have hε0' : (0:ℚ) < ε := by exact_mod_cast hε0
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show tp - (ε:ℝ) < tp + ε by linarith)
  have hcε : |tp - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨X1, hX1, ⟨δ1, hδ1, d1⟩, m1⟩ := o1 c ε hε0' hεa hcε
  obtain ⟨X2, hX2, ⟨δ2, hδ2, d2⟩, m2⟩ := o2 c ε hε0' hεb hcε
  set O := Ioo tp (min (min (tp+δ1) (tp+δ2)) ((c:ℝ)+ε)) with hO
  have hOne : O.Nonempty := nonempty_Ioo.2 (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  have hO1 : O ⊆ Ioo tp (tp+δ1) := Ioo_subset_Ioo_right ((min_le_left _ _).trans (min_le_left _ _))
  have hO2 : O ⊆ Ioo tp (tp+δ2) := Ioo_subset_Ioo_right ((min_le_left _ _).trans (min_le_right _ _))
  have hne1 : (O ∩ X1).Nonempty := by
    obtain ⟨y, hy⟩ := hOne
    exact mem_closure_iff.1 (d1 (hO1 hy)) O isOpen_Ioo hy
  have hne2 : (O ∩ X1 ∩ X2).Nonempty := by
    obtain ⟨y, hy⟩ := hne1
    exact mem_closure_iff.1 (d2 (hO2 hy.1)) _ (isOpen_Ioo.inter hX1) hy
  obtain ⟨x, ⟨hxO, hx1⟩, hx2⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_Ioo.inter hX1).inter hX2) hne2
  have hxtp : tp < (x:ℝ) := hxO.1
  have hxc : (x:ℝ) < c+ε := lt_of_lt_of_le hxO.2 (min_le_right _ _)
  have hxcε : |(x:ℝ) - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  have w1 : (xword p I c ε x true).legal :=
    word_legal_low p hp hr2 I hmk c ε x hε0' (by linarith) (by linarith) _
      (by rw [pathAngle_true_chi p hp]; exact hp.2.1) (by rw [pathAngle_true_chi p hp]; exact hp.2.2.le)
  have w2 : (yword p I c ε x).legal :=
    word_legal_low p hp hr2 I hmk c ε x hε0' (by linarith) (by linarith) _
      (by rw [lowAngle_chi p hp]; exact hp.2.1.trans hp.2.2) (by rw [lowAngle_chi p hp])
  have hE : EdgeOk p I true (c,ε,(x:ℝ)) := ⟨hε0', by linarith, hxcε, Or.inr ⟨x, rfl⟩,
    IGBlueprint.Lib.N5_2.ready_of_legal w1⟩
  obtain ⟨hS1, a, b, ha, hat, htb, hb, σ, hσc, hσm, hσI, hσ⟩ := m1 x hx1
  obtain ⟨hS2, a', b', ha', haT, hTb, hb', τ, hτc, hτm, hτI, hτ⟩ := m2 x hx2
  set E1 := edgeLineAt p I (lowAngle p) c ε x h with hE1
  set E2 := lineOf p I h true (.inr (c,ε,(x:ℝ))) with hE2
  have htab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hTab : T₀ ∈ Icc a' b' := ⟨haT.le, hTb.le⟩
  have up : ∀ y : ℝ, atInfinity (deck 1) (pt (((y - fullTurn : ℝ):ℂ)*Complex.I)) = pt ((y:ℂ)*Complex.I) := by
    intro y
    show pt (deck 1 (((y - fullTurn : ℝ):ℂ)*Complex.I)) = _
    congr 1; unfold deck; push_cast; ring
  have inj : Function.Injective (atInfinity (deck 1)) :=
    Option.map_injective fun a b h => by
      unfold deck at h; exact add_right_cancel h
  have hs1 : E1.run (σ t) = pt ((tp:ℂ)*Complex.I) := (hσ t htab).trans (by show atInfinity (deck 1) (A.run t) = _; rw [hAt, up])
  have hs2 : E2.run (τ T₀) = pt ((tp:ℂ)*Complex.I) := by rw [hτ T₀ hTab, hBt]
  refine ⟨c, ε, x, ⟨hE, w1, w2⟩, hΦ, hxtp, hcε,
    ⟨σ t, hσI htab, hs1, fun t' ht' e => hS1 ht' (hσI htab) (e.trans hs1.symm)⟩, ?_,
    ⟨t, ht, hAt, hS1, a, b, ha, hat, htb, hb, σ, hσc, hσm, hσI, hσ⟩, τ T₀, ?_, hs2,
    fun t' ht' e => hS2 ht' (hτI hTab) (e.trans hs2.symm), ?_⟩
  · set α := max a (t - η/2) with hα
    set β := min b (t + η/2) with hβ
    have hαt : α < t := max_lt hat (by linarith)
    have htβ : t < β := lt_min htb (by linarith)
    have hαab : α ∈ Icc a b := ⟨le_max_left _ _, hαt.le.trans htb.le⟩
    have hβab : β ∈ Icc a b := ⟨hat.le.trans htβ.le, min_le_left _ _⟩
    have hIab : Icc α β ⊆ Icc a b := Icc_subset_Icc hαab.1 hβab.2
    have h1' : σ α < σ t := hσm hαab htab hαt
    have h2' : σ t < σ β := hσm htab hβab htβ
    set Kc := E1.run '' (unitInterval \ Ioo (σ α) (σ β)) with hKc
    have hKcl : IsClosed Kc :=
      ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run E1)).isClosed
    have hpK : pt ((tp:ℂ)*Complex.I) ∉ Kc := by
      rintro ⟨u, hu, e⟩
      have := hS1 hu.1 (hσI htab) (e.trans hs1.symm)
      exact hu.2 (this ▸ ⟨h1', h2'⟩)
    have hcont : Continuous (fun y : ℝ => pt ((y:ℂ)*Complex.I)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKcl.isOpen_compl.preimage hcont) tp hpK
    refine ⟨max q0 (tp - δ/2), max_lt hq0 (by linarith), fun y hy hmem => ?_⟩
    have hyK : pt ((y:ℂ)*Complex.I) ∉ Kc := by
      apply hball
      have h3 := (le_max_right _ _).trans hy.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.2]
    obtain ⟨u, hu, e⟩ := hmem
    have huI : u ∈ Ioo (σ α) (σ β) := by
      by_contra hn
      exact hyK ⟨u, ⟨hu, hn⟩, e⟩
    obtain ⟨t', ht', e'⟩ := intermediate_value_Icc (hαt.trans htβ).le (hσc.mono hIab) (Ioo_subset_Icc_self huI)
    have htη : t' ∈ Ioo (t-η) (t+η) := by
      have h3 : t - η/2 ≤ α := le_max_right _ _
      have h4 : β ≤ t + η/2 := min_le_right _ _
      constructor <;> linarith [ht'.1, ht'.2]
    apply haway t' htη y ⟨(le_max_left _ _).trans hy.1, hy.2⟩
    apply inj
    rw [up]
    exact (hσ t' (hIab ht')).symm.trans ((congrArg E1.run e').trans e)
  · refine ⟨(hτI hTab).1, ?_⟩
    have hbab : b' ∈ Icc a' b' := right_mem_Icc.2 (haT.trans hTb).le
    exact (hτm hTab hbab hTb).trans_le (hτI hbab).2
  · intro T' hT' hpart δ hδ
    rw [huniq T' hT' hpart]
    exact germ_of_clock haT hTb hτc hτm hτ δ hδ

/-- The datum of the upper case from the two one-cut statements and the geometry. -/
theorem atPoint_of (p : PairParameters) (hp : p.good) (hr2 : p.r < 2*lam p.q) (I J : AnnularCut) (hmk : I.marked)
    (h : Fld I.window) (Φc : ℂ → ℂ) (A B C : Curve) (hAs : A.Simple) (hBs : B.Simple) (t T₀ tp : ℝ)
    (hΦ : Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) (G : GeomUp I B C A Φc t T₀ tp)
    (o1 : ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo (tp-δ0) tp ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          (lineOf p I h false (.inr (c,ε,(x:ℝ)))).Simple ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
            (A.part a b).subarc (lineOf p I h false (.inr (c,ε,(x:ℝ)))))
    (o2 : ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo (tp-δ0) tp ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          (lineOf p I h true (.inr (c,ε,(x:ℝ)))).Simple ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < T₀ ∧ T₀ < b ∧ b ≤ 1 ∧
            (B.part a b).subarc (lineOf p I h true (.inr (c,ε,(x:ℝ)))))
    : ∃ c ε x : ℚ, AtPoint p I J h Φc A B C c ε x tp := by
  obtain ⟨htp, ht, hAt, -, hT₀, hBt, -, huniq, q0, hq0, η, hη, haway⟩ := G
  obtain ⟨η1, hη1, o1⟩ := o1
  obtain ⟨η2, hη2, o2⟩ := o2
  have hmod : 0 < I.modulus := hmk.2.2.2.1
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0:ℝ) < min (min η1 η2)
      (min (min ((tp - I.force)/4) ((I.driver+fullTurn - tp)/4)) (min π I.modulus/2)) from
    lt_min (lt_min hη1 hη2) (lt_min (lt_min (by linarith [htp.1]) (by linarith [htp.2]))
      (by have := lt_min Real.pi_pos hmod; linarith)))
  simp only [lt_min_iff] at hε
  obtain ⟨⟨hεa, hεb⟩, ⟨hεc, hεd⟩, hεe⟩ := hε
  have hε0' : (0:ℚ) < ε := by exact_mod_cast hε0
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show tp - (ε:ℝ) < tp + ε by linarith)
  have hcε : |tp - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨X1, hX1, ⟨δ1, hδ1, d1⟩, m1⟩ := o1 c ε hε0' hεa hcε
  obtain ⟨X2, hX2, ⟨δ2, hδ2, d2⟩, m2⟩ := o2 c ε hε0' hεb hcε
  set O := Ioo (max (max (tp-δ1) (tp-δ2)) ((c:ℝ)-ε)) tp with hO
  have hOne : O.Nonempty := nonempty_Ioo.2 (max_lt (max_lt (by linarith) (by linarith)) (by linarith))
  have hO1 : O ⊆ Ioo (tp-δ1) tp := Ioo_subset_Ioo_left ((le_max_left _ _).trans (le_max_left _ _))
  have hO2 : O ⊆ Ioo (tp-δ2) tp := Ioo_subset_Ioo_left ((le_max_right _ _).trans (le_max_left _ _))
  have hne1 : (O ∩ X1).Nonempty := by
    obtain ⟨y, hy⟩ := hOne
    exact mem_closure_iff.1 (d1 (hO1 hy)) O isOpen_Ioo hy
  have hne2 : (O ∩ X1 ∩ X2).Nonempty := by
    obtain ⟨y, hy⟩ := hne1
    exact mem_closure_iff.1 (d2 (hO2 hy.1)) _ (isOpen_Ioo.inter hX1) hy
  obtain ⟨x, ⟨hxO, hx1⟩, hx2⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_Ioo.inter hX1).inter hX2) hne2
  have hxtp : (x:ℝ) < tp := hxO.2
  have hxc : (c:ℝ)-ε < x := lt_of_le_of_lt (le_max_right _ _) hxO.1
  have hxcε : |(x:ℝ) - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  have hw : ∀ s', (xword p I c ε x s').legal := fun s' =>
    xword_legal p hp hr2 I hmk c ε x hε0' (by linarith) (by linarith) s'
  have hE : ∀ s', EdgeOk p I s' (c,ε,(x:ℝ)) := fun s' =>
    ⟨hε0', by linarith, hxcε, Or.inr ⟨x, rfl⟩, IGBlueprint.Lib.N5_2.ready_of_legal (hw s')⟩
  obtain ⟨hS1, a, b, ha, hat, htb, hb, hsub⟩ := m1 x hx1
  obtain ⟨hS2, a', b', ha', haT, hTb, hb', hsub'⟩ := m2 x hx2
  set E1 := lineOf p I h false (.inr (c,ε,(x:ℝ))) with hE1
  set E2 := lineOf p I h true (.inr (c,ε,(x:ℝ))) with hE2
  obtain ⟨σ, hσc, hσm, hσI, hσ⟩ := clock_of_subarc hAs hS1 ha (hat.trans htb) hb hsub
  obtain ⟨τ, hτc, hτm, hτI, hτ⟩ := clock_of_subarc hBs hS2 ha' (haT.trans hTb) hb' hsub'
  have htab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hTab : T₀ ∈ Icc a' b' := ⟨haT.le, hTb.le⟩
  have hs1 : E1.run (σ t) = pt ((tp:ℂ)*Complex.I) := by rw [hσ t htab, hAt]
  have hs2 : E2.run (τ T₀) = pt ((tp:ℂ)*Complex.I) := by rw [hτ T₀ hTab, hBt]
  refine ⟨c, ε, x, ⟨hE false, hE true, hw false, hw true⟩, hΦ, hxtp, hcε,
    ⟨σ t, hσI htab, hs1, fun t' ht' e => hS1 ht' (hσI htab) (e.trans hs1.symm)⟩, ?_,
    ⟨t, ht, hAt, hS1, a, b, ha, hat, htb, hb, hsub⟩, τ T₀, ?_, hs2,
    fun t' ht' e => hS2 ht' (hτI hTab) (e.trans hs2.symm), ?_⟩
  · set α := max a (t - η/2) with hα
    set β := min b (t + η/2) with hβ
    have hαt : α < t := max_lt hat (by linarith)
    have htβ : t < β := lt_min htb (by linarith)
    have hαab : α ∈ Icc a b := ⟨le_max_left _ _, hαt.le.trans htb.le⟩
    have hβab : β ∈ Icc a b := ⟨hat.le.trans htβ.le, min_le_left _ _⟩
    have hIab : Icc α β ⊆ Icc a b := Icc_subset_Icc hαab.1 hβab.2
    have h1' : σ α < σ t := hσm hαab htab hαt
    have h2' : σ t < σ β := hσm htab hβab htβ
    set Kc := E1.run '' (unitInterval \ Ioo (σ α) (σ β)) with hKc
    have hKcl : IsClosed Kc :=
      ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run E1)).isClosed
    have hpK : pt ((tp:ℂ)*Complex.I) ∉ Kc := by
      rintro ⟨u, hu, e⟩
      have := hS1 hu.1 (hσI htab) (e.trans hs1.symm)
      exact hu.2 (this ▸ ⟨h1', h2'⟩)
    have hcont : Continuous (fun y : ℝ => pt ((y:ℂ)*Complex.I)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKcl.isOpen_compl.preimage hcont) tp hpK
    refine ⟨min q0 (tp + δ/2), lt_min hq0 (by linarith), fun y hy hmem => ?_⟩
    have hyK : pt ((y:ℂ)*Complex.I) ∉ Kc := by
      apply hball
      have h3 := hy.2.trans (min_le_right _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1]
    obtain ⟨u, hu, e⟩ := hmem
    have huI : u ∈ Ioo (σ α) (σ β) := by
      by_contra hn
      exact hyK ⟨u, ⟨hu, hn⟩, e⟩
    obtain ⟨t', ht', e'⟩ := intermediate_value_Icc (hαt.trans htβ).le (hσc.mono hIab) (Ioo_subset_Icc_self huI)
    have htη : t' ∈ Ioo (t-η) (t+η) := by
      have h3 : t - η/2 ≤ α := le_max_right _ _
      have h4 : β ≤ t + η/2 := min_le_right _ _
      constructor <;> linarith [ht'.1, ht'.2]
    apply haway t' htη y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    rw [← hσ t' (hIab ht'), e', e]
  · refine ⟨(hτI hTab).1, ?_⟩
    have hbab : b' ∈ Icc a' b' := right_mem_Icc.2 (haT.trans hTb).le
    exact (hτm hTab hbab hTb).trans_le (hτI hbab).2
  · intro T' hT' hpart δ hδ
    rw [huniq T' hT' hpart]
    have hca : ContinuousWithinAt τ (Icc a' b') T₀ := hτc T₀ hTab
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.1 hca δ hδ
    set d := min (min δ (ρ/2)) (b' - T₀) with hd
    have hd0 : 0 < d := lt_min (lt_min hδ (by linarith)) (by linarith)
    have hdb : d ≤ b' - T₀ := min_le_right _ _
    have hTd : T₀ + d ∈ Icc a' b' := ⟨by linarith, by linarith⟩
    have hlt : τ T₀ < τ (T₀+d) := hτm hTab hTd (by linarith)
    have hsmall : τ (T₀+d) - τ T₀ < δ := by
      have h3 : d ≤ ρ/2 := (min_le_left _ _).trans (min_le_right _ _)
      have := hρ' hTd (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; linarith)
      rw [Real.dist_eq, abs_lt] at this
      exact this.2
    refine ⟨d, ⟨hd0, (min_le_left _ _).trans (min_le_left _ _)⟩, τ (T₀+d) - τ T₀,
      ⟨by linarith, hsmall.le⟩, ?_⟩
    rw [add_sub_cancel]
    have hI' : Icc T₀ (T₀+d) ⊆ Icc a' b' := Icc_subset_Icc haT.le hTd.2
    have himg : τ '' Icc T₀ (T₀+d) = Icc (τ T₀) (τ (T₀+d)) := by
      apply Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨hτm.monotoneOn hTab (hI' hu) hu.1, hτm.monotoneOn (hI' hu) hTd hu.2⟩
      · exact intermediate_value_Icc (by linarith) (hτc.mono hI')
    rw [← himg, image_image]
    exact image_congr fun u hu => (hτ u (hI' hu)).symm


theorem lemmaOB_of (p : PairParameters) (hp : p.good) (h1 : OneCut p) (h3 : OneCutLow p) (h2 : ContactGeomB p) :
    LemmaOB p := by
  intro I hI s hs K hK
  have e1 := ae_ae_of_given hK (h1 I hI)
  have e3 := ae_ae_of_given hK (h3 I hI)
  filter_upwards [h2 I hI s hs K hK, e1, e3] with J g2 g1 g3
  intro hm hs' hlaw hsep
  filter_upwards [g2 hm hs' hlaw hsep, g1, g3] with h k2 k1 k3
  intro A T hA hG Φ hR hL1 hL2 Φc hc hne hre hfirst hct B hB C hC
  obtain ⟨hr2, t, T₀, tp, hΦ, G | G⟩ := k2 A T hA hG Φ hR hL1 hL2 Φc hc hne hre hfirst hct B hB C hC
  · have G' := G
    obtain ⟨htp, ht, hAt, hcA, hT₀, hBt, hcB, -⟩ := G'
    obtain ⟨c, ε, x, hx⟩ := atPoint_of p hp hr2 I J hI.1 h Φc A B C hA.1 hB.1 t T₀ tp hΦ G
      (k1 hr2 false A hA t ht tp htp hAt hcA) (k1 hr2 true B hB T₀ hT₀ tp htp hBt hcB)
    exact ⟨c, ε, x, tp, Or.inl hx⟩
  · have G' := G
    obtain ⟨htp, ht, hAt, hcA, hT₀, hBt, hcB, -⟩ := G'
    obtain ⟨c, ε, x, hx⟩ := atPointLow_of p hp hr2 I J hI.1 h Φc A B C hA.1 hB.1 t T₀ tp hΦ G
      ((k3 hr2 tp htp).1 A hA t ht hAt hcA) ((k3 hr2 tp htp).2 B hB T₀ hT₀ hBt hcB)
    exact ⟨c, ε, x, tp, Or.inr hx⟩

/-- The edge lines from `x` of the lower case are the lines of the half-plane field `g`. -/
def XLinesLow (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε x : ℚ) (g : HField) : Prop :=
  edgeLineAt p I (lowAngle p) c ε x h =
      (((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) g).through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ).map
        (fun y => pt (-Complex.I*value y)) ∧
  lineOf p I h true (.inr (c,ε,(x:ℝ))) =
      (((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g).through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ).map
        (fun y => pt (-Complex.I*value y))

/-- **Stated lemma** (the change of coordinates in the lower case). -/
def PocketTransferLow (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 → FirstTurn I J Φc →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      ∀ c' ε' x : ℚ, ∀ tp : ℝ, AtPointLow p I J h Φc A B C c' ε' x tp →
        ∀ g : HField, restrictField (halfDisc c' ε') g = I.edgeField p h c' ε' → XLinesLow p I h c' ε' x g →
          PocketAtLow U p.q (p.r - p.d) (yword p I c' ε' x) (xword p I c' ε' x true) (yfield p x g) →
            LineSample p U J (restrictField J.window h) C c ε

/-- The two words of the lower case differ by `r-d`. -/
theorem yword_diff (p : PairParameters) (hp : p.good) (I : AnnularCut) (c ε x : ℚ) (hε : (0:ℚ) < ε) :
    DiffBy p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) := by
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb := (edgeSteps_spec p I c hε').1
  intro z hz
  rw [mem_union, not_or] at hz
  unfold yword xword at hz ⊢
  rw [IGBlueprint.Lib.N5_2Fin.word_heights hp.1.1 hb _ _ hz.1,
    IGBlueprint.Lib.N5_2Fin.word_heights hp.1.1 hb _ _ hz.2, lowAngle_chi p hp, pathAngle_true_chi p hp]
  ring

/-- The law of the half-plane field read at the root `x` with angle `θ`. -/
theorem afield_law (p : PairParameters) (hp : p.good) (I : AnnularCut) (c ε x : ℚ) (hε : (0:ℚ) < ε) (θ : ℝ) :
    AEMeasurable (fun g : HField => pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => θ * chi p.q) g)
        (I.edgeSteps p c ε).law ∧
      (I.edgeSteps p c ε).law.map (fun g => pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => θ * chi p.q) g)
        = ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) θ).field p.q := by
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  set b := I.edgeSteps p c ε with hbdef
  have hb : b.valid := (edgeSteps_spec p I c hε').1
  have hk : 0 < p.q := hp.1.1
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk hb (x := -(x:ℝ)) (θ := θ) hB
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = fun g => pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => θ * chi p.q) g :=
    funext fun g => N5_2.translate_eq_pullAdd (hT g)
  have hA : AEMeasurable h' b.law := measurable_snd.aemeasurable.comp_aemeasurable hP.1
  refine ⟨hh' ▸ hA, ?_⟩
  rw [← hh', ← N37_3.paired_snd hk (N5_2.word_ordered b p.q (-(x:ℝ)) θ), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
  rfl

/-- For almost every field of `I`, every rational datum of the lower case has a half-plane field with its pockets. -/
theorem ae_pocketAtLow (p : PairParameters) (hp : p.good) (h2 : PocketUsualLow) (I : AnnularCut) (hI : I.marked)
    (U : Set (Word × (Curve × HField))) (hUm : MeasurableSet U)
    (hFull : ∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, XDatumLow p I c ε x →
      ∃ g : HField, restrictField (halfDisc c ε) g = I.edgeField p h c ε ∧ XLinesLow p I h c ε x g ∧
        PocketAtLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g) := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
  by_cases hX : XDatumLow p I c ε x
  swap
  · exact Eventually.of_forall fun _ h => absurd h hX
  obtain ⟨ok1, l1, l0⟩ := hX
  obtain ⟨hε, hsmall, hx, -, -⟩ := id ok1
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb := edgeSteps_spec p I c hε'
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hxc : |(-(x:ℝ)) + c| < ε := by
    rw [show (-(x:ℝ)) + c = -((x:ℝ) - c) by ring, abs_neg]; exact hx
  have w : ∀ θ : ℝ, ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) θ).ready → ∃ F, EdgeVersionAt p I θ c ε x F := by
    intro θ hr
    obtain ⟨F, hF, hae⟩ := IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb.1 (-(x:ℝ)) θ c ε hr hxc
    exact ⟨F, hF, hae⟩
  have hF0 := Classical.epsilon_spec (w (lowAngle p) (IGBlueprint.Lib.N5_2.ready_of_legal l0))
  have hF1 := Classical.epsilon_spec (w (pathAngle p true) (IGBlueprint.Lib.N5_2.ready_of_legal l1))
  have hlaw := afield_law p hp I c ε x hε (lowAngle p)
  have hU := h2 p.q (p.r - p.d) hk (by linarith [hp.2.2]) _ _ l0 l1 (yword_diff p hp I c ε x hε) U hUm hFull
  unfold yword at hU
  rw [← hlaw.2] at hU
  have hg := ae_of_ae_map hlaw.1 hU
  have key : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      ∃ g' : HField, restrictField (halfDisc c ε) g' = restrictField (halfDisc c ε) g ∧
        (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) (restrictField (halfDisc c ε) g) =
          ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g').through
            (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
        PocketAtLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g') := by
    filter_upwards [hg, hF0.2, hF1.2] with g h1 e0 e1
    exact ⟨g, rfl, e0, e1, h1⟩
  have h2ε : 2*(ε:ℝ) ≤ min π I.modulus := hsmall.le
  have := edge_ae p I (edgeFacts_marked p I hI) (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2ε _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun y => ∃ g' : HField, restrictField (halfDisc c ε) g' = y ∧
      (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) y =
        ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
      (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) y =
        ((I.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g').through (IGBlueprint.Lib.N79_1Edge.halfD c ε)ᶜ) ∧
      PocketAtLow U p.q (p.r - p.d) (yword p I c ε x) (xword p I c ε x true) (yfield p x g')) key
  filter_upwards [this] with h hh _
  obtain ⟨g, hr, e0, e1, hP⟩ := hh
  refine ⟨g, hr, ⟨?_, ?_⟩, hP⟩
  · change (Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) (I.edgeField p h c ε)).map _ = _
    rw [e0]
  · rw [lineOf_true_eq]
    change (Classical.epsilon (EdgeVersionAt p I (pathAngle p true) c ε x) (I.edgeField p h c ε)).map _ = _
    rw [e1]

/-- `PocketSample` for an image of the force mark on the first turn. -/
def PocketSampleFirst (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 → FirstTurn I J Φc →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      LineSample p U J (restrictField J.window h) C c ε

/-- **Stated lemma** (only `r < q λ/2`): line 1 closed the force mark by touching itself, in the interior or at a point of
the edge reached on a later turn (intermediate cuts). -/
def SelfSampleB (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    ((Φc ((J.force:ℂ)*Complex.I)).re ≠ 0 ∨ ¬ FirstTurn I J Φc) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      LineSample p U J (restrictField J.window h) C c ε

/-- The two stated lemmas of `HitMoved` from their parts. -/
theorem selfSample_of (p : PairParameters) (h : SelfSampleB p) : SelfSample p := by
  intro U hUm hFull I good s hs K hKg
  filter_upwards [h U hUm hFull I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h f
  intro A T hA hG Φ hΦ hL1 hL2 Φc hC hre
  exact f A T hA hG Φ hΦ hL1 hL2 Φc hC (Or.inl hre)

theorem pocketSample_of_turns (p : PairParameters) (h1 : PocketSampleFirst p) (h2 : SelfSampleB p) :
    PocketSample p := by
  intro U hUm hFull I good s hs K hKg
  filter_upwards [h1 U hUm hFull I good s hs K hKg, h2 U hUm hFull I good s hs K hKg] with J e1 e2
  intro hm hs' hlaw hsep
  filter_upwards [e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep] with h f1 f2
  intro A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hlim B hB C hC' c ε hok
  by_cases hf : FirstTurn I J Φc
  · exact f1 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hf hlim B hB C hC' c ε hok
  · exact f2 A T hA hG Φ hΦ hL1 hL2 Φc hC (Or.inr hf) B hB C hC' c ε hok

/-- **`PocketSample`** from the stated lemmas, both cases. -/
theorem pocketSample_of2 (p : PairParameters) (hp : p.good) (h1 : LemmaOB p) (h2 : PocketUsual)
    (h3 : PocketTransfer p) (h4 : PocketUsualLow) (h5 : PocketTransferLow p) : PocketSampleFirst p := by
  intro U hUm hFull I good s hs K hKg
  have hfield := ae_ae_of_given hKg (ae_pocketAt p hp h2 I good.1 U hUm hFull)
  have hlow := ae_ae_of_given hKg (ae_pocketAtLow p hp h4 I good.1 U hUm hFull)
  filter_upwards [hfield, hlow, h1 I good s hs K hKg, h3 U hUm hFull I good s hs K hKg,
    h5 U hUm hFull I good s hs K hKg] with J e0 e2 e1 e3 e4
  intro hm hs' hlaw hsep
  filter_upwards [e0, e2, e1 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, e4 hm hs' hlaw hsep] with h f0 f2 f1 f3 f4
  intro A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hfirst hlim B hB C hC' c ε hok
  obtain ⟨c', ε', x, tp, hat | hat⟩ := f1 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hfirst hlim B hB C hC'
  · obtain ⟨g, hres, hlines, hpocket⟩ := f0 c' ε' x hat.1
    exact f3 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hfirst hlim B hB C hC' c ε hok c' ε' x tp hat g hres hlines hpocket
  · obtain ⟨g, hres, hlines, hpocket⟩ := f2 c' ε' x hat.1
    exact f4 A T hA hG Φ hΦ hL1 hL2 Φc hC hne hre hfirst hlim B hB C hC' c ε hok c' ε' x tp hat g hres hlines hpocket

#print axioms lemmaOB_of
#print axioms pocketSample_of2
#print axioms pocketSample_of_turns
#print axioms selfSample_of
end IGBlueprint.Root79Line2
