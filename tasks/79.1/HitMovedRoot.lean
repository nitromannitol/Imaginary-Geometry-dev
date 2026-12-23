import MeetWeak
import JEMeetHalf
import StartForceRoot
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N62_4ChartUniform

/-! # Node 79.1: `HitMoved`, the case in which line 1 moved the force mark: root over four stated lemmas (igx-s4)

`HitMoved` gives s3's `StartHit` and `StartHitStopped` (`StartForceRoot`).  The stopped tail `H` of line 2 and the edge
line `E` of `J` from its force mark are two usual samples of one opening word, whose fields differ by a conformal change
of coordinates near the common root; `half_start_extends` (igx-s3) then gives a common initial arc.

Stated lemmas: `EdgeSample` (E is a sample), `ArcTouch` and `PocketSample` (line 1 closed the mark on the old edge),
`SelfSample` (line 1 closed it by touching itself).  Route: ig-max, `ig-79.1-contact-with-line-1`.

Test at `r < q λ/2`: line 1 touches the old edge beyond the force mark (weight `r/λ-2 ∈ (-2, q/2-2)`) on a perfect set,
so the mark it cuts off is a limit of earlier contacts. In the same range it can touch its own translate by `2πi`
(angle gap `r/χ` below the critical one), so `SelfSample` is not empty there. For `r ≥ q λ/2` neither contact occurs
and the hypotheses of `ArcTouch`, `PocketSample`, `SelfSample` are null. Near weight `-2` (small `r`) the contacts are
dense; nothing changes. Lines touch the boundary only at new records, which `SimpleStage` allows.

Proof hints. `EdgeSample`: the word is legal (`eword_legal`), so `N79_1Usual.ae_usual_steps` (igx-s3) gives the usual
sample with `b.line = a.path.map (translate x)`; `Steps.line` is by definition the translate of the graph path of
`pullAdd hWin (z ↦ z + x) (θ χ)` of the field; `edgeLine` is that line up to its first exit from the half disc; `edge_ae`
moves any predicate from `b.law` to `J.gaussian`. `SelfSample`: cut line 1 at an earlier time, the point is then on the
old edge of the intermediate piece.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory
open Set Topology Filter Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate ComplexOrder
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar)

/-- A usual sample with its field: what `half_start_extends` asks of one side. -/
def Usual (U : Set (Word × (Curve × HField))) (a : Stage) (w : Word) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ N2_8.SimpleStage a ∧ (w,(a.path,h)) ∈ U

/-- The window `ball 0 ρ ∩ H`. -/
def VW (ρ : ℝ) : Window := ⟨ball (0:ℂ) ρ ∩ H, isOpen_ball.inter QuantumZipper.isOpen_H⟩

/-- The chart of the strip of `J` at its force mark. -/
def chartE (J : AnnularCut) : ℂ → ℂ := fun z => -Complex.I*(z - (J.force:ℂ))

/-- The word of the edge line of line 2 from the force mark. -/
def eword (p : PairParameters) (J : AnnularCut) (c ε : ℝ) : Word :=
  (J.edgeSteps p c ε).word p.q (-J.force) (pathAngle p true)

/-- The word of the edge line from the force mark is legal, not only ready: the window reaches less than `3π/2` from the
mark, where the boundary heights are at least `-λ` below it and at most `λ - r` above it. (The non-legal edge words
occur only for roots one turn up.) -/
theorem eword_legal (p : PairParameters) (hp : p.good) (J : AnnularCut) (hm : J.marked) (c ε : ℚ)
    (ok : EdgeOk p J true (c,ε,J.force)) : (eword p J c ε).legal := by
  have hk : 0 < p.q := hp.1.1
  have hd : 0 < p.d := hp.2.1
  have hdr : p.d < p.r := hp.2.2
  obtain ⟨hε, hsmall, hnear, -, hready⟩ := ok
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have h2ε : 2*(ε:ℝ) < π := lt_of_lt_of_le hsmall (min_le_left _ _)
  obtain ⟨hn1, hn2⟩ := abs_lt.1 hnear
  have hfd := hm.2.2.2.2.2.2.1
  have hχ : chi p.q ≠ 0 := by
    have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hk
    have hs2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hk.le
    have : 0 < 2/Real.sqrt p.q - Real.sqrt p.q/2 := by
      rw [sub_pos, div_lt_div_iff₀ two_pos hs]
      nlinarith [hp.1.2]
    exact ne_of_gt this
  have hθ : pathAngle p true * chi p.q = p.d := by
    unfold pathAngle
    rw [if_pos rfl, div_mul_cancel₀ _ hχ]
  have hl : 0 < lam p.q := by
    change 0 < InteractingSLE.sleLambda p.q
    unfold InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  obtain ⟨hb, hval⟩ := edgeSteps_spec p J c hε'
  set b := J.edgeSteps p c ε with hbdef
  have hlo : ∀ z, -J.force < z → z ∉ b.changes → -lam p.q ≤ b.value z := by
    intro z hz hzc
    rw [hval z hzc]
    set y := max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-z)) with hy
    have y1 : y < J.force := max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have y2 : J.force - 3*ε < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    unfold leftHeight fullTurn
    simp only [fullTurn, mem_Icc] at hfd
    dsimp only
    have hπ := Real.pi_pos
    by_cases hyd : J.driver ≤ y
    · have n0 : ⌊(y - J.driver)/(2*π)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith [hfd.2])⟩
      rw [n0]
      simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, if_pos y1]
      linarith
    · have n1 : ⌊(y - J.driver)/(2*π)⌋ = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        constructor <;> linarith [hfd.1]
      rw [n1]
      push_cast
      rw [if_neg (by linarith)]
      linarith
  have hhi : ∀ z, z < -J.force → z ∉ b.changes → b.value z ≤ lam p.q - p.r := by
    intro z hz hzc
    rw [hval z hzc]
    set y := max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-z)) with hy
    have y1 : J.force < y := lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
    have y2 : y < J.force + 3*ε :=
      lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) (show (c:ℝ)+2*ε < J.force + 3*ε by linarith)
    unfold leftHeight fullTurn
    simp only [fullTurn, mem_Icc] at hfd
    dsimp only
    have hπ := Real.pi_pos
    have hr : 0 < p.r := hd.trans hdr
    by_cases hyd : y < J.driver + 2*π
    · have n0 : ⌊(y - J.driver)/(2*π)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg (by linarith [hfd.1]) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
      rw [n0]
      simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, if_neg (not_lt.2 y1.le)]
      linarith
    · have n1 : ⌊(y - J.driver)/(2*π)⌋ = 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        constructor <;> linarith [hfd.2]
      rw [n1]
      push_cast
      rw [if_pos (by linarith)]
      linarith
  refine ⟨hready.1, fun s r hr => ?_⟩
  cases s
  · have h := IGBlueprint.Lib.N5_2Fin.cum_left_lim hk hb (-J.force) (pathAngle p true) hr
    rw [hθ] at h
    have hle : IGBlueprint.Lib.N5_2Fin.limL b.value (-r + -J.force) ≤ lam p.q - p.r := by
      obtain ⟨z, h1, h2⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limL hb (-r + -J.force)).and self_mem_nhdsWithin).exists
      have hz : z < -r + -J.force := h2
      rw [← h1.2]
      exact hhi z (by linarith) h1.1
    change -2 < (b.word p.q (-J.force) (pathAngle p true)).cum .left r
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-J.force) (pathAngle p true)).cum .left r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le
        (show (0:ℝ) ≤ -2 - (b.word p.q (-J.force) (pathAngle p true)).cum .left r by linarith)]
    linarith
  · have h := IGBlueprint.Lib.N5_2Fin.cum_right_lim hk hb (-J.force) (pathAngle p true) hr
    rw [hθ] at h
    have hge : -lam p.q ≤ IGBlueprint.Lib.N5_2Fin.limR b.value (r + -J.force) := by
      obtain ⟨z, h1, h2⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limR hb (r + -J.force)).and self_mem_nhdsWithin).exists
      have hz : r + -J.force < z := h2
      rw [← h1.2]
      exact hlo z (by linarith) h1.1
    change -2 < (b.word p.q (-J.force) (pathAngle p true)).cum .right r
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-J.force) (pathAngle p true)).cum .right r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le
        (show (0:ℝ) ≤ -2 - (b.word p.q (-J.force) (pathAngle p true)).cum .right r by linarith)]
    linarith

/-- The edge field of `J` near its force mark, moved to the origin and turned to the angle of line 2. -/
def eField (p : PairParameters) (J : AnnularCut) (h : Fld J.window) (c ε ρ : ℝ) : Fld (VW ρ) :=
  pullAdd (VW ρ) (fun z => z - (J.force:ℂ)) (fun _ => pathAngle p true * chi p.q) (J.edgeField p h c ε)

/-- **Stated lemma 1.** The edge line of `J` from its force mark is the image of a usual sample of `eword`. -/
def EdgeSample (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
    ∀ ρ : ℝ, 0 < ρ → ρ + |J.force - c| ≤ ε →
      ∃ (b : Stage) (h₂ : HField), Usual U b (eword p J c ε) h₂ ∧ restrictField (VW ρ) h₂ = eField p J h c ε ρ ∧
        ∀ t : ℝ≥0, 0 < t → b.track t ⊆ ball (0:ℂ) ρ → ∃ v ∈ Ioc (0 : ℝ) 1,
          (forceLine p J h c ε).run '' Icc 0 v = (fun z => pt (chartE J z)) '' b.track t

/-- `C` is the image of a usual sample `a` of the same opening word, whose field is the edge field of `J` seen through a
conformal `T` which fixes `0`. -/
def LineSample (p : PairParameters) (U : Set (Word × (Curve × HField))) (J : AnnularCut) (h' : Fld J.window) (C : Curve)
    (c ε : ℝ) : Prop :=
  ∃ (a : Stage) (w₁ : Word) (h₁ : HField) (V : Set ℂ) (T : ℂ → ℂ) (μ : ℂ → ℝ) (ρ : ℝ) (hV : IsOpen V),
    Usual U a w₁ h₁ ∧ openingWord w₁ = openingWord (eword p J c ε) ∧ 0 < ρ ∧ ρ + |J.force - c| ≤ ε ∧
    (0:ℂ) ∈ V ∧ DifferentiableOn ℂ T V ∧ InjOn T V ∧ T 0 = 0 ∧ 0 < deriv T 0 ∧
    (∀ z ∈ V, T (conj z) = conj (T z)) ∧ MapsTo T (V ∩ H) H ∧ MapsTo T V (ball (0:ℂ) ρ) ∧ Lift (V ∩ H) T μ ∧
    (∀ W : Set ℂ, IsOpen W → (0:ℂ) ∈ W → ∃ x : ℝ, (x:ℂ) ∈ W ∧ Tendsto μ (𝓝[V ∩ H] (x:ℂ)) (𝓝 0)) ∧
    restrictField ⟨V ∩ H, hV.inter QuantumZipper.isOpen_H⟩ h₁ =
      coordField ⟨V ∩ H, hV.inter QuantumZipper.isOpen_H⟩ T μ (chi p.q) (eField p J h' c ε ρ) ∧
    ∀ t : ℝ≥0, 0 < t → a.track t ⊆ V → ∃ u ∈ Ioc (0 : ℝ) 1,
      C.run '' Icc 0 u = (fun z => pt (chartE J (T z))) '' a.track t

/-- `AtGrown` with line 1 and its stopping time visible. -/
def AtGrownL (p : PairParameters)
    (P : ∀ I J : AnnularCut, Fld I.window → (ℂ → ℂ) → Curve → ℝ → Prop) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J →
          ∀ Φ, Reads I (A.part 0 T) J Φ →
            Lands p I h false → Lands p J (restrictField J.window h) false → P I J h Φ A T

/-- **Stated lemma 2** (topology and one almost sure fact). If line 1 closed the force mark of `I` at a point of the old
edge, that point (up to `2πik`) is on line 1, as a limit of earlier contacts of line 1 with the old edge. -/
def ArcTouch (p : PairParameters) : Prop :=
  AtGrownL p fun I J _ Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
      ∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ,
        A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
        ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base

/-- **Stated lemma 3** (the analytic one: pockets, `n5_2` clause 2 twice, `n5_3` with `ReadsSecond`). Line 1 closed the
force mark at a limit `t` of its contacts with the old edge: then the stopped tail of line 2 is a sample rooted there. -/
def PocketSample (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      LineSample p U J (restrictField J.window h) C c ε

/-- **Stated lemma 4** (only `r < q λ/2`). Line 1 closed the force mark by touching itself. -/
def SelfSample (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    (Φc ((J.force:ℂ)*Complex.I)).re ≠ 0 →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      LineSample p U J (restrictField J.window h) C c ε

/-- The two samples of one root give a common initial arc. -/
theorem begin_of_samples (p : PairParameters) (hk : 0 < p.q)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    {U : Set (Word × (Curve × HField))} (hReady : ∀ q∈U,q.1.ready)
    (hTest : ∀ q∈U,∀ᵐ X ∂gauss,∀ i,(q.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord q.1,E i (X,q.2.2))=S i (X,q.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) p.q h)
    (J : AnnularCut) (h' : Fld J.window) (C Ecur : Curve) (c ε : ℝ) (hC : LineSample p U J h' C c ε)
    (hE : ∀ ρ : ℝ, 0 < ρ → ρ + |J.force - c| ≤ ε →
      ∃ (b : Stage) (h₂ : HField), Usual U b (eword p J c ε) h₂ ∧ restrictField (VW ρ) h₂ = eField p J h' c ε ρ ∧
        ∀ t : ℝ≥0, 0 < t → b.track t ⊆ ball (0:ℂ) ρ → ∃ v ∈ Ioc (0 : ℝ) 1,
          Ecur.run '' Icc 0 v = (fun z => pt (chartE J z)) '' b.track t) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, C.run '' Icc 0 u = Ecur.run '' Icc 0 v := by
  obtain ⟨a, w₁, h₁, V, T, μ, ρ, hV, ha, hw, hρ, hρε, h0, hTd, hTi, hT0, hTp, hTs, hTH, hTb, hLift, hGround,
    hField, hA⟩ := hC
  obtain ⟨b, h₂, hb, hres, hB⟩ := hE ρ hρ hρε
  obtain ⟨haG, haW, ha0, haT, haS, haU⟩ := ha
  obtain ⟨hbG, hbW, hb0, hbT, hbS, hbU⟩ := hb
  have hField' : restrictField ⟨V ∩ H, hV.inter QuantumZipper.isOpen_H⟩ h₁ =
      coordField ⟨V ∩ H, hV.inter QuantumZipper.isOpen_H⟩ T μ (chi p.q) h₂ := by
    rw [hField, ← hres]
    unfold coordField
    refine IGBlueprint.Lib.N27_1.pullAdd_restrict_input (O := VW ρ) (U := hWin) ?_
      (hTd.mono inter_subset_left) (hTi.mono inter_subset_left) ?_ (continuousOn_const.mul hLift.1) h₂
    · exact fun z hz => hz.2
    · exact fun z hz => ⟨hTb hz.1, hTH hz⟩
  obtain ⟨p', q', hp, hq, hsub, -, himg⟩ := IGBlueprint.Lib.N79_1.half_start_extends (k := p.q) haG hbG haW hbW ha0 hb0
    haT hbT haS hbS haU hbU hw hReady hTest hCode hV h0 hTd hTi hT0 hTp hTs hTH hLift hGround hField'
  obtain ⟨u, hu, eu⟩ := hA p' hp hsub
  have hbq : b.track q' ⊆ ball (0:ℂ) ρ := by
    rw [← himg]
    rintro _ ⟨z, hz, rfl⟩
    exact hTb (hsub hz)
  obtain ⟨v, hv, ev⟩ := hB q' hq hbq
  refine ⟨u, hu, v, hv, ?_⟩
  rw [eu, ev, ← himg, image_image]

/-- **`HitMoved`** from the four stated lemmas. -/
theorem hitMoved_of_samples (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h1 : EdgeSample p) (h2 : ArcTouch p) (h3 : PocketSample p) (h4 : SelfSample p) : HitMoved p := by
  have hk : 0 < p.q := hp.1.1
  have h41 : N4_6.Launch41 p.q := (IGBlueprint.n4_1 p.q hk).1
  obtain ⟨G,S,E,U,hUm,hReady,hFull,hTest,hCode⟩ := exists_chart_uniform hk h41
  intro I good s hs K hKg
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hKg.2.2.2.1
  filter_upwards [prob, h2 I good s hs K hKg, h3 U hUm hFull I good s hs K hKg, h4 U hUm hFull I good s hs K hKg]
    with J hprob e2 e3 e4
  intro hm hs' hlaw hsep
  haveI := hprob
  have lJ := hL J hm hsep
  have hm0 : 0 < J.modulus := hs' ▸ hs.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm0
  have other : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      (∀ c ε c' ε' : ℚ, EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
        (forceLine p J (restrictField J.window h) c ε).run 0 = J.start true ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 u =
              (forceLine p J (restrictField J.window h) c' ε').run '' Icc 0 v) ∧
      (∃ B, J.lineBefore p (restrictField J.window h) true B) ∧
      ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) → ∀ ρ : ℝ, 0 < ρ → ρ + |J.force - c| ≤ ε →
        ∃ (b : Stage) (h₂ : HField), Usual U b (eword p J c ε) h₂ ∧
          restrictField (VW ρ) h₂ = eField p J (restrictField J.window h) c ε ρ ∧
          ∀ t : ℝ≥0, 0 < t → b.track t ⊆ ball (0:ℂ) ρ → ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 v = (fun z => pt (chartE J z)) '' b.track t := by
    have b1 := edgesNest_of p hp J hm hsep
    have b2 := edgeStart_of p hp J hm hsep
    have b3 := lJ.2.1 true n hn
    have b4 := h1 U hUm hFull J hm hsep
    rw [← hlaw.2] at b1 b2 b3 b4
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2, ae_of_ae_map hlaw.1 b3,
      ae_of_ae_map hlaw.1 b4] with h u v w z
    obtain ⟨B, hB, -⟩ := w
    exact ⟨u.1, v, ⟨B, hB⟩, z⟩
  filter_upwards [other, e2 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, e4 hm hs' hlaw hsep] with h oth r2 r3 r4
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc hmoved A hA C hC
  set h' := restrictField J.window h with hh'
  obtain ⟨B, hB⟩ := oth.2.2.1
  obtain ⟨c, ε, -, ok, -⟩ := startsOnEdge_of_lineBefore hB
  have hls : LineSample p U J h' C c ε := by
    by_cases hre : (Φc ((J.force:ℂ)*Complex.I)).re = 0
    · have touch := r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hmoved hre
      exact r3 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hmoved hre touch A hA C hC c ε ok
    · exact r4 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hre A hA C hC c ε ok
  obtain ⟨u, hu, v, hv, huv⟩ := begin_of_samples p hk hReady hTest hCode J h' C (forceLine p J h' c ε) c ε hls
    (oth.2.2.2 c ε ok)
  have sE := oth.1 _ ok
  have e0 : (forceLine p J h' c ε).run 0 = J.start true := (oth.2.1 c ε c ε ok ok).1
  have start : C.run 0 = (forceLine p J h' c ε).run 0 := hC.2.2.1.trans e0.symm
  have eq := part_eq_part hC.2.1 sE hu hv huv start
  exact ⟨c, ε, u, ok, hu.1, hu.2, 0, unitInterval.zero_mem, v, ⟨hv.1.le, hv.2⟩, eq.symm⟩

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.eword_legal
#print axioms IGBlueprint.Root79Line2.hitMoved_of_samples
