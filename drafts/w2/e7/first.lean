
namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open scoped Real

/-- The receiver sum of a matched constant on one side. -/
noncomputable def recSum (p : PairParameters) (c : ℝ) : Side → ℝ
  | .left => -(c + 3 * π * chi p.q / 2) / lam p.q - 1
  | .right => (c - π * chi p.q / 2) / lam p.q - 1

/-- The first conjunct of `chamber_data`, with the sums of its words. -/
theorem chamber_first_words (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∃ (c : Bool → ℝ) (W : Bool → Ribbon → Word),
      (∀ s, (c s = π*chi p.q/2-lam p.q ∨ c s = lam p.q-3*π*chi p.q/2) ∧
        ∀ a ∈ I.outer.receivers s,
          let x := a+fullTurn*I.outer.offsets s
          let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
          u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes →
            I.outer.height p x + (if s then p.d else 0) = c s) ∧
      ∀ B C, matchPair I B C → ∀ s : Bool, let Z := if s then C else B
        Trim I s Z →
          (∀ (e : Side) (r : ℝ), 0 ≤ r →
            (Z.chart (realPt (e.sign*r)) ∈ IGBlueprint.Lib.N78_2Host.line 0 →
              (W s Z).cum e r = if s then (match e with | .left => p.left | .right => p.right) else 0) ∧
            (Z.chart (realPt (e.sign*r)) ∈ I.receive s → (W s Z).cum e r = recSum p (c s) e)) ∧
          IsFiniteMeasure (refLaw I p.q s Z (W s Z)) ∧ ∃ G f v, Side773 I p.q s Z (W s Z) G f v := by
  classical
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcont := AnnularCut.edgeAngle_continuous I hI
  have hmono := AnnularCut.edgeAngle_mono I hI
  have hunb : (∀ B : ℝ, ∃ y, B < I.edgeAngle y) ∧ ∀ B : ℝ, ∃ y, I.edgeAngle y < B := by
    refine IGBlueprint.Lib.N78_2Chamber1.edge_unbounded hM I.diskLog ?_ I.edgeAngle hmono ?_
    · intro w
      have h : Complex.exp (w + (2 * π : ℝ) * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
        rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I - I.modulus = w - I.modulus + 2 * π * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      unfold AnnularCut.diskLog AnnularCut.logPoint
      rw [h]
    · have hz : pt 0 ∈ I.fill := by
        obtain ⟨e, he, hstub, _⟩ := hI.2.2.2.2.2.2.2.1
        show pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [hstub]
        exact IGBlueprint.Lib.N79_2.pt_zero_mem_fill he _
      have h0 : I.outer.diskChart (pt 0) ∉ I.region := by
        rw [hI.1.2.2.1]
        exact fun h => h.2 hz
      have hpole : pole ∉ I.outer.region :=
        IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _
      have hfits := hI.2.2.2.2.2.2.2.2
      have key := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hM (F := I.map)
        (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hI.1.2.2.2.1
        diff_subset h0 hpole hfits.1 hfits.2.2 _ rfl
      exact (key.2 I.edgeAngle rfl).2.2.2.2
  choose c hc hmatch using fun s : Bool => hm.2 s
  set β : Bool → Side → ℝ := fun s e => if s then (match e with | .left => p.left | .right => p.right) else 0
    with hβdef
  have hβ : ∀ s e, -2 < β s e := by
    intro s e
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    cases s
    · simp [hβdef]
    · cases e
      · have h : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
        show -2 < (p.r - p.d) / lam p.q - 2
        linarith
      · have h : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
        show -2 < p.d / lam p.q - 2
        linarith
  set ρ : Bool → Side → ℝ := fun s => recSum p (c s) with hρdef
  have hρ : ∀ s e, crit p.q < ρ s e := by
    intro s e
    have h := IGBlueprint.Lib.N78_2Chamber1.matched_sums hp.1 (hc s)
    cases e
    · exact h.2
    · exact h.1
  set P : Bool → Ribbon → Word → Prop := fun s Z w => w.ready ∧ ∀ e r, 0 ≤ r →
      (Z.chart (realPt (e.sign*r)) ∈ IGBlueprint.Lib.N78_2Host.line 0 → w.cum e r = β s e) ∧
      (Z.chart (realPt (e.sign*r)) ∈ I.receive s → w.cum e r = ρ s e) with hP
  refine ⟨c, fun s Z => Classical.epsilon (P s Z), fun s => ⟨hc s, hmatch s⟩, ?_⟩
  intro B C hBC s Z htrim
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, _, _, hcross⟩ := hBC
  have hZv : Z.valid := by cases s <;> assumption
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hmodel : Z.model = if s then C.model else B.model := by cases s <;> rfl
  have hentry' : Z.model.start = Z.entry := hZv.2.2.2.2.2.1
  have hord := hcross.1.1 s
  have hfinish : Z.model.finish ∈ I.receive s := by
    cases s
    · exact hcross.2.1
    · exact hcross.2.2
  have hlanding : trueLanding I.oneEdge (I.receive s) Z.model := by
    refine ⟨hfinish, fun z hz => hz.1, ?_⟩
    rw [hmodel]
    cases s
    · exact hord.2.2.2.2.1
    · exact hord.2.2.2.2.1
  have hentry : Z.entry ∈ IGBlueprint.Lib.N78_2Host.line 0 := by
    have h : Z.model.start = I.start s := by
      rw [hmodel]
      cases s
      · exact hord.2.1
      · exact hord.2.1
    rw [← hentry', h]
    refine ⟨_, ?_, rfl⟩
    show (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I).re = 0
    simp
  have hrec : I.receive s = IGBlueprint.Lib.N78_2Chamber1.angleSet I.modulus I.edgeAngle
      (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hw' : (I.modulus : ℂ) + w.im * Complex.I = w := by
        have h1 : w.re = I.modulus := hw
        rw [← h1]
        exact Complex.re_add_im w
      exact ⟨w.im, hz, by simp only [hw']⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨_, by simp, rfl⟩, ?_⟩
      have h1 : (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
        show ((I.modulus : ℂ) + y * Complex.I).im = y
        simp
      rw [h1]
      exact hy
  have hland := hlanding
  have htr := htrim
  unfold Trim at htr
  rw [hrec] at hland htr
  have hex : ∃ w, P s Z w := by
    have h := IGBlueprint.Lib.N78_2Chamber1.exists_chamberWord hM hmono hunb.1 hunb.2
      (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 Z hZv hentry
      hland (β s) (ρ s) (hβ s)
    rw [← hrec] at h
    exact h
  have hw := Classical.epsilon_spec hex
  have hw2 := hw.2
  rw [hrec] at hw2
  obtain ⟨ε, hε, _, hsec⟩ := hZr.2.1.2.2
  have h := IGBlueprint.Lib.N78_2Chamber1.chamber_first hM hcont hmono hunb.1 hunb.2
    (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 hp.1 Z hZv hZs
    hentry htr ⟨ε, hε, hsec⟩ hZr.2.2 hland (β s) (ρ s) (hβ s) (hρ s)
    (Classical.epsilon (P s Z)) hw.1 (fun e r hr => hw2 e r hr)
  rw [← hrec] at h
  obtain ⟨hfin, G, f, v, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e r hr => ?_, hfin, G, f, v, hZv, hZr.1, h1, hw.1, h2, h3, h4, h5, h6, h7⟩
  have h := hw.2 e r hr
  exact h

end IGBlueprint.Root782

#print axioms IGBlueprint.Root782.chamber_first_words
