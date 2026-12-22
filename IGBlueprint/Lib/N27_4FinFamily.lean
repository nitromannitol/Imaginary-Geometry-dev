import IGBlueprint.Lib.N27_4FinLanding

/-!
# Node 27.4: countably many caps for one window

`Site.family`: the caps at the seed and at all landings, for rational sizes and rational places,
cover every contact of the two lines whose past stays in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

/-- A point off the tail of a proper simple path has a distance to it. -/
theorem tail_gap {Γ : ℝ≥0 → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (hf : Tendsto (fun t => ‖Γ t‖) atTop atTop) {u S : ℝ≥0} (hu : u < S) :
    ∃ δ > 0, ∀ s ≥ S, δ ≤ dist (Γ s) (Γ u) := by
  have hE : IsClosed (Γ '' Ici S) := (far_embedding hc hi hf).isClosedMap _ isClosed_Ici
  have hn : Γ u ∉ Γ '' Ici S := fun ⟨s, hs, h⟩ => not_lt.2 (show S ≤ s from hs) (hi h ▸ hu)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hE.isOpen_compl _ hn
  exact ⟨δ, hδ, fun s hs => not_lt.1 fun h => hb (Metric.mem_ball.2 h) ⟨s, hs, rfl⟩⟩

variable {Ω : Type} [MeasurableSpace Ω]

section Modes

variable (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (a : Ω → Stage) (ρ : Ω → ℝ≥0 → ℝ≥0)

def mG (e : Side) : Option ℚ → Set Ω
  | none => univ
  | some q => {ω | Lands e.opp (q : ℝ).toNNReal (a ω).η}

def mW : Option ℚ → Ω → ℂ → ℂ
  | none => W
  | some q => fun ω => W ω ∘ zipMap (a ω) (landAt a (q : ℝ).toNNReal ω)

def mβ : Option ℚ → Ω → Stage
  | none => a
  | some q => fun ω => laterOf (a ω) (landAt a (q : ℝ).toNNReal ω)

def mκ : Option ℚ → Ω → ℝ≥0 → ℝ≥0
  | none => ρ
  | some q => fun ω s => ρ ω (landAt a (q : ℝ).toNNReal ω + s)

end Modes

/-- The index of a cap: seed or landing, two times, a size and a place. -/
abbrev CapIx : Type := Option ℚ × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)

def ixPt (i : CapIx) : ℂ := ⟨(i.2.2.2.1 : ℝ), (i.2.2.2.2 : ℝ)⟩

variable {μ : Measure Ω} {k : ℝ} {e : Side} {m θ xb : ℝ} {V : Set ℂ} {T : HField}
    {h : Ω → HField} {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ} {τ σ : Ω → ℝ → ℝ≥0} {W : Ω → ℂ → ℂ}
    {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} {ρ : Ω → ℝ≥0 → ℝ≥0}

theorem Site.member (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) (i : CapIx) :
    ∃ (B : Set Ω) (C : Ω → RecordCap), MeasurableSet B ∧
      AEMeasurable (fun ω => capObs k θ (h ω) (g ω) (C ω)) (μ.restrict B) ∧
      (μ.restrict B).map (fun ω => capObs k θ (h ω) (g ω) (C ω)) ≪ localReference k (Word.one e.opp 0 m) ∧
      (∀ᵐ ω ∂μ, ω ∈ B → (C ω).valid e (f ω) (g ω)) ∧
      ((0 : ℝ) < i.2.2.1.1 → (0 : ℝ) < i.2.2.1.2 →
        Metric.closedBall (ixPt i) i.2.2.1.2 ⊆ V ∩ QuantumZipper.H →
        ∀ᵐ ω ∂μ, ω ∈ mG a e i.1 → Spot V (i.2.1.1 : ℝ).toNNReal (i.2.1.2 : ℝ).toNNReal i.2.2.1.1 i.2.2.1.2
          (ixPt i) (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (mW W a i.1 ω) → ω ∈ B ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
          (∃ r, σ ω t = mκ a ρ i.1 ω r ∧ ∀ r' ≤ r, ‖(mβ a i.1 ω).η r'‖ < i.2.2.1.1) →
            (C ω).covers (f ω) (g ω) s t) := by
  by_cases hi : (0 : ℝ) < i.2.2.1.1 ∧ (0 : ℝ) < i.2.2.1.2 ∧
      Metric.closedBall (ixPt i) i.2.2.1.2 ⊆ V ∩ QuantumZipper.H
  · obtain ⟨o, ⟨S, S'⟩, ⟨c, ε⟩, p⟩ := i
    cases o with
    | none =>
      obtain ⟨B, C, h1, h2, h3, h4, h5⟩ := H.piece hk hm (H.seed hk hm) (S : ℝ).toNNReal (S' : ℝ).toNNReal
        hi.1 hi.2.1 hi.2.2
      exact ⟨B, C, h1, h2, h3, h4, fun _ _ _ => h5⟩
    | some q =>
      obtain ⟨B, C, h1, h2, h3, h4, h5⟩ := H.piece hk hm (H.land hk hm (q : ℝ).toNNReal) (S : ℝ).toNNReal
        (S' : ℝ).toNNReal hi.1 hi.2.1 hi.2.2
      exact ⟨B, C, h1, h2, h3, h4, fun _ _ _ => h5⟩
  · refine ⟨∅, fun _ => ⟨⟨0, fun z => z, fun _ _ => 0⟩, fun _ => 0, 0, 0, 0⟩, .empty, ?_, ?_,
      Eventually.of_forall fun _ h => h.elim, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi⟩
    · rw [Measure.restrict_empty]; exact aemeasurable_zero_measure
    · rw [Measure.restrict_empty, Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _

/-- **The caps of one window cover its contacts.** -/
theorem Site.family (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) :
    ∃ (B : CapIx → Set Ω) (C : CapIx → Ω → RecordCap), (∀ i, MeasurableSet (B i) ∧
      AEMeasurable (fun ω => capObs k θ (h ω) (g ω) (C i ω)) (μ.restrict (B i)) ∧
      (μ.restrict (B i)).map (fun ω => capObs k θ (h ω) (g ω) (C i ω)) ≪
        localReference k (Word.one e.opp 0 m) ∧
      ∀ᵐ ω ∂μ, ω ∈ B i → (C i ω).valid e (f ω) (g ω)) ∧
      ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t →
        (∃ S > τ ω s, ∀ u ≤ S, Γ ω u ∈ V ∧ (0 < u → 0 < (Γ ω u).im)) →
        (∃ S > σ ω t, ∀ u ≤ S, Δ ω u ∈ V ∧ (0 < u → 0 < (Δ ω u).im)) →
        ∃ i, ω ∈ B i ∧ (C i ω).covers (f ω) (g ω) s t := by
  choose B C h1 h2 h3 h4 h5 using H.member hk hm
  refine ⟨B, C, fun i => ⟨h1 i, h2 i, h3 i, h4 i⟩, ?_⟩
  have h5' : ∀ᵐ ω ∂μ, ∀ i : CapIx, (0 : ℝ) < i.2.2.1.1 → (0 : ℝ) < i.2.2.1.2 →
      Metric.closedBall (ixPt i) i.2.2.1.2 ⊆ V ∩ QuantumZipper.H →
      ω ∈ mG a e i.1 → Spot V (i.2.1.1 : ℝ).toNNReal (i.2.1.2 : ℝ).toNNReal i.2.2.1.1 i.2.2.1.2
          (ixPt i) (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (mW W a i.1 ω) → ω ∈ B i ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (f ω).pos s = (g ω).pos t → Γ' ω (τ ω s) = Γ ω (τ ω s) →
          (∃ r, σ ω t = mκ a ρ i.1 ω r ∧ ∀ r' ≤ r, ‖(mβ a i.1 ω).η r'‖ < i.2.2.1.1) →
            (C i ω).covers (f ω) (g ω) s t := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : (0 : ℝ) < i.2.2.1.1 ∧ (0 : ℝ) < i.2.2.1.2 ∧
        Metric.closedBall (ixPt i) i.2.2.1.2 ⊆ V ∩ QuantumZipper.H
    · exact (h5 i hi.1 hi.2.1 hi.2.2).mono fun ω h _ _ _ => h
    · exact Eventually.of_forall fun ω a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hi
  have hfut : ∀ᵐ ω ∂μ, ∀ t, (a ω).landingEnd (Word.one e.opp 0 m) e.opp m t → ∃ b, Later (a ω) t b :=
    H.full _ (landing_futures hk.1 hm e.opp)
  filter_upwards [h5', H.scene, H.rideΓ, H.rideΔ, hfut, H.strand hk hm, H.first, H.farΔ] with ω key hsc
    ⟨ζ, r1, r2⟩ ⟨ξ, r3, r4⟩ hF hst hfi hΔf s hs t ht hst' ⟨S₁, hS₁, hΓ⟩ ⟨T₁, hT₁, hΔ⟩
  have eΓ := (r2 S₁ fun u hu => (hΓ u hu).1).2
  have eΔ := (r4 T₁ fun u hu => (hΔ u hu).1).2
  have hmeet : Γ ω (τ ω s) = Δ ω (σ ω t) := by
    rw [← eΓ _ hS₁.le, ← eΔ _ hT₁.le, ← r1.pos s ⟨hs.1.le, hs.2⟩, ← r3.pos t ⟨ht.1.le, ht.2⟩, hst']
  obtain ⟨hsu, htv⟩ := hfi _ _ hmeet
  have hScene := hsc (fun u hu => (hΓ u ((hu.2.trans hsu).trans hS₁.le)).2 hu.1)
    fun u hu => (hΔ u ((hu.2.trans htv).trans hT₁.le)).2 hu.1
  set u := τ ω s with hu
  set v := σ ω t with hv
  have hu0 : 0 < u := hScene.s0.trans_le hsu
  -- the times
  obtain ⟨S, -, hS1, hS2⟩ := (NNReal.lt_iff_exists_rat_btwn u S₁).1 hS₁
  obtain ⟨S', -, hS1', hS2'⟩ := (NNReal.lt_iff_exists_rat_btwn v T₁).1 hT₁
  -- the place
  have hPV : Γ ω u ∈ V ∩ QuantumZipper.H := ⟨(hΓ u hS₁.le).1, (hΓ u hS₁.le).2 hu0⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 (H.op.inter QuantumZipper.isOpen_H) _ hPV
  obtain ⟨δ₂, hδ₂, hb₂⟩ := tail_gap hScene.Γc hScene.Γi hScene.Γf hS1
  obtain ⟨δ₃, hδ₃, hb₃⟩ := tail_gap hScene.Δc hScene.Δi hΔf hS1'
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < min δ₁ (min δ₂ δ₃) / 3 by positivity)
  have hε1 : 3 * (ε : ℝ) < δ₁ := by linarith [min_le_left δ₁ (min δ₂ δ₃)]
  have hε2 : 3 * (ε : ℝ) < δ₂ := by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]
  have hε3 : 3 * (ε : ℝ) < δ₃ := by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]
  obtain ⟨p, hp⟩ : ∃ p : ℚ × ℚ, dist (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) (Γ ω u) < ε / 2 := by
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show (Γ ω u).re - ε / 4 < (Γ ω u).re + ε / 4 by linarith)
    obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show (Γ ω u).im - ε / 4 < (Γ ω u).im + ε / 4 by linarith)
    refine ⟨(x, y), ?_⟩
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h6 : |(x : ℝ) - (Γ ω u).re| < ε / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h7 : |(y : ℝ) - (Γ ω u).im| < ε / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  set P : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ with hPdef
  have hball : Metric.closedBall P ε ⊆ V ∩ QuantumZipper.H := fun z hz => hb₁ (by
    rw [Metric.mem_ball]
    have := dist_triangle z P (Γ ω u)
    have h6 : dist z P ≤ ε := hz
    linarith)
  have hoffΓ : ∀ s' ≥ (S : ℝ).toNNReal, 2 * (ε : ℝ) ≤ dist (Γ ω s') P := fun s' hs' => by
    have := dist_triangle (Γ ω s') P (Γ ω u)
    linarith [hb₂ s' hs']
  have hoffΔ : ∀ t' ≥ (S' : ℝ).toNNReal, 2 * (ε : ℝ) ≤ dist (Δ ω t') P := fun t' ht' => by
    have := dist_triangle (Δ ω t') P (Δ ω v)
    have h6 := hb₃ t' ht'
    rw [← hmeet] at this h6
    linarith
  have hspot : ∀ (W' : ℂ → ℂ) (c : ℝ), (∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → ‖W' z - Γ ω u‖ < ε / 2) →
      Spot V (S : ℝ).toNNReal (S' : ℝ).toNNReal c ε P (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) W' := fun W' c hW' =>
    { hs := hsu.trans_lt hS1, ht := htv.trans_lt hS1'
      inΓ := fun x hx => (hΓ x (hx.2.trans hS2.le)).1
      inΔ := fun x hx => (hΔ x (hx.2.trans hS2'.le)).1
      upΓ := fun x hx => (hΓ x (hx.2.trans hS2.le)).2 hx.1
      upΔ := fun x hx => (hΔ x (hx.2.trans hS2'.le)).2 hx.1
      offΓ := hoffΓ, offΔ := hoffΔ
      near := fun z hz hn => by
        have h6 := hW' z (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le) hn.le
        rw [Metric.mem_closedBall]
        have h7 := dist_triangle (W' z) (Γ ω u) P
        have h8 : dist (W' z) (Γ ω u) < ε / 2 := by rw [Complex.dist_eq]; exact h6
        rw [dist_comm (Γ ω u)] at h7
        linarith }
  have hηc := hst.1.reg.cont
  -- the size
  obtain ⟨c₀, hc₀, hcov⟩ := hScene.cover (fun r _ hn ⟨u', hu', hv'⟩ => by
    obtain ⟨q, hq1, hq2⟩ := lands_index hn hu' hv'
    exact hF r (hq1 ▸ lands_end hηc hst.2 hq2)) hmeet (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hc₀
  have hag : Γ' ω u = Γ ω u := eΓ _ hS₁.le
  rcases hcov c hc1 hc2.le with ⟨h1, r', h2, h3⟩ | ⟨r, hr, hn, ⟨u', hu', hv'⟩, h1, h2⟩
  · obtain ⟨g1, g2⟩ := key (none, (S, S'), (c, ε), p) hc1 hε0 hball trivial (hspot _ c h1)
    exact ⟨_, g1, g2 s hs t ht hst' hag ⟨r', h2, h3⟩⟩
  · obtain ⟨q, hq1, hq2⟩ := lands_index hn hu' hv'
    have h4 := laterOf_spec (hF r (hq1 ▸ lands_end hηc hst.2 hq2))
    obtain ⟨r', h5, h6⟩ := h2 _ h4
    have h7 : landAt a (q : ℝ).toNNReal ω = r := hq1
    have h8 : mW W a (some q) ω = W ω ∘ zipMap (a ω) r := by
      show W ω ∘ zipMap (a ω) (landAt a _ ω) = _
      rw [h7]
    obtain ⟨g1, g2⟩ := key (some q, (S, S'), (c, ε), p) hc1 hε0 hball hq2 (by
      show Spot V _ _ c ε P (Γ ω) (Δ ω) (s₀ ω) (t₀ ω) (mW W a (some q) ω)
      rw [h8]
      exact hspot _ c h1)
    refine ⟨_, g1, g2 s hs t ht hst' hag ⟨r', ?_, ?_⟩⟩
    · show v = ρ ω (landAt a _ ω + r')
      rw [h7]; exact h5
    · show ∀ r'' ≤ r', ‖(laterOf (a ω) (landAt a _ ω)).η r''‖ < c
      rw [h7]; exact h6

end IGBlueprint.Lib.N27_4Fin
