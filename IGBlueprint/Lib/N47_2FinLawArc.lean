import IGBlueprint.Lib.N47_2FinLawPre
import IGBlueprint.Lib.N47_2FinLawMak

/-!
# Node 47.2, step `LawStep`: the real parts of the walks

`ae_arcs`: the real points of a walk are those of finitely many intervals and those of its pieces, which contain no real interval.
`ends`: **the parts of the sides of a cell on the line are finitely many intervals.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14
open WalkLaw GW3Between LocalSets WalkMean WalkBdry GW3Joint

/-- The real connectors of a history are intervals. -/
theorem arcs_run (κ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (spec : ExplSpec) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) (k : ℕ) :
    ∀ a ∈ (ExplState.run κ b J spec D k).2.1, a.OrdConnected := by
  unfold ExplState.run
  have key : ∀ (l : List (Instr × ℕ)) (s : ExplState), (∀ a ∈ s.2.1, a.OrdConnected) →
      ∀ a ∈ (l.foldl (ExplState.step κ b J spec.2.1 D) s).2.1, a.OrdConnected := by
    intro l
    induction l with
    | nil => exact fun s h => h
    | cons ik l ih =>
      intro s h
      refine ih _ ?_
      have hcont : ∀ v pref, ∀ a ∈ (ExplState.contStep κ b J s v pref).2.1, a.OrdConnected := fun v pref a ha => by
        rcases Exist.StagedLaw.contStep_cases (κ := κ) (b := b) (jumps := J) s v pref with e | e | ⟨r, x, m, e⟩ | ⟨r, e⟩
        · rw [e] at ha; exact h a ha
        · rw [e] at ha; exact h a ha
        · rw [e] at ha
          rcases List.mem_append.1 (show a ∈ s.2.1 ++ [if r then Icc s.2.2.2.2.2.2.1 x else Icc x s.2.2.2.2.2.2.1] from ha) with h1 | h1
          · exact h a h1
          · rw [List.mem_singleton.1 h1]
            split_ifs <;> exact ordConnected_Icc
        · rw [e] at ha
          rcases List.mem_append.1 (show a ∈ s.2.1 ++ [if r then Ici s.2.2.2.2.2.2.1 else Iic s.2.2.2.2.2.2.1] from ha) with h1 | h1
          · exact h a h1
          · rw [List.mem_singleton.1 h1]
            split_ifs
            exacts [ordConnected_Ici, ordConnected_Iic]
      obtain ⟨ins, j⟩ := ik
      rcases ins with ⟨θ, t⟩ | pref | ⟨v, pref⟩
      · intro a ha
        have ha' : a ∈ (ExplState.flowStep κ b spec.2.1 s j (D j) θ t).2.1 := ha
        rcases Exist.StagedLaw.flowStep_trichotomy (κ := κ) (b := b) spec.2.1 s j (D j) θ t with e | e | e
        · rw [e] at ha'; exact h a ha'
        · rw [e] at ha'; exact h a ha'
        · rw [e] at ha'
          have e2 : (ExplState.launch s j (D j) θ t).2.1 = s.2.1 := by
            obtain ⟨pieces, arcs, retained, launches, chart, status, pt, angle, recR, recL⟩ := s
            unfold ExplState.launch
            dsimp only
            repeat' first | rfl | split
          rw [e2] at ha'
          exact h a ha'
      · exact hcont none pref
      · exact hcont (some v) pref
  exact key _ _ fun a ha => by simp [ExplState.init] at ha

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
  {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- **The real points of a walk** with the set `X` and the pieces `O`. -/
structure Arcs (X O : Set ℂ) (A : Set (Set ℝ)) : Prop where
  fin : A.Finite
  ord : ∀ a ∈ A, a.OrdConnected
  sub : ∀ a ∈ A, ((↑) : ℝ → ℂ) '' a ⊆ X
  up : ∀ z ∈ X, 0 < z.im → z ∈ O
  cov : ∀ x : ℝ, (x : ℂ) ∈ X → (x : ℂ) ∈ O ∨ x = 0 ∨ ∃ a ∈ A, x ∈ a
  thin : ∀ u v : ℝ, u < v → ∃ x ∈ Ioo u v, (x : ℂ) ∉ O

/-- Finitely many sets whose closures contain no real interval. -/
theorem thin_of {O : List (Set ℂ)} (h : ∀ p ∈ O, ∀ A ⊆ closure p ∩ range ((↑) : ℝ → ℂ), IsPreconnected A → A.Subsingleton) {u v : ℝ}
    (huv : u < v) : ∃ x ∈ Ioo u v, ∀ p ∈ O, (x : ℂ) ∉ p := by
  induction O generalizing u v with
  | nil => exact ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, by simp⟩
  | cons p O ih =>
    have h1 : ∃ x ∈ Ioo u v, (x : ℂ) ∉ closure p := by
      by_contra hn
      push Not at hn
      obtain ⟨m, hm1, hm2⟩ := exists_between huv
      obtain ⟨l, hl1, hl2⟩ := exists_between hm1
      have h2 := h p List.mem_cons_self (((↑) : ℝ → ℂ) '' Icc l m) (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hn x ⟨hl1.trans_le hx.1, hx.2.trans_lt hm2⟩, x, rfl⟩) (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
      exact hl2.ne (Complex.ofReal_injective (h2 ⟨l, ⟨le_rfl, hl2.le⟩, rfl⟩ ⟨m, ⟨hl2.le, le_rfl⟩, rfl⟩))
    obtain ⟨x, hx, hxp⟩ := h1
    have h3 : IsOpen (Ioo u v ∩ {x : ℝ | (x : ℂ) ∉ closure p}) :=
      isOpen_Ioo.inter (isClosed_closure.isOpen_compl.preimage Complex.continuous_ofReal)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h3 x ⟨hx, hxp⟩
    obtain ⟨y, hy, hyO⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (show x - ε < x + ε by linarith)
    have h4 := hb (show y ∈ ball x ε by rw [Real.ball_eq_Ioo]; exact hy)
    exact ⟨y, h4.1, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ fun h5 => h4.2 (subset_closure h5)) (hyO q)⟩

/-- **The real points of the walks.** -/
theorem ae_arcs (S : Setting κ b jumps P h W' ζ' E) : ∀ᵐ ω ∂P, ∀ right : Bool,
    ∃ A, Arcs (ph κ b jumps E right ω) (ordOf (rn κ b jumps E right ω)) A ∧ ∀ a ∈ A, a ⊆ if right then Ici 0 else Iic 0 := by
  filter_upwards [walk_facts.1 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg,
      walk_facts.2.1 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg,
      (S.reg _ (GW1X.isBoundaryContinuedProgram_walkR b jumps)).ae_pieceRegular,
      (S.reg _ (GW1X.isBoundaryContinuedProgram_walkL b jumps)).ae_pieceRegular,
      GW1X.walkConnectorSideRegStatement_of_theorem13 thm13 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg]
    with ω hR hL hrR hrL hsd right
  obtain ⟨γR, hγR, -, eR⟩ := hR
  obtain ⟨γL, hγL, -, eL⟩ := hL
  have hthin : ∀ p ∈ (rn κ b jumps E right ω).1, ∀ A ⊆ closure (p.1.tipSet p.2.1 p.2.2) ∩ range ((↑) : ℝ → ℂ),
      IsPreconnected A → A.Subsingleton := by
    cases right
    · exact WalkPiece.pieces_real_subsingleton_of_range _ _ hrL hγL eL
    · exact WalkPiece.pieces_real_subsingleton_of_range _ _ hrR hγR eR
  have e0 : (GW1Z.walkSpec b jumps right).1 = 0 := by cases right <;> rfl
  have eph : ph κ b jumps E right ω = {((GW1Z.walkSpec b jumps right).1 : ℂ)} ∪ ordOf (rn κ b jumps E right ω) ∪
    ⋃ a ∈ (rn κ b jumps E right ω).2.1, ((↑) : ℝ → ℂ) '' a := rfl
  refine ⟨{a | a ∈ (rn κ b jumps E right ω).2.1}, ⟨List.finite_toSet _, arcs_run _ _ _ _ _ _, fun a ha => ?_, fun z hz hi => (mem_wset hz hi).1,
    fun x hx => ?_, fun u v huv => ?_⟩, fun a ha => ?_⟩
  rotate_left 3
  · cases right
    · exact hsd.2 a ha
    · exact hsd.1 a ha
  · rw [eph]
    exact fun z hz => Or.inr (mem_iUnion₂.2 ⟨a, ha, hz⟩)
  · rw [eph, e0] at hx
    rcases hx with (h1 | h1) | h1
    · exact Or.inr (Or.inl (Complex.ofReal_injective h1))
    · exact Or.inl h1
    · obtain ⟨a, ha, y, hy, e⟩ := mem_iUnion₂.1 h1
      exact Or.inr (Or.inr ⟨a, ha, Complex.ofReal_injective e ▸ hy⟩)
  · obtain ⟨x, hx, h1⟩ := thin_of (O := (rn κ b jumps E right ω).1.map fun p => p.1.tipSet p.2.1 p.2.2) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hthin q hq) huv
    refine ⟨x, hx, fun h2 => ?_⟩
    obtain ⟨p, hp, h3⟩ := mem_iUnion₂.1 h2
    exact h1 _ (List.mem_map.2 ⟨p, hp, rfl⟩) h3

end IGBlueprint.Lib.N47_2FinLaw
