import IGBlueprint.S11Factor
import IGBlueprint.Lib.N11_4Glue

/-! 11.4, the cards in exact words (s1). `S` is the ONE open design: what a label scheme carries
beyond `valid` and `covers` (boxes, separation of compatible tubes, reference completions).
`root` shows that for every `S` the cards give the frozen statement.

State when 11.4 was set aside (gate clause of 11.3 under question): nothing below is proved but
`root`. Next step: write the design `S` with the gate clause that is agreed, check L with it, then
give out M, W, R, C. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root11_4
open IGBlueprint IGBlueprint.Lib.N11_4

abbrev Design := Profile → ℝ → (End → BandTests) → Scheme → Prop

/-- What is known of the scheme in every card after L. -/
def Given (S : Design) (p : Profile) (L : ℝ) (T : End → BandTests) (A : Scheme) : Prop :=
  0 < L ∧ (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧ S p L T A

def CardL (S : Design) : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme, (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧ S p L T A

def CardM : Prop :=
  ∀ (p : Profile), p.valid → ∀ (A : Scheme) (L : ℝ), 0 < L → (∀ e, (A e).valid p e L) →
    ∀ (C : Copy A) (D : ℝ), 40*L < D → p.clearEnds (D-40*L) → C.measurable p L D

def CardW (S : Design) : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ (L : ℝ) (T : End → BandTests) (A : Scheme), Given S p L T A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          WalkFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 40*L < R₀ ∧ ∀ R, R₀ ≤ R → ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
            ∀ x ∈ C.mTest L D false false, ∀ z t : Output,
              z.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
              t.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
              C.matchEnds p L D R z t →
              tv ((G C D).L1 ((C.middle L D false x, C.missing L D false x), z.1))
                ((G C D).L1 ((C.middle L D false x, C.missing L D false x), t.1)) < ε

def CardR (S : Design) : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ (L : ℝ) (T : End → BandTests) (A : Scheme), Given S p L T A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          RedrawFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 40*L < R₀ ∧ ∀ R, R₀ ≤ R → ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
            ∀ (z t : Output) (b : WalkEnds),
              ((z.1, b), z.2) ∈ (G C D).T2 → ((t.1, b), t.2) ∈ (G C D).T2 →
              C.matchEnds p L D R z t →
              tv ((G C D).L2 ((z.1, b), z.2)) ((G C D).L2 ((t.1, b), t.2)) < ε

def CardC (S : Design) : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ (L : ℝ) (T : End → BandTests) (A : Scheme), Given S p L T A →
      ∃ M₀ D₀ : ℝ, 40*L < D₀ ∧ ∀ M, M₀ ≤ M → ∀ C : Copy A, C.compatible →
        ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → C.compare p k L D M

theorem root (S : Design) (hL : CardL S) (hM : CardM) (hW : CardW S) (hR : CardR S)
    (hC : CardC S) : type_of% @IGBlueprint.n11_4 := by
  intro k hk p hp hw
  obtain ⟨n, a, ha, h⟩ := hL k hk p hp hw
  refine ⟨n, a, ha, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L hL' hL0
  intro T hT
  obtain ⟨A, hA, hS⟩ := hL' T hT
  have hG : Given S p L T A := ⟨hL0, hA, hS⟩
  obtain ⟨M₁, D₁, G₁, hM₁, hD₁, hW1, hW2⟩ := hW k hk p hp hw L T A hG
  obtain ⟨M₂, D₂, G₂, _, _, hR1, hR2⟩ := hR k hk p hp hw L T A hG
  obtain ⟨M₀, D₃, _, hC1⟩ := hC k hk p hp hw L T A hG
  set M : ℝ := max (max M₁ M₂) (max M₀ 1) with hMdef
  have h1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h0 : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMM : M ≤ M*M := le_mul_of_one_le_left (zero_le_one.trans h3) h3
  have hM0 : 0 < M := zero_lt_one.trans_le h3
  set D₀ : ℝ := max (max D₁ D₂) D₃ with hDdef
  have d1 : D₁ ≤ D₀ := (le_max_left _ _).trans (le_max_left _ _)
  have d2 : D₂ ≤ D₀ := (le_max_right _ _).trans (le_max_left _ _)
  have d3 : D₃ ≤ D₀ := le_max_right _ _
  let G : Copy A → ℝ → Data := fun C D =>
    { B1 := (G₁ C D).B1, B2 := (G₂ C D).B2, L1 := (G₁ C D).L1, L2 := (G₂ C D).L2
      T1 := (G₁ C D).T1, T2 := (G₂ C D).T2
      finB1 := (G₁ C D).finB1, finB2 := (G₂ C D).finB2
      finL1 := (G₁ C D).finL1, finL2 := (G₂ C D).finL2 }
  refine ⟨A, hA, factorization_of hL0 ⟨M, D₀, G, hM0, hD₁.trans_le d1, ?_, ?_⟩⟩
  · intro C hc D hD hce
    have hW' := hW1 C hc D (d1.trans hD) hce
    have hR' := hR1 C hc D (d2.trans hD) hce
    refine ⟨hM p hp A L hL0 (fun e => (hA e).1) C D ((hD₁.trans_le d1).trans_le hD) hce,
      ?_, ?_, hC1 (M*M) (h0.trans hMM) C hc D (d3.trans hD) hce⟩
    · refine ⟨hW'.finK, hW'.redraw_meas, hW'.obs_meas, hW'.rec_meas, hW'.law, hW'.typ_meas,
        hW'.typ, fun x hx s hs => ?_⟩
      obtain ⟨u, l, ae⟩ := hW'.good x hx s hs
      exact ⟨u.trans h1, fun hx' => (one_div_le_one_div_of_le hM₁ h1).trans (l hx'), ae⟩
    · refine ⟨hR'.law, hR'.meas, fun t ht => ?_⟩
      obtain ⟨u, l⟩ := hR'.bound t ht
      exact ⟨u.trans h2, (one_div_le_one_div_of_le (by assumption) h2).trans l⟩
  · intro ε hε
    obtain ⟨R₁, hR₁, f1⟩ := hW2 ε hε
    obtain ⟨R₂, _, f2⟩ := hR2 ε hε
    refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _), fun C hc D hD hce => ?_⟩
    exact ⟨f1 _ (le_max_left _ _) C hc D (d1.trans hD) hce,
      f2 _ (le_max_right _ _) C hc D (d2.trans hD) hce⟩


end IGBlueprint.Root11_4
