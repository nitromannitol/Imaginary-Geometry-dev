import IGBlueprint.Lib.N69_1FinRchAsm
import IGBlueprint.Lib.N69_1FinRchCel
import IGBlueprint.Lib.N69_1Fin

/-!
# Node 69.1 with programs that reach their tests

`strongA_of`: 69.1 for every alphabet (`Alph A`), with the further clause `exhausts`, for one family `W`. `n69_1_strong`: the case of the rational angles, that is
the frozen statement and the further clause for the same `W`. `n69_1_mirror`: the mirrored alphabet. All from 66.3, 42.2 and 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd pos)
open IGBlueprint.Lib.N48_4Fin (sgn law_signed)
open IGBlueprint.Lib.N69_4Fin (low_part)
open IGBlueprint.Lib.N69_1Fin (Pf Agr ctr Grm trn lo up md crvB Om crvB_simple crvB_ends cll exists_typ held_law ctr_mem plane_ae bnk_ae start_of Gaps gapStep openStep_of stem_used)

variable {A : Set ℝ} {K θ : ℝ} {u : ℂ} {m n : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ}

/-- **The threads near the target** (deterministic). -/
theorem threads_of {D : HitBook} {w : Word} {g : HField} {Tq : Set HField} {Gc : HField → Curve} {x₀ : WPField (sd (dual K)).r} {V : Window} {t₀ : ℝ}
    (hK : 4 < K) (hθ : θ ∈ A) (hTq : ∀ f e, f ∈ Tq → shift f e ∈ Tq → e = 0) (hX : (fullLift K w u g).finish = pt 0) (P : Pf K u Tq Gc θ x₀)
    (hA : Agr (sd (dual K)).r (ctr u) t₀ V (centeredOut (dual K) g) x₀.rep) (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V)
    (G : Grm u (geometricBanks K w u g) (fullLift K w u g) (trn n (lo K x₀)) (trn n (up K x₀)) m b T T' κ) (R₀ : ℝ) :
    ∃ R < R₀, (∀ r ≤ R, deck n (md K θ x₀ r) ∈ Om u) ∧ ∃ x ∈ commonInterior (geometricBanks K w u g),
      Threads A D K w u (· ∈ Tq) θ g x (crvB u (deck n ∘ md K θ x₀) R) := by
  have M := P.pg.mid.trn P.sht.la P.sht.lc n
  obtain ⟨Q, hQ⟩ := (M.lk.lo.eventually_lt_atBot b).exists_forall_of_atBot
  obtain ⟨B, hB⟩ := low_part M.lk (min Q R₀)
  obtain ⟨x, τ, hx, hτ⟩ := G.early hX B
  obtain ⟨h1, h2⟩ := G.meet hx
  obtain ⟨R, hR⟩ := G.at_con M h2
  have hRl := hB R (by rw [hR]; exact hτ)
  have hb : ∀ r ≤ R, ((deck n ∘ md K θ x₀) r).re < b := fun r hr => hQ r (hr.trans (hRl.le.trans (min_le_left _ _)))
  have hO : ∀ r ≤ R, (deck n ∘ md K θ x₀) r ∈ Om u := fun r hr => G.om _ (hb r hr)
  refine ⟨R, hRl.trans_le (min_le_right _ _), hO, x, G.common hx, crvB_simple G.hu M.lk hO, (crvB_ends G.hu M.lk hO).1,
    (crvB_ends G.hu M.lk hO).2.trans (by rw [hR]; exact h1), fun d hd => ?_⟩
  have h00 : (geometricBanks K w u g .left).run 0 = pt 0 := ((G.occ.1.1.1 .left).2.1).trans hX
  refine G.thr h00 M hx hR hb (Y := fun C => (wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f) fun C hC => ?_
  obtain ⟨l, e, E, -⟩ := G.erl hx hC
  have hc := hd C hC
  obtain ⟨v1, v2, -, -, v5⟩ := hc.valid
  have hp := held_in hθ
  exact ⟨(d C).f, v1, cll hK hTq P.pg G E v1 v2 v5 hc.typ hV hA (hc.good.simple _ hp) (hc.good.start _ hp) (hc.good.finish _ hp)
    ((hc.good.chord _ hp).trans hc.good.half)⟩

/-- `GermStep` for the alphabet, from the stems of the banks. -/
theorem germ_of [Alph A] (h66 : N56_9Fin.Used66_3) (hK : narrow K) : ∃ Q : HField → Prop, (∀ᵐ h ∂(criticalPair K).field K, Q h) ∧
  ∀ (D : HitBook) (w : Word) (u : ℂ), D.valid → w.branching K → u ∈ H → ∀ θ ∈ A,
    ∀ᵐ g ∂w.field K, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads A D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t := by
  obtain ⟨Tq, hTm, hT1, hT2⟩ := exists_typ (N37_3A.harmonic_mean (criticalPair K) K)
  refine ⟨(· ∈ Tq), hT1, fun D w u hD hw hu θ hθ => ?_⟩
  have hθ' := Alph.strict hθ
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  obtain ⟨Gc, hGc, hl⟩ := held_law hK.1 hθ'
  have hTq : ∀ᵐ g ∂(gapHeights (dual K)).law, sgn K g ∈ Tq := by
    have h1 : ∀ᵐ f ∂(gapHeights (dual K)).law.map (sgn K), f ∈ Tq := by rw [law_signed hK]; exact hT1
    exact ae_of_ae_map (N48_4Fin.meas_sgn K).aemeasurable h1
  have hP := plane_ae (u := u) hK hθ' hTq hGc (hl.mono fun g a => ⟨a.1, a.2.1⟩)
  have hg := N64_3Fin.ae_good (θ := θ - π) hk (N47_2Fin.outerSteps_valid K w) (ctr_mem hu)
  filter_upwards [bnk_ae h66 hK hw hu hP, N65_4Fin.out_ae w hg, (h66 K w u hK hw hu).1.2.2] with g a1 a2 a3
  obtain ⟨x₀, V, n, b, T, T', κ, P, hA, hV, G, hgo⟩ := a1
  obtain ⟨-, hX, -, -, -⟩ := a3.1
  have M := P.pg.mid.trn P.sht.la P.sht.lc n
  obtain ⟨R₀, hR₀⟩ := start_of hu a2 hgo M.lk fun r => (N29_5Fin.exp_deck n _).trans (P.emd r)
  obtain ⟨R, hR, hO, x, hx, hT⟩ := threads_of (D := D) hK.1 hθ hT2 hX P hA hV G R₀
  exact ⟨x, hx, _, hT, hR₀ R hR hO⟩

/-- **69.1 for every alphabet**, with the clause that the programs which reach their tests are dense. -/
theorem strongA_of (A : Set ℝ) [Alph A] (h66 : Open66_3) (h42 : Open42_2) (h35 : N36_2Fin.Open35_3) : StrongA A := by
  intro D K w u hK hw hu hD
  obtain ⟨Q, hQ, hθ⟩ := germ_of (A := A) (stem_used h66) hK
  have h1 := cell_ae (A := A) h66 h42 D hK hw hu hQ
  have h2 : ∀ᵐ g ∂w.field K, ∀ θ ∈ A, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads A D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t :=
    (ae_ball_iff (Alph.count (A := A))).2 fun θ h => hθ D w u hD.1 hw hu θ h
  filter_upwards [h1, h2, openStep_of h66 h35 K w u hK hw hu, (h66 K w u hK hw hu).1.2.2] with g g1 g2 g3 g4
  have h3 : ∀ C, ∃ d, C ∈ Gaps (geometricBanks K w u g) → Cell A D K w u Q g C d := fun C => by
    by_cases h : C ∈ Gaps (geometricBanks K w u g)
    · obtain ⟨x, hx, hB⟩ := id h
      obtain ⟨d, hd⟩ := g1 x hx C hB
      exact ⟨d, fun _ => hd⟩
    · exact ⟨⟨id, fun _ _ => 0, wallB K⟩, fun h' => absurd h' h⟩
  choose d hd using h3
  exact (⟨g4.1, hd⟩ : Site A D K w u Q g d).all g2 g3

/-- **69.1 of the node together with the further clause**, for one family `W`. -/
theorem n69_1_strong (h66 : Open66_3) (h42 : Open42_2) (h35 : N36_2Fin.Open35_3) :
    ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H) (_hD : D.forProfile w u),
      ∀ᵐ g ∂w.field K, ∃ W, N69_1Fin.reachCommon D K w u g W ∧
        (∀ x ∈ N69_1Fin.commonInterior (geometricBanks K w u g), N69_1Fin.precedingRead D K w u g W x) ∧
        ∀ x ∈ N69_1Fin.commonInterior (geometricBanks K w u g), ∀ p ∈ HitProgram.dictionary D,
          ((W p).through {x}).trace ⊆ closure (⋃ q ∈ HitProgram.dictionary D,
            ⋃ (_ : N47_4Fin.reached D (((W q).through {x}).map (coverDisk u)) q.tests), ((W q).through {x}).trace) :=
  fun D K w u hK hw hu hD => (strongA_of rationalAngles h66 h42 h35 D K w u hK hw hu hD).mono fun _ ⟨W, h1, h2⟩ =>
    ⟨W, h1, fun x hx => (h2 x hx).1, fun x hx => (h2 x hx).2⟩

/-- **The mirrored alphabet.** -/
theorem n69_1_mirror (h66 : Open66_3) (h42 : Open42_2) (h35 : N36_2Fin.Open35_3) : StrongA ((fun θ => 2 * π - θ) '' rationalAngles) :=
  strongA_of _ h66 h42 h35

/-- The strong form contains the node. -/
theorem statement_of_strong (h : StrongA rationalAngles) : N69_1Fin.Statement := fun D K w u hK hw hu hD =>
  (h D K w u hK hw hu hD).mono fun _ ⟨W, h1, h2⟩ => ⟨W, h1, fun x hx => (h2 x hx).1⟩

end IGBlueprint.Lib.N69_1Rch
