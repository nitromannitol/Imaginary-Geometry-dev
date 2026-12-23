import IGBlueprint.Lib.N72_7FinFkrAsm

/-!
# Node 72.7, the foot at the critical weight: the repair of `FlankP`

After the collision the arc of the circle which is not yet visited can close from both sides. If the path visits `1 + q` before `q`, the foot is seen near `1 + q`, one turn down
(`FlankA`, the text of `FlankP` with this condition). If it visits `q` first, then `q` is a landing as above the critical weight (`FlankB`, the text of `FlankStep` with this
condition). `footCrit_of_split`: **`FootCrit` from both and the seven other parts, which are not changed.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open IGBlueprint.Lib.N72_7Fin.Fnr (Lan Flank)
open IGBlueprint.Lib.N72_7Fin.Fkr

/-- Each visit of the foot `q` is after a visit of `1 + q`. -/
def Later (r : Radial) (q : ℝ) : Prop := ∀ t : ℝ≥0, cv r t = q → ∃ t' < t, cv r t' = ((1 + q : ℝ) : ℂ)

/-- **The landings on the side of the mark**, if the copy of the foot is visited first. (Replaces `FlankP`.) -/
def FlankA : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d →
  Later (fut p x).1 d.foot → Flanks (fut p x).1 d.foot

/-- **The landings on the other side**, if the foot is visited first: as above the critical weight. (New.) -/
def FlankB : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d →
  ¬ Later (fut p x).1 d.foot → Continuous (fut p x).1.oneGap ∧
    ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ t, Lan (fut p x).1 s t → Flank (fut p x).1 t ((fut p x).1.oneGap t / fullTurn)

/-- **`FootCrit` from the two cases and the seven other parts.** `h42` is only used in the second case, by `Fot.sideStep`. -/
theorem footCrit_of_split (h42 : N72_2Fin.Open42_2L) (sA : FlankA) (sB : FlankB) (s2 : StartP) (s3 : MarkovP) (s4 : GlueP) (s5 : SideP) (s6 : AngleStep)
    (s7 : WallCopy) (s8 : CarryP) : FootCrit := fun p hp hc S hS => by
  have hK : 4 < p.K := hp.1.1
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hG : ∀ᵐ g ∂(Wc p.K).field p.K, g ∈ {g | (∀ Q v₀ v₁ : ℝ, ExtremeP (cp p.K g) Q v₀ v₁ → ∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) ∧
      (cp p.K g).trace ⊆ closure half} := by
    filter_upwards [walkedP_ae s5 s6 hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) (wc_legal hK)] with g a1 a2 using ⟨a1, a2.2.2⟩
  have hG' : ∀ᵐ g ∂(Word.bare).field p.K, g ∈ {g | (∀ q v₀ v₁ : ℝ, Fot.Extreme (Fot.bp p.K g) q v₀ v₁ → ∀ A, Fot.Outer (Fot.bp p.K g) q v₁ A → Fot.Walked p.K S g q A) ∧
      (Fot.bp p.K g).trace ⊆ closure half} := by
    filter_upwards [Fot.walked_ae Fot.turnStep (Fot.sideStep h42) hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) Fot.bare_ok] with g a1 a2 using ⟨a1, a2.2.2⟩
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => s2 p hp hc _ hG _ (hn n)
  choose ρ' hρ' 𝒜' hm' hu' hA' using fun n : ℕ => Fst.startStep p hp _ hG' _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), sA p hp hc, sB p hp hc, s7 p hp hc, ae_all_iff.2 fun n : ℕ => s3 p hp (𝒜 n) (hm n) (hu n),
    ae_all_iff.2 fun n : ℕ => Fmk.markovStep p hp _ (hn n) (𝒜' n) (hm' n) (hu' n)] with x h1 hxA hxB h2 h3 h3' hf hs d hd t ht e
  have hg := h1 hf
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  have e1 : (fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  by_cases hL : Later (fut p x).1 d.foot
  · -- the copy of the foot is visited first
    have hFl := hxA hf d hF hL
    obtain ⟨N, hN, h4⟩ := s8 p S x d hp hc hg hs hd (h2 hf d hF)
    obtain ⟨g, hgG, φ, e', V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := s4 p hp _ x hg d hF hFl (fun n => ⟨ρ n, hρ n, fun s hs t ht => by
      obtain ⟨-, l, -, hl⟩ := hFl
      obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs.1 t ht (hl s hs t ht).gap
      exact startsAt_sees ⟨v, a, b, c, hA n v h⟩⟩) N hN
    rw [e1] at h5
    exact h4 g φ e' V O Q v₀ v₁ σ₀ σ₁ hgG.2 h5 h6 (hgG.1 Q v₀ v₁ h5.extr) t ht e
  · -- the foot is visited first
    have hFl := hxB hf d hF hL
    obtain ⟨N, hN, n1, n2, n3⟩ := Fnr.small_nhd hg hd
    obtain ⟨g, hgG, φ, e', V, O, q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Fnr.glueStep p hp _ x hg d hF hFl.1 hFl.2 (fun n => ⟨ρ' n, hρ' n, fun s hs t ht hgp => by
      obtain ⟨v, a, b, c, h⟩ := h3' n hf s hs t ht hgp
      exact Fnr.starts_sees ⟨v, a, b, c, hA' n v h⟩⟩) N hN
    rw [e1] at h5
    have hNr := Fnr.near_of hp hg hs hd n1 n2 n3 h5 h6
    exact Fca.carryStepH p S x d hp hg hs hd g φ _ V O q v₀ v₁ σ₀ σ₁ hgG.2 hNr (hgG.1 q v₀ v₁ hNr.extr) t ht e

/-- **`FootStep` from `FlankStep` (above the critical weight) and the repaired parts.** -/
theorem footStep_of_split (h42 : N72_2Fin.Open42_2L) (s1 : Fnr.FlankStep) (sA : FlankA) (sB : FlankB) (s2 : StartP) (s3 : MarkovP) (s4 : GlueP) (s5 : SideP)
    (s6 : AngleStep) (s7 : WallCopy) (s8 : CarryP) : FootStep :=
  footStep_of_crit h42 s1 (footCrit_of_split h42 sA sB s2 s3 s4 s5 s6 s7 s8)

end IGBlueprint.Lib.N72_7Fin.Kfl
