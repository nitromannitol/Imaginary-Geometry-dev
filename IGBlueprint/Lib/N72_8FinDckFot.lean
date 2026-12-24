import IGBlueprint.Lib.N72_8FinDckFoA
import IGBlueprint.Lib.N72_8FinDckFoB
import IGBlueprint.Lib.N72_8FinFts

/-!
# Node 72.8, the deck lemma: the walk of the right bank through the foot

`footN`: at the critical weight, the passage of the right bank through the foot with the clauses of `VisitN`. ADAPTED COPY of `Kfl.footCrit_of_split` (and `Fts.critFoot_of_split`),
with `carryA`, `carryB` at the end. Open inputs: `FlankA`, `FlankB`, `SideP`, and the ground inputs `Open42_2L`, `StripLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T markedLaw markedWord banks shape)
open IGBlueprint.Lib.N72_4Fin (fut)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fkr IGBlueprint.Lib.N72_7Fin.Kfl

/-- **The right bank passes the foot**, at the critical weight, with the clauses of `VisitN`. -/
theorem footN (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (sA : FlankA) (sB : FlankB) (s5 : SideP) {p : ConeProfile} (hp : Fit p) (hc : p.c = crit p.K) {S : WalkTests}
    (hS : Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, N72_7Fin.Cur p S x d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → VisitN p S x d .right (banks p x .right) t := by
  have hK : 4 < p.K := hp.1.1
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hG : ∀ᵐ g ∂(Wc p.K).field p.K, g ∈ {g | (∀ Q v₀ v₁ : ℝ, ExtremeP (cp p.K g) Q v₀ v₁ → ∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) ∧
      (cp p.K g).trace ⊆ closure half} := by
    filter_upwards [walkedP_ae s5 Fkr.angleStep hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) (wc_legal hK)] with g a1 a2 using ⟨a1, a2.2.2⟩
  have hG' := Ftn.bare_ae h42 hK hS
  choose ρ hρ 𝒜 hm hu hA using fun n : ℕ => Kst.startP p hp hc _ hG _ (hn n)
  choose ρ' hρ' 𝒜' hm' hu' hA' using fun n : ℕ => Fst.startStep p hp _ hG' _ (hn n)
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), sA p hp hc, sB p hp hc, Kwc.wallCopy_of hL p hp hc, ae_all_iff.2 fun n : ℕ => Kmk.markovP p hp (𝒜 n) (hm n) (hu n),
    ae_all_iff.2 fun n : ℕ => Fmk.markovStep p hp _ (hn n) (𝒜' n) (hm' n) (hu' n)] with x h1 hxA hxB h2 h3 h3' hf hs d hd t ht e
  have hg := h1 hf
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  have e1 : (fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  by_cases hLt : Later (fut p x).1 d.foot
  · -- the copy of the foot is visited first
    have hFl := hxA hf d hF hLt
    obtain ⟨N, hN, h4⟩ := carryA hp hc hg hs hd (h2 hf d hF)
    obtain ⟨g, hgG, φ, e', V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Kgl.glueP p hp _ x hg d hF hFl (fun n => ⟨ρ n, hρ n, fun s hs t ht => by
      obtain ⟨-, l, -, hl⟩ := hFl
      obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs.1 t ht (hl s hs t ht).gap
      exact startsAt_sees ⟨v, a, b, c, hA n v h⟩⟩) N hN
    rw [e1] at h5
    exact h4 g φ e' V O Q v₀ v₁ σ₀ σ₁ hgG.2 h5 h6 (hgG.1 Q v₀ v₁ h5.extr) t ht e
  · -- the foot is visited first
    have hFl := hxB hf d hF hLt
    obtain ⟨N, hN, n1, n2, n3⟩ := Fnr.small_nhd hg hd
    obtain ⟨g, hgG, φ, e', V, O, q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Fnr.glueStep p hp _ x hg d hF hFl.1 hFl.2 (fun n => ⟨ρ' n, hρ' n, fun s hs t ht hgp => by
      obtain ⟨v, a, b, c, h⟩ := h3' n hf s hs t ht hgp
      exact Fnr.starts_sees ⟨v, a, b, c, hA' n v h⟩⟩) N hN
    rw [e1] at h5
    have hNr := Fnr.near_of hp hg hs hd n1 n2 n3 h5 h6
    exact carryB hg hs hd hgG.2 hNr (fun z hz => n1 _ (h6 ⟨z, hz, rfl⟩) (closure_mono h5.sub (h5.ext.2.image_closure ⟨z, hz, rfl⟩))) (hgG.1 q v₀ v₁ hNr.extr) ht e

end IGBlueprint.Lib.N72_8Fin.Dck
