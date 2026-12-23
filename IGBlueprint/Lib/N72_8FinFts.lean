import IGBlueprint.Lib.N72_8FinFtn
import IGBlueprint.Lib.N72_7FinKfl
import IGBlueprint.Lib.N72_7FinKst
import IGBlueprint.Lib.N72_7FinKmk
import IGBlueprint.Lib.N72_7FinKgl
import IGBlueprint.Lib.N72_7FinKan
import IGBlueprint.Lib.N72_7FinKwc
import IGBlueprint.Lib.N72_7FinKcr

/-!
# The foot in 72.7 and 72.8 from the parts which are still open

All proved parts are filled in. `critFoot_of_split`, `footRun_of_split`: the clause on the constant (72.8). `footStep_of_open`: the passage through the foot (72.7).
Open are `FlankStep` (above the critical weight), `FlankA`, `FlankB`, `SideP` (at the critical weight), and the ground inputs `Open42_2L` and `StripLaw`;
`stripLaw_of_nodes` gives `StripLaw` from the open nodes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Fts

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_4Fin (fut)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fkr IGBlueprint.Lib.N72_7Fin.Kfl
open IGBlueprint.Lib.N72_8Fin.Ftn (CritFoot)

/-- `StripLaw` from the open nodes, as in `Kwc.wallCopy_of_nodes`. -/
theorem stripLaw_of_nodes (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : N72_3Fin.Roo.StripLaw :=
  N72_3Fin.Roo.stripLaw_of (N72_3Fin.Roo.highLaw_of hs h2 h25 h35 h42 h46) (N72_3Fin.Roo.lowLaw_of hs h2 h3 h4 h35)

/-- **`CritFoot` from the two cases, `SideP` and the ground inputs.** The proof of `Kfl.footCrit_of_split`, with the clause on the open disk of the collision. -/
theorem critFoot_of_split (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (sA : FlankA) (sB : FlankB) (s5 : SideP) : CritFoot := fun p hp hc S hS => by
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
    obtain ⟨N, hN, h4⟩ := Kcr.carryR p S x d hp hc hg hs hd (h2 hf d hF)
    obtain ⟨g, hgG, φ, e', V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Kgl.glueP p hp _ x hg d hF hFl (fun n => ⟨ρ n, hρ n, fun s hs t ht => by
      obtain ⟨-, l, -, hl⟩ := hFl
      obtain ⟨v, a, b, c, h⟩ := h3 n hf s hs.1 t ht (hl s hs t ht).gap
      exact startsAt_sees ⟨v, a, b, c, hA n v h⟩⟩) N hN
    rw [e1] at h5
    exact (h4 g φ e' V O Q v₀ v₁ σ₀ σ₁ hgG.2 h5 h6 (hgG.1 Q v₀ v₁ h5.extr) t ht e).zero
  · -- the foot is visited first
    have hFl := hxB hf d hF hLt
    obtain ⟨N, hN, n1, n2, n3⟩ := Fnr.small_nhd hg hd
    obtain ⟨g, hgG, φ, e', V, O, q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := Fnr.glueStep p hp _ x hg d hF hFl.1 hFl.2 (fun n => ⟨ρ' n, hρ' n, fun s hs t ht hgp => by
      obtain ⟨v, a, b, c, h⟩ := h3' n hf s hs t ht hgp
      exact Fnr.starts_sees ⟨v, a, b, c, hA' n v h⟩⟩) N hN
    rw [e1] at h5
    have hNr := Fnr.near_of hp hg hs hd n1 n2 n3 h5 h6
    exact (Ftn.carryRun hg hs hd hgG.2 hNr (hgG.1 q v₀ v₁ hNr.extr) ht e).zero

/-- **`FootRun` from the open parts.** -/
theorem footRun_of_split (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (s1 : Fnr.FlankStep) (sA : FlankA) (sB : FlankB) (s5 : SideP) : Inn.FootRun :=
  Ftn.footRun_of h42 s1 (critFoot_of_split h42 hL sA sB s5)

/-- **`FootStep` from the open parts.** -/
theorem footStep_of_open (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (s1 : Fnr.FlankStep) (sA : FlankA) (sB : FlankB) (s5 : SideP) : FootStep :=
  footStep_of_split h42 s1 sA sB Kst.startP Kmk.markovP Kgl.glueP s5 Fkr.angleStep (Kwc.wallCopy_of hL) Kca.carryP

end IGBlueprint.Lib.N72_8Fin.Fts
