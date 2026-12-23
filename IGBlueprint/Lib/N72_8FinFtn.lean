import IGBlueprint.Lib.N72_8FinFtnCar
import IGBlueprint.Lib.N72_7FinFkrAsm
import IGBlueprint.Lib.N72_8FinInnAsm

/-!
# Node 72.8, `FootRun`: the assembly

`footRun_of`: `FootRun` from `FlankStep` (above the critical weight) and `CritFoot` (at the critical weight). `footRun_of_near`: from `NearStep` for all weights.
`critFoot_of_parts`: `CritFoot` from the eight parts of `FootCrit`, with `CarryR` for `CarryP`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ftn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fkr
open IGBlueprint.Lib.N72_8Fin.Inn

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {e : ℝ}

theorem OffRun.zero (h : OffRun S p x d s e) : Zero S p x d s e := by
  obtain ⟨l, hl, r, hr, h⟩ := h
  exact ⟨l, hl, r, hr, h.mono (subset_univ _) Subset.rfl fun _ _ => Subset.rfl⟩

theorem OffRun.visit (h : OffRun S p x d s e) : Visit p S x s (banks p x s) e := by
  obtain ⟨l, hl, r, hr, h⟩ := h
  exact ⟨l, hl, r, hr, h.passes fun z hz t ht => hz ⟨t, ht.symm⟩⟩

/-- **`CarryR` gives `CarryP`.** -/
theorem carryP_of (h : CarryR) : CarryP := fun p S x d hp hc hg hs hd hw => by
  obtain ⟨N, hN, h1⟩ := h p S x d hp hc hg hs hd hw
  exact ⟨N, hN, fun g φ a V O Q v₀ v₁ σ₀ σ₁ hX h2 h3 h4 t ht e => (h1 g φ a V O Q v₀ v₁ σ₀ σ₁ hX h2 h3 h4 t ht e).visit⟩

/-- The tested walks of the bare path and its place in the closed half-plane, almost surely. -/
theorem bare_ae (h42 : N72_2Fin.Open42_2L) {K : ℝ} (hK : 4 < K) (hS : Full (dual K) S) : ∀ᵐ g ∂(Word.bare).field K,
    g ∈ {g | (∀ q v₀ v₁ : ℝ, Fot.Extreme (Fot.bp K g) q v₀ v₁ → ∀ A, Fot.Outer (Fot.bp K g) q v₁ A → Fot.Walked K S g q A) ∧ (Fot.bp K g).trace ⊆ closure half} := by
  filter_upwards [Fot.walked_ae Fot.turnStep (Fot.sideStep h42) hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < K) Fot.bare_ok] with g a1 a2 using ⟨a1, a2.2.2⟩

/-- **`FootRun` from `NearStep`** for all weights. -/
theorem footRun_of_near (h42 : N72_2Fin.Open42_2L) (h : Fot.NearStep) : FootRun := fun p hp S hS => by
  filter_upwards [h p hp _ (bare_ae h42 hp.1.1 hS) S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hf hs d hd t ht e
  obtain ⟨g, hG, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hf hs d hd
  exact (carryRun (hg hf) hs hd hG.2 hN (hG.1 q v₀ v₁ hN.extr) ht e).zero

/-- **`FootRun` from `FlankStep` and `CritFoot`.** -/
theorem footRun_of (h42 : N72_2Fin.Open42_2L) (s1 : Fnr.FlankStep) (h : CritFoot) : FootRun := fun p hp S hS => by
  rcases (N72_3Fin.crit_le hp).eq_or_lt with hc | hc
  · exact h p hp hc.symm S hS
  filter_upwards [near_ae s1 Fst.startStep Fmk.markovStep hp hc (bare_ae h42 hp.1.1 hS) S, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x hx hg hf hs d hd t ht e
  obtain ⟨g, hG, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hf hs d hd
  exact (carryRun (hg hf) hs hd hG.2 hN (hG.1 q v₀ v₁ hN.extr) ht e).zero

/-- **`CritFoot` from the eight parts of `FootCrit`**, with `CarryR` for `CarryP`. -/
theorem critFoot_of_parts (s1 : FlankP) (s2 : StartP) (s3 : MarkovP) (s4 : GlueP) (s5 : SideP) (s6 : AngleStep) (s7 : WallCopy) (s8 : CarryR) : CritFoot := fun p hp hc S hS => by
  have hK : 4 < p.K := hp.1.1
  have hG : ∀ᵐ g ∂(Wc p.K).field p.K, g ∈ {g | (∀ Q v₀ v₁ : ℝ, ExtremeP (cp p.K g) Q v₀ v₁ → ∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) ∧
      (cp p.K g).trace ⊆ closure half} := by
    filter_upwards [walkedP_ae s5 s6 hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) (wc_legal hK)] with g a1 a2 using ⟨a1, a2.2.2⟩
  filter_upwards [spotP_ae s1 s2 s3 s4 hp hc hG, s7 p hp hc, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x h1 h2 h3 hf hs d hd t ht e
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  obtain ⟨N, hN, h4⟩ := s8 p S x d hp hc (h3 hf) hs hd (h2 hf d hF)
  obtain ⟨g, hg, φ, e', V, O, Q, v₀, v₁, σ₀, σ₁, h5, h6⟩ := h1 hf d hF N hN
  exact (h4 g φ e' V O Q v₀ v₁ σ₀ σ₁ hg.2 h5 h6 (hg.1 Q v₀ v₁ h5.extr) t ht e).zero

end IGBlueprint.Lib.N72_8Fin.Ftn
