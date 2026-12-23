import IGBlueprint.Lib.N72_7FinAbnDefs
import IGBlueprint.Lib.N72_7FinAbvAsm
import IGBlueprint.Lib.N72_7FinAbsAsm
import IGBlueprint.Lib.N72_7FinAbf

/-!
# Node 72.7, `AboveStep` from the parts for late cuts

`aboveStep_of_near`: `AboveStep` from `AbvField` (proved), `AbvSideN`, `AbvTurnN`. `abvSideN_of`: `AbvSideN` from `AbsCut`, `AbsNear` and `AbsBankN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated mE)

/-- **`AboveStep` from the parts for late cuts.** -/
theorem aboveStep_of_near (h1 : AbvField) (h2 : AbvSideN) (h3 : AbvTurnN) : AboveStep := by
  intro p hp hc S hS
  obtain ⟨A, hA, h2'⟩ := h2 p hp hc
  have hS' := hS (flat p) lft (flat_valid p) lft_valid (flat_permits hp hc)
  filter_upwards [h1 p hp hc (A ∩ S (flat p) lft) (hA.and hS'), h2' S hS, h3 p hp hc S hS] with x a1 a2 a3 hf hs d hd t ht e
  obtain ⟨v₀, hv₀, a4⟩ := a3 hf hs d hd t ht e
  obtain ⟨v, y, ρ, f, hv1, hv, hN, hl, h4⟩ := a2 hf hs d hd t ht e v₀ hv₀
  obtain ⟨a, ha, hb, h5⟩ := a4 v y ρ f hv1 hv hN hl
  obtain ⟨G, hG, hGe⟩ := a1 v y ρ f a hv hN ha hb
  obtain ⟨hR, hRc, l, hl, r, hr, q, w, hq, hqw, hw, k1, k2⟩ := h4 a ha hb G hG.1 hGe
  refine ⟨l, hl, r, hr, f '' half, f, a, flat p, lft, pt '' Metric.ball 0 (1 / 4), cap, G, hN.chart, hN.sub, hN.inj, ha, flat_valid p, lft_valid,
    flat_permits hp hc, fun z _ u hu => absurd hu (hN.real (N72_3Fin.real_cl z) u), fun z u hu => absurd hu (hN.real (N72_3Fin.real_cl z) u),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball, cap_ball, hG.2, hGe, 0, by simp [lft], fun i hi => ?_, 0, ⟨le_rfl, zero_le_one⟩, q,
    ⟨hq, hqw.le.trans hw⟩, w, ⟨hqw.le, hw⟩, ?_, k1, k2, h5 _ hR hRc l hl r hr q w hq hqw hw k2⟩
  · have h6 : i = foreverTurn Side.left.θ .left := List.mem_singleton.1 hi
    rw [h6]; show Side.left.θ = Side.left.θ + π - π; ring
  · exact (part_const hRc.1).trans (take_zero p G).symm

theorem aboveStep_of_late (h2 : AbvSideN) (h3 : AbvTurnN) : AboveStep := aboveStep_of_near abvField h2 h3

/-! ### The relations to the old texts -/

theorem abvTurnN_of_turn (h : AbvTurn) : AbvTurnN := by
  intro p hp hc S hS
  filter_upwards [h p hp hc S hS, N72_3Fin.pairStep p hp _ ((N72_3Fin.ae_all N72_3Fin.used72 hp).mono fun r h => h.2.pos)] with x hx hT hf hs d hd t ht e
  exact ⟨0, hT, fun v y ρ f _ => hx hf hs d hd t ht e v y ρ f⟩

theorem abvSide_of_sideN (h : AbvSideN) : AbvSide := by
  intro p hp hc
  obtain ⟨A, hA, h1⟩ := h p hp hc
  refine ⟨A, hA, fun S hS => ?_⟩
  filter_upwards [h1 S hS, N72_3Fin.pairStep p hp _ ((N72_3Fin.ae_all N72_3Fin.used72 hp).mono fun r h => h.2.pos)] with x hx hT hf hs d hd t ht e
  obtain ⟨v, y, ρ, f, -, h2⟩ := hx hf hs d hd t ht e 0 hT
  exact ⟨v, y, ρ, f, h2⟩

/-- **`AbvSideN` from its three parts.** -/
theorem abvSideN_loc (h1 : AbsCut) (h2 : AbsLoc) (h3 : AbsBankN) : AbvSideN := by
  intro p hp hc
  have h2' : ∀ ρ : ℚ, ∃ (A : Set HField) (Q : Set ((Word × ℝ) × HField)), (∀ᵐ G ∂(flat p).law, G ∈ A) ∧ (0 < ρ → ρ < 1 → Wide p.K Q ∧
      (∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
      ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → ((w, τ), g) ∈ Q → ∃ L, SideOk p ρ A w τ g L) := fun ρ => by
    by_cases h : 0 < ρ ∧ ρ < 1
    · obtain ⟨A, hA, Q, hQ⟩ := h2 p hp hc ρ h.1 h.2
      exact ⟨A, Q, hA, fun _ _ => hQ⟩
    · exact ⟨univ, ∅, ae_of_all _ fun _ => mem_univ _, fun a b => absurd ⟨a, b⟩ h⟩
  choose A Q hA hQ using h2'
  refine ⟨⋂ ρ, A ρ, (ae_all_iff.2 hA).mono fun G hG => mem_iInter.2 hG, fun S hS => ?_⟩
  have h4 : ∀ᵐ x ∂markedLaw p, ∀ ρ : ℚ, 0 < ρ → ρ < 1 → ∀ (v : ℚ≥0) (y : ℚ) (f : SphereMap) (s : ℝ≥0), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f →
      Beyond p x v y ρ → Alive x v y ρ s → ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ Clean p w ρ τ ∧ ((w, τ), g) ∈ Q ρ ∧ Starts p.K x v y τ s w g ∧
        ∀ a, Lift H (localCoord f) a → boundaryValue (N72_5Fin.passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
          Reads (dual p.K) ρ τ (restrictField cap (N72_5Fin.passageField p x f a)) g := by
    refine ae_all_iff.2 fun ρ => ?_
    by_cases h : 0 < ρ ∧ ρ < 1
    · obtain ⟨q1, q2, -⟩ := hQ ρ h.1 h.2
      exact (h1 p hp hc ρ h.1 h.2 (Q ρ) q1 q2).mono fun x hx _ _ => hx
    · exact ae_of_all _ fun x a b => absurd ⟨a, b⟩ h
  filter_upwards [h4, h3 p hp hc S hS] with x a1 a2 hf hs d hd t ht e v₀ hv₀
  obtain ⟨v, y, ρ, f, s, hv1, hv, hρ1, hN, hB, hL, hA', h5⟩ := a2 hf hs d hd t ht e v₀ hv₀
  have hρ0 : 0 < ρ := by exact_mod_cast hN.pos
  obtain ⟨w, τ, g, hw, hC, hg, hS', hR⟩ := a1 ρ hρ0 hρ1 v y f s hv hN hB hA'
  obtain ⟨L, ⟨R', g1⟩, g2⟩ := (hQ ρ hρ0 hρ1).2.2 w τ g hw hC hg
  obtain ⟨l, hl, r, hr, c, hc', k1, k2⟩ := h5 w τ g hw hC hS' L R' g1
  refine ⟨v, y, ρ, f, hv1, hv, hN, hL, fun a ha hb G hG hGe => ?_⟩
  obtain ⟨m1, m2, m3⟩ := g2 G (mem_iInter.1 hG ρ) (hGe ▸ hR a ha hb)
  obtain ⟨σ, hσ, m4, m5⟩ := m3 c hc' k1
  obtain ⟨q, hq, m6⟩ := k2 _ m1 m2 σ hσ m4 m5
  refine ⟨m1, m2, l, hl, r, hr, q, σ, hq.1, hq.2, hσ.2, ?_, m6⟩
  refine Subset.trans ?_ m4
  rw [N15_1.trace_part _ hq.1 hq.2.le hσ.2, N15_1.trace_part _ le_rfl hσ.1.le hσ.2]
  exact image_mono (Icc_subset_Icc hq.1 le_rfl)

theorem abvSideN_of (h1 : AbsCut) (h2 : AbsNear) (h3 : AbsBankN) : AbvSideN := abvSideN_loc h1 (absLoc_of h2) h3

end IGBlueprint.Lib.N72_7Fin
