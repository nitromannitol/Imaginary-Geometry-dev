import IGBlueprint.Lib.N72_8FinTsnAsm
import IGBlueprint.Lib.N72_8FinRidWin
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 72.8, `TurnCone`: the text needs a repair (U8TTC)

`TurnCone` asks for a gap `gp ∈ (0, 2 lam)` for EVERY full set `E`. But `CutAtT` does not fix the field of the stage: the lift `Receiver.arg` is only fixed up to full turns, so with
`(w, Y, g)` also `(w, Y, g - 2πn chi)` stands at the cut (`cutAtT_turn`). A full set `E` may have all these samples (the word of the stage does not open with `0 | 0`, so nothing else in the
text sees them), and then the gap is the true one plus `2πn chi`, which is not below `2 lam`. The missing fact is that the field of a sample has the boundary heights of its word.

* `TurnConeE`: the repaired text. A full set `E₁` is chosen before, and `E` is below it (as `S₀` for the walks).
* `turnConeE_of`: the old text gives the new one. `turnSeenT_of_parts'`: the assembly with the new text; the other eight texts are unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- **The cut stage does not fix the field of the stage**: a multiple of `2π chi` can be taken off. -/
theorem cutAtT_turn {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {X : Curve} {t : ℝ} {w : Word} {e : ℕ → ℝ} {g : HField} {Y : Stage}
    (h : CutAtT p S x d s X t ⟨w, e, g, Y⟩) (n : ℤ) : CutAtT p S x d s X t ⟨w, e, shift g (-(2 * π * n * chi (dual p.K))), Y⟩ := by
  obtain ⟨R, q, W, l, r, σ, ν, h⟩ := h
  refine ⟨⟨R.center, R.radius, R.s, R.F, fun z => R.arg z + 2 * π * n⟩, q, W, l, r, σ, ν, ?_⟩
  have hin : InjOn (localCoord R.F) (points R.cap) := fun z hz z' hz' e => by
    obtain ⟨u, -, hu⟩ := h.into ⟨z, hz, rfl⟩
    obtain ⟨u', -, hu'⟩ := h.into ⟨z', hz', rfl⟩
    have e1 : u = u' := by
      have h1 : localCoord R.F z = u := by show value (R.F (pt z)) = u; rw [← hu]; rfl
      have h2 : localCoord R.F z' = u' := by show value (R.F (pt z')) = u'; rw [← hu']; rfl
      rw [← h1, ← h2, e]
    exact N62_8Fin.pt_inj (h.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨z', hz', rfl⟩) (by rw [← hu, ← hu', e1]))
  have hmp : MapsTo (localCoord R.F) (points R.cap) (points W) := fun z hz => by
    obtain ⟨u, hu, e⟩ := h.into ⟨z, hz, rfl⟩
    have : localCoord R.F z = u := by show value (R.F (pt z)) = u; rw [← e]; rfl
    rw [this]; exact hu
  have hcap : R.cap ≤ hWin := fun z hz => (interior_subset hz).1
  have hf : restrictField R.cap (shift g (-(2 * π * n * chi (dual p.K)))) =
      coordField R.cap (localCoord R.F) (fun z => R.arg z + 2 * π * n) (chi (dual p.K)) (shift (Goi.plane p x W) (s.θ * chi (dual p.K))) := by
    have h0 : restrictField R.cap g = coordField R.cap (localCoord R.F) R.arg (chi (dual p.K)) (shift (Goi.plane p x W) (s.θ * chi (dual p.K))) := h.fld
    rw [N29_12Fin.restrict_shift hcap, h0]
    have h2 := N21_2Fin.pullAdd_shift (f := localCoord R.F) (g := fun z => -chi (dual p.K) * R.arg z) (g' := fun z => -chi (dual p.K) * (R.arg z + 2 * π * n)) h.diff hin hmp
      (continuousOn_const.mul h.lift.1) (s.θ * chi (dual p.K)) (2 * π * n * chi (dual p.K)) (fun z _ => by ring) (Goi.plane p x W)
    have h3 := N21_2Fin.pullAdd_shift (f := localCoord R.F) (g := fun z => -chi (dual p.K) * R.arg z) (g' := fun z => -chi (dual p.K) * R.arg z) h.diff hin hmp
      (continuousOn_const.mul h.lift.1) (s.θ * chi (dual p.K)) 0 (fun z _ => by ring) (Goi.plane p x W)
    unfold coordField
    rw [h2, h3]
    refine N25_2.fld_ext fun φ => ?_
    simp only [N25_2Pin.shift_apply]
    ring
  exact { h with lift := Goi.lift_turn h.lift n, fld := hf }

theorem fullS_inter {k : ℝ} {E E' : Set StS} (h : FullS k E) (h' : FullS k E') : FullS k (E ∩ E') :=
  ⟨h.1.inter h'.1, fun w hw => by filter_upwards [h.2 w hw, h'.2 w hw] with z a b using ⟨a, b⟩⟩

/-- **`TurnCone`, repaired**: the samples are in a full set `E₁` chosen before (fields with the boundary heights of a ready word, simple paths from `0`). -/
def TurnConeE : Prop := ∀ p, Fit p → ∃ ℋ 𝒟 : Set ℝ, ℋ.Countable ∧ 𝒟.Countable ∧ ∃ E₁, FullS (dual p.K) E₁ ∧ ∀ E, FullS (dual p.K) E → E ⊆ E₁ →
  ∀ S : WalkTests, Full (dual p.K) S →
  (∀ b u, S b u ⊆ cutTest E (dual p.K) b u) → AtCur p S fun x d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False →
    (∀ z : ℝ, (banks p x s).run t = realPt z → ¬p.realMark z) → ∀ w Y g, (w, (Y, g)) ∈ E → ∀ e : ℕ → ℝ, CutAtT p S x d s (banks p x s) t ⟨w, e, g, Y⟩ →
      ∃ w₁ X₁ h, (w₁, (X₁, h)) ∈ E ∧ ∃ gp ∈ 𝒟, 0 < gp ∧ gp < 2 * lam (dual p.K) ∧ ∃ Γ a r q T₁ t₀ t₁ y₀ ν,
        CapSlit (dual p.K) gp ℋ w₁ X₁ h w Y g Γ a r q T₁ t₀ t₁ y₀ ν ∧
        ∀ E₀ : Set StS, (∃ w' X' h', (w', (X', h')) ∈ E₀ ∧ ∃ Φ a' x₀ ρ ε κ, Φ x₀ = Γ y₀ ∧
          RealRide (dual p.K) (W := hWin) (shift h (-gp)) (fun o => Γ (value (Y.path.run o))) t₀ w' X' h' Φ a' 0 x₀ ρ ε κ) → RideAt p E₀ x s (banks p x s) t

theorem turnConeE_of (h : TurnCone) : TurnConeE := by
  intro p hp
  obtain ⟨ℋ, 𝒟, c1, c2, k⟩ := h p hp
  exact ⟨ℋ, 𝒟, c1, c2, univ, ⟨MeasurableSet.univ, fun _ _ => Eventually.of_forall fun _ => mem_univ _⟩, fun E hE _ => k E hE⟩

/-- **The assembly with the repaired text.** -/
theorem turnSeenT_of_parts' (h1 : TurnLaw) (h2 : CutSample) (h3 : TubePartner) (h4 : LocalGo) (h5 : TubeExists) (h6 : TurnPlane) (h7 : TurnConeE) (h8 : SeenReal)
    (h9 : LandMark) : TurnSeenT := by
  intro p hp w P hF S' hS'
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  have hfin := hF.fin
  obtain ⟨E₀, hE₀, k8⟩ := h8 h3 h4 h5 p hp S' hS'
  obtain ⟨ℋ, 𝒟, c1, c2, E₁, hE₁, k7⟩ := h7 p hp
  obtain ⟨E₂, hE₂, k6⟩ := h6 h1 h3 h4 h5 _ hk E₀ hE₀ ℋ 𝒟 c1 c2
  have hE := fullS_inter hE₂ hE₁
  refine ⟨cutTest (E₂ ∩ E₁) (dual p.K), h2 _ hk _ hE, fun n => {y | (w n, ((heldS (dual p.K) (w n, 0) y.2).X, y.2)) ∈ E₂ ∩ E₁}, fun n => held_full hE (hF.held n),
    fun S hS hle => ?_⟩
  filter_upwards [k7 _ hE inter_subset_right S hS hle, k8 S hS, h9 p hp S hS] with x a7 a8 a9 hf hs d hd s t ht hr n g hg hc
  have hm := a9 hf hs d hd s t ht hr
  obtain ⟨w₁, X₁, h, m1, gp, g0, g1, g2, Γ, a, r, q, T₁, t₀, t₁, y₀, ν, hC, back⟩ := a7 hf hs d hd s t ht hr hm (w n) _ g hg 0 hc
  exact a8 hf hs d hd s t ht hr hm (back E₀ (k6 _ _ _ _ _ _ m1.1 hg.1 gp g0 g1 g2 _ _ _ _ _ _ _ _ _ hC))

end IGBlueprint.Lib.N72_8Fin.Tsn
