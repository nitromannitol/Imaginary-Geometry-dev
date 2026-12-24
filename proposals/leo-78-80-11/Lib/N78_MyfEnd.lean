import IGBlueprint.Lib.N78_MyfNew

/-!
# Node 78.1, `HeldSideStep` with the corrected turn: the end

`frame'`: `N78_Mue.Shared.frame` with the corrected turn, without a hypothesis (`recStep'`, `coverStep`). `heldSide'`: the sides of the held path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1PosSta (E inv inv_spec)
open IGBlueprint.Lib.N79_1Rul.Rai (look)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair}

/-- **The mean on a connected part of the room**, with the corrected turn. -/
theorem frame' (hp : p.good) (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ room I X) {w₀ : ℂ} (hw₀ : w₀ ∈ N) : ∃ D v c τ, Reads' p I (pr X j) (!j) D v c τ ∧ ∃ k : ℤ, ∀ w ∈ N, pt (deck k w) ∈ D.U ∧
      plain p I (pairValue' p I j X) w = inner p I (pr X j) (!j) (pr X (!j)) D v (inv D.chart (deck k w)) +
        chi p.q * τ (inv D.chart (deck k w)) - c + p.r * k := by
  have hA : HeldPath I (pr X j) (!j) := held_pr o j
  have hr := recStep' p hp I hI (pr X j) (!j) hA (bank_pr hb j)
  have hs' : N ⊆ I.openStrip := fun w hw => (hs hw).1
  have hoff : ∀ w ∈ N, I.logPoint w ∉ inRegion I (pr X j) := fun w hw hw' => by
    refine (hs hw).2.2 ?_
    have h2 : pt (look I w) = I.logPoint w := N78_Mub.read_E hI (hs hw).1 |>.symm
    show pt (look I w) ∈ _
    rw [h2]
    cases j; exacts [Or.inl hw', Or.inr hw']
  have turn : ∀ (k : ℤ) (w : ℂ), AnnularCut.γ p * I.edgeExt (deck k w) = AnnularCut.γ p * I.edgeExt w + p.r * k := fun k w => by
    have h0 : fullTurn ≠ 0 := N78_Mhd.turn_pos.ne'
    rw [N78_Mua.ext_deck k hI]; unfold AnnularCut.γ; field_simp
  have val : ∀ w, plain p I (pairValue' p I j X) w =
      heldValue' p I (pr X j) (!j) (E I w) + cellCorr p I (pr X j) (!j) (pr X (!j)) (E I w) - AnnularCut.γ p * I.edgeExt w := fun w => rfl
  rcases corr_form (p := p) hI (ord_pr o j) hN hs' hoff hw₀ with ⟨h, h0⟩ | ⟨D, hD, hB, k, hk⟩
  · have key : ∃ D v c τ, Reads' p I (pr X j) (!j) D v c τ ∧ ∃ k : ℤ, pt (deck k w₀) ∈ D.U := by
      obtain ⟨k, ⟨D, hD, h1⟩ | ⟨h2, r, D, hD, h1⟩⟩ := N78_Myk.coverStep I hI X o hb j w₀ (hs hw₀)
      · obtain ⟨v, τ, a, b⟩ := hr.1 D hD
        exact ⟨D, v, _, τ, Or.inl ⟨hD, a, b, rfl⟩, k, h1⟩
      · have h2' : (!j) = false := by rw [h2]; rfl
        obtain ⟨τ, b⟩ := hr.2 h2' r D hD
        exact ⟨D, _, _, τ, Or.inr ⟨h2', r, hD, b, rfl, rfl⟩, k, h1⟩
    obtain ⟨D, v, c, τ, hR, k, h1⟩ := key
    refine ⟨D, v, c, τ, hR, k, fun w hw => ?_⟩
    obtain ⟨h2, h3⟩ := held_form' hp hI hA hR hN hs' hoff hw₀ h1 w hw
    refine ⟨h2, ?_⟩
    have ne : ¬ (D ∈ I.disks (pr X j) (!j) ∧ ((pr X (!j)).openTrace ∩ D.U).Nonempty) := fun h4 =>
      h ⟨D, h4.1, ⟨_, h1, by rw [I.logPoint_deck, N78_Mub.read_E hI (hs' hw₀)]⟩, h4.2⟩
    rw [val, h3, h0 w hw, inner_out ne]
    unfold form
    rw [turn]; ring
  · obtain ⟨v₀, τ, a, b⟩ := hr.1 D hD
    have a' := Classical.epsilon_spec (p := ChamberWord p I (pr X j) (!j) D) ⟨v₀, a⟩
    have hR : Reads' p I (pr X j) (!j) D (Classical.epsilon (ChamberWord p I (pr X j) (!j) D)) (if (!j) then p.d else 0) τ :=
      Or.inl ⟨hD, a', b, rfl⟩
    refine ⟨D, _, _, τ, hR, k, fun w hw => ⟨(hk w hw).1, ?_⟩⟩
    obtain ⟨h2, h3⟩ := held_form' hp hI hA hR hN hs' hoff hw₀ (hk w₀ hw₀).1 w hw
    rw [val, h3, (hk w hw).2, inner_in ⟨hD, hB⟩]
    unfold form
    rw [turn]; ring

/-- **The sides of the held path, with the corrected turn.** No hypothesis. -/
theorem heldSide' : HeldSideStep' := by
  intro p hp I hI X o hb j e r f T a B hroom Ft
  obtain ⟨pre, w, hw⟩ := half_pre B.1
  obtain ⟨D, v, c, τ, hR, k, hk⟩ := frame' hp hI o hb j (pre.image f (B.2.1.mono subset_closure)) (image_subset_iff.2 hroom) ⟨w, hw, rfl⟩
  have hA : HeldPath I (pr X j) (!j) := held_pr o j
  refine side_rec N78_Myj.flowWallStep hp hI o hb j B hroom Ft ?_ (hR.chart hI hA) hk
  exact hR.imp (fun h1 => ⟨h1.1, h1.2.1, heldTurn'_fits hI hA (bank_pr hb j) h1.1 h1.2.2.1, h1.2.2.2⟩) id

/-- For the record, in the present words of `HeldTurn`: only `RecStep` is left, which is false there. -/
theorem heldSide_rec (h1 : RecStep) : HeldSideStep := heldSide_three h1 N78_Myk.coverStep N78_Myj.flowWallStep

end IGBlueprint.Lib.N78_Myf
