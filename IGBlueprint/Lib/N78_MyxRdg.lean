import IGBlueprint.Lib.N78_MxhRdg

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the readings of a cut without a gate

`exists_rd'` is `N78_Mxh.exists_rd` for a cut whose last chamber may begin at the tip of the stub (the clause `gate` of `N78_Mxh.Cut` is not used there).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N78_Mwc hiding low
open IGBlueprint.Lib.N78_Mxh

/-- **The readings of a cut of a good pair** (the proof of `N78_Mxh.exists_rd`, with only the clauses of `Cut` which it uses). -/
theorem exists_rd' {p : PairParameters} {s : ℝ} {j : Bool} {x : DirectedPair} {I : AnnularCut} {B : DirectedPair} {D₀ : Chamber} (hg : Gd p s j x)
    (hst : I.stub = orderedPrefix x.1 s) (hmk : I.marked) (hsp : I.separated) (hsm : I.stubMark) (hcr : crossProp I x B) (hlast : D₀ ∈ I.disks (pr B j) (!j))
    (hed : (closure D₀.U ∩ I.oneEdge).Nonempty) {Λ : ℂ → ℂ} (hΛ : Lg I Λ) :
    ∃ (N : ℤ) (β : ℝ → ℂ) (θ : ℝ → ℝ) (r₁ r₂ : ℝ) (y : ℝ → ℝ) (τ : ℝ), Role I (!j) (pr x (!j)) (pr B (!j)) β θ r₁ r₂ ∧
      Rd I (pr B j) (pr B (!j)) (!j) (heldLine x j) (moveLine x j) (rot Λ N) β θ (dom r₁ r₂) y τ ∧
      (j = true → ∀ t, pt (Complex.exp (moveLine x j t)) = I.stub.finish → t = τ) := by
  obtain ⟨tail1, tail2⟩ := tails hmk hsm hg.first hg.second hg.lifts hcr hg.safe.1 hg.safe.2
  obtain ⟨⟨βA, θA, t₂, R1⟩, βB, θB, r₁, r₂, R2⟩ := roles hmk hsp hsm hg.first hg.second hst hg.tip hg.lifts hcr tail1 tail2
  have o : I.ordered B := hcr.1.1
  have hO := hg.ord
  cases j
  · obtain ⟨ca, -⟩ := cuts_of_ordered hO
    obtain ⟨hgm, -⟩ := N78_OlfFin.clock_of ca hO.1
    obtain ⟨σ, H⟩ := N78_FlfFin.exists_setup hmk hsp ca hO.1 hgm hg.tip hst
    obtain ⟨m₁, m₂, K⟩ := N78_FlfFin.exists_marks hsm
    have st : I.stub.trace ⊆ x.1.trace := by
      obtain ⟨o', hη, cl⟩ := (N78_OlfFin.clock_of ca hO.1).2
      rw [(N78_OlfFin.fill_ex (I := I) hgm hη hst).2]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨t, -, rfl⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hg.first.1⟩
      · exact ⟨_, Ioo_subset_Icc_self (cl.mem t), cl.run t⟩
    obtain ⟨N, y, hR⟩ := rd_core (second := true) (τ := 0) hmk hsp hsm (B := B.2) o hg.first hg.second R1 R2 hO ⟨H.cont, H.mono, H.run⟩
      (fun h => absurd h (by decide)) (fun Λ n hΛ hn _ => by
        obtain ⟨n', e, b1, b2⟩ := H.banks K hΛ.cont hΛ.exp hΛ.turn
        have h0 := (hn 0 (dom_all H.mem.1 R1.lt ⟨le_rfl, zero_lt_one⟩)).2
        rw [R1.lift.start] at h0
        have h0 : Λ ((I.driver : ℂ) * Complex.I) = _ := h0
        rw [e, show plc ((coordinateRay x.1).capTime x.1 s) t₂ 0 = (coordinateRay x.1).capTime x.1 s by unfold plc; ring] at h0
        obtain rfl := N78_FlfFin.deck_inj_int h0
        exact ⟨fun y hy hF => ⟨_, (b1 y hy hF.2.1).2.2.symm⟩, fun y hy hF => ⟨_, (b2 y hy hF.2.1).2.2.symm⟩⟩)
      (fun _ => st) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hΛ hlast hed
    exact ⟨N, βB, θB, r₁, r₂, y, 0, R2, hR, fun h => absurd h (by decide)⟩
  · obtain ⟨cL, cM⟩ := cuts_of_ordered hO
    obtain ⟨hgL, -⟩ := N78_OlfFin.clock_of cL hO.1
    obtain ⟨hgm, o', hη, cl⟩ := N78_OlfFin.clock_of cM hO.2.1
    obtain ⟨⟨σ, k1, k2, -, k4⟩, -⟩ := N78_FlfFin.exists_line cL hO.1 hgL 0
    have e1 : I.stub.finish = pt (Complex.exp ((relativeLift (heldLift x.2) x.1).pos (o' s))) := by
      rw [hst]; exact (N27_1.PrefixState.finish_prefixTo hgm.2.1 s).trans (congrArg pt (hη s))
    have un : ∀ t, pt (Complex.exp ((relativeLift (heldLift x.2) x.1).pos t)) = I.stub.finish → t = o' s := fun t ht => by
      have h1 : ((coordinateRay x.1).capTime x.1 ∘ o'.symm) t ∈ x.1.times (pt ((coordinateRay x.1).η s)) :=
        ⟨Ioo_subset_Icc_self (cl.mem t), by
          have h2 := cl.run t
          exact h2.trans (ht.trans (e1.trans (congrArg pt (hη s)).symm))⟩
      rw [show x.1.times _ = _ from hg.tip] at h1
      have h3 := hgm.2.2.2.1.injective (show (coordinateRay x.1).capTime x.1 (o'.symm t) = (coordinateRay x.1).capTime x.1 s from h1)
      rw [← h3, OrderIso.apply_symm_apply]
    have e2 : x.1.run ((coordinateRay x.1).capTime x.1 s) = I.stub.finish := by
      exact (N78_TipFacts.run_capTime hgm s).trans ((congrArg pt (hη s)).trans e1.symm)
    obtain ⟨N, y, hR⟩ := rd_core (second := false) (τ := o' s) hmk hsp hsm (B := B.1) o hg.second hg.first R2 R1 hO ⟨k1, k2, k4⟩
      (fun _ => (N77_5RayMeas.capTime_mem hgm s).1) (fun _ _ _ _ h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ => (N78_OlfFin.fill_ex (I := I) hgm hη hst).2) (fun _ => ⟨rfl, e1, e2, un⟩) hΛ hlast hed
    exact ⟨N, βA, θA, _, t₂, y, o' s, R1, hR, fun _ => un⟩

end IGBlueprint.Lib.N78_Myx
