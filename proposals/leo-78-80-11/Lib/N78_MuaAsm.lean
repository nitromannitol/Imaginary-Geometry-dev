import IGBlueprint.Lib.N78_MuaPkd
import IGBlueprint.Lib.N78_MuaInn

/-!
# Node 78.1, `heldValue_unique`: the assembly

`TurnStep`: the turn of a chamber is unique. `LastStep`: the value read in the chamber at the outer edge does not depend on the exit, word and turn of
the record. `valueUnique_of`: with the clause `CleanBank` these two give `heldValue_unique` for the same data.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath HeldValueAt HeldTurn PocketTurn ChamberWord ChartTurn)

/-- The turn of a chamber is unique (`heldTurn_unique` of the other group, `HeldRoot.lean`). -/
def TurnStep : Prop := ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ D ∈ I.disks A second,
  ∀ τ τ' : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ → HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ' →
    EqOn τ τ' H

/-- The value in the chamber at the outer edge does not depend on the record: exit, word, turn. -/
def LastStep : Prop := ∀ (p : PairParameters), p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second →
  ∀ D ∈ I.disks A second, ∀ D' ∈ I.disks A second, D.U = D'.U → (closure D.U ∩ I.oneEdge).Nonempty →
    ∀ v v' : Word, ChamberWord p I A second D v → ChamberWord p I A second D' v' →
      ∀ τ τ' : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ → HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D' τ' →
        ∀ ζ ∈ H, ∀ ζ' ∈ H, D.chart (pt ζ) = D'.chart (pt ζ') → v.mean p.q ζ + chi p.q * τ ζ = v'.mean p.q ζ' + chi p.q * τ' ζ'

/-- Two lifts of one derivative differ by a multiple of `2π`. Taken over from `HeldRoot.lean` (commit 43f34445) of the other group. -/
theorem lift_sub_const {g : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : Lift QuantumZipper.H g τ)
    (h' : Lift QuantumZipper.H g τ') : ∃ k : ℤ, ∀ ζ ∈ QuantumZipper.H, τ' ζ = τ ζ + k * (2 * π) := by
  have hH : IsPreconnected QuantumZipper.H :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  set f : ℂ → ℝ := fun ζ => (τ' ζ - τ ζ) / (2 * π) with hf
  have hfc : ContinuousOn f QuantumZipper.H := (h'.1.sub h.1).div_const _
  have hint : ∀ ζ ∈ QuantumZipper.H, ∃ n : ℤ, f ζ = n := by
    intro ζ hζ
    obtain ⟨hne, e⟩ := h.2 ζ hζ
    obtain ⟨-, e'⟩ := h'.2 ζ hζ
    have hc : cis (τ' ζ) = cis (τ ζ) := by
      have hn : (‖deriv g ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      exact mul_left_cancel₀ hn (e'.symm.trans e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [hf]
    field_simp
    linarith
  have h0 : Complex.I ∈ QuantumZipper.H := by
    show (0 : ℝ) < Complex.I.im
    simp
  obtain ⟨k, hk⟩ := hint _ h0
  refine ⟨k, fun ζ hζ => ?_⟩
  obtain ⟨n, hn⟩ := hint ζ hζ
  have : n = k := by
    by_contra hne
    have hmid : ∀ a b : ℤ, a < b → ∀ z ∈ QuantumZipper.H, ∀ w ∈ QuantumZipper.H,
        f z = a → f w = b → False := by
      intro a b hab z hz w hw ha hb
      have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hm : (a : ℝ) + 1 / 2 ∈ Icc (f z) (f w) := by
        rw [ha, hb]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, hfu⟩ := hH.intermediate_value hz hw hfc hm
      obtain ⟨c, hc⟩ := hint u hu
      have h2 : (2 * c : ℝ) = 2 * a + 1 := by rw [← hc, hfu]; ring
      have h3 : 2 * c = 2 * a + 1 := by exact_mod_cast h2
      omega
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hmid n k hl ζ hζ _ h0 hn hk
    · exact hmid k n hl _ h0 ζ hζ hk hn
  have h2 : (τ' ζ - τ ζ) / (2 * π) = k := by
    rw [← this]
    exact hn
  have h3 := (div_eq_iff (by positivity : (2 * π : ℝ) ≠ 0)).1 h2
  linarith

/-- Taken over from `HeldRoot.lean` (commit 43f34445) of the other group. -/
theorem pocketTurn_unique (I : AnnularCut) (D : Chamber) (τ τ' : ℂ → ℝ) (h : PocketTurn I D τ)
    (h' : PocketTurn I D τ') : EqOn τ τ' QuantumZipper.H := by
  obtain ⟨hτ, ⟨x, hx, harc⟩, hall⟩ := h
  obtain ⟨hτ', -, hall'⟩ := h'
  obtain ⟨k, hk⟩ := lift_sub_const hτ hτ'
  have h2 : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (x : ℂ), τ' ζ - τ ζ = k * (2 * π) := by
    refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
    rw [hk ζ hζ]
    ring
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [this]
    simp
  have h3 := ((hall' x hx harc).sub (hall x hx harc)).congr' h2
  have h4 : (k : ℝ) * (2 * π) = -(π / 2) - -(π / 2) := tendsto_nhds_unique tendsto_const_nhds h3
  intro ζ hζ
  rw [hk ζ hζ, h4]
  ring

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool}

/-- **One value at each point**, for a held path whose pockets are clean on the bank. -/
theorem valueUnique_of (hT : TurnStep) (hL : LastStep) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second)
    (hc : second = false → CleanBank I A) : ValueUnique p I A second := by
  intro x y y' hy hy'
  obtain ⟨D, v, c, τ, hR, ζ, hζ, w, e1, e2, rfl⟩ := held_iff.1 hy
  obtain ⟨D', v', c', τ', hR', ζ', hζ', w', e1', e2', rfl⟩ := held_iff.1 hy'
  have hw : pt w ∈ D.U := by rw [e1]; exact (N79_1Rul.chart_strip hR.marked).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
  have hw' : pt w' ∈ D'.U := by rw [e1']; exact (N79_1Rul.chart_strip hR'.marked).1.1.1.2.2.1.mapsTo ⟨ζ', hζ', rfl⟩
  have gap : ∀ {D v c τ}, Reads p I A second D v c τ → D.U ⊆ pt '' I.gap A second := by
    rintro D v c τ (⟨h, -⟩ | ⟨hs, r, h, -⟩)
    · exact h.2.2.1
    · rw [hs]; exact (pocket_iff.1 h).2.2.1
  have mem : ∀ {z : ℂ} {U : Set Sph}, U ⊆ pt '' I.gap A second → pt z ∈ U → z ∈ I.gap A second := fun hU hz => by
    obtain ⟨u, hu, e⟩ := hU hz
    rwa [← N79_1RulHld.pt_emb.injective e]
  have hww : w = w' := point_same hI hA (mem (gap hR) hw) (mem (gap hR') hw') (hR.strip hw) (hR'.strip hw') (e2.trans e2'.symm)
  subst hww
  have hx : (D.U ∩ D'.U).Nonempty := ⟨_, hw, hw'⟩
  have hz : D.chart (pt ζ) = D'.chart (pt ζ') := e1.symm.trans e1'
  have same : D = D' → ζ = ζ' := fun e => by
    subst e
    have cl : ∀ {u : ℂ}, u ∈ H → pt u ∈ closure half := fun hu => subset_closure ⟨_, hu, rfl⟩
    exact N79_1RulHld.pt_emb.injective (N79_1Rul.chart_inj hR.marked (cl hζ) (cl hζ') hz)
  congr 1
  rcases hR with ⟨hD, hv, hτ, rfl⟩ | ⟨hs, r, hD, hτ, rfl, rfl⟩ <;> rcases hR' with ⟨hD', hv', hτ', rfl⟩ | ⟨hs', r', hD', hτ', rfl, rfl⟩
  · congr 1
    by_cases hd : Disjoint (closure D.U) I.oneEdge
    · have e := inner_same hI hA hD hD' hx hd
      subst e
      obtain rfl := same rfl
      have word : ∀ {v}, ChamberWord p I A second D v → v = I.word p second A D := fun h => by
        rcases h with h | ⟨h, -⟩
        · exact h.2
        · exact absurd h (Set.not_nonempty_iff_eq_empty.2 hd.inter_eq)
      rw [word hv, word hv', hT I hI A second hA D hD τ τ' hτ hτ' hζ]
    · exact hL p hp I hI A second hA D hD D' hD' (disks_region hD hD' hx) (Set.not_disjoint_iff_nonempty_inter.1 hd) v v' hv hv' τ τ' hτ hτ' ζ hζ
        ζ' hζ' hz
  · subst hs'
    exact absurd (by rwa [inter_comm]) (pocket_disk (hold_of hI hA) (hc rfl) hI hA hD' hD)
  · subst hs
    exact absurd hx (pocket_disk (hold_of hI hA) (hc rfl) hI hA hD hD')
  · subst hs
    have h := hold_of hI hA
    have hr : r = r' := by
      cases r <;> cases r'
      · rfl
      · exact absurd (by rwa [inter_comm]) (pocket_cross h (hc rfl) hD' hD)
      · exact absurd hx (pocket_cross h (hc rfl) hD hD')
      · rfl
    subst hr
    have e := pocket_same h (hc rfl) hD hD' hx
    subst e
    obtain rfl := same rfl
    rw [pocketTurn_unique I D τ τ' hτ hτ' hζ]

end IGBlueprint.Lib.N78_Mua
