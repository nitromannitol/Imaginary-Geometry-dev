import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N34_3_WideCode

/-!
# Node 78.1, `CoverStep`: the lens of a set between a held line and its next turn

`L` is the line of the held path, `M` a line between `L` and its next turn. A connected set `V` between `L` and the next turn lies in one lens of the held path.
**`gate_of`**: a contact of the two walls on `M` in the closure of `V`, after which `M` is again in the closure of `V`, is the entrance of the lens, and `M` was not in the
closure of `V` before. If `M` is in the closure at arbitrarily early times, the entrance is the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N77_5Second
open IGBlueprint.Lib.N29_5Fin (lineArc)

variable {A B : Curve} {M : Passage}

/-- Every component of the gap is a lens with an index. -/
theorem exists_idx (hbij : BijOn Complex.exp ((heldLift A).gapRegion ((heldLift A).translate 1)) (heldLift A).slitRegion)
    (hc : ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    {y : ℂ} (hy : y ∈ (heldLift A).gapRegion ((heldLift A).translate 1)) :
    ∃ m ∈ lensIdx A, points (lensAt A m).dom = connectedComponentIn ((heldLift A).gapRegion ((heldLift A).translate 1)) y := by
  obtain ⟨l, hl, e⟩ := hc _ ⟨y, hy, rfl⟩
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  have hex : ∃ i, planeList i ∈ l.physical :=
    hD.exists_mem_open (Complex.isOpenMap_exp _ l.dom.isOpen) ⟨_, y, e ▸ mem_connectedComponentIn hy, rfl⟩
  classical
  have hm : Nat.find hex ∈ lensIdx A := ⟨l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨_, hm, ?_⟩
  have hk := lensAt_spec hm
  obtain ⟨v, hv, ev⟩ := hk.2.1
  obtain ⟨w, hw, ew⟩ := Nat.find_spec hex
  obtain ⟨y', hy', e'⟩ := hk.1.1.2.1
  have hvg := connectedComponentIn_subset _ _ (e' ▸ hv)
  have hwg := connectedComponentIn_subset _ _ (e ▸ hw)
  have hvw : v = w := hbij.injOn hvg hwg (ev.trans ew.symm)
  subst hvw
  rw [e'] at hv ⊢
  rw [e] at hw
  exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hw).symm

/-- **The gate.** -/
theorem gate_of (hO : orderedLifts (heldLift A) M (A, B))
    (hc : ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    {V : Set ℂ} (hV : IsPreconnected V) (hVs : V ⊆ (heldLift A).gapRegion ((heldLift A).translate 1)) (hne : V.Nonempty) :
    ∃ m ∈ lensIdx A, ((∀ b : ℝ, ∃ w < b, M.pos w ∈ closure V) → expPacked (lensAt A m).entry = pt 0) ∧
      ∀ x y : ℝ, x < y → M.pos x ∈ closure V → M.pos y ∈ closure V → M.pos x ∈ range (heldLift A).pos →
      M.pos x ∈ range ((heldLift A).translate 1).pos →
      expPacked (lensAt A m).entry = pt (Complex.exp (M.pos x)) ∧ ∀ w < x, M.pos w ∉ closure V := by
  obtain ⟨T, hab, -, -, -, hbij, -, hcr, -⟩ := triple_of hO
  obtain ⟨v, hv⟩ := hne
  obtain ⟨m, hm, e⟩ := exists_idx hbij hc (hVs hv)
  have hk := (lensAt_spec hm).1.1
  set l := lensAt A m
  have sub : closure V ⊆ closure (points l.dom) := closure_mono (e ▸ hV.subset_connectedComponentIn hv hVs)
  have cr := hcr l hk
  obtain ⟨s, t, S⟩ := exists_span hk.1 T.hb cr.1
  have mem : ∀ r : ℝ, M.pos r ∈ closure V → ∃ q ∈ Ioo (0:ℝ) 1, N29_5Fin.lt q = r ∧ q ∈ Icc s t ∧ pt (lineArc M.pos q) = packed (M.pos r) := by
    intro r hr
    obtain ⟨q, hq, e1⟩ := N29_5Fin.exists_lt r
    have e2 : pt (lineArc M.pos q) = packed (M.pos r) := by rw [arc_mid hq, e1]
    exact ⟨q, hq, e1, mem_span T.hb S cr (Ioo_subset_Icc_self hq) (by rw [e2]; exact mem_closure_packed.2 (sub hr)), e2⟩
  have ord : ∀ {q q' r r' : ℝ}, q ∈ Ioo (0:ℝ) 1 → q' ∈ Ioo (0:ℝ) 1 → N29_5Fin.lt q = r → N29_5Fin.lt q' = r' → r < r' → q < q' := by
    intro q q' r r' h h' e1 e2 hr
    exact (N29_5Fin.lt_strictMono.lt_iff_lt h h').1 (by rw [e1, e2]; exact hr)
  refine ⟨m, hm, fun hb => ?_, fun x y hxy hx hy h1 h2 => ?_⟩
  · have hs0 : s = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) S.s0.1
      have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨h, S.lt.trans_le S.t1.2⟩
      obtain ⟨w, hw, hwV⟩ := hb (N29_5Fin.lt s)
      obtain ⟨q, hq, e1, hqs, -⟩ := mem w hwV
      linarith [hqs.1, ord hq hsI e1 rfl hw]
    rw [S.entry, hs0, N29_5Fin.lineArc_zero]
    unfold expPacked
    exact ite_eq_left rfl
  obtain ⟨q, hq, e1, hqs, e2⟩ := mem x hx
  obtain ⟨q', hq', e1', hqs', -⟩ := mem y hy
  have hqq := ord hq hq' e1 e1' hxy
  have hen : packed (M.pos x) = l.entry := by
    refine (N34_4.pinch_is_end l _ _ T.ha T.hc hk hab _ (sub hx) h1 h2).resolve_right fun h => ?_
    rw [← e2, S.exit] at h
    have := arc_inj T.hb (Ioo_subset_Icc_self hq) S.t1 h
    linarith [hqs'.2]
  refine ⟨by rw [← hen]; exact N34_3.expPacked_packed' _, fun w hw hwV => ?_⟩
  obtain ⟨q'', hq'', e1'', hqs'', -⟩ := mem w hwV
  rw [← e2, S.entry] at hen
  have := arc_inj T.hb (Ioo_subset_Icc_self hq) S.s0 hen
  linarith [hqs''.1, ord hq'' hq e1'' e1 hw]

end IGBlueprint.Lib.N78_Mwc
