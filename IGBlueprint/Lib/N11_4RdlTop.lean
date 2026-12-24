import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N11_4CrlDep
import IGBlueprint.Lib.N64_5FinImg
import IGBlueprint.Lib.N11_4Rdd2Defs

/-! # Node 11.4, `LivePart`: the topology

`outside`: a point which is not in the region between two shields, nor on them, is joined off the shields to every point off the closed
half plane. `region_transfer`: the region between two pairs of shields which differ by their ends only: a point which is joined to a point
off the closed half plane once off the ends at the top and once off those at the bottom lies between the one pair if it lies between the
other (Janiszewski's theorem, once for each end). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

/-- The two shields. -/
def pair (S : Shields) : Set Sph := S.1.trace ∪ S.2.trace

theorem closed_pair (S : Shields) : IsClosed (pair S) :=
  (N4_1.isCompact_trace _).isClosed.union (N4_1.isCompact_trace _).isClosed

theorem pair_sub {S : Shields} (hS : usable S) : pair S ⊆ closure half :=
  union_subset hS.1.2.2 hS.2.1.2.2

/-- The region between two shields. -/
def reg (S : Shields) : Set Sph := betweenChart S.1 S.2 '' half

theorem reg_half {S : Shields} (hS : usable S) : reg S ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  exact (N13_1Fin.btw_of_usable hS).emb.up hz

theorem closure_reg {S : Shields} (hS : usable S) : closure (reg S) ⊆ reg S ∪ pair S := by
  have B := N13_1Fin.btw_of_usable hS
  obtain ⟨hL, hR, -, -, -⟩ := hS
  have hcl : closure (reg S) ⊆ betweenChart S.1 S.2 '' closure half := closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn B.emb.cont).isClosed
  have open_sub : ∀ c : Curve, c.openTrace ⊆ c.trace := fun c => image_mono Ioo_subset_Icc_self
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hcl hp
  rcases N7_3.closure_half_cases .left hq with h | h | ⟨z, hz, h⟩ | h | h
  · right; left
    rw [h, B.emb.inf]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hL.2.1⟩
  · right; left
    rw [h, B.zero]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, hL.1⟩
  · left
    exact ⟨q, h ▸ ⟨z, hz, rfl⟩, rfl⟩
  · exact Or.inr (Or.inl (open_sub _ (B.left ▸ mem_image_of_mem _ h)))
  · exact Or.inr (Or.inr (open_sub _ (B.right ▸ mem_image_of_mem _ h)))

theorem reg_off {S : Shields} (hS : usable S) : Disjoint (reg S) (pair S) := by
  obtain ⟨q, -, e⟩   := IGBlueprint.R11w.Crl.between_region (a := 0) (b := 0) hS
  have e' : reg S = connectedComponentIn (half \ ⋃ t : Side, (t.select S.1 S.2).trace) q := e
  rw [disjoint_left]
  rintro p hp h
  rw [e'] at hp
  refine (connectedComponentIn_subset _ _ hp).2 (mem_iUnion.2 ?_)
  rcases h with h | h
  exacts [⟨.left, h⟩, ⟨.right, h⟩]

/-- A connected set off the shields which meets the region between them lies in it. -/
theorem sub_reg {S : Shields} (hS : usable S) {E : Set Sph} (hE : IsPreconnected E) (h : Disjoint E (pair S)) {q : Sph}
    (hq : q ∈ E) (hr : q ∈ reg S) : E ⊆ reg S := by
  have ho : IsOpen (reg S) := ((N13_1Fin.btw_of_usable hS).emb.strip (N13_1Fin.btw_of_usable hS).zero).1.1.1.2.1.1
  refine hE.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) ⟨q, hq, hr⟩
  by_cases h1 : p ∈ closure (reg S)
  · rcases closure_reg hS h1 with h2 | h2
    · exact Or.inl h2
    · exact absurd h2 (disjoint_left.1 h hp)
  · exact Or.inr h1

/-- The outside of the region is connected. -/
theorem outside {S : Shields} (hS : usable S) {q l : Sph} (hq : q ∉ reg S) (hq' : q ∉ pair S) (hl : l ∉ closure half) :
    ∃ E : Set Sph, IsPreconnected E ∧ q ∈ E ∧ l ∈ E ∧ Disjoint E (pair S) := by
  have B := N13_1Fin.btw_of_usable hS
  have hst := B.emb.strip B.zero
  have hcon := N64_5Fin.strip_compl hst (p := l) fun h => hl (closure_mono (reg_half hS) h)
  refine ⟨(closure (reg S))ᶜ, hcon, fun h => ?_, fun h => hl (closure_mono (reg_half hS) h), ?_⟩
  · exact (closure_reg hS h).elim hq hq'
  · rw [disjoint_left]
    intro p hp h
    -- the shields are in the closure of the region
    refine hp ?_
    have hbk : ∀ s : Side, ∀ z ∈ s.physicalRay, betweenChart S.1 S.2 z ∈ closure (reg S) := fun s z hz => by
      refine B.emb.cont.image_closure (mem_image_of_mem _ ?_)
      obtain ⟨x, -, rfl⟩ := hz
      exact N7_3Fin.realPt_mem x
    have ends : pt 0 ∈ closure (reg S) ∧ pole ∈ closure (reg S) := by
      constructor
      · have := B.emb.cont.image_closure (mem_image_of_mem _ (N7_3Fin.realPt_mem 0))
        have e : betweenChart S.1 S.2 (realPt 0) = pt 0 := by
          have : (realPt 0 : Sph) = pt 0 := congrArg pt Complex.ofReal_zero
          rw [this, B.zero]
        rwa [e] at this
      · have := B.emb.cont.image_closure (mem_image_of_mem _ N17_2Chart.pole_mem)
        rwa [B.emb.inf] at this
    obtain ⟨hL, hR, -, -, -⟩ := hS
    rcases h with h | h
    · rcases N9_3Fin.trace_split _ h with h1 | h1 | h1
      · rw [← B.left] at h1
        obtain ⟨z, hz, rfl⟩ := h1
        exact hbk .left z hz
      · rw [h1, hL.1]; exact ends.1
      · rw [h1, hL.2.1]; exact ends.2
    · rcases N9_3Fin.trace_split _ h with h1 | h1 | h1
      · rw [← B.right] at h1
        obtain ⟨z, hz, rfl⟩ := h1
        exact hbk .right z hz
      · rw [h1, hR.1]; exact ends.1
      · rw [h1, hR.2.1]; exact ends.2

/-- **Two pairs of shields which differ by their ends.** `T` holds the ends at the top of both, `B` those at the bottom. -/
theorem region_transfer {S S' : Shields} (hS : usable S) (hS' : usable S') {T B : Set Sph} (cT : IsClosed T) (cB : IsClosed B)
    (hT : IsPreconnected (pair S ∩ T)) (hB : IsPreconnected ((pair S ∪ T) ∩ B)) (hsub : pair S' ⊆ pair S ∪ T ∪ B)
    {q l : Sph} (hl : l ∉ closure half) {P Q : Set Sph} (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPT : Disjoint P T)
    (hQB : Disjoint Q B) (qP : q ∈ P) (lP : l ∈ P) (qQ : q ∈ Q) (lQ : l ∈ Q) (hq : q ∈ reg S') (hqS : q ∉ pair S) :
    q ∈ reg S := by
  by_contra hn
  obtain ⟨E, hE, qE, lE, dE⟩ := outside hS hn hqS hl
  obtain ⟨F, hF, qF, lF, dF⟩ := N11_4Rba.jan_join (closed_pair S) cT hT hE hP dE hPT qE lE qP lP
  obtain ⟨G, hG, qG, lG, dG⟩ := N11_4Rba.jan_join ((closed_pair S).union cT) cB hB hF hQ dF hQB qF lF qQ lQ
  exact hl (subset_closure (reg_half hS' (sub_reg hS' hG (dG.mono_right hsub) qG hq lG)))

end IGBlueprint.Lib.N11_4Rdl
