import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.4, follow-up: order of the contacts on a path of the lift

`visits`, `orders`: a path on the lift from its end to its start visits every contact, and the contacts in the order of the banks. `low_order`: the clause on
containment and order which 70.2 uses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)

local notation "I" => unitInterval

variable {Z : BankPair} {X Y : Curve} {x y z : Sph}

/-- A path on the lift which starts after the contact `x` and is before it at the time `b` visits `x` in between. -/
theorem meets (h : Z.ordered X) (hY : Y.trace ⊆ X.trace) (hx : x ∈ Z.contacts) {b : ℝ} (hb : b ∈ I)
    (h0 : Y.run 0 ∈ X.run '' Icc (ft X x) 1) (h1 : Y.run b ∈ X.run '' Icc 0 (ft X x)) : ∃ t ∈ Icc 0 b, Y.run t = x := by
  have hc := run_cont X
  have hA : IsClosed (X.run '' Icc 0 (ft X x)) := (isCompact_Icc.image hc).isClosed
  have hB : IsClosed (X.run '' Icc (ft X x) 1) := (isCompact_Icc.image hc).isClosed
  have hp : IsPreconnected (Y.run '' Icc 0 b) := isPreconnected_Icc.image _ (run_cont Y).continuousOn
  have hsub : Y.run '' Icc 0 b ⊆ X.run '' Icc (ft X x) 1 ∪ X.run '' Icc 0 (ft X x) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, e⟩ := hY (run_mem Y ⟨ht.1, ht.2.trans hb.2⟩)
    rcases le_total r (ft X x) with h2 | h2
    · exact Or.inr ⟨r, ⟨hr.1, h2⟩, e⟩
    · exact Or.inl ⟨r, ⟨h2, hr.2⟩, e⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, h3, h4⟩ := (isPreconnected_closed_iff.1 hp) _ _ hB hA hsub ⟨_, ⟨0, ⟨le_rfl, hb.1⟩, rfl⟩, h0⟩ ⟨_, ⟨b, ⟨hb.1, le_rfl⟩, rfl⟩, h1⟩
  exact ⟨t, ht, cut_unique h hx h4 h3⟩

theorem visits (h : Z.ordered X) (hY : Y.trace ⊆ X.trace) (hs : Y.start = X.finish) (hf : Y.finish = X.start) (hx : x ∈ Z.contacts) : x ∈ Y.trace := by
  obtain ⟨t, ht, e⟩ := meets h hY hx (b := 1) ⟨zero_le_one, le_rfl⟩ ⟨1, ⟨(ft_mem X x).2, le_rfl⟩, hs.symm⟩ ⟨0, ⟨le_rfl, (ft_mem X x).1⟩, hf.symm⟩
  exact ⟨t, ht, e⟩

/-- **The contacts are visited in the order of the banks.** -/
theorem orders (h : Z.ordered X) (hY : Y.trace ⊆ X.trace) (hs : Y.start = X.finish) (hf : Y.finish = X.start)
    (hx : x ∈ Z.contacts) (hy : y ∈ Z.contacts) (hxy : (Z .left).precedes x y) : Y.precedes x y := by
  have h1 : ft X y ≤ ft X x := ((N69_1Fin.ord_bk h).prec hx.1 hy.1).1 hxy
  have mx := visits h hY hs hf hx
  have my := visits h hY hs hf hy
  refine ⟨mx, my, ?_⟩
  obtain ⟨t, ht, e⟩ := meets h hY hx (b := Y.firstTime {y}) (N4_1.firstTime_mem _ _) ⟨1, ⟨(ft_mem X x).2, le_rfl⟩, hs.symm⟩ (by
    rw [first_run my, ← first_run ((N69_1Fin.ord_bk h).sub hy.1)]
    exact ⟨ft X y, ⟨(ft_mem X y).1, h1⟩, rfl⟩)
  exact (N4_1.firstTime_le ⟨ht.1, ht.2.trans (N4_1.firstTime_mem _ _).2⟩ (by rw [e]; exact mem_singleton _)).trans ht.2

/-- **Containment and order** for a path on the lift. -/
theorem low_order {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hs : properShape K w u g (geometricBanks K w u g))
    (hY : Y.trace ⊆ (fullLift K w u g).trace) (h0 : Y.start = pt 0) (h1 : Y.finish = pole) :
    Y.trace ⊆ (geometricBanks K w u g).closed ∧
      ∀ x ∈ (geometricBanks K w u g).contacts, ∀ y ∈ (geometricBanks K w u g).contacts, (geometricBanks K w u g .left).precedes x y → Y.precedes x y := by
  refine ⟨hY.trans ?_, fun x hx y hy => orders hs.2.2.2.2.1.1 hY (h0.trans hs.2.1.symm) (h1.trans hs.1.2.1.symm) hx hy⟩
  rw [hs.2.2.2.2.1.2.1]; exact fun _ hz h => connectedComponentIn_subset _ _ h hz

end IGBlueprint.Lib.N69_4Fin
