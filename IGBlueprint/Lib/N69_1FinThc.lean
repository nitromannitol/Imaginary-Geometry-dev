import IGBlueprint.Lib.N69_1FinCrv

/-!
# Node 69.1: the curve goes through all chambers

`Grm.thr`: the curve along a middle line from the target to an early contact is the union of the contacts before and of the arcs in the chambers before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk lineArc Below mem_range_of_notMem)
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_mono)
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free prec_iff run_mem mem0 mem1)
open InteractingSLE.WangWu (jordanIn)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}
  {j : Lens} {ϑ : ℝ → ℂ} {R : ℝ} {x : Sph} {τ : Side → ℝ}

theorem ii (y : ℝ) : il y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (il_mem y)

/-- Each point of the line is in a closed cell. -/
theorem some_cell (H : Pr a c) (M : Mid a c ϑ) {r : ℝ} (hn : ¬ (ϑ r ∈ range a.pos ∧ ϑ r ∈ range c.pos)) :
    ∃ s₀ s₁ t₀ t₁, N29_5Fin.Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ pk (ϑ r) ∈ closure (jordanIn (N29_5Fin.loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
  by_cases h1 : ϑ r ∈ range a.pos
  · obtain ⟨y, hy⟩ := h1
    obtain ⟨s₀, s₁, t₀, t₁, hC, h2⟩ := N54_2Fin.cell_right H.la H.lc H.h1 (ii y) (N54_2Fin.arc_ne fun h => hn ⟨⟨y, hy⟩, hy ▸ h⟩)
    refine ⟨s₀, s₁, t₀, t₁, hC, ?_⟩
    rw [← hy, pk_line]
    exact hC.loop_closure H.la H.lc (Or.inl ⟨_, Ioo_subset_Icc_self h2, rfl⟩)
  by_cases h2 : ϑ r ∈ range c.pos
  · obtain ⟨y, hy⟩ := h2
    have h3 : c.pos y ∉ range a.pos := hy ▸ h1
    obtain ⟨s₀, s₁, t₀, t₁, hC, h4⟩ := N54_2Fin.cell_left H.la H.lc H.h1 (ii y) fun s hs he => N54_2Fin.arc_ne h3 s hs he.symm
    refine ⟨s₀, s₁, t₀, t₁, hC, ?_⟩
    rw [← hy, pk_line]
    exact hC.loop_closure H.la H.lc (Or.inr ⟨_, Ioo_subset_Icc_self h4, rfl⟩)
  · have h3 : ϑ r ∈ upSet a.pos := by by_contra h; exact h1 (mem_range_of_notMem H.la h (M.ak.up M.lk r))
    have h4 : ϑ r ∈ downSet c.pos := by by_contra h; exact h2 (mem_range_of_notMem H.lc (M.kc.down M.lk r) h)
    obtain ⟨s₀, s₁, t₀, t₁, hC, h5, -⟩ := N29_5Fin.exists_cell H.la H.lc H.h1 (z := ϑ r) ⟨h3, h4⟩
    exact ⟨s₀, s₁, t₀, t₁, hC, subset_closure h5⟩

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

/-- The line at a common point of the two sheets. -/
theorem at_con (M : Mid a c ϑ) {y y' : ℝ} (h : a.pos y = c.pos y') : ∃ r, ϑ r = a.pos y := by
  have H := G.pr
  obtain ⟨σ, h1, h2⟩ := N29_5Fin.middle_contact H.la M.lk H.lc M.ak M.kc (ii y) (ii y') (by rw [← pk_line, ← pk_line, h])
  obtain ⟨r, -, h3⟩ := lt_mid h1 h2
  exact ⟨r, h3⟩

/-- The order of common points. -/
theorem ord_con (M : Mid a c ϑ) {y y' r r' : ℝ} (h : ϑ r = a.pos y) (h' : ϑ r' = a.pos y') : r ≤ r' ↔ y ≤ y' := by
  have H := G.pr
  have h1 := N29_5Fin.contact_le_iff H.la M.lk M.ak (ii y) (ii r) (ii y') (ii r') (by rw [← pk_line, ← pk_line, h]) (by rw [← pk_line, ← pk_line, h'])
  rw [il_mono.le_iff_le, il_mono.le_iff_le] at h1
  exact h1.symm

/-- **A point of the line before an early contact** is a contact or in a closed chamber before the contact. -/
theorem before_pt (M : Mid a c ϑ) (hx : Ecn Z T x τ) (hR : ϑ R = a.pos (κ .right (τ .right))) {r : ℝ} (hr : r ≤ R)
    (hn : ¬ (ϑ r ∈ range a.pos ∧ ϑ r ∈ range c.pos)) : ∃ C l e, Before Z C x ∧ Erl Z C T l e ∧
      pk (ϑ r) ∈ closure (jordanIn (N29_5Fin.loop a.pos c.pos (il (κ .right (l .right))) (il (κ .right (e .right))) (il (κ .left (l .left)))
        (il (κ .left (e .left))))) := by
  have H := G.pr
  have hm := G.mz hx
  obtain ⟨s₀, s₁, t₀, t₁, hC, h1⟩ := some_cell H M hn
  obtain ⟨σ₀, σ₁, g0, g1, g2, g3, g4⟩ := hC.exists_times H.la M.lk H.lc M.ak M.kc
  have g5 := hC.mem_times H.la M.lk H.lc M.ak M.kc g0 g1 g2 g3 g4 (ii r) (by rwa [← pk_line])
  have T0 := G.sub' (hx.mem .right)
  have hcx := G.con hm T0 (G.sub' (hx.mem .left)) ((hx.run _).trans (hx.run _).symm)
  have ex : lineArc a.pos (il (κ .right (τ .right))) = lineArc c.pos (il (κ .left (τ .left))) := by rw [← pk_line, ← pk_line, hcx]
  have eR : lineArc ϑ (il R) = lineArc a.pos (il (κ .right (τ .right))) := by rw [← pk_line, ← pk_line, hR]
  -- the cell ends before the contact
  have h2 : s₁ ≤ il (κ .right (τ .right)) := by
    by_contra h
    have h3 : il (κ .right (τ .right)) ≤ s₀ := by
      by_contra h'
      exact hC.free _ ⟨not_le.1 h', not_le.1 h⟩ _ (ii _) ex
    have h4 := (N29_5Fin.contact_le_iff H.la M.lk M.ak (ii _) (ii R) hC.s0I g0 eR.symm g3.symm).1 h3
    have h5 : R ≤ r := il_mono.le_iff_le.1 (h4.trans g5.1)
    have h6 : r = R := le_antisymm hr h5
    exact hn (h6 ▸ ⟨⟨_, hR.symm⟩, ⟨_, (hR.trans hcx).symm⟩⟩)
  obtain ⟨σ, hσ⟩ := exists_between hC.slt
  have hσI : σ ∈ Ioo (0:ℝ) 1 := ⟨hC.s0I.1.trans_lt hσ.1, hσ.2.trans_le hC.s1I.2⟩
  have e1 : il (N29_5Fin.lt σ) = σ := N29_8Geo.il_lt hσI
  have h3 : N29_5Fin.lt σ < κ .right (τ .right) := il_mono.lt_iff_lt.1 (by rw [e1]; exact hσ.2.trans_le h2)
  obtain ⟨t, ht, e2⟩ := G.dwn .right _ T0 _ h3
  have h4 : t < τ .right := ((G.km .right).lt_iff_lt ht T0).1 (by rw [e2]; exact h3)
  have hn' : (Z .right).run t ∉ Z.contacts := fun hc => by
    obtain ⟨t', ht', e3⟩ := hc.1
    -- the time on the left bank
    have W := G.wk
    have p1 : (Z .right).precedes ((Z .right).run t) x := by
      rw [← hx.run .right]; exact (prec_iff (W.simple _) (G.II ⟨ht.1, h4.trans (hx.mem _).2⟩) (G.II (hx.mem _))).2 h4.le
    have p2 := W.side hc hx.con (r := .left) p1
    rw [← e3, ← hx.run .left] at p2
    have p3 := (prec_iff (W.simple _) ht' (G.II (hx.mem _))).1 p2
    have p4 : 0 < t' := lt_of_le_of_ne ht'.1 fun h0 => by
      have p5 : (Z .right).run t = (Z .right).run 0 := by
        rw [← e3, ← h0]; exact (W.start .right).symm
      exact ht.1.ne' (W.simple .right (G.II ⟨ht.1, h4.trans (hx.mem _).2⟩) mem0 p5)
    have p6 := G.con hm ht (G.sub' ⟨p4, p3.trans_lt (hx.mem _).2⟩) e3.symm
    refine hC.free σ hσ _ (ii (κ .left t')) ?_
    rw [← e1, ← e2, ← pk_line, ← pk_line, p6]
  obtain ⟨C, hB, h5⟩ := G.fnd hx ⟨ht.1, h4⟩ hn'
  obtain ⟨l, e, E, -⟩ := G.erl hx hB
  refine ⟨C, l, e, hB, E, ?_⟩
  obtain ⟨f, hf⟩ := hB.1.2.2.2
  obtain ⟨j, hj, hd⟩ := G.lens E hf
  have hC' := (G.cel E hf hj hd).cell
  rw [E.op] at h5
  obtain ⟨t'', h6, h7⟩ := h5
  have h8 : t'' = t := G.wk.simple .right (G.II (sub E (Ioo_subset_Icc_self h6))) (G.II ⟨ht.1, h4.trans (hx.mem _).2⟩) h7
  rw [h8] at h6
  have h9 : il (κ .right (l .right)) < σ := by
    rw [← e1, ← e2]; exact il_mono (G.km .right (G.sub' (sub E ⟨le_rfl, (E.le _).le⟩)) ht h6.1)
  have h10 : σ < il (κ .right (e .right)) := by
    rw [← e1, ← e2]; exact il_mono (G.km .right ht (G.sub' (sub E ⟨(E.le _).le, le_rfl⟩)) h6.2)
  obtain ⟨q1, q2, q3, q4⟩ := hC.eq_of_overlap H.lc hC' (h9.trans hσ.2) (hσ.1.trans h10)
  rw [← q1, ← q2, ← q3, ← q4]; exact h1

/-- **The curve goes through all chambers.** -/
theorem thr (h00 : (Z .left).run 0 = pt 0) (M : Mid a c ϑ) (hx : Ecn Z T x τ) (hR : ϑ R = a.pos (κ .right (τ .right))) (hb : ∀ r ≤ R, (ϑ r).re < b) {Y : Chamber → Curve}
    (hY : ∀ C, Before Z C x → ∃ f, Z.fits C f ∧ (Y C).Simple ∧ (Y C).start = C.leave ∧ (Y C).finish = C.enter ∧
      ∀ w ∈ H, ∀ r, Lc u f w = ϑ r → f (pt w) ∈ (Y C).trace) :
    (crvB u ϑ R).trace = {z ∈ Z.contacts | (Z .left).precedes z x} ∪ ⋃ C ∈ {C | Before Z C x}, (Y C).trace := by
  have H := G.pr
  have hm := G.mz hx
  have W := G.wk
  have hO : ∀ r ≤ R, ϑ r ∈ Om u := fun r hr => G.om _ (hb r hr)
  have T0 := G.sub' (hx.mem .right)
  rw [crvB_trace G.hu M.lk hO]
  have fr : ∀ {r t : ℝ}, t ∈ Ioo 0 T' → ϑ r = a.pos (κ .right t) → Fi u (ϑ r) = (Z .right).run t := fun ht h => by
    rw [(G.run .right _ ht).2, h]; rfl
  refine Subset.antisymm ?_ (union_subset ?_ (iUnion₂_subset fun C hC => ?_))
  · rintro z (rfl | ⟨r, hr, rfl⟩)
    · left
      have h1 : (Z .left).start = pt 0 := h00
      have h2 := W.start_con (s := .left)
      rw [h1] at h2
      refine ⟨h2, ?_⟩
      rw [← hx.run .left, ← h1]
      exact (prec_iff (W.simple _) mem0 (G.II (hx.mem _))).2 (hx.mem _).1.le
    · by_cases hn : ϑ r ∈ range a.pos ∧ ϑ r ∈ range c.pos
      · left
        obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := hn
        have h1 : y ≤ κ .right (τ .right) := (G.ord_con M hy.symm hR).1 hr
        have hre : ∀ v, ϑ r = v → v.re < b := fun v h => h ▸ hb r hr
        obtain ⟨t, ht, rfl⟩ := G.sur .right y (hre _ hy.symm)
        obtain ⟨t', ht', rfl⟩ := G.sur .left y' (by
          have := hre _ hy'.symm
          show (deck m (c.pos y')).re < b
          simpa [deck] using this)
        have h2 : (Z .left).run t' = (Z .right).run t := by
          rw [(G.run .left t' ht').2, (G.run .right t ht).2]
          show pt (Mm u (deck m (c.pos (κ .left t')))) = pt (Mm u (a.pos (κ .right t)))
          rw [hy, hy', hm]; simp [deck]
        have h3 : t ≤ τ .right := ((G.km .right).le_iff_le ht T0).1 h1
        have tI : ∀ {t : ℝ}, t ∈ Ioo 0 T' → t ∈ Icc (0:ℝ) 1 := fun ht => ⟨ht.1.le, (ht.2.trans G.T1).le⟩
        have h4 : (Z .right).run t ∈ Z.contacts := ⟨h2 ▸ run_mem _ (tI ht'), run_mem _ (tI ht)⟩
        show Fi u (ϑ r) ∈ _
        rw [fr ht hy.symm]
        refine ⟨h4, W.side h4 hx.con (s := .right) ?_⟩
        rw [← hx.run .right]
        exact (prec_iff (W.simple _) (tI ht) (G.II (hx.mem _))).2 h3
      · right
        obtain ⟨C, l, e, hB, E, h1⟩ := G.before_pt M hx hR hr hn
        obtain ⟨f, hf, y1, y2, y3, y4⟩ := hY C hB
        obtain ⟨r₀, r₁, -, -, -, h2, h3⟩ := G.chord E hf M y1 y2 y3 y4
        refine mem_iUnion₂.2 ⟨C, hB, ?_⟩
        rw [h3]; exact ⟨r, (h2 r).2 h1, rfl⟩
  · rintro z ⟨hz, hp⟩
    obtain ⟨t', ht', e1⟩ := hz.1
    obtain ⟨t, ht, e2⟩ := hz.2
    have p1 := hp
    have p2 := W.side hz hx.con (r := .right) hp
    rw [← e1, ← hx.run .left] at p1
    rw [← e2, ← hx.run .right] at p2
    have q1 := (prec_iff (W.simple _) ht' (G.II (hx.mem _))).1 p1
    have q2 := (prec_iff (W.simple _) ht (G.II (hx.mem _))).1 p2
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · left; show z = pt 0; rw [← e1, ← h0]; exact h00
    · right
      have h0' : 0 < t := lt_of_le_of_ne ht.1 fun h => h0.ne' (W.simple .left ht' mem0 (by
        rw [e1, ← e2, ← h]; exact W.start .right))
      have t1 := G.sub' ⟨h0', q2.trans_lt (hx.mem _).2⟩
      have h1 := G.con hm t1 (G.sub' ⟨h0, q1.trans_lt (hx.mem _).2⟩) (e2.trans e1.symm)
      obtain ⟨r, hr⟩ := G.at_con M h1
      refine ⟨r, (G.ord_con M hr hR).2 (((G.km .right).le_iff_le t1 T0).2 q2), ?_⟩
      show Fi u (ϑ r) = z
      rw [fr t1 hr, e2]
  · obtain ⟨f, hf, y1, y2, y3, y4⟩ := hY C hC
    obtain ⟨l, e, E, h1⟩ := G.erl hx hC
    obtain ⟨r₀, r₁, -, -, h2, -, h3⟩ := G.chord E hf M y1 y2 y3 y4
    rw [h3]
    rintro _ ⟨r, hr, rfl⟩
    refine Or.inr ⟨r, hr.2.trans ((G.ord_con M h2 hR).2 ?_), rfl⟩
    exact ((G.km .right).le_iff_le (G.sub' (sub E ⟨(E.le _).le, le_rfl⟩)) T0).2 (h1 _)

end Grm

end IGBlueprint.Lib.N69_1Fin
