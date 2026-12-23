import IGBlueprint.Lib.N49_4FinIns

/-!
# Node 49.4: the insertions determine the curve

`part_order`: equal pieces of two curves visit two points in the same order. `oneStep`: seeds of different cells are visited in the order of the
births, which is read from the chord; seeds of one cell in the order of the block, which is the rooted filling of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

theorem part_clock (c : Curve) (α β : ℝ) : ∃ φ, Clocked (c.part α β) (fun s => c.run (α + (β - α) * s)) φ :=
  clocked_fun ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn

/-- **Equal pieces visit two points in the same order.** -/
theorem part_order {c c' : Curve} {α β α' β' : ℝ} (h1 : α < β) (h1' : α' < β') (hI : α' ∈ I) (hI' : β' ∈ I)
    (h : c.part α β = c'.part α' β') {x y : Sph} (hxy : x ≠ y) {u v u' v' : ℝ} (hu : u ∈ Icc α β) (hv : v ∈ Icc α β) (huv : u ≤ v)
    (ex : c.run u = x) (ey : c.run v = y) (ox : ∀ t ∈ I, c'.run t = x → t = u') (oy : ∀ t ∈ I, c'.run t = y → t = v') : u' < v' := by
  obtain ⟨φ, hφ⟩ := part_clock c α β
  obtain ⟨ψ, hψ⟩ := part_clock c' α' β'
  rw [← h] at hψ
  have h0 : 0 < β - α := sub_pos.2 h1
  have h0' : 0 < β' - α' := sub_pos.2 h1'
  have hf : ∀ {r : ℝ}, r ∈ Icc α β → (r - α) / (β - α) ∈ I ∧ α + (β - α) * ((r - α) / (β - α)) = r := fun hr =>
    ⟨⟨div_nonneg (sub_nonneg.2 hr.1) h0.le, (div_le_one h0).2 (by linarith [hr.2])⟩, by field_simp; ring⟩
  have hg : ∀ {r : ℝ}, r ∈ I → α' + (β' - α') * r ∈ I := fun hr =>
    ⟨add_nonneg hI.1 (mul_nonneg h0'.le hr.1), by nlinarith [hr.1, hr.2, hI'.2]⟩
  -- the time of a visit of the second curve
  have key : ∀ {r : ℝ} {p : Sph}, r ∈ Icc α β → c.run r = p → ∃ s ∈ I, ψ s = φ ((r - α) / (β - α)) ∧ c'.run (α' + (β' - α') * s) = p := by
    intro r p hr hp
    obtain ⟨m, e⟩ := hf hr
    obtain ⟨s, hs, hs'⟩ := hψ.surj (hφ.maps m)
    refine ⟨s, hs, hs', ?_⟩
    have h2 : (c.part α β).run (φ ((r - α) / (β - α))) = c.run (α + (β - α) * ((r - α) / (β - α))) := hφ.run _ m
    have h3 : (c.part α β).run (ψ s) = c'.run (α' + (β' - α') * s) := hψ.run _ hs
    rw [e, hp] at h2
    rw [← h3, hs', h2]
  obtain ⟨s, hs, s1, s2⟩ := key hu ex
  obtain ⟨r, hr, r1, r2⟩ := key hv ey
  have es := ox _ (hg hs) s2
  have er := oy _ (hg hr) r2
  by_contra hn
  have hrs : r ≤ s := by
    by_contra h'
    have := mul_lt_mul_of_pos_left (not_le.1 h') h0'
    linarith
  have h4 : ψ r ≤ ψ s := hψ.mono hr hs hrs
  have h5 : φ ((u - α) / (β - α)) ≤ φ ((v - α) / (β - α)) :=
    hφ.mono (hf hu).1 (hf hv).1 (div_le_div_of_nonneg_right (by linarith) h0.le)
  have h6 : φ ((u - α) / (β - α)) = φ ((v - α) / (β - α)) := le_antisymm h5 (by rw [← s1, ← r1]; exact h4)
  have h7 : (c.part α β).run (φ ((u - α) / (β - α))) = c.run (α + (β - α) * ((u - α) / (β - α))) := hφ.run _ (hf hu).1
  have h8 : (c.part α β).run (φ ((v - α) / (β - α))) = c.run (α + (β - α) * ((v - α) / (β - α))) := hφ.run _ (hf hv).1
  rw [(hf hu).2, ex] at h7
  rw [(hf hv).2, ey] at h8
  exact hxy (by rw [← h7, h6, h8])

/-- The order of the visits passes to another curve with the same insertions. -/
theorem order_le {K : ℝ} {w : Word} {g : HField} {z : SeedList} {X X' : Curve} (hz : inHalf z) (h : chordInsertions K w g z X)
    (h' : chordInsertions K w g z X') (hd : X.denseVisits z) (hd' : X'.denseVisits z) {i j : ℕ} (hij : X.visitOrder z i j) :
    X'.visitOrder z i j := by
  obtain ⟨⟨b1, b2⟩, -, -, b3, T, ⟨hT, -⟩, h4⟩ := h
  obtain ⟨-, -, -, -, T', ⟨hT', -⟩, h4'⟩ := h'
  set c := graphPath K w g
  have hopen : ∀ i, IsOpen (Fusion.cell (fusedAt K w g (z i))) := fun i => N51_1Fin.Tre.atPoint_open
  have hm : ∀ i, pt (z i) ∈ Fusion.cell (fusedAt K w g (z i)) := fun i => (h4 i).1.1.1.2.2.1
  have hr : ∀ {Y : Curve}, Y.denseVisits z → ∀ i, Y.firstTime {pt (z i)} ∈ Y.inRegion (Fusion.cell (fusedAt K w g (z i))) := fun hY i =>
    ⟨N37_3.firstTime_mem _ _, by rw [N44_1Fin.Cod.visit_run hY i]; exact hm i⟩
  have hij : X.firstTime {pt (z i)} < X.firstTime {pt (z j)} := hij
  show X'.firstTime {pt (z i)} < X'.firstTime {pt (z j)}
  obtain ⟨ti, bi, -, ci⟩ := (h4 i).2
  obtain ⟨tj, bj, -, cj⟩ := (h4 j).2
  obtain ⟨ti', bi', -, ci'⟩ := (h4' i).2
  obtain ⟨tj', bj', -, cj'⟩ := (h4' j).2
  obtain rfl : ti' = ti := (b1 _ bi.2.1).unique bi' bi
  obtain rfl : tj' = tj := (b1 _ bj.2.1).unique bj' bj
  have ri := hr hd i
  have rj := hr hd j
  have ri' := hr hd' i
  have rj' := hr hd' j
  have si := Fil.region_sub (h4 i).1.2.1 ri
  have sj := Fil.region_sub (h4 j).1.2.1 rj
  have si' := Fil.region_sub (h4' i).1.2.1 ri'
  have sj' := Fil.region_sub (h4' j).1.2.1 rj'
  have ei := (ci _ ri.1).2 si
  have ej := (cj _ rj.1).2 sj
  have ei' := (ci' _ ri'.1).2 si'
  have ej' := (cj' _ rj'.1).2 sj'
  have hle := hT.2.1 ri.1 rj.1 hij.le
  rw [ei, ej] at hle
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hn
    have := hT'.2.1 rj'.1 ri'.1 (not_lt.1 hn)
    rw [ei', ej'] at this
    exact absurd this (not_le.2 hlt)
  · have eV : Fusion.cell ((fusedAt K w g ∘ z) j) = Fusion.cell ((fusedAt K w g ∘ z) i) := b2 _ _ _ bj (heq ▸ bi)
    rw [eV] at sj
    have hE := Fil.ends (hopen i) (h4 i).1.2.1
    have hE' := Fil.ends (hopen i) (h4' i).1.2.1
    have hne : pt (z i) ≠ pt (z j) := fun e => by
      rw [hz.2 (OnePoint.coe_injective e)] at hij; exact lt_irrefl _ hij
    exact part_order hE.2.2 hE'.2.2 hE'.1 hE'.2.1 ((h4 i).1.2.2.1.trans (h4' i).1.2.2.1.symm) hne si sj hij.le
      (N44_1Fin.Cod.visit_run hd i) (N44_1Fin.Cod.visit_run hd j) (fun t ht e => N44_1Fin.Cod.visit_only hd' ht e)
      fun t ht e => N44_1Fin.Cod.visit_only hd' ht e

/-- **The step `OneStep`.** -/
theorem oneStep : OneStep := fun _ _ _ _ _ _ hz h h' hd hd' => N44_1Fin.Cod.same_of_order hd hd' (by
  funext i j
  exact propext ⟨order_le hz h h' hd hd', order_le hz h' h hd' hd⟩)

end IGBlueprint.Lib.N49_4Fin
