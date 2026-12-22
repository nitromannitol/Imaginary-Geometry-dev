import IGBlueprint.Lib.N34_5FinSamLif
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N32_3FinPa

/-!
# Node 34.5, step `SameStep`: the past at a mark determines the chain up to the mark

The past at the mark `j` in area time (`same_past`) gives the past at each earlier mark, hence both rays from this mark (`pastStep`),
its two walls (`rel_index`) and its lens. The identification of the lens gives the driver and the force point on the circle at the
levels of the earlier marks. These levels are dense, so the lifts differ by one multiple of the full turn (`turns`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N32_2Fin (Full)

variable {k : ℝ} {q : ℕ → ℂ} {L R L₁ R₁ : ℕ → Ray} {c c₁ : Contour}

/-- The left side depends on the past only. -/
theorem side_congr' {z : ℂ} (h : ∀ r, 0 ≤ r → c.η (c.through z - r) = c₁.η (c₁.through z - r)) :
    c.side z .left = c₁.side z .left := by
  have key : Curve.ofFun (fun x => if x < 1 then pt (c.η (c.through z + Side.left.sign * x / (1 - x))) else pole) =
      Curve.ofFun (fun x => if x < 1 then pt (c₁.η (c₁.through z + Side.left.sign * x / (1 - x))) else pole) := by
    refine ofFun_congr fun x hx => ?_
    by_cases h1 : x < 1
    · simp only [ite_eq_left h1]
      have h2 : ∀ T : ℝ, T + Side.left.sign * x / (1 - x) = T - x / (1 - x) := fun T => by
        show T + -1 * x / (1 - x) = _
        ring
      rw [h2, h2, h _ (div_nonneg hx.1 (by linarith))]
    · simp only [ite_eq_right h1]
  exact congrArg Curve.rev key

/-- **The left side at a mark determines its two walls.** -/
theorem same_wls (hD : dyadicSeeds ⊤ ⊆ range q) (G : Geo k q L R c) (G₁ : Geo k q L₁ R₁ c₁) (i : ℕ)
    (hs : c.side (q i) .left = c₁.side (q i) .left) (h : ∃ l : Lens, l.atWalls k (wls (L i) (R i)) .right)
    (h₁ : ∃ l : Lens, l.atWalls k (wls (L₁ i) (R₁ i)) .right) : wls (L₁ i) (R₁ i) = wls (L i) (R i) := by
  obtain ⟨e, e', W, F, hL, hR⟩ := G.world
  obtain ⟨f, f', W₁, F₁, hL₁, hR₁⟩ := G₁.world
  have hv : q i ∈ range q := mem_range_self i
  obtain ⟨a1, a2⟩ := pastStep k e e' f f' _ W W₁ hD c _ c₁ _ F F₁ _ hv hs
  obtain ⟨d, hd⟩ := W.alt _ hv
  have hd₁ : Alt (f (q i)) (f' (q i)) d := a1 ▸ a2 ▸ hd
  obtain ⟨a, ha⟩ := hL i
  obtain ⟨b, hb⟩ := hR i
  obtain ⟨a', ha'⟩ := hL₁ i
  obtain ⟨b', hb'⟩ := hR₁ i
  have e1 : wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex (b - a)).sequence) := by rw [ha, hb]; exact wls_eq (W.nL _ hv) a b
  have e2 : wls (L₁ i) (R₁ i) = ((f (q i)).sequence, ((f' (q i)).addIndex (b' - a')).sequence) := by rw [ha', hb']; exact wls_eq (W₁.nL _ hv) a' b'
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h₁
  have n1 := rel_index W hD F hv hd e1 (fun hk => G.one hk i) (fun hk => G.many hk i .right) hl
  have n2 := rel_index W₁ hD F₁ hv hd₁ e2 (fun hk => G₁.one hk i) (fun hk => G₁.many hk i .right) hl'
  rw [e1, e2, n1, n2, a1, a2]

/-- **Step 2: the past at a mark determines the chain up to the mark, the earlier marks and their walls.** -/
theorem sameStep : SameStep := by
  intro k u q L R c e L₁ R₁ c₁ e₁ _ hq G G₁ E E₁ j hj hj₁ hs
  obtain ⟨ep, ep', W, F, -, -⟩ := G.world
  obtain ⟨fp, fp', W₁, F₁, -, -⟩ := G₁.world
  set T := c.through (q j) with hT
  set a := c₁.through (q j) - T with ha
  have past : ∀ t ≤ T, c₁.η (t + a) = c.η t := fun t ht => by
    have := same_past F.area F₁.area hs (r := T - t) (by linarith)
    rw [show c.through (q j) - (T - t) = t by rw [← hT]; ring,
      show c₁.through (q j) - (T - t) = t + a by rw [ha]; ring] at this
    exact this.symm
  have img : ∀ t ≤ T, c.η '' Iic t = c₁.η '' Iic (t + a) := fun t ht => by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r + a, add_le_add_left (a := a) hr, past r (le_trans hr ht)⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : r - a ≤ t := by have : r ≤ t + a := hr; linarith
      refine ⟨r - a, h1, ?_⟩
      rw [← past _ (h1.trans ht), sub_add_cancel]
  have dom : ∀ t ≤ T, e.U (e.A t) = e₁.U (e₁.A (t + a)) ∧ e.A t = e₁.A (t + a) := fun t ht =>
    dom_eq E.contour E₁.contour (lt_of_le_of_lt ht hj) (lt_of_le_of_lt (by rw [ha]; linarith) hj₁) (img t ht)
  have hTI : T ∈ e.I := by rw [E.contour.1]; exact hj
  have hUs : ∀ s ≤ e.A T, e₁.U s = e.U s := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := lvl_time E.contour.2.2.1 hTI hs
    obtain ⟨h1, h2⟩ := dom t ht
    rw [h1, ← h2]
  have thr : ∀ i, c.through (q i) ≤ T → c₁.through (q i) = c.through (q i) + a := fun i hi => by
    refine (F₁.once _ (mem_range_self i) _ ?_).symm
    rw [past _ hi]
    exact F.thru.val _ (mem_range_self i)
  have sid : ∀ i, c.through (q i) ≤ T → c₁.side (q i) .left = c.side (q i) .left := fun i hi => by
    refine side_congr' fun r hr => ?_
    rw [thr i hi, ← past _ (show c.through (q i) - r ≤ T by linarith)]
    congr 1; ring
  have act : ∀ i, c.through (q i) ≤ T → c.through (q i) < c.through u ∧ c₁.through (q i) < c₁.through u := fun i hi =>
    ⟨lt_of_le_of_lt hi hj, lt_of_le_of_lt (by rw [thr i hi, ha]; linarith) hj₁⟩
  have wal : ∀ i, c.through (q i) ≤ T → wls (L₁ i) (R₁ i) = wls (L i) (R i) := fun i hi =>
    same_wls hq.dy G G₁ i (sid i hi).symm ⟨_, (E.ident i (act i hi).1).1⟩ ⟨_, (E₁.ident i (act i hi).2).1⟩
  set D : Set ℝ := {s | ∃ i, c.through (q i) ≤ T ∧ s = e.A (c.through (q i))} with hD
  have hDS : D ⊆ Iic (e.A T) := by
    rintro _ ⟨i, hi, rfl⟩
    exact E.contour.2.2.1.2.2.2.2.2.1 (E.contour.2.2.1.2.1 T hTI hi) hTI hi
  have hcl : Iic (e.A T) ⊆ closure D := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := lvl_time E.contour.2.2.1 hTI hs
    rcases ht.eq_or_lt with rfl | ht
    · exact subset_closure ⟨j, le_rfl, rfl⟩
    have h1 : t ∈ closure ((c.through '' range q) ∩ Iio T) := by
      rw [inter_comm]
      exact F.thru.dense.open_subset_closure_inter isOpen_Iio ht
    have h2 : ContinuousAt e.A t :=
      E.contour.2.2.1.2.2.2.2.1.continuousAt (E.contour.2.2.1.1.mem_nhds (E.contour.2.2.1.2.1 T hTI ht.le))
    refine closure_mono ?_ (h2.continuousWithinAt.mem_closure_image h1)
    rintro _ ⟨_, ⟨⟨_, ⟨i, rfl⟩, rfl⟩, h3⟩, rfl⟩
    exact ⟨i, le_of_lt h3, rfl⟩
  have o := E.contour.2.2.2.1
  have o₁ := E₁.contour.2.2.2.1
  obtain ⟨m, hm⟩ := turns hcl hDS (continuousOn_univ.1 o.1) (continuousOn_univ.1 o.2.1)
    (continuousOn_univ.1 o₁.1) (continuousOn_univ.1 o₁.2.1) (by
      rintro s hs
      have hsT := hDS hs
      obtain ⟨i, hi, rfl⟩ := hs
      have i1 := (E.ident i (act i hi).1).2.2
      have i2 := (E₁.ident i (act i hi).2).2.2
      rw [thr i hi, ← (dom _ hi).2] at i2
      have h5 : lns k (L₁ i) (R₁ i) (q i) u = lns k (L i) (R i) (q i) u := by
        show diskAt k (wls (L₁ i) (R₁ i)) _ _ = diskAt k (wls (L i) (R i)) _ _
        rw [wal i hi]
      rw [h5] at i2
      obtain ⟨h6, h7⟩ := ident_eq (hUs _ hsT).symm (E.contour.2.2.2.2.2.1 _) i1 i2
      exact ⟨h6, h7, i1.1, i2.1⟩)
  exact ⟨a, m, fun t ht => ⟨past t ht, (dom t ht).2.symm⟩, by rw [ha]; ring,
    fun s hs => ⟨hUs s hs, hm s hs⟩, fun i hi => ⟨thr i hi, wal i hi, sid i hi⟩⟩

end IGBlueprint.Lib.N34_5Fin
