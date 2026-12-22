import IGBlueprint.Lib.N7_3FinLand
import IGBlueprint.Lib.N7_3FinArc
import IGBlueprint.Lib.N15_1Early

/-!
# Node 7.3: the boundary values of the current word along the walk

* `Stop.hgt`: the relation between the word and the original wall survives an active piece;
* `Hgt.cum_opp`: the cumulative weights of the word on the flank are at least `avoid k`;
* `Hgt.low`: at a threshold the wall read up to the next mark is nonpositive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands Cut dom)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

theorem signs {w : Word} (hw : w.ordered) (s : Side) : ∀ m ∈ w.atSide s, 0 ≤ s.sign * m.1 := by
  obtain ⟨-, h2, -, h4⟩ := hw
  intro m hm
  cases s
  · obtain ⟨i, rfl⟩ := List.get_of_mem hm
    have := h2 i
    simp only [Side.sign, neg_mul, one_mul]
    exact neg_nonneg.2 this
  · obtain ⟨i, rfl⟩ := List.get_of_mem hm
    have := h4 i
    simp only [Side.sign, one_mul]
    exact this

theorem cum_eq {w : Word} (hw : w.ordered) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if s.sign * m.1 ≤ r then m.2 else 0).sum := by
  unfold Word.cum
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h3 : i < (w.atSide s).length := by simpa using h2
  have h4 := signs hw s _ (List.getElem_mem h3)
  simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem]
  refine if_congr ?_ rfl rfl
  have h5 : |((w.atSide s)[i]).1| = s.sign * ((w.atSide s)[i]).1 := by
    rw [← abs_of_nonneg h4, abs_mul]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]
  rw [h5]

theorem heights_cum {k : ℝ} {w : Word} (hw : w.ordered) (s : Side) {x : ℝ} (hx : 0 < s.sign * x)
    (hm : ∀ m ∈ w.atSide s, m.1 ≠ x) :
    w.heights k x = s.sign * lam k * (1 + w.cum s (s.sign * x)) := by
  rw [heights_side s w hx hm, cum_eq hw]

theorem sum_right (l : Marks) (x : ℝ) : ∀ᶠ z in 𝓝[>] x,
    (l.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (l.map fun m => if m.1 ≤ x then m.2 else 0).sum := by
  have h := val_right ⟨0, l⟩ x
  filter_upwards [h] with z hz
  rw [val_eq, val_eq] at hz
  simpa using hz

theorem cum_right_cont {w : Word} (hw : w.ordered) (s : Side) (r : ℝ) :
    ∀ᶠ z in 𝓝[>] r, w.cum s z = w.cum s r := by
  filter_upwards [sum_right ((w.atSide s).map fun m => (s.sign * m.1, m.2)) r] with z hz
  rw [List.map_map, List.map_map] at hz
  rw [cum_eq hw, cum_eq hw]
  exact hz

/-- The marks of one side. -/
def spots (w : Word) (s : Side) : Finset ℝ := ((w.atSide s).map Prod.fst).toFinset

theorem not_spot {w : Word} {s : Side} {x : ℝ} (h : x ∉ spots w s) : ∀ m ∈ w.atSide s, m.1 ≠ x := by
  intro m hm e
  exact h (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, e⟩))

namespace Stop

variable {s : Side} {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}

theorem heights (h : Stop s W t A Z x c) (k : ℝ) {w : Word} (hw : w.ordered) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
      (∀ z, Z (realPt y) = realPt z → realPt z ∉ c.trace →
        (pushed w W t).heights k y = w.heights k z) ∧
      (Z (realPt y) ∈ c.trace → (pushed w W t).heights k y = -(s.sign * lam k)) := by
  have hinj : Function.Injective fun y : ℝ => Z (realPt y) := fun a b e =>
    realPt_inj (h.emb.inj (realPt_mem a) (realPt_mem b) e)
  refine ⟨insert 0 (locs w W t ∪ (fun y : ℝ => Z (realPt y)) ⁻¹'
    (realPt '' (spots w s ∪ spots w s.opp : Set ℝ))), ?_, fun y hy => ?_⟩
  · exact ((locs w W t).finite_toSet.union (((Finset.finite_toSet _).union
      (Finset.finite_toSet _)).image _ |>.preimage hinj.injOn)).insert 0
  simp only [mem_insert_iff, mem_union, not_or, mem_preimage, Finset.mem_coe] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hspot : ∀ z, Z (realPt y) = realPt z → z ∉ spots w s ∧ z ∉ spots w s.opp := fun z hz =>
    ⟨fun h1 => hy2 ⟨z, Or.inl h1, hz.symm⟩, fun h1 => hy2 ⟨z, Or.inr h1, hz.symm⟩⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne s) hy0) with hs | hs
  · have hs' : 0 < s.opp.sign * y := by rw [sign_opp]; linarith
    refine ⟨fun z hz hzc => ?_, fun hm => ?_⟩
    · have h1 : Z (realPt y) ∈ Z '' shut s := ⟨_, ⟨y, hs.le, rfl⟩, rfl⟩
      rw [h.trav.left, hz] at h1
      have h2 := mem_opp.1 (h1.resolve_right hzc)
      have ha := h.opp_alive h2
      refine h.drv.heights_alive k s.opp w (by rw [sign_opp]; linarith) ha
        (h.cut.img_of_zip ha hz) hs' hy1 (not_spot (hspot z hz).2)
    · rw [h.drv.heights_flank k s.opp w hs' hy1 (signs hw s.opp) fun z hz ha he => ?_]
      · rw [sign_opp, neg_mul]
      · have h1 := h.cut.zip ha
        rw [he] at h1
        rw [h1] at hm
        exact disjoint_left.1 h.walk.off hm ⟨z, hz, rfl⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := h.side_val hs
    refine ⟨fun z' hz' _ => ?_, fun hm => ?_⟩
    · have : z' = z := realPt_inj (hz'.symm.trans h4)
      subst this
      exact h.drv.heights_alive k s w (h.lnd.pos.trans h1) h2 h3 hs hy1 (not_spot (hspot _ h4).1)
    · rw [h4] at hm
      exact absurd (h.real_le hm) (not_le.2 h1)

/-- **The heights after an active piece.** -/
theorem hgt (h : Stop s W t A Z x c) {k : ℝ} {w : Word} (hw : w.ordered) {u : Wall} {f : SphereMap}
    {P : Curve} (hf : Trav s f P) (hb : Hgt k s u f (w.heights k))
    (hc : ∀ a b : ℝ, a < b → ∃ x ∈ Icc a b, realPt x ∉ c.trace) :
    Hgt k s u (f ∘ Z) ((pushed w W t).heights k) :=
  hb.comp hf h.trav.piece hc (h.heights k hw)

end Stop

section Class

variable {k : ℝ} {s : Side} {u : Wall} {f : SphereMap} {w : Word}

/-- **The cumulative weights on the flank.** -/
theorem Hgt.cum_opp (hb : Hgt k s u f (w.heights k)) (hk : ordinary k) (hw : w.ordered) {r : ℝ}
    (hr : 0 ≤ r) : avoid k ≤ w.cum s.opp r := by
  obtain ⟨S, hS, h⟩ := hb
  have hne : ∀ᶠ z in 𝓝[>] r, s.opp.sign * z ∉ S ∪ spots w s.opp := by
    have h1 : ((fun z => s.opp.sign * z) ⁻¹' (S ∪ spots w s.opp : Set ℝ)).Finite :=
      (hS.union (Finset.finite_toSet _)).preimage fun x _ y _ e =>
        mul_left_cancel₀ (sign_ne s.opp) e
    have h2 : ((fun z => s.opp.sign * z) ⁻¹' (S ∪ spots w s.opp : Set ℝ) \ {r})ᶜ ∈ 𝓝 r :=
      (h1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz' hm
    exact hz ⟨hm, (show r < z from hz').ne'⟩
  obtain ⟨z, h1, h2, h3⟩ := ((cum_right_cont hw s.opp r).and (hne.and self_mem_nhdsWithin)).exists
  have hz : 0 < z := lt_of_le_of_lt hr h3
  rw [mem_union, not_or] at h2
  have h4 : s.opp.sign * (s.opp.sign * z) = z := by rw [← mul_assoc, sign_sq, one_mul]
  have h5 := heights_cum (k := k) hw s.opp (x := s.opp.sign * z) (by rw [h4]; exact hz)
    (not_spot h2.2)
  rw [h4, h1] at h5
  have hl : 0 < lam k := lam_pos hk.1
  have hs0 := sign_ne s.opp
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  obtain ⟨g1, g2, g3⟩ := h _ h2.1
  have hneg : s.sign * (s.opp.sign * z) < 0 := by
    have : s.sign = -s.opp.sign := by rw [sign_opp, neg_neg]
    rw [this, neg_mul, h4]
    linarith
  have hss : s.sign = -s.opp.sign := by rw [sign_opp, neg_neg]
  by_cases ho : f (realPt (s.opp.sign * z)) ∈ s.opp.physicalRay
  · have h6 := g1 ho
    rw [h5, hss] at h6
    have h7 : s.opp.sign * lam k * (1 + w.cum s.opp r) = s.opp.sign * lam k * (1 + avoid k) := by
      rw [h6]; ring
    have := mul_left_cancel₀ (mul_ne_zero hs0 hl.ne') h7
    linarith
  · have h6 := g2 ho
    have h8 := g3 hneg ho
    rw [h5, hss] at h6
    have h7 : s.opp.sign * lam k * (1 + w.cum s.opp r) =
        s.opp.sign * lam k * (1 - seen s u f (s.opp.sign * z)) := by
      rw [h6]; ring
    have := mul_left_cancel₀ (mul_ne_zero hs0 hl.ne') h7
    linarith

/-- A word of the walk that is not ready is at its threshold on the side of the walk. -/
theorem Hgt.thr (hb : Hgt k s u f (w.heights k)) (hk : ordinary k) (hw : w.ordered)
    (hn : ¬ w.ready) : w.cum s 0 ≤ -2 := by
  have h1 : w.cum .left 0 ≤ -2 ∨ w.cum .right 0 ≤ -2 := by
    rw [← N15_1.threshold_iff_cum]
    by_contra h
    exact hn ⟨hw, h⟩
  have h2 : -2 < w.cum s.opp 0 := by
    have := hb.cum_opp hk hw le_rfl
    unfold avoid at this
    linarith [hk.1]
  cases s
  · exact h1.resolve_right (not_le.2 h2)
  · exact h1.resolve_left (not_le.2 h2)

/-- At the threshold the wall read before the next mark is nonpositive. -/
theorem Hgt.low (hb : Hgt k s u f (w.heights k)) (hk : ordinary k) (hw : w.ordered)
    (hn : w.cum s 0 ≤ -2) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 ≤ s.sign * y →
      (∀ m ∈ w.atSide s, s.sign * m.1 ≤ s.sign * y → s.sign * m.1 ≤ 0) →
        f (realPt y) ∉ s.opp.physicalRay → seen s u f y ≤ 0 := by
  obtain ⟨S, hS, h⟩ := hb
  refine ⟨insert 0 (S ∪ spots w s), (hS.union (Finset.finite_toSet _)).insert 0,
    fun y hy h0 hm ho => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hs : 0 < s.sign * y := lt_of_le_of_ne h0 (mul_ne_zero (sign_ne s) hy0).symm
  have h1 := heights_cum (k := k) hw s hs (not_spot hy2)
  have h2 : w.cum s (s.sign * y) = w.cum s 0 := by
    rw [cum_eq hw, cum_eq hw]
    congr 1
    exact List.map_congr_left fun m hm' => if_congr
      ⟨fun h3 => hm m hm' h3, fun h3 => h3.trans h0⟩ rfl rfl
  have h3 := (h y hy1).2.1 ho
  rw [h1, h2] at h3
  have h4 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h3
  linarith

end Class

end IGBlueprint.Lib.N7_3Fin
