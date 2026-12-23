import IGBlueprint.Lib.N36_2FinMkt

/-!
# Node 36.2, step `BlockStep`: the visits of the components

`cvx_iff`: the order form of `Cvx`. `cvx_fut`: the future of a mark visits each component of the open future without interruption.
`shift`: the same in the clock of an earlier mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- **The order form.** -/
theorem cvx_iff {S : Set I} : Cvx S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ x y, a < x → x < y → y < b → ∃ t ∈ S, x < t ∧ t < y := by
  constructor
  · intro h a ha b hb x y h1 h2 h3
    obtain ⟨z, h4, h5⟩ := exists_between h2
    have h6 : z ∈ closure S := h.out (subset_closure ha) (subset_closure hb) ⟨(h1.trans h4).le, (h5.trans h3).le⟩
    obtain ⟨t, ht, hS⟩ := mem_closure_iff.1 h6 (Ioo x y) isOpen_Ioo ⟨h4, h5⟩
    exact ⟨t, hS, ht⟩
  · intro h
    refine ⟨fun x hx z hz y hy => ?_⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · exact hx
    rcases hy.2.eq_or_lt with rfl | h2
    · exact hz
    refine mem_closure_iff.2 fun O hO hyO => ?_
    obtain ⟨l, r, ⟨h3, h4⟩, h5⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨x, h1⟩ ⟨z, h2⟩).1 (hO.mem_nhds hyO)
    have h6 : max x l < y := max_lt h1 h3
    have h7 : y < min z r := lt_min h2 h4
    obtain ⟨l', h8, h9⟩ := exists_between h6
    obtain ⟨r', h10, h11⟩ := exists_between h7
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.1 hx (Iio l') isOpen_Iio ((le_max_left _ _).trans_lt h8)
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff.1 hz (Ioi r') isOpen_Ioi (h11.trans_le (min_le_left _ _))
    obtain ⟨t, ht, h12, h13⟩ := h a ha' b hb' l' r' ha (h9.trans h10) hb
    exact ⟨t, h5 ⟨((le_max_right _ _).trans_lt h8).trans h12, h13.trans (h11.trans_le (min_le_right _ _))⟩, ht⟩

theorem comp_inter {O O' D : Set ℂ} {x : ℂ} (hD : IsComp O D) (hO : O' ⊆ O) (hxD : x ∈ D) :
    connectedComponentIn O' x ⊆ D := by
  obtain ⟨z, -, rfl⟩ := hD
  rw [connectedComponentIn_eq hxD]
  exact connectedComponentIn_mono _ hO

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m n : ℕ} {l : Lens} {g : I → I} {y y' : ℂ}

/-- **The future of a mark visits each component of the open future without interruption.** -/
theorem cvx_fut (G : Geo k q L R c) (m : ℕ) {U : Set ℂ} (hU : IsComp (points (c.openSide (q m) .right)) U) :
    Cvx {v : I | fw c (q m) v ∈ pt '' U} := by
  have key : ∃ l : Lens, l.atWalls k (wls (L m) (R m)) .right ∧ points (l.window (q m)) = U := by
    rcases le_or_gt k 2 with h | h
    · obtain ⟨⟨l, h1, -⟩, h2⟩ := G.one h m
      refine ⟨l, h1, ?_⟩
      have h3 := N34_5FinPrj.window_connected h1.1.1 (q m)
      rw [(h2 l h1).1] at h3 ⊢
      obtain ⟨x, hx, rfl⟩ := hU
      exact Subset.antisymm (h3.isPreconnected.subset_connectedComponentIn hx le_rfl) (connectedComponentIn_subset _ _)
    · obtain ⟨l, h1, -, h2⟩ := (G.many h m .right).2.1 U hU
      exact ⟨l, h1, h2⟩
  obtain ⟨l, h1, rfl⟩ := key
  obtain ⟨g, K⟩ := link G h1
  exact K.cvx

/-- The change of the clock from the mark to an earlier one. -/
def sft (d v : ℝ) : ℝ := (d * (1 - v) + v) / ((1 + d) * (1 - v) + v)

theorem sft_den {d v : ℝ} (hd : 0 ≤ d) (hv : v ∈ I) : 0 < (1 + d) * (1 - v) + v := by
  nlinarith [mul_nonneg hd (sub_nonneg.2 hv.2)]

theorem sft_mem {d v : ℝ} (hd : 0 ≤ d) (hv : v ∈ I) : sft d v ∈ I := by
  have h := sft_den hd hv
  have h1 : 0 ≤ 1 - v := sub_nonneg.2 hv.2
  exact ⟨div_nonneg (add_nonneg (mul_nonneg hd h1) hv.1) h.le, (div_le_one h).2 (by nlinarith)⟩

theorem sft_eq {d v : ℝ} (hd : 0 ≤ d) (hv : v ∈ I) (h1 : v < 1) : sft d v = usr (d + v/(1-v)) := by
  have h := sft_den hd hv
  have h2 : 1 - v ≠ 0 := by linarith
  have h3 : 1 + (d + v/(1-v)) ≠ 0 := by linarith [inv_nonneg hv.1 h1]
  unfold sft usr
  rw [div_eq_div_iff h.ne' h3]
  field_simp
  ring

/-- **The visits of a region of the future of `m`, in the clock of the earlier mark `i`.** -/
theorem shift (h : c.through (q i) ≤ c.through (q m)) {U : Set ℂ} (hU : Disjoint U (c.η '' Iic (c.through (q m))))
    (hc : Cvx {v : I | fw c (q m) v ∈ pt '' U}) : Cvx {v : I | fw c (q i) v ∈ pt '' U} := by
  have hd : 0 ≤ c.through (q m) - c.through (q i) := sub_nonneg.2 h
  set d := c.through (q m) - c.through (q i) with hdd
  set φ : I → I := fun v => ⟨sft d v, sft_mem hd v.2⟩ with hφ
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun v => (sft_den hd v.2).ne') _
  have hpole : ∀ z : ℂ, ∀ v : I, fw c z v ∈ pt '' U → (v : ℝ) < 1 := fun z v hv => by
    refine lt_of_le_of_ne v.2.2 fun h1 => ?_
    obtain ⟨w, -, e⟩ := hv
    rw [h1, fw_one] at e
    exact OnePoint.coe_ne_infty _ e
  have e : {v : I | fw c (q i) v ∈ pt '' U} = φ '' {v : I | fw c (q m) v ∈ pt '' U} := by
    ext v
    constructor
    · intro hv
      have h1 := hpole _ v hv
      have h0 := inv_nonneg v.2.1 h1
      obtain ⟨w, hw, e⟩ := hv
      rw [fw_lt h1] at e
      have e := OnePoint.coe_injective e
      have h2 : c.through (q m) < c.through (q i) + v/(1-v) := by
        by_contra hn
        exact disjoint_left.1 hU hw ⟨_, not_lt.1 hn, e.symm⟩
      have h3 : 0 ≤ (v:ℝ)/(1-v) - d := by linarith
      obtain ⟨h4, h5⟩ := usr_mem h3
      refine ⟨⟨_, h4⟩, ⟨w, hw, ?_⟩, Subtype.ext ?_⟩
      · rw [fw_lt h5, usr_inv h3]
        rw [e]; congr 2; ring
      · show sft d (usr _) = v
        rw [sft_eq hd h4 h5, usr_inv h3, add_sub_cancel, inv_usr h1]
    · rintro ⟨w, hw, rfl⟩
      have h1 := hpole _ w hw
      have h0 := inv_nonneg w.2.1 h1
      show fw c (q i) (sft d w) ∈ pt '' U
      have h2 : 0 ≤ d + (w:ℝ)/(1-w) := add_nonneg hd h0
      rw [sft_eq hd w.2 h1, fw_lt (usr_mem h2).2, usr_inv h2]
      have h3 : fw c (q m) w ∈ pt '' U := hw
      rw [fw_lt h1] at h3
      have : c.through (q i) + (d + (w:ℝ)/(1-w)) = c.through (q m) + (w:ℝ)/(1-w) := by rw [hdd]; ring
      rwa [this]
  rw [e]
  exact hc.image hφc

end IGBlueprint.Lib.N36_2Fin
