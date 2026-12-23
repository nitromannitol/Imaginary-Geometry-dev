import IGBlueprint.Lib.N19_1RepEnum

/-!
# Node 19.1, repaired: the listed chambers are the gaps of the past and the domain of the future

`cel_cases`, `exists_cel`, `cel_inj`: the active chambers of the list are the members of `cells A`, each once.
`ear_iff`: the order of the list is the order of the positions on the floor.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (land_of frontier_unique gap_half)
open IGBlueprint.Lib.N17_3Fin (gap_ends pos pos_pole pos_real)

variable {A p : Curve} {C D : Chamber} {n m : ℕ}

/-- The chamber of the future. -/
def fc (A : Curve) : Chamber := ⟨dom A, pt 0, realPt (-1)⟩

/-- All chambers cut out by the arc. -/
def cells (A : Curve) : Set Chamber := insert (fc A) (gaps A)

theorem cells_comp (g : Geo A p) (hC : C ∈ cells A) : IsComp (half \ A.trace) C.U := by
  rcases hC with rfl | hC
  · exact dom_comp g.land
  · exact gap_comp g.land hC

theorem fc_notMem (g : Geo A p) : fc A ∉ gaps A := fun h => gap_ne_dom g h rfl

theorem cells_inj (g : Geo A p) (hC : C ∈ cells A) (hD : D ∈ cells A) (h : C.U = D.U) : C = D := by
  rcases hC with rfl | hC <;> rcases hD with rfl | hD
  · rfl
  · exact absurd h.symm (gap_ne_dom g hD)
  · exact absurd h (gap_ne_dom g hC)
  · exact frontier_unique g.order hC hD h

/-! ### Positions -/

theorem emb_real {q : ℝ} (hq : 0 ≤ q) : emb (ENNReal.ofReal q) = realPt q := by
  unfold emb; rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq]

theorem pos_emb_lt {a b : ℝ≥0∞} : pos (emb a) < pos (emb b) ↔ a < b := by
  have key : ∀ t : ℝ≥0∞, t ≠ ⊤ → pos (emb t) = -(t.toReal + 2)⁻¹ := fun t ht => by
    unfold emb; rw [ite_eq_right ht, pos_real]
  have hT : pos (emb ⊤) = 0 := by unfold emb; rw [ite_eq_left rfl]; rfl
  have hn : ∀ t : ℝ≥0∞, 0 < (t.toReal + 2)⁻¹ := fun t => inv_pos.2 (by linarith [ENNReal.toReal_nonneg (a := t)])
  by_cases ha : a = ⊤
  · subst ha
    refine iff_of_false ?_ not_top_lt
    rw [hT, not_lt]
    by_cases hb : b = ⊤
    · rw [hb, hT]
    · rw [key b hb]; linarith [hn b]
  · by_cases hb : b = ⊤
    · subst hb
      refine iff_of_true ?_ (lt_top_iff_ne_top.2 ha)
      rw [hT, key a ha]; linarith [hn a]
    · rw [key a ha, key b hb, neg_lt_neg_iff, inv_lt_inv₀ (by linarith [ENNReal.toReal_nonneg (a := b)])
        (by linarith [ENNReal.toReal_nonneg (a := a)]), add_lt_add_iff_right, ENNReal.toReal_lt_toReal ha hb]

theorem ray_emb {z : Sph} (hz : z ∈ (alongRay .right).trace) : ∃ t : ℝ≥0∞, z = emb t := by
  rw [N7_3Fin.alongRay_trace] at hz
  rcases hz with rfl | ⟨s, hs, rfl⟩
  · exact ⟨⊤, by unfold emb; rw [ite_eq_left rfl]⟩
  · have hs : (0 : ℝ) ≤ 1 * s := hs
    exact ⟨ENNReal.ofReal s, (emb_real (by linarith)).symm⟩

/-- The ends of a gap, from the rational points which it reaches. -/
theorem gap_marks (g : Geo A p) (hn : pt (zs n) ∉ A.trace) (hC : C ∈ gaps A) (hU : C.U = cmp A n) :
    C.enter = emb (hi A n) ∧ C.leave = emb (lo A n) := by
  obtain ⟨h1, h2, h3⟩ := gap_ends hC
  obtain ⟨e, he⟩ := ray_emb h1
  obtain ⟨l, hl⟩ := ray_emb h2
  rw [he, hl, pos_emb_lt] at h3
  have hz : pt (zs n) ∈ half \ A.trace := ⟨⟨_, zs_mem n, rfl⟩, hn⟩
  have key : ∀ q : ℚ, 0 < q → (At A (pt (zs n)) q ↔ l < ENNReal.ofReal q ∧ ENNReal.ofReal q < e) := fun q hq => by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [at_iff hz, ← cmp_eq, ← hU, gap_reach g hC hq', he, hl, ← emb_real hq'.le, pos_emb_lt, pos_emb_lt]
  have hbt : ∀ {a b : ℝ≥0∞}, a < b → ∃ q : ℚ, 0 < q ∧ a < ENNReal.ofReal q ∧ ENNReal.ofReal q < b := fun {a b} hab => by
    obtain ⟨q, -, h5, h6⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hab
    refine ⟨q, ?_, h5, h6⟩
    have h7 : 0 < ENNReal.ofReal q := bot_le.trans_lt h5
    exact_mod_cast ENNReal.ofReal_pos.1 h7
  constructor
  · rw [he]; congr 1
    refine le_antisymm (le_of_forall_lt fun a ha => ?_) (iSup_le fun q => ?_)
    · obtain ⟨q, h5, h6, h7⟩ := hbt (max_lt ha h3)
      refine ((le_max_left a l).trans_lt h6).trans_le (le_iSup_of_le q ?_)
      rw [ite_eq_left ⟨h5, (key q h5).2 ⟨(le_max_right a l).trans_lt h6, h7⟩⟩]
    · split_ifs with h
      · exact ((key q h.1).1 h.2).2.le
      · exact bot_le
  · rw [hl]; congr 1
    refine le_antisymm (le_iInf fun q => ?_) (le_of_forall_gt fun a ha => ?_)
    · split_ifs with h
      · exact ((key q h.1).1 h.2).1.le
      · exact le_top
    · obtain ⟨q, h5, h6, h7⟩ := hbt (lt_min ha h3)
      refine (iInf_le_of_le q ?_).trans_lt (h7.trans_le (min_le_left a e))
      rw [ite_eq_left ⟨h5, (key q h5).2 ⟨h6, h7.trans_le (min_le_right a e)⟩⟩]

/-- **An active chamber is the chamber of the future or a gap of the past.** -/
theorem cel_cases (g : Geo A p) (hn : Act A n) : (Ft A n ∧ cel A n = fc A) ∨ (¬ Ft A n ∧ cel A n ∈ gaps A) := by
  have hz : pt (zs n) ∈ half \ A.trace := ⟨⟨_, zs_mem n, rfl⟩, hn.1⟩
  obtain ⟨y, hy, hf, hL⟩ := land_of g.land
  rcases comp_cases g (U := cmp A n) ⟨_, hz, cmp_eq A n⟩ with h | ⟨C, hC, h⟩
  · left
    have h1 : Ft A n := (at_iff hz _).2 ⟨hL.not_mem_trace (by norm_num) (by linarith), by
      rw [← cmp_eq, h]; exact dom_real g.land hf (by linarith) (by norm_num)⟩
    refine ⟨h1, ?_⟩
    unfold cel fc; rw [ite_eq_left h1, h]
  · right
    have h1 : ¬ Ft A n := fun hF => by
      have h2 := ((at_iff hz _).1 hF).2
      rw [← cmp_eq, ← h] at h2
      exact gap_far g hC hf (by linarith) (by norm_num) h2
    refine ⟨h1, ?_⟩
    obtain ⟨h2, h3⟩ := gap_marks g hn.1 hC h
    unfold cel
    rw [ite_eq_right h1, ← h2, ← h3, ← h]
    exact hC

theorem cel_mem (g : Geo A p) (hn : Act A n) : cel A n ∈ cells A := by
  rcases cel_cases g hn with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem ft_iff (g : Geo A p) (hn : Act A n) : Ft A n ↔ cel A n = fc A := by
  rcases cel_cases g hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true h1 h2
  · exact iff_of_false h1 fun h => fc_notMem g (h ▸ h2)

theorem nft_iff (g : Geo A p) (hn : Act A n) : ¬ Ft A n ↔ cel A n ∈ gaps A := by
  rcases cel_cases g hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_false (not_not.2 h1) (h2 ▸ fc_notMem g)
  · exact iff_of_true h1 h2

/-- **Every chamber is listed.** -/
theorem exists_cel (g : Geo A p) (hC : C ∈ cells A) : ∃ n, Act A n ∧ cel A n = C := by
  have hc := cells_comp g hC
  have hr := comp_region hc
  have hs := (comp_closed hc).1
  have hex : ∃ n, pt (zs n) ∈ C.U := by
    refine exists_zs (V := pt ⁻¹' C.U) (hr.1.preimage OnePoint.continuous_coe) ?_ ?_
    · obtain ⟨z, hz⟩ := hr.2.nonempty
      obtain ⟨w, -, rfl⟩ := (hs hz).1
      exact ⟨w, hz⟩
    · intro w hw
      obtain ⟨u, hu, he⟩ := (hs hw).1
      exact pt_inj he ▸ hu
  have h1 := Nat.find_spec hex
  set n := Nat.find hex
  have h2 : cmp A n = C.U := by
    refine comp_eq ⟨_, hs h1, cmp_eq A n⟩ hc ⟨pt (zs n), ?_, h1⟩
    rw [cmp_eq]; exact mem_connectedComponentIn (hs h1)
  have h3 : Act A n := ⟨(hs h1).2, fun m hm h => Nat.find_min hex hm (h2 ▸ h)⟩
  exact ⟨n, h3, cells_inj g (cel_mem g h3) hC ((cel_U A n).trans h2)⟩

/-- **No chamber is listed twice.** -/
theorem cel_inj (hn : Act A n) (hm : Act A m) (h : cel A n = cel A m) : n = m := by
  have h1 : cmp A n = cmp A m := by rw [← cel_U, h, cel_U]
  have hself : ∀ {k}, Act A k → pt (zs k) ∈ cmp A k := fun {k} hk => by
    rw [cmp_eq]; exact mem_connectedComponentIn ⟨⟨_, zs_mem k, rfl⟩, hk.1⟩
  rcases lt_trichotomy n m with h2 | h2 | h2
  · exact absurd (h1 ▸ hself hn) (hm.2 n h2)
  · exact h2
  · exact absurd (h1 ▸ hself hm) (hn.2 m h2)

/-- **The order of the list.** -/
theorem ear_iff (g : Geo A p) (hn : Act A n) (hm : Act A m) : Ear A n m ↔
    (cel A n ∈ gaps A ∧ cel A m = fc A) ∨
      (cel A n ∈ gaps A ∧ cel A m ∈ gaps A ∧ pos (cel A m).enter ≤ pos (cel A n).leave) := by
  unfold Ear
  rw [nft_iff g hn, nft_iff g hm, ft_iff g hm]
  refine or_congr Iff.rfl (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
  rw [(gap_marks g hm.1 h2 (cel_U A m)).1, (gap_marks g hn.1 h1 (cel_U A n)).2, ← not_lt, ← not_lt, pos_emb_lt]

end IGBlueprint.Lib.N19_1Rep
