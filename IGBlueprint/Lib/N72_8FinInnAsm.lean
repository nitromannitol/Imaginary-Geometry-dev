import IGBlueprint.Lib.N72_8FinInnDefs
import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_8FinGra
import IGBlueprint.Lib.N72_6FinCrtDet

/-!
# Node 72.8, `InnerOpen` and `InnerVisit`: the assembly

`spread`: a constant which is locally constant along the bank and `0` at the end is `0`. `free_end`: the free part of a wall ends at the seam, or, at the critical weight on the left, at the
copy of the foot; from there the bank runs along the copy of the lap. `innerOpen_of`, `innerVisit_of`: the two parts of 72.8 from the parts of `N72_8FinInnDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Inn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (Facts)
open IGBlueprint.Lib.N72_7Fin (Cur seam)

variable {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {B : Curve} {θ m l r : ℝ} {N N' M M' E : Region}

theorem Runs.mono (h : Runs m N M E p S x θ B l r) (h1 : N ⊆ N') (h2 : M ⊆ M') (h3 : ∀ b u, S b u ⊆ S' b u) : Runs m N' M' E p S' x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4.trans h1, p5, p6, p7, p8, p9, p10.trans h2, p11, h3 _ _ p12, p13⟩

/-- **With the constant `0` and off the real line** the walk is one of 72.5. -/
theorem Runs.passes (h : Runs 0 N M E p S x θ B l r) (hN : ∀ z ∈ N, ∀ t : ℝ, z ≠ realPt t) : Passes p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, hn, p14, c, hc, q, hq, w, hw, p15, p16, p17, -, p18⟩ := h
  rw [N21_2Fin.shift_zero] at p13
  have h0 : ∀ y t : ℝ, f (realPt y) ≠ realPt t := fun y t => hN _ (p4 ⟨_, real_cl y, rfl⟩) t
  exact ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p5, p6, p7, p8, fun y _ t e => absurd e (h0 y t), fun y t e => absurd e (h0 y t), p9, p11, p12, p13, n, hn, p14, c, hc, q, hq, w, hw,
    p15, p16, p17, p18⟩

/-- **If the window is over the open half-plane too**, the walk is clear. -/
theorem Runs.clear (h : Runs 0 N half E p S x θ B l r) (hN : ∀ z ∈ N, ∀ t : ℝ, z ≠ realPt t) : N72_6Fin.Clear p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, hn, p14, c, hc, q, hq, w, hw, p15, p16, p17, -, p18⟩ := h
  rw [N21_2Fin.shift_zero] at p13
  have h0 : ∀ y t : ℝ, f (realPt y) ≠ realPt t := fun y t => hN _ (p4 ⟨_, real_cl y, rfl⟩) t
  exact ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p5, p6, p7, p8, fun y _ t e => absurd e (h0 y t), fun y t e => absurd e (h0 y t),
    fun y hy => absurd (p10 hy) (N43_4Fin.real_not_half y), p9, p11, p12, p13, n, hn, p14, c, hc, q, hq, w, hw, p15, p16, p17, p18⟩

/-- **A constant which does not change along the curve.** `J`: the times at which two walks can be compared. -/
theorem spread {Q : ℝ → ℝ → ℝ → Prop} {J : Set ℝ} {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (hJ : ∀ t ∈ Ioo 0 e, ∀ ε > 0, ∃ t' ∈ Ioo (t - ε) t, t' ∈ J)
    (has : ∀ t ∈ Ioo 0 e, ∃ m, ∃ l ∈ Ioo 0 t, ∃ r ∈ Ioo t 1, Q m l r)
    (uniq : ∀ m m' l r l' r' : ℝ, l ∈ Ioo (0 : ℝ) 1 → r ∈ Ioo l 1 → l' ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo l' 1 → Q m l r → Q m' l' r' → ∀ t ∈ Ioo l r, t ∈ Ioo l' r' → t ∈ J → m = m')
    (last : ∃ l ∈ Ioo 0 e, ∃ r ∈ Ioo e 1, Q 0 l r) {t : ℝ} (ht : t ∈ Ioo 0 e) {m l r : ℝ} (hl : l ∈ Ioo 0 t) (hr : r ∈ Ioo t 1) (hQ : Q m l r) : m = 0 := by
  by_contra hm
  let A : Set ℝ := {t | ∃ l r, 0 < l ∧ r < 1 ∧ t ∈ Ioo l r ∧ Q 0 l r}
  let A' : Set ℝ := {t | ∃ m l r, m ≠ 0 ∧ 0 < l ∧ r < 1 ∧ t ∈ Ioo l r ∧ Q m l r}
  have oA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ⟨l, r, h1, h2, h3, h4⟩ => mem_of_superset (isOpen_Ioo.mem_nhds h3) fun t' h' => ⟨l, r, h1, h2, h', h4⟩
  have oA' : IsOpen A' := isOpen_iff_mem_nhds.2 fun t ⟨m, l, r, h0, h1, h2, h3, h4⟩ => mem_of_superset (isOpen_Ioo.mem_nhds h3) fun t' h' => ⟨m, l, r, h0, h1, h2, h', h4⟩
  obtain ⟨t₁, ht₁, ⟨l₁, r₁, a1, a2, a3, a4⟩, m₂, l₂, r₂, b0, b1, b2, b3, b4⟩ := isPreconnected_Ioo (a := (0 : ℝ)) (b := e) A A' oA oA' (fun t ht => by
      obtain ⟨m, l, hl, r, hr, h⟩ := has t ht
      by_cases h0 : m = 0
      · subst h0; exact Or.inl ⟨l, r, hl.1, hr.2, ⟨hl.2, hr.1⟩, h⟩
      · exact Or.inr ⟨m, l, r, h0, hl.1, hr.2, ⟨hl.2, hr.1⟩, h⟩) (by
      obtain ⟨l, hl, r, hr, h⟩ := last
      exact ⟨(l + e) / 2, ⟨by linarith [hl.1, he.1], by linarith [hl.2]⟩, l, r, hl.1, hr.2, ⟨by linarith [hl.2], by linarith [hl.2, hr.1]⟩, h⟩)
    ⟨t, ht, m, l, r, hm, hl.1, hr.2, ⟨hl.2, hr.1⟩, hQ⟩
  have hpos : 0 < t₁ - max l₁ l₂ := sub_pos.2 (max_lt a3.1 b3.1)
  obtain ⟨t', ht', h'⟩ := hJ t₁ ht₁ _ hpos
  have k : max l₁ l₂ < t' := by linarith [ht'.1]
  exact b0 (uniq 0 m₂ l₁ r₁ l₂ r₂ ⟨a1, by linarith [a3.1, a3.2]⟩ ⟨a3.1.trans a3.2, a2⟩ ⟨b1, by linarith [b3.1, b3.2]⟩ ⟨b3.1.trans b3.2, b2⟩ a4 b4 t'
    ⟨(le_max_left _ _).trans_lt k, ht'.2.trans a3.2⟩ ⟨(le_max_right _ _).trans_lt k, ht'.2.trans b3.2⟩ h').symm

theorem ins_open (hd : d.record p x) : IsOpen (ins d) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.1; exact h1.1.2.1.1

theorem ins_half (hd : d.record p x) : ins d ⊆ half := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.1; exact h1

/-- **The free part of a wall.** Before its end `e` there is no exceptional landing, and from `e` to the seam there are only exceptional landings. -/
theorem free_end (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) :
    (¬(p.c = crit p.K ∧ s = .left) ∨ ∃ v ∈ Ioo (0 : ℝ) c, (banks p x s).run v = d.embed (realPt (1 + d.foot)) ∧
      (∀ t ∈ Ioo (0 : ℝ) v, ∀ y ∈ Icc 0 (1 + d.foot), (banks p x s).run t ≠ d.embed (realPt y)) ∧
      ∀ t ∈ Ico v c, ∃ y ∈ Icc 0 (1 + d.foot), (banks p x s).run t = d.embed (realPt y)) := by
  by_cases h : p.c = crit p.K ∧ s = .left
  swap
  · exact Or.inl h
  right
  obtain ⟨hcr, rfl⟩ := h
  obtain ⟨θ, hθ, e1, h0⟩ := wall_part hg hp hs hd .left
  obtain rfl : θ = c := (bank_half hs .left).1 (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hc) (e1.trans e.symm)
  obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, -, a5, -⟩ := hd.rcd.2.1
  obtain ⟨b, hb, b1, b2⟩ := a5 (by rw [← N72_3Fin.crit_iff hp]; exact hcr)
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hi := N72_6Fin.emb_inj hg hd.rcd
  have hWm : ∀ u ∈ Icc (0 : ℝ) 1, (d.walls .left).run u ∈ closure half := fun u hu => (hd.root.walls .left).2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun u => d.embed ((d.walls .left).run u)) (hE.comp (N17_2Window.continuous_run (d.walls .left)).continuousOn hWm)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, (banks p x .left).run (θ * κ u) = d.embed ((d.walls .left).run u) := fun u hu => by
    rw [← N17_1Fin.part_run _ ⟨hθ.1.le, hθ.2.le⟩ (hκ.maps hu), h0]; exact hκ.run u hu
  have hbI : b ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb
  have pos : 0 < 1 + d.foot := by linarith [a1.1]
  have hfb : (d.walls .left).run b = realPt (1 + d.foot) := by
    rw [← N60_4Fin.part_start _ b 1, b1]; exact (N59_1Fin.line_simple pos.ne').2
  have line : ∀ u ∈ Icc b 1, ∃ y ∈ Icc 0 (1 + d.foot), (d.walls .left).run u = realPt y := fun u hu => by
    have h1 : (d.walls .left).run u ∈ ((d.walls .left).part b 1).trace := by rw [N15_1.trace_part _ hb.1.le hb.2.le le_rfl]; exact ⟨u, hu, rfl⟩
    rw [b1, N62_7Fin.Slit.line_trace, uIcc_of_ge pos.le] at h1
    obtain ⟨y, hy, h2⟩ := h1
    exact ⟨y, hy, h2.symm⟩
  have back : ∀ t ∈ Ioo (0 : ℝ) θ, ∃ u ∈ Ioo (0 : ℝ) 1, θ * κ u = t := fun t ht => by
    obtain ⟨u, hu, h1⟩ := hκ.surj (show t / θ ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg ht.1.le hθ.1.le, (div_le_one hθ.1).2 ht.2.le⟩)
    have h2 : θ * κ u = t := by rw [h1]; field_simp [hθ.1.ne']
    refine ⟨u, ⟨hu.1.lt_of_ne fun h3 => ?_, hu.2.lt_of_ne fun h3 => ?_⟩, h2⟩
    · rw [← h3, hκ.zero, mul_zero] at h2; exact ht.1.ne h2
    · rw [h3, hκ.one, mul_one] at h2; exact ht.2.ne h2.symm
  have hbE : (banks p x .left).run (θ * κ b) = d.embed (realPt (1 + d.foot)) := by rw [hrun b hbI, hfb]
  have hκb := hκ.maps hbI
  have k1 : 0 < κ b := hκb.1.lt_of_ne fun h => by
    rw [← h, mul_zero] at hbE
    have h1 : d.embed pole = pt 0 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1
    have h2 := hi (real_cl _) N17_2Chart.pole_mem (hbE.symm.trans ((bank_half hs .left).2.1.trans h1.symm))
    exact OnePoint.coe_ne_infty _ h2
  have k2 : κ b < 1 := hκb.2.lt_of_ne fun h => by
    rw [h, mul_one, e] at hbE
    have h2 := hi (real_cl _) (real_cl _) ((N72_7Fin.lap_start hd.rcd).1.symm.trans hbE)
    exact pos.ne (N44_2Fin.realPt_inj h2)
  refine ⟨θ * κ b, ⟨mul_pos hθ.1 k1, mul_lt_of_lt_one_right hθ.1 k2⟩, hbE, fun t ht y hy h => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := back t ⟨ht.1, ht.2.trans (mul_lt_of_lt_one_right hθ.1 k2)⟩
    have hub : u < b := by
      by_contra hn
      exact absurd ht.2 (not_lt.2 (mul_le_mul_of_nonneg_left (hκ.mono hbI (Ioo_subset_Icc_self hu) (not_lt.1 hn)) hθ.1.le))
    rw [hrun u (Ioo_subset_Icc_self hu)] at h
    have h2 := hi (hWm u (Ioo_subset_Icc_self hu)) (real_cl _) h
    exact disjoint_left.1 b2 ⟨u, ⟨hu.1, hub⟩, h2⟩ ⟨y, hy, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := back t ⟨(mul_pos hθ.1 k1).trans_le ht.1, ht.2⟩
    by_cases hub : b ≤ u
    · obtain ⟨y, hy, h⟩ := line u ⟨hub, hu.2.le⟩
      exact ⟨y, hy, by rw [hrun u (Ioo_subset_Icc_self hu), h]⟩
    · have h1 : θ * κ u = θ * κ b := le_antisymm (mul_le_mul_of_nonneg_left (hκ.mono (Ioo_subset_Icc_self hu) hbI (not_le.1 hub).le) hθ.1.le) ht.1
      exact ⟨1 + d.foot, ⟨pos.le, le_rfl⟩, by rw [h1, hbE]⟩

end IGBlueprint.Lib.N72_8Fin.Inn
