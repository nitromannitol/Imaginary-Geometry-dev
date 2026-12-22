import IGBlueprint.Lib.N42_1FinCutGeo
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N61_1G

/-!
# Node 42.1: one active piece

`Reg.piece`: a regular stage of an ordered word up to a positive finite time, possibly its lifetime,
is a `Piece`: at the visible points the word after the piece has the heights of the word before it, and
over the piece it reads the flank value.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.StrongMarkov
  InteractingSLE MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

theorem lam_chi {k : ℝ} (hk : 0 < k) : π * chi k / lam k = -avoid k := by
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  unfold avoid chi lam QuantumZipper.chiC InteractingSLE.sleLambda
  field_simp
  nlinarith

/-- The flank value for every angle of the plan. -/
theorem flank_value {k : ℝ} (hk : flowing k) (s : Side) {δ : ℝ} (hδ : |δ| ≤ π) :
    avoid k ≤ -1 + s.sign * (s.sign * lam k + δ * chi k) / lam k := by
  have h1 := lam_chi hk.1
  have h2 := lam_pos hk.1
  have h3 : 0 ≤ chi k / lam k := by
    have h4 : 0 ≤ π * (chi k / lam k) := by
      rw [← mul_div_assoc, h1]
      unfold avoid
      linarith [hk.2]
    exact (mul_nonneg_iff_of_pos_left Real.pi_pos).1 h4
  have h5 : -1 + s.sign * (s.sign * lam k + δ * chi k) / lam k = s.sign * δ * (chi k / lam k) := by
    have := N7_3Fin.sign_sq s
    field_simp
    linear_combination (lam k) * this
  have h6 : -π ≤ s.sign * δ := by
    have := abs_le.1 hδ
    cases s <;> simp only [Side.sign] <;> linarith
  rw [h5]
  have h7 : avoid k = -π * (chi k / lam k) := by rw [mul_div_assoc] at h1; linarith
  rw [h7]
  exact mul_le_mul_of_nonneg_right h6 h3

theorem reword_pushed {w : Word} {a : Stage} (h : Fine w a) (t : ℝ≥0) :
    a.reword w t = pushed w a.toDrive.realDriver t := by
  have h1 := reword_left h t
  have h2 := reword_right h t
  cases hr : a.reword w t with
  | mk l r =>
    rw [hr] at h1 h2
    simp only at h1 h2
    rw [h1, h2]
    rfl

/-- The chart of a regular stage on the real line, in terms of the points alive at `t`. -/
theorem Reg.alive {v : Word} {a : Stage} (h : Reg v a) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) ≤ a.life) : ∃ W : ℝ → ℝ, W = a.toDrive.realDriver ∧ Drv W t ∧
      (∀ s : Side, ∀ x ∈ s.ray, a.zipChart t (realPt x) ∈ (a.segment t).trace ∨
        ∃ y ∈ s.ray, a.zipChart t (realPt x) = realPt y ∧ Al W t y ∧ img W t y = x) ∧
      (∀ y, Al W t y → realPt y ∉ (a.segment t).trace) ∧
      (∀ y, Al W t y → a.zipChart t (realPt (img W t y)) = realPt y) ∧
      a.reword v t = pushed v W t ∧ (v.ordered → (a.reword v t).ordered) := by
  obtain ⟨b, hb, hbW, hbη, hbZ, hbs, hbr⟩ := h.exists_fine ht0 ht
  have hcut := cut_of hb.good ht0
  have htr := trace_segment hb.good ht0
  obtain ⟨U, -, ⟨-, h0, hinf⟩⟩ := zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1
    hb.good.2.1 ht0
  have h0A : (0 : ℂ) ∈ b.η '' Icc 0 t := ⟨0, ⟨le_rfl, bot_le⟩, hb.good.1.1.1⟩
  have hgeo := h.geo ht0 ht
  rw [← hbZ, ← hbs] at hgeo ⊢
  rw [← hbr]
  refine ⟨b.toDrive.realDriver, by unfold Drive.realDriver; rw [hbW], hcut.drv, fun s x hx => ?_, fun y hy => ?_, fun y hy => hcut.zip hy,
    reword_pushed hb t, fun hv => reword_ordered hv hb t⟩
  · rcases hcut.real_val h0A hinf hgeo.maps
      (fun x hx hx' z₀ hz₀ => LiftedFuture.zipChart_ne hb.good ht0 hx hx' hz₀)
      (fun x hx he => LiftedFuture.eq_pole hb.good ht0 hx he) hx with ⟨z, hz, he⟩ | h1
    · exact Or.inl (by rw [htr, he]; exact ⟨z, hz, rfl⟩)
    · exact Or.inr h1
  · rw [htr]
    rintro ⟨z, hz, he⟩
    have hz' : z = y := OnePoint.coe_injective he
    exact hcut.hit y (hz' ▸ hz) hy

theorem ordered_side {v : Word} (hv : v.ordered) {s : Side} {m : ℝ × ℝ} (hm : m ∈ v.atSide s) :
    0 ≤ s.sign * m.1 := by
  cases s
  · have h1 := N14_1.left_nonpos hv (show m ∈ v.left from hm)
    simp only [Side.sign]
    linarith
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show m ∈ v.right from hm)
    have h1 : 0 ≤ v.xR i := hv.2.2.2 i
    have h2 : v.xR i = m.1 := congrArg Prod.fst hi
    simp only [Side.sign]
    linarith

/-- A mark on an open ray sits on that side. -/
theorem mark_side {v : Word} (hv : v.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∈ v.marks) :
    ∃ m ∈ v.atSide s, m.1 = x := by
  have hx' : 0 < s.sign * x := hx
  rcases (N7_1H.mem_marks v x).1 hm with h | ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
  · exact absurd h (ray_ne hx)
  · have h3 := ordered_side hv (s := .left) (show m ∈ v.atSide .left from h1)
    cases s
    · exact ⟨m, h1, h2⟩
    · simp only [Side.sign] at h3 hx'
      linarith
  · have h3 := ordered_side hv (s := .right) (show m ∈ v.atSide .right from h1)
    cases s
    · simp only [Side.sign] at h3 hx'
      linarith
    · exact ⟨m, h1, h2⟩

/-- An alive point whose image is the image of a mark is that mark. -/
theorem eq_of_loc {W : ℝ → ℝ} {t : ℝ} (hd : Drv W t) {s : Side} {m y : ℝ} (hy : y ∈ s.ray)
    (ha : Al W t y) (he : loc s W t m = img W t y) : m = y := by
  by_contra hne
  have h1 := (hd.order hy ha hne).1 (by rw [he])
  have hopen : ∀ᶠ z in 𝓝 y, Al W t z := (N61_1.isOpen_alive hd.cont hd.pos.le).mem_nhds ha
  have hgt : ∀ᶠ z in 𝓝 y, s.sign * m < s.sign * z :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds h1)
  obtain ⟨⟨z, hz, hlt, -, h2, h3⟩, -⟩ := exists_near hy Set.finite_empty (hopen.and hgt)
  have h4 := (hd.order (m := m) hz h2 (fun h => h3.ne (by rw [h]))).2 h3
  have h5 := hd.mono hz hlt h2 ha
  rw [he] at h4
  exact absurd h4 (not_le.2 h5)

theorem Reg.piece {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ordered) {a : Stage} (h : Reg v a) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    Piece k v (a.zipChart t) (a.segment t) (a.reword v t) := by
  have hgeo := h.geo ht0 ht
  obtain ⟨W, -, hd, h1, h2, h3, h4, h5⟩ := h.alive ht0 ht
  have hvis : ∀ {s : Side} {x y : ℝ}, x ∈ s.ray → a.zipChart t (realPt x) = realPt y →
      realPt y ∉ (a.segment t).trace → y ∈ s.ray ∧ Al W t y ∧ img W t y = x := by
    intro s x y hx he hn
    rcases h1 s x hx with h6 | ⟨y', hy, h6, h7, h8⟩
    · exact absurd (he ▸ h6) hn
    · obtain rfl : y' = y := N7_3Fin.realPt_inj (h6.symm.trans he)
      exact ⟨hy, h7, h8⟩
  refine ⟨hgeo, h5 hv, ⟨_, (locs v W t).finite_toSet, fun s x hx hn y he hy => ?_⟩,
    ⟨_, (locs v W t).finite_toSet, fun s x hx hn he δ hδ => ?_⟩, fun s x hx hm y he hy => ?_⟩
  · obtain ⟨h6, h7, h8⟩ := hvis hx he hy
    rw [h4]
    refine hd.heights_alive k s v h6 h7 h8 hx hn fun m hm he' => hn ?_
    have h9 := mem_locs (W := W) (t := t) hm
    rw [he', hd.loc_self h6 h7, h8] at h9
    exact h9
  · have h6 := hd.heights_flank k s v (y := x) hx hn (fun m hm => ordered_side hv hm) fun z hz hz' hz'' => by
      have h7 := h3 z hz'
      rw [hz''] at h7
      exact h2 z hz' (h7 ▸ he)
    rw [h4, h6]
    exact flank_value hk s hδ
  · obtain ⟨h6, h7, h8⟩ := hvis hx he hy
    obtain ⟨m', hm', he'⟩ := mark_side (h5 hv) hx hm
    rw [h4, atSide_pushed] at hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
    have h9 := eq_of_loc hd h6 h7 (he'.trans h8.symm)
    rw [← h9, N7_1H.mem_marks]
    cases s
    · exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
    · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

end IGBlueprint.Lib.N42_1Fin
