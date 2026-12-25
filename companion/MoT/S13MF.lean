import MoT.S13ME

/-!
# 13.M, part F: the seam of the cut and the seam of the middle sector

`W` is the chord of the chain `p`; `a` lists the pieces on its side `τ`, `e` those on the other side. `d` lists the pieces of the sector next to `W` inside `e`
(its bank `τ` runs along `W`), `f` is the same list seen in the pieces of `e`. The reading of `d` along `W` is a dense part of the reading of `e`, so
`a` matches `d` if and only if it matches `e` (`seam_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (Good shore)

/-- One side of `NestedCut`. -/
structure Nest (e d f : CutData) : Prop where
  out : f.out = d.out
  idx : ∀ m, (d.out m).isSome → e.idx (f.idx m) = d.idx m
  chart : ∀ m, (d.out m).isSome → EqOn (d.piece m).F ((e.piece (f.idx m)).F ∘ (f.piece m).F) (closure half)

/-- The bank `τ` of the pieces of `d` runs along the chord of `p`. -/
def Along (p : RawChain (Dec hWin 1)) (d : CutData) (τ : Side) : Prop :=
  ∀ m, (d.out m).isSome → ∃ l h c, p (d.idx m) = some (l, h, c) ∧
    ∀ x > 0, (d.piece m).F (realPt (τ.sign * x)) = (c 0).run ((d.piece m).u τ x) ∧ (d.piece m).u τ x ∈ Icc (0 : ℝ) 1

variable {γ : ℝ} {p q : RawChain (Dec hWin 1)} {a e d f : CutData} {τ : Side}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem Lists.along {σ : Side} (h : Lists γ p σ e) : Along p e σ.opp := fun m hm => by
  obtain ⟨l, g, c, e1, hp, -⟩ := h.entry hm
  refine ⟨l, g, c, e1, fun x hx => ⟨?_, ?_⟩⟩
  · have := (hp.2 σ.opp).2.2.2.2.2.2.2 x hx
    rwa [S12E1.wall_in] at this
  · have h1 := time_mem hp σ.opp hx
    have h2 := piece_times hp σ.opp
    exact ⟨h2.1.trans h1.1.le, h1.2.le.trans h2.2.2⟩

theorem real_mem (y : ℝ) : realPt y ∈ closure half :=
  N5_3Fin.shore_subset (σ := if 0 ≤ y then .right else .left) (by
    split_ifs with h
    · rcases h.eq_or_lt with rfl | h
      · have h1 := S12E1.ray_mem_shore .right (v := 0) ⟨le_rfl, zero_le_one⟩
        rwa [S12E1.ray_zero] at h1
      · exact subset_closure ⟨y, by show 0 < Side.sign .right * y; simpa [Side.sign] using h, rfl⟩
    · exact subset_closure ⟨y, by show 0 < Side.sign .left * y; simp [Side.sign]; exact not_le.1 h, rfl⟩)

/-- A common point of the two readings: the piece `m` of `f` in the bead `n` of `e`. -/
theorem nest_time (hG : Chords p) (he : Along p e τ) (hd : Along p d τ) (hN : Nest e d f) {m : ℕ} (hm : (d.out m).isSome)
    (hn : (e.out (f.idx m)).isSome) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : (f.piece m).F (realPt (τ.sign * x)) = realPt (τ.sign * y)) :
    (e.piece (f.idx m)).u τ y = (d.piece m).u τ x := by
  obtain ⟨l, g, c, e1, h1⟩ := he _ hn
  obtain ⟨l', g', c', e1', h1'⟩ := hd _ hm
  rw [hN.idx m hm, e1'] at e1
  obtain ⟨rfl, rfl, rfl⟩ : l' = l ∧ g' = g ∧ c' = c := by simpa using e1
  refine (hG _ _ _ _ e1').1 (h1 y hy).2 (h1' x hx).2 ?_
  rw [← (h1 y hy).1, ← (h1' x hx).1, hN.chart m hm (real_mem _), Function.comp_apply, h]

/-- The reading of `d` is a part of the reading of `e`. -/
theorem sub_at (hG : Chords p) (he : Along p e τ) (hd : Along p d τ) (hN : Nest e d f) (hf : Lists γ q τ f) (hl : Labelled q)
    (hGq : Chords q) (hO : OuterLen γ q f τ) (hq : forget q = e.out) {i : ℕ} {t : ℝ} {v : ℝ≥0∞} (h : At γ d τ i t v) : At γ e τ i t v := by
  obtain ⟨m, x, hm, hx, rfl, rfl, rfl⟩ := h
  have hm' : (f.out m).isSome := by rwa [hN.out]
  have hn := hf.isSome hm'
  rw [hq] at hn
  obtain ⟨G, hR⟩ := hf.rays
  have h1 := hR.eq m hm' x hx
  have h2 := outer_pos hf hl hGq hO hm' hx h1
  rw [hq, hN.out] at h2
  exact ⟨f.idx m, G m x, hn, hR.pos m hm' x hx, hN.idx m hm, nest_time hG he hd hN hm hn hx (hR.pos m hm' x hx) h1, h2.symm⟩

/-- No chord of the chain lies in the real line along an interval. -/
def Thin (p : RawChain (Dec hWin 1)) : Prop := ∀ i l h c, p i = some (l, h, c) → ∀ σ : Side, interior ((c 0).realTrace ∩ σ.ray) = ∅

/-- **Every interval of the chord has a point on both readings.** -/
theorem common_point (hG : Chords p) (hT : Thin p) (ha : Lists γ p τ a) (he : Lists γ p τ.opp e) (hd : Along p d τ) (hN : Nest e d f)
    (hf : Lists γ q τ f) (hGq : Chords q) (hO : OuterLen γ q f τ) (hq : forget q = e.out) (hF : Full γ e.out τ) {i : ℕ}
    (hi : (p i).isSome) {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) :
    ∃ u ∈ Ioo t₀ t₁, ∃ v w, At γ a τ.opp i u v ∧ At γ d τ i u w := by
  have he' : Along p e τ := by have := he.along; rwa [opp_opp] at this
  obtain ⟨⟨l, h, c⟩, ei⟩ := Option.isSome_iff_exists.1 hi
  have hc := hG _ _ _ _ ei
  have hcont := N17_2Window.continuous_run (c 0)
  -- off the side `τ`
  obtain ⟨s, hs, hsn⟩ := off_ray (σ := τ) hc (hT _ _ _ _ ei τ) h0 h01 h1
  obtain ⟨b₀, b₁, hb, hbs⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (((isOpen_Ioo (a := t₀) (b := t₁)).inter ((isClosed_closure (s := τ.physicalRay)).isOpen_compl.preimage hcont)).mem_nhds ⟨hs, hsn⟩)
  have hb01 := hb.1.trans hb.2
  have hmem : ∀ u ∈ Ioo (max b₀ t₀) (min b₁ t₁), u ∈ Ioo t₀ t₁ ∧ (c 0).run u ∉ shore τ := fun u hu =>
    ⟨⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩,
      (hbs ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩).2⟩
  -- off the other side
  obtain ⟨s', hs', hsn'⟩ := off_ray (σ := τ.opp) (a := max b₀ t₀) (b := min b₁ t₁) hc (hT _ _ _ _ ei τ.opp) (h0.trans (le_max_right _ _))
    ((max_lt hb.1 hs.1).trans (lt_min hb.2 hs.2)) ((min_le_right _ _).trans h1)
  have hI : ∀ {u}, u ∈ Ioo t₀ t₁ → u ∈ Icc (0 : ℝ) 1 := fun hu => ⟨h0.trans hu.1.le, hu.2.le.trans h1⟩
  obtain ⟨n, y, hn, hy, hni, hny⟩ := he.at_chord hG ei (hI (hmem s' hs').1) hsn'
  rw [opp_opp] at hny
  -- an interval of the bank of the piece `n`
  obtain ⟨-, -, c', -, hp, -⟩ := he.entry hn
  have hu := (hp.2 τ).2.2.2.2.1
  have hO' : IsOpen (Ioi (0 : ℝ) ∩ (e.piece n).u τ ⁻¹' Ioo (max b₀ t₀) (min b₁ t₁)) := hu.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo
  have hpos := (hF.at hn).2 _ inter_subset_left hO' ⟨y, hy, by rw [mem_preimage, hny]; exact hs'⟩
  have hn' : (forget q n).isSome := by rwa [hq]
  obtain ⟨⟨l₂, h₂, c₂⟩, e₂⟩ := Option.isSome_iff_exists.1 ((forget_isSome q n) ▸ hn')
  obtain ⟨y', hy', hyn⟩ : ∃ y' ∈ Ioi (0 : ℝ) ∩ (e.piece n).u τ ⁻¹' Ioo (max b₀ t₀) (min b₁ t₁), realPt (τ.sign * y') ∉ (c₂ 0).trace := by
    by_contra hcon
    push Not at hcon
    refine hpos.ne' ?_
    rw [← hq, ← allBanks_slice hn' hO'.measurableSet]
    refine measure_mono_null ?_ (touch_null hO)
    rintro ⟨j, z⟩ ⟨hj, hz⟩
    obtain rfl : j = n := hj
    exact ⟨hz.1, hn', by rw [curveAt_eq e₂]; exact hcon z hz⟩
  obtain ⟨G, hR⟩ := hf.rays
  obtain ⟨m, x, hm, hx, hmn, hG'⟩ := hf.reach hGq hR e₂ hy'.1 hyn
  have hm' : (d.out m).isSome := by rwa [← hN.out]
  have h3 := hmem _ hy'.2
  have hti := nest_time hG he' hd hN hm' (by rwa [hmn]) hx hy'.1 ((hR.eq m hm x hx).trans (by rw [hG']))
  rw [hmn] at hti
  obtain ⟨m₁, x₁, hm₁, hx₁, hi₁, ht₁⟩ := ha.at_chord hG ei (hI h3.1) h3.2
  exact ⟨_, h3.1, _, _, ⟨m₁, x₁, hm₁, hx₁, hi₁, ht₁, rfl⟩, ⟨m, x, hm', hx, by rw [← hN.idx m hm', hmn, hni], hti.symm, rfl⟩⟩

/-- Lengths agree along the chord: the bank `s` of `a` and the bank `t` of `e`, both of full length. -/
def Seam (γ : ℝ) (a : CutData) (s : Side) (e : CutData) (t : Side) : Prop := Matched γ a s e t ∧ Full γ a.out s ∧ Full γ e.out t

/-- **The middle sector matches along the chord if and only if the whole side does.** -/
theorem seam_iff (hlp : Labelled p) (hG : Chords p) (hT : Thin p) (ha : Lists γ p τ a) (he : Lists γ p τ.opp e) (hd : Along p d τ)
    (hN : Nest e d f) (hf : Lists γ q τ f) (hl : Labelled q) (hGq : Chords q) (hO : OuterLen γ q f τ) (hq : forget q = e.out)
    (hF : Full γ e.out τ) (hFe : FinPos γ e.out τ) (hFd : Full γ d.out τ) : Seam γ a τ.opp e τ ↔ Seam γ a τ.opp d τ := by
  have he' : Along p e τ := by have := he.along; rwa [opp_opp] at this
  have hsub : ∀ i t v, At γ d τ i t v → At γ e τ i t v := fun i t v => sub_at hG he' hd hN hf hl hGq hO hq
  constructor
  · rintro ⟨h1, h2, -⟩
    obtain ⟨h3, h4, h5⟩ := matched_iff.1 h1
    refine ⟨matched_iff.2 ⟨h3, fun m x hm hx => ?_, h5.part hsub⟩, h2, hFd⟩
    obtain ⟨m', x', hm', hx', -, -, h6⟩ := hsub _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩
    rw [← h6]; exact h4 m' x' hm' hx'
  · rintro ⟨h1, h2, -⟩
    obtain ⟨h3, h4, h5⟩ := matched_iff.1 h1
    have hA := ha.inc hlp hG h2 h3
    refine ⟨matched_iff.2 ⟨h3, hFe, extend hlp hA (he.inc hlp hG hF hFe) hsub ?_ (ha.cont hlp hG h2 h3) h5⟩, h2, hF⟩
    intro i t i' t' hi hi' ht ht' hb
    rcases hb with hb | ⟨rfl, hb⟩
    · obtain ⟨u, hu, v, w, h6, h7⟩ := common_point hG hT ha he hd hN hf hGq hO hq hF hi ht.1.le ht.2 le_rfl
      exact ⟨i, u, v, w, h6, h7, .inr ⟨rfl, hu.1⟩, .inl hb⟩
    · obtain ⟨u, hu, v, w, h6, h7⟩ := common_point hG hT ha he hd hN hf hGq hO hq hF hi ht.1.le hb ht'.2.le
      exact ⟨i, u, v, w, h6, h7, .inr ⟨rfl, hu.1⟩, .inr ⟨rfl, hu.2⟩⟩

end MoT.S13M
