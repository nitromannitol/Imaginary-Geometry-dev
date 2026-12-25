import MoT.S12R2A

/-! # 12-R2, second part: the arcs around one point of the chord (deterministic)

`Slit η T F`: `F` is the continuous extension to the closed half-plane of the inverse slit map of the chord
`η` at time `T`. Around every point `η t`, `0 < t < T`, there are arbitrarily small rational arcs. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Complex Filter Topology QuantumZipper QuantumZipper.JS
open scoped ENNReal

namespace MoT.S12R2

/-- `F` is the extended inverse slit map of `η` at time `T`. -/
structure Slit (η : ℝ → ℂ) (T : ℝ) (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F Hbar
  holo : DifferentiableOn ℂ F H
  inj : InjOn F H
  holder : ∀ R : ℝ, 0 < R → IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R)
  off : ∀ z ∈ H, F z ∉ η '' Ioc 0 T
  inj0 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F x = F y → x = y
  tip : F 0 = η T
  surj : ∀ t ∈ Ioo 0 T, ∃ x : ℝ, 0 < x ∧ F x = η t
  onArc : ∀ x : ℝ, F x ∈ H → F x ∈ η '' Ioc 0 T
  far : ∃ q : ℝ, 0 < q ∧ ∀ x : ℝ, F x ∈ H → x < q

/-- The neighbourhood of `[a, b]` which is used. -/
def nbhd (a b : ℝ) : Set ℂ := Ioo (a - (b - a)) (b + (b - a)) ×ℂ Ioo (-1) (4 * (b - a))

/-- The properties of one arc on the chord `S`. -/
structure Piece (S : Set ℂ) (F : ℂ → ℂ) (a b : ℝ) : Prop where
  chart : S12R1.IsShadowChart a b (nbhd a b) F
  box : Icc a b ×ℂ Ioc 0 (3 * (b - a)) ⊆ nbhd a b
  off : Disjoint (F '' (nbhd a b ∩ {z | 0 < z.im})) S
  sub : F '' S12R1.base a b ⊆ S ∩ {z | 0 < z.im}
  near : ∃ V : Set ℂ, IsOpen V ∧ (∀ x ∈ Ioo a b, F (x : ℂ) ∈ V) ∧ S ∩ V ⊆ F '' S12R1.base a b

/-- The tail of a simple chord is closed. -/
theorem isClosed_tail {η : ℝ → ℂ} (hη : IsSimpleChord η) {T : ℝ} (hT : 0 ≤ T) :
    IsClosed (η '' Ici T) := by
  obtain ⟨-, hc, -, -, hinf⟩ := hη
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hinf.eventually (eventually_gt_atTop (‖z‖ + 1)))
  have hK : IsClosed (η '' Icc T (max M T)) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono fun s hs => hT.trans hs.1)).isClosed
  have h1 : z ∈ closure (η '' Icc T (max M T)) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨w, ⟨hwV, hwb⟩, s, hs, rfl⟩ :=
      mem_closure_iff_nhds.1 hz _ (inter_mem hV (Metric.ball_mem_nhds z one_pos))
    refine ⟨η s, hwV, s, ⟨hs, ?_⟩, rfl⟩
    by_contra hlt
    have h2 := hM s ((le_max_left _ _).trans (not_le.1 hlt).le)
    have h3 : ‖η s‖ ≤ ‖z‖ + ‖η s - z‖ := norm_le_norm_add_norm_sub' _ _
    rw [Metric.mem_ball, dist_eq_norm] at hwb
    linarith
  rw [hK.closure_eq] at h1
  exact image_mono (fun s hs => hs.1) h1

variable {η : ℝ → ℂ} {T : ℝ} {F : ℂ → ℂ}

theorem ofReal_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := by
  show (0 : ℝ) ≤ (x : ℂ).im
  simp

/-- The arc coincides with the chord near its inner points. -/
theorem near_arc (hη : IsSimpleChord η) (hF : Slit η T F) (hT : 0 < T) {a b : ℝ} (ha : 0 < a)
    (hin : ∀ x ∈ Icc a b, F (x : ℂ) ∈ H) :
    ∃ V : Set ℂ, IsOpen V ∧ (∀ x ∈ Ioo a b, F (x : ℂ) ∈ V) ∧
      η '' Ici 0 ∩ V ⊆ F '' S12R1.base a b := by
  obtain ⟨q, hq0, hq⟩ := hF.far
  have hFc : Continuous fun x : ℝ => F x := hF.cont.comp_continuous continuous_ofReal ofReal_Hbar
  set Z : Set ℂ := (fun x : ℝ => F x) '' (Icc 0 q \ Ioo a b) ∪ (η '' Ici T ∪ {0}) with hZ
  have hZc : IsClosed Z :=
    ((isCompact_Icc.diff isOpen_Ioo).image hFc).isClosed.union
      ((isClosed_tail hη hT.le).union isClosed_singleton)
  refine ⟨Zᶜ, hZc.isOpen_compl, fun x hx => ?_, ?_⟩
  · have hxH := hin x (Ioo_subset_Icc_self hx)
    have hx0 : 0 < x := ha.trans hx.1
    rintro (⟨y, hy, hyx⟩ | ⟨s, hs, hsx⟩ | h0)
    · exact hy.2 (hF.inj0 y x hy.1.1 hx0.le hyx ▸ hx)
    · obtain ⟨r, hr, hrx⟩ := hF.onArc x hxH
      have hrs : r = s := hη.2.2.1 hr.1.le (hT.le.trans hs) (hrx.trans hsx.symm)
      have hrT : r = T := le_antisymm hr.2 (hrs ▸ hs)
      have h1 : F ((0 : ℝ) : ℂ) = F x := by rw [ofReal_zero, hF.tip, ← hrT, hrx]
      exact hx0.ne (hF.inj0 0 x le_rfl hx0.le h1)
    · have h1 : F x = 0 := h0
      rw [h1] at hxH
      exact lt_irrefl (0 : ℝ) hxH
  · rintro _ ⟨⟨s, hs, rfl⟩, hsZ⟩
    have hs0 : 0 < s := lt_of_le_of_ne hs fun h => hsZ (Or.inr (Or.inr (by rw [← h]; exact hη.1)))
    have hsT : s < T := not_le.1 fun h => hsZ (Or.inr (Or.inl ⟨s, h, rfl⟩))
    obtain ⟨x, hx0, hx⟩ := hF.surj s ⟨hs0, hsT⟩
    have hxH : F x ∈ H := by rw [hx]; exact hη.2.2.2.1 s hs0
    have hxab : x ∈ Ioo a b := by
      by_contra h
      exact hsZ (Or.inl ⟨x, ⟨⟨hx0.le, (hq x hxH).le⟩, h⟩, hx⟩)
    exact ⟨x, ⟨x, Ioo_subset_Icc_self hxab, rfl⟩, hx⟩

/-- **Small rational arcs around a point.** -/
theorem exists_piece (hη : IsSimpleChord η) (hF : Slit η T F) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {V : Set ℂ} (hV : V ∈ 𝓝 (η t)) :
    ∃ a b : ℚ, Piece (η '' Ici 0) F a b ∧ (∃ x ∈ Ioo (a : ℝ) b, F (x : ℂ) = η t) ∧
      F '' (nbhd a b ∩ {z | 0 < z.im} ∪ S12R1.base a b) ⊆ V := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨x, hx0, hx⟩ := hF.surj t ht
  have htail : η t ∉ η '' Ici T := by
    rintro ⟨s, hs, h⟩
    exact absurd (hη.2.2.1 (hT.le.trans hs) ht.1.le h) (ht.2.trans_le hs).ne'
  have hV' : V ∩ (H ∩ (η '' Ici T)ᶜ) ∈ 𝓝 (F x) := by
    rw [hx]
    exact inter_mem hV (inter_mem (isOpen_H.mem_nhds (hη.2.2.2.1 t ht.1))
      ((isClosed_tail hη hT.le).isOpen_compl.mem_nhds htail))
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.1 (hF.cont x (ofReal_Hbar x) hV')
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show max 0 (x - r / 16) < x from max_lt hx0 (by linarith))
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + r / 16 by linarith)
  have ha0 : (0 : ℝ) < a := (le_max_left _ _).trans_lt ha1
  have ha3 : x - r / 16 < a := (le_max_right _ _).trans_lt ha1
  have hab : (a : ℝ) < b := ha2.trans hb1
  have hball : ∀ z : ℂ, z ∈ nbhd a b ∩ {z | 0 < z.im} ∪ S12R1.base a b →
      F z ∈ V ∩ (H ∩ (η '' Ici T)ᶜ) := by
    intro z hz
    refine hr ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h1 : |(z - x).re| < r / 4 ∧ |(z - x).im| < r / 2 := by
        rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, abs_lt, abs_lt]
        rcases hz with ⟨hz, hz0⟩ | ⟨y, hy, rfl⟩
        · rw [nbhd, mem_reProdIm] at hz
          have hz0' : 0 < z.im := hz0
          refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith, by linarith [hz.2.2]⟩
        · simp only [ofReal_re, ofReal_im]
          exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith, by linarith⟩
      linarith [norm_le_abs_re_add_abs_im (z - x), h1.1, h1.2]
    · rcases hz with ⟨-, hz0⟩ | ⟨y, -, rfl⟩
      · exact le_of_lt (α := ℝ) hz0
      · exact ofReal_Hbar y
  have hbase : ∀ y ∈ Icc (a : ℝ) b, F (y : ℂ) ∈ H := fun y hy => (hball y (Or.inr ⟨y, hy, rfl⟩)).2.1
  have hsub : F '' S12R1.base a b ⊆ η '' Ici 0 := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact image_mono (fun s hs => hs.1.le) (hF.onArc y (hbase y hy))
  have hoff : Disjoint (F '' (nbhd a b ∩ {z | 0 < z.im})) (η '' Ici 0) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs, hsz⟩
    have h1 := hball z (Or.inl hz)
    have hs0 : 0 < s := lt_of_le_of_ne hs fun h => by
      have h2 := h1.2.1
      rw [← hsz, ← h, hη.1] at h2
      exact lt_irrefl (0 : ℝ) h2
    rcases le_or_gt T s with h | h
    · exact h1.2.2 ⟨s, h, hsz⟩
    · exact hF.off z hz.2 ⟨s, ⟨hs0, h.le⟩, hsz⟩
  refine ⟨a, b, ⟨⟨hab, isOpen_Ioo.reProdIm isOpen_Ioo, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hoff, ?_, ?_⟩,
    ⟨x, ⟨ha2, hb1⟩, hx⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [nbhd, mem_reProdIm, ofReal_re, ofReal_im]
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith, by linarith⟩
  · refine hF.cont.mono ?_
    rintro z (⟨-, hz⟩ | ⟨y, -, rfl⟩)
    · exact le_of_lt (α := ℝ) hz
    · exact ofReal_Hbar y
  · exact hF.holo.mono fun z hz => hz.2
  · exact hF.inj.mono fun z hz => hz.2
  · exact fun z hz h => disjoint_left.1 hoff ⟨z, hz, rfl⟩ (hsub h)
  · exact decay_box hF.cont hF.holo hF.inj hF.holder hab
  · intro z hz
    rw [mem_reProdIm] at hz
    rw [nbhd, mem_reProdIm]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨hsub ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hbase y hy⟩
  · exact near_arc hη hF hT ha0 hbase
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball z hz).1

/-- **The countable family**, for a chord with an extended slit map at each positive rational time. -/
theorem exists_family (hη : IsSimpleChord η) (hS : ∀ T : ℚ, 0 < T → ∃ F, Slit η T F) :
    ∃ (a b : ℕ → ℝ) (F : ℕ → ℂ → ℂ), (∀ n, Piece (η '' Ici 0) (F n) (a n) (b n)) ∧
      ∀ p ∈ η '' Ici 0 \ {0}, ∀ V ∈ 𝓝 p, ∃ n, (∃ x ∈ Ioo (a n) (b n), F n (x : ℂ) = p) ∧
        F n '' (nbhd (a n) (b n) ∩ {z | 0 < z.im} ∪ S12R1.base (a n) (b n)) ⊆ V := by
  classical
  choose! F hF using hS
  set I := {i : ℚ × ℚ × ℚ // Piece (η '' Ici 0) (F i.1) i.2.1 i.2.2} with hI
  have key : ∀ t : ℝ, 0 < t → ∀ V ∈ 𝓝 (η t), ∃ i : I,
      (∃ x ∈ Ioo (i.1.2.1 : ℝ) i.1.2.2, F i.1.1 (x : ℂ) = η t) ∧
      F i.1.1 '' (nbhd i.1.2.1 i.1.2.2 ∩ {z | 0 < z.im} ∪ S12R1.base i.1.2.1 i.1.2.2) ⊆ V := by
    intro t ht V hV
    obtain ⟨T, hT, -⟩ := exists_rat_btwn (show t < t + 1 by linarith)
    obtain ⟨a, b, h1, h2, h3⟩ :=
      exists_piece hη (hF T (by exact_mod_cast ht.trans hT)) ⟨ht, hT⟩ hV
    exact ⟨⟨(T, a, b), h1⟩, h2, h3⟩
  have : Nonempty I := ⟨(key 1 one_pos univ univ_mem).choose⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  refine ⟨fun n => (e n).1.2.1, fun n => (e n).1.2.2, fun n => F (e n).1.1, fun n => (e n).2, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, h0⟩ V hV
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h => h0 (by rw [← h]; exact hη.1)
  obtain ⟨i, hi⟩ := key t ht0 V hV
  obtain ⟨n, rfl⟩ := he i
  exact ⟨n, hi⟩

end MoT.S12R2
