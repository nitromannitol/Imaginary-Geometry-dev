import IGBlueprint.Lib.N68_4FinCol

/-!
# Node 68.4: from regular times to all times

`Nox q`: no two separate time intervals of `q` wind around each other. `nox_of_reg`: it is enough to know that the past of `b` does not wind around the future of
`c` for all `b < c` in a dense set of times whose points are visited once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

/-- No two separate time intervals wind around each other. -/
def Nox (q : ℝ → ℂ) : Prop := ∀ a b c d : ℝ, 0 ≤ a → b ≤ c → d ≤ 1 → Gd q a b q c d → box q a b q c d = 0

/-- The same for the open time interval. -/
def Nin (q : ℝ → ℂ) : Prop := ∀ a b c d : ℝ, 0 < a → b ≤ c → d < 1 → Gd q a b q c d → box q a b q c d = 0

variable {P Q q : ℝ → ℂ} {a b c d : ℝ}

/-- A point off the second path has a neighborhood of times off the second path. -/
theorem off_near {I : Set ℝ} (hP : ContinuousOn P I) (ha : a ∈ I) (hQ : ContinuousOn Q (Icc c d)) (h : ∀ t ∈ Icc c d, P a ≠ Q t) :
    ∃ δ > 0, ∀ s ∈ I, |s - a| < δ → ∀ t ∈ Icc c d, P s ≠ Q t := by
  have hK : IsClosed (Q '' Icc c d) := (isCompact_Icc.image_of_continuousOn hQ).isClosed
  have h1 : P a ∉ Q '' Icc c d := by rintro ⟨t, ht, e⟩; exact h t ht e.symm
  have h2 := (hP a ha).eventually (hK.isOpen_compl.mem_nhds h1)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨δ, hδ, fun s hs h4 t ht e => h3 ⟨by rwa [mem_ball, Real.dist_eq], hs⟩ ⟨t, ht, e.symm⟩⟩

theorem box_left_zero (h : ∀ t ∈ Icc c d, P a ≠ Q t) (hcd : c ≤ d) : box P a a Q c d = 0 := by
  have h1 := h c (left_mem_Icc.2 hcd)
  have h2 := h d (right_mem_Icc.2 hcd)
  rw [box, inc_self (γ := fun s => P s - Q c) (sub_ne_zero.2 h1), inc_self (γ := fun s => P s - Q d) (sub_ne_zero.2 h2)]; ring

theorem gd_glue {m : ℝ} (h1 : Gd P a m Q c d) (h2 : Gd P m b Q c d) : Gd P a b Q c d := by
  have hu : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc h1.hab h2.hab).symm
  refine ⟨h1.hab.trans h2.hab, h1.hcd, ?_, h1.cQ, h1.p0, h2.p1, ?_, ?_⟩
  · rw [hu]; exact h1.cP.union_of_isClosed h2.cP isClosed_Icc isClosed_Icc
  · rw [hu]; rintro s (hs | hs); exacts [h1.q0 s hs, h2.q0 s hs]
  · rw [hu]; rintro s (hs | hs); exacts [h1.q1 s hs, h2.q1 s hs]

theorem gd_sub {m n : ℝ} (h : Gd P a b Q c d) (hm : m ∈ Icc a b) (hn : n ∈ Icc a b) (hmn : m ≤ n) (h1 : ∀ t ∈ Icc c d, P m ≠ Q t) (h2 : ∀ t ∈ Icc c d, P n ≠ Q t) :
    Gd P m n Q c d :=
  have hs := Icc_subset_Icc hm.1 hn.2
  ⟨hmn, h.hcd, h.cP.mono hs, h.cQ, h1, h2, fun s hs' => h.q0 s (hs hs'), fun s hs' => h.q1 s (hs hs')⟩

/-- A small move of the first end of the first path. -/
theorem move_left {I : Set ℝ} (hI : I.OrdConnected) (hP : ContinuousOn P I) (ha : a ∈ I) (h : Gd P a b Q c d) (hab : a < b) :
    ∃ δ > 0, ∀ a' ∈ I, |a' - a| < δ → a' < b ∧ Gd P a' b Q c d ∧ box P a' b Q c d = box P a b Q c d := by
  obtain ⟨δ, hδ, h1⟩ := off_near hP ha h.cQ h.p0
  refine ⟨min δ (b - a), lt_min hδ (sub_pos.2 hab), fun a' ha' h2 => ?_⟩
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  have h5 := abs_lt.1 h4
  have hb : a' < b := by linarith [h5.2]
  refine ⟨hb, ?_⟩
  rcases le_total a' a with h6 | h6
  · have hd : ∀ s ∈ Icc a' a, ∀ t ∈ Icc c d, P s ≠ Q t := fun s hs => h1 s (hI.out ha' ha hs)
      (by rw [abs_sub_lt_iff]; have := abs_lt.1 h3; constructor <;> linarith [hs.1, hs.2, this.1])
    have cP := hP.mono (hI.out ha' ha)
    have g := gd_glue (disj_gd h6 h.hcd cP h.cQ hd) h
    exact ⟨g, by rw [box_left g h6 hab.le, box_disj h6 h.hcd cP h.cQ hd, zero_add]⟩
  · have hm : a' ∈ Icc a b := ⟨h6, hb.le⟩
    have hs : Icc a a' ⊆ Icc a b := Icc_subset_Icc le_rfl hb.le
    have hd : ∀ s ∈ Icc a a', ∀ t ∈ Icc c d, P s ≠ Q t := fun s hs => h1 s (hI.out ha ha' hs)
      (by rw [abs_sub_lt_iff]; have := abs_lt.1 h3; constructor <;> linarith [hs.1, hs.2, this.2])
    refine ⟨gd_sub h hm (right_mem_Icc.2 hab.le) hb.le (hd a' (right_mem_Icc.2 h6)) h.p1, ?_⟩
    rw [box_left h h6 hb.le, box_disj h6 h.hcd (h.cP.mono hs) h.cQ hd, zero_add]

/-- A small move of the second end of the first path. -/
theorem move_right {I : Set ℝ} (hI : I.OrdConnected) (hP : ContinuousOn P I) (hb : b ∈ I) (h : Gd P a b Q c d) (hab : a < b) :
    ∃ δ > 0, ∀ b' ∈ I, |b' - b| < δ → a < b' ∧ Gd P a b' Q c d ∧ box P a b' Q c d = box P a b Q c d := by
  obtain ⟨δ, hδ, h1⟩ := off_near hP hb h.cQ h.p1
  refine ⟨min δ (b - a), lt_min hδ (sub_pos.2 hab), fun b' hb' h2 => ?_⟩
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  have h5 := abs_lt.1 h4
  have ha : a < b' := by linarith [h5.1]
  refine ⟨ha, ?_⟩
  rcases le_total b b' with h6 | h6
  · have hd : ∀ s ∈ Icc b b', ∀ t ∈ Icc c d, P s ≠ Q t := fun s hs => h1 s (hI.out hb hb' hs)
      (by rw [abs_sub_lt_iff]; have := abs_lt.1 h3; constructor <;> linarith [hs.1, hs.2, this.2])
    have cP := hP.mono (hI.out hb hb')
    have g := gd_glue h (disj_gd h6 h.hcd cP h.cQ hd)
    exact ⟨g, by rw [box_left g hab.le h6, box_disj h6 h.hcd cP h.cQ hd, add_zero]⟩
  · have hm : b' ∈ Icc a b := ⟨ha.le, h6⟩
    have hs : Icc b' b ⊆ Icc a b := Icc_subset_Icc ha.le le_rfl
    have hd : ∀ s ∈ Icc b' b, ∀ t ∈ Icc c d, P s ≠ Q t := fun s hs => h1 s (hI.out hb' hb hs)
      (by rw [abs_sub_lt_iff]; have := abs_lt.1 h3; constructor <;> linarith [hs.1, hs.2, this.1])
    refine ⟨gd_sub h (left_mem_Icc.2 hab.le) hm ha.le h.p0 (hd b' (left_mem_Icc.2 h6)), ?_⟩
    rw [box_left h ha.le h6, box_disj h6 h.hcd (h.cP.mono hs) h.cQ hd, add_zero]

/-- The time `t` is the only visit of its point. -/
def Reg (q : ℝ → ℂ) (t : ℝ) : Prop := t ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, q s = q t → s = t

theorem Pth.reg (h : Pth q) {t : ℝ} (ht : Reg q t) {s : ℝ} (e : qx q s = qx q t) : s = t := by
  have h1 : ‖qx q t‖ ≤ 1 := by rw [qx_mid ht.1]; exact h.disc t ht.1
  rcases lt_or_ge s 0 with h0 | h0
  · exact absurd (e ▸ h1) (not_le.2 (h.norm_low h0))
  rcases lt_or_ge 1 s with h2 | h2
  · exact absurd (e ▸ h1) (not_le.2 (h.norm_high h2))
  rw [qx_mid ⟨h0, h2⟩, qx_mid ht.1] at e
  exact ht.2 s ⟨h0, h2⟩ e

theorem Pth.gd (h : Pth q) (hb : Reg q b) (hc : Reg q c) (hbc : b < c) : Gd (qx q) (-1) b (qx q) c 2 := by
  have e1 : qx q (-1) = -2 := by rw [h.low (by norm_num), ea_pi]; push_cast; ring
  have e2 : qx q 2 = 2 := by rw [h.high (by norm_num), ea_zero]; push_cast; ring
  refine ⟨by linarith [hb.1.1], by linarith [hc.1.2], h.qx_cont.continuousOn, h.qx_cont.continuousOn, fun t ht e => ?_,
    fun t ht e => absurd (h.reg hb e.symm) (hbc.trans_le ht.1).ne', fun s hs e => absurd (h.reg hc e) (hs.2.trans_lt hbc).ne, fun s hs e => ?_⟩
  · rcases le_or_gt t 1 with h1 | h1
    · have := h.disc t ⟨hc.1.1.trans ht.1, h1⟩
      rw [qx_mid ⟨hc.1.1.trans ht.1, h1⟩, e1] at e
      rw [← e] at this; norm_num at this
    · rw [h.high h1.le, e1, ea_zero, mul_one] at e
      have := congrArg Complex.re e
      norm_num at this; linarith
  · rcases le_or_gt 0 s with h1 | h1
    · have := h.disc s ⟨h1, hs.2.trans hb.1.2⟩
      rw [qx_mid ⟨h1, hs.2.trans hb.1.2⟩, e2] at e
      rw [e] at this; norm_num at this
    · rw [h.low h1.le, e2, ea_pi] at e
      have := congrArg Complex.re e
      norm_num at this; linarith

/-- The winding of two intervals with regular ends. -/
theorem box_reg (h : Pth q) {S : Set ℝ} (hS : ∀ t ∈ S, Reg q t) (hM : ∀ b ∈ S, ∀ c ∈ S, b < c → box (qx q) (-1) b (qx q) c 2 = 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a < b) (hbc : b < c) (hcd : c < d) : box q a b q c d = 0 := by
  have ra := hS a ha
  have rb := hS b hb
  have rc := hS c hc
  have rd := hS d hd
  have a0 : -1 ≤ a := by linarith [ra.1.1]
  have d2 : d ≤ 2 := by linarith [rd.1.2]
  -- the first path cut at `a`
  have g1 := h.gd rb rc hbc
  have g2 := h.gd rb rd (hbc.trans hcd)
  have m1 := hM b hb c hc hbc
  have m2 := hM b hb d hd (hbc.trans hcd)
  have n1 : ∀ t ∈ Icc c 2, qx q a ≠ qx q t := fun t ht e => absurd (h.reg ra e.symm) ((hab.trans hbc).trans_le ht.1).ne'
  have g3 : Gd (qx q) a b (qx q) c 2 := gd_sub g1 ⟨a0, hab.le⟩ (right_mem_Icc.2 g1.hab) hab.le n1 g1.p1
  have k1 : box (qx q) a b (qx q) c 2 = 0 := by
    have := box_left g1 a0 hab.le
    rw [m1, hM a ha c hc (hab.trans hbc), zero_add] at this; exact this.symm
  have k2 : box (qx q) a b (qx q) d 2 = 0 := by
    have := box_left g2 a0 hab.le
    rw [m2, hM a ha d hd (hab.trans (hbc.trans hcd)), zero_add] at this; exact this.symm
  have k3 := box_right g3 hcd.le d2
  rw [k1, k2, add_zero] at k3
  have e : ∀ x ∈ Icc (0 : ℝ) 1, qx q x = q x := fun x hx => qx_mid hx
  have sP : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨ra.1.1.trans hs.1, hs.2.trans rb.1.2⟩
  have sQ : ∀ s ∈ Icc c d, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨rc.1.1.trans hs.1, hs.2.trans rd.1.2⟩
  have nz1 : ∀ w ∈ Icc c d, w ∈ S → Nz (fun s => q s - q w) a b := fun w hw hwS => nz_left (h.cont.mono sP) fun s hs e =>
    absurd ((hS w hwS).2 s (sP s hs) e) (hs.2.trans_lt (hbc.trans_le hw.1)).ne
  have nz2 : ∀ w ∈ Icc a b, w ∈ S → Nz (fun t => q w - q t) c d := fun w hw hwS => nz_right (h.cont.mono sQ) fun s hs e =>
    absurd ((hS w hwS).2 s (sQ s hs) e.symm) (hw.2.trans_lt (hbc.trans_le hs.1)).ne'
  have hcI := left_mem_Icc.2 hcd.le
  have hdI := right_mem_Icc.2 hcd.le
  have haI := left_mem_Icc.2 hab.le
  have hbI := right_mem_Icc.2 hab.le
  rw [box, inc_congr hab.le (nz1 c hcI hc) (δ := fun s => qx q s - qx q c) fun s hs => by simp only [e _ (sP s hs), e _ rc.1],
    inc_congr hab.le (nz1 d hdI hd) (δ := fun s => qx q s - qx q d) fun s hs => by simp only [e _ (sP s hs), e _ rd.1],
    inc_congr hcd.le (nz2 a haI ha) (δ := fun t => qx q a - qx q t) fun s hs => by simp only [e _ (sQ s hs), e _ ra.1],
    inc_congr hcd.le (nz2 b hbI hb) (δ := fun t => qx q b - qx q t) fun s hs => by simp only [e _ (sQ s hs), e _ rb.1]]
  exact k3.symm

/-- **From regular ends to all ends.** -/
theorem box_dense {I S : Set ℝ} (hI : I.OrdConnected) (hq : ContinuousOn q I) (hSI : S ⊆ I) (hS : I ⊆ closure S)
    (hz : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d → box q a b q c d = 0)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I) (hbc : b ≤ c) (h : Gd q a b q c d) : box q a b q c d = 0 := by
  rcases hbc.eq_or_lt with rfl | hbc
  · exact absurd rfl (h.p1 b (left_mem_Icc.2 h.hcd))
  rcases h.hab.eq_or_lt with rfl | hab
  · exact box_left_zero h.p0 h.hcd
  rcases h.hcd.eq_or_lt with rfl | hcd
  · have := box_swap h
    rw [box_left_zero h.swap.p0 h.hab] at this
    exact neg_eq_zero.1 this.symm
  have pick : ∀ x ∈ I, ∀ δ > 0, ∃ x' ∈ S, |x' - x| < δ := fun x hx δ hδ => by
    obtain ⟨x', h1, h2⟩ := Metric.mem_closure_iff.1 (hS hx) δ hδ
    exact ⟨x', h1, by rwa [dist_comm, Real.dist_eq] at h2⟩
  -- the four moves
  have hη : 0 < (c - b) / 2 := by linarith
  obtain ⟨δ, hδ, h1⟩ := move_left hI hq ha h hab
  obtain ⟨a', a1, a2⟩ := pick a ha δ hδ
  obtain ⟨a3, g1, e1⟩ := h1 a' (hSI a1) a2
  obtain ⟨δ, hδ, h1⟩ := move_right hI hq hb g1 a3
  obtain ⟨b', b1, b2⟩ := pick b hb (min δ ((c - b) / 2)) (lt_min hδ hη)
  obtain ⟨b3, g2, e2⟩ := h1 b' (hSI b1) (b2.trans_le (min_le_left _ _))
  have b4 := abs_lt.1 (b2.trans_le (min_le_right _ _))
  obtain ⟨δ, hδ, h1⟩ := move_left hI hq hc g2.swap hcd
  obtain ⟨c', c1, c2⟩ := pick c hc (min δ ((c - b) / 2)) (lt_min hδ hη)
  obtain ⟨c3, g3, e3⟩ := h1 c' (hSI c1) (c2.trans_le (min_le_left _ _))
  have c4 := abs_lt.1 (c2.trans_le (min_le_right _ _))
  obtain ⟨δ, hδ, h1⟩ := move_right hI hq hd g3 c3
  obtain ⟨d', d1, d2⟩ := pick d hd δ hδ
  obtain ⟨d3, g4, e4⟩ := h1 d' (hSI d1) d2
  have hz' := hz a' a1 b' b1 c' c1 d' d1 b3 (by linarith [b4.2, c4.1]) d3
  have k := box_swap g4
  rw [hz', e4, e3, box_swap g2, e2, e1] at k
  simpa using k.symm

/-- **It is enough to look at regular times.** -/
theorem nox_of_reg (h : Pth q) {S : Set ℝ} (hS : ∀ t ∈ S, Reg q t) (hd : Icc (0 : ℝ) 1 ⊆ closure S)
    (hM : ∀ b ∈ S, ∀ c ∈ S, b < c → box (qx q) (-1) b (qx q) c 2 = 0) : Nox q := fun _ _ _ _ ha hbc hd1 g =>
  box_dense ordConnected_Icc h.cont (fun t ht => (hS t ht).1) hd (fun _ ha _ hb _ hc _ hd h1 h2 h3 => box_reg h hS hM ha hb hc hd h1 h2 h3)
    ⟨ha, g.hab.trans (hbc.trans (g.hcd.trans hd1))⟩ ⟨ha.trans g.hab, hbc.trans (g.hcd.trans hd1)⟩ ⟨ha.trans (g.hab.trans hbc), g.hcd.trans hd1⟩
    ⟨ha.trans (g.hab.trans (hbc.trans g.hcd)), hd1⟩ hbc g

end IGBlueprint.Lib.N68_4Fin
