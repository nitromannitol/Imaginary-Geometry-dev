import IGBlueprint.Lib.N72_6FinCelMir
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_5FinTas
import IGBlueprint.Lib.N72_6FinSea

/-!
# Node 72.6, the cells: the rule of the banks at a record

`old_rule`: the sides of the old fill have the tails of late bands, so they have the rule. `join_rule`: a curve which first follows a piece without real intervals and then a
curve with the rule has the rule. `no_run`: the image of the walls has no real interval, since the circle is null seen from the domain. `rec_rule`: at a record both banks have
the rule at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good T LiftAt ConeCollision)
open IGBlueprint.ConeCollision (raw)
open IGBlueprint.Lib.N72_5Fin (Sm exists_sm DenseB late_tail rec_old)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision}

/-- Bands with the rule at a dense set of times before the collision. -/
def LateR (p : ConeProfile) (x : DiskPair) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ T p x.1 → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt x.1 v X ∧ W.encloses X ∧ ∀ s, ∀ e ∈ Ioo (0 : ℝ) 1, LRule p s (W s).run e

/-- The rule on a common tail. -/
theorem tail_rule {s : Side} {A B : Curve} (hAs : A.Simple) (hBs : B.Simple) (hA1 : A.finish = pole) (hB1 : B.finish = pole) {c a : ℝ} (hc : c ∈ Ico (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (e : A.part c 1 = B.part a 1) (H : ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s B.run o) : ∀ o ∈ Ioo c 1, LRule p s A.run o := by
  intro o ho
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.lt_of_ne fun h1 => by
    rw [h1] at e
    have h2 : A.run c = B.run 1 := by rw [← N60_4Fin.part_start A c 1, e, N60_4Fin.part_start]
    exact hc.2.ne (hAs ⟨hc.1, hc.2.le⟩ i1 (h2.trans (hB1.trans hA1.symm)))⟩
  obtain ⟨κ, h⟩ := exists_sm hc ha1 (fun h1 => one_ne_zero (hAs i1 i0 h1)) (fun h1 => one_ne_zero (hBs i1 i0 h1)) e
  have hoI : o ∈ Icc c 1 := Ioo_subset_Icc_self ho
  refine LRule.pull (B := B.run) (ck_of h.cont h.mono ho) (by filter_upwards [Icc_mem_nhds ho.1 ho.2] with u hu using h.run u hu) (H _ ⟨?_, ?_⟩)
  · exact ha1.1.trans_lt (by rw [← h.zero]; exact h.mono ⟨le_rfl, hc.2.le⟩ hoI ho.1)
  · rw [← h.one]; exact h.mono hoI ⟨hc.2.le, le_rfl⟩ ho.2

/-- **The sides of the old fill have the rule.** -/
theorem old_rule (h : Good p x.1) (hd : d.record p x) (hL : LateR p x) (s : Side) : ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s (d.old s).run o := by
  intro t ht
  obtain ⟨hZ, -⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2, -⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨v, hv, X, W, hX, hW, hWr⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 v hv X W hX hW
  exact tail_rule (hZ.1.1 s).1 (hW.1.1 s).1 ((hZ.1.1 s).2.2.trans hl.start) ((hW.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm (hWr s)
    t ⟨by linarith [ht.1], ht.2⟩

/-! ### The part along the walls -/

/-- An injective curve does not run along the image of a null set of the real line. -/
theorem no_run {E : SphereMap} (hE : ContinuousOn E (closure half)) (hi : InjOn E (closure half)) {N : Set ℝ} (hN : volume N = 0)
    {R : ℝ → Sph} {a b : ℝ} (hab : a < b) (hR : ContinuousOn R (Icc a b)) (hRi : InjOn R (Icc a b)) (h : ∀ t ∈ Icc a b, ∃ y ∈ N, E (realPt y) = R t) : False := by
  set G := InverseOn E (closure half)
  have hG : ContinuousOn G (E '' closure half) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hE hi
  have key : ∀ t ∈ Icc a b, ∃ y ∈ N, G (R t) = realPt y ∧ E (realPt y) = R t := fun t ht => by
    obtain ⟨y, hy, e⟩ := h t ht
    have hm := N9_8.realPt_mem_closure_half y
    have h1 := N14_1.inverseOn_spec (f := E) (K := closure half) (y := R t) ⟨_, hm, e⟩
    exact ⟨y, hy, hi h1.1 hm (h1.2.trans e.symm), e⟩
  set φ : ℝ → ℝ := fun t => (value (G (R t))).re with hφ
  have hv : ∀ {t y : ℝ}, G (R t) = realPt y → φ t = y := fun {t y} e => by
    show (value (G (R t))).re = y
    rw [e]; rfl
  have hc : ContinuousOn φ (Icc a b) := by
    have h1 : ContinuousOn (fun t => G (R t)) (Icc a b) := hG.comp hR fun t ht => by
      obtain ⟨y, -, -, e⟩ := key t ht
      exact ⟨_, N9_8.realPt_mem_closure_half y, e⟩
    intro t ht
    obtain ⟨y, -, e, -⟩ := key t ht
    have hp : G (R t) ≠ pole := by rw [e]; exact OnePoint.coe_ne_infty _
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => G (R t)) (g := fun w : Sph => (value w).re)
      (Complex.continuous_re.continuousAt.comp (N59_2Fin.continuousAt_value' hp)) (h1 t ht)
  have hsub : uIcc (φ a) (φ b) ⊆ N := by
    refine (intermediate_value_uIcc (by rw [uIcc_of_le hab.le]; exact hc)).trans ?_
    rw [uIcc_of_le hab.le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, e, -⟩ := key t ht
    rw [hv e]; exact hy
  obtain ⟨y, -, e1, e2⟩ := key a ⟨le_rfl, hab.le⟩
  obtain ⟨z, -, e3, e4⟩ := key b ⟨hab.le, le_rfl⟩
  have hyz : φ a ≠ φ b := fun e => by
    rw [hv e1, hv e3] at e
    rw [e] at e2
    exact hab.ne (hRi ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (e2.symm.trans e4))
  have h2 := measure_mono_null hsub hN
  rw [uIcc, Real.volume_Icc, ENNReal.ofReal_eq_zero, max_sub_min_eq_abs] at h2
  exact hyz (by have := abs_nonpos_iff.1 h2; linarith)

/-- **The rule of a joined curve.** Its first part `A` has no real interval. -/
theorem join_rule {s : Side} {A B D : Curve} (hB : B.Simple) (hD : D.Simple) (hB1 : B.finish = pole) (hD1 : D.finish = pole) {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1)
    (hj : A.finish = (D.part n 1).start) (e : B = A.join (D.part n 1))
    (hA : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ u ∈ Icc a b, B.run u ∈ A.trace ∧ B.run u ∈ range realPt)
    (H : ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s D.run o) : ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s B.run o := by
  intro o ho
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split hj
  rw [← e] at e1 e2
  rcases lt_or_ge θ o with h | h
  · exact tail_rule hB hD hB1 hD1 ⟨hθ.1, h.trans ho.2⟩ hn e2 H o ⟨h, ho.2⟩
  · have hno : ¬∀ᶠ u in 𝓝[<] o, B.run u ∈ range realPt := fun h1 => by
      obtain ⟨a, ha, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem h1 (Ioo_mem_nhdsLT ho.1))
      have ha : a < o := ha
      set a' := max a 0
      have ha' : a' < o := max_lt ha ho.1
      refine hA ((2 * a' + o) / 3) ((a' + 2 * o) / 3) (by have := le_max_right a 0; linarith [ho.1]) (by linarith) (by linarith [ho.2]) fun u hu => ?_
      have h3 : u ∈ Ioo a o := ⟨by have := le_max_left a 0; linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨?_, (h2 h3).1⟩
      rw [← e1, N15_1.trace_part B le_rfl hθ.1 hθ.2]
      exact ⟨u, ⟨(h2 h3).2.1.le, h3.2.le.trans h⟩, rfl⟩
    exact ⟨fun h1 => (hno (h1.filter_mono nhdsWithin_le_nhds)).elim, fun h1 => (hno h1.1).elim⟩

/-- **At a record both banks have the rule.** -/
theorem rec_rule (h : Good p x.1) (hN : N72_5Fin.harmonicNullIn (N72_3Fin.chartAt x.1 (T p x.1)) (frontier disc)) (hL : LateR p x)
    (hbk : ∀ s, (banks p x s).Simple ∧ (banks p x s).finish = pole ∧ (banks p x s).start = pt 0) (hd : d.record p x) (hR : N72_3Fin.Rec4.Rt p d) (hg : glued d p x) (s : Side) :
    ∀ o ∈ Ioo (0 : ℝ) 1, LRule p s (banks p x s).run o := by
  obtain ⟨-, -, g1, g2, g3, g4, g5, g6, -⟩ := hg
  have hold := old_rule h hd hL
  have hZ := (rec_old h hd).1
  have hl := h.old_lift
  have hsim : ∀ s, (d.old s).Simple ∧ (d.old s).finish = pole := fun s => ⟨(hZ.1.1 s).1, (hZ.1.1 s).2.2.trans hl.start⟩
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h7, -⟩ := hd.1; exact h7.2
  -- no real interval along the walls
  have hwall : ∀ s, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ u ∈ Icc a b, (banks p x s).run u ∈ ((d.walls s).map d.embed).trace ∧ (banks p x s).run u ∈ range realPt := by
    intro s a b ha hab hb hr
    have hWs : (d.walls s).trace ⊆ closure half := (hR.walls s).2.2.1.trans hR.sub
    have hI : ∀ u ∈ Icc ((a + b) / 2) b, u ∈ Icc a b ∧ 0 < u ∧ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨⟨by linarith [hu.1], hu.2⟩, by linarith [hu.1], ⟨by linarith [hu.1], hu.2.trans hb⟩⟩
    refine no_run hEc (emb_inj h hd) (N72_4Fin.null_turns hN) (show (a + b) / 2 < b by linarith) (R := (banks p x s).run)
      (N59_2Fin.continuous_run _).continuousOn (fun u hu v hv e => (hbk s).1 (hI u hu).2.2 (hI v hv).2.2 e) fun u hu => ?_
    obtain ⟨h1, t, ht⟩ := hr u (hI u hu).1
    rw [(N7_4Fin.map_facts' (hEc.mono hWs)).2.2] at h1
    obtain ⟨z, hz, e⟩ := h1
    have ht0 : t ≠ 0 := fun e1 => (hI u hu).2.1.ne' ((hbk s).1 (hI u hu).2.2 ⟨le_rfl, zero_le_one⟩ (by
      rw [← ht, e1, N7_3Fin.realPt_zero]; exact (hbk s).2.2.symm))
    obtain ⟨y, hy, rfl⟩ := over_circle hd (hWs hz) (by rw [e, ← ht]; exact real_circle ht0)
    exact ⟨y, hy, e⟩
  cases s
  · refine join_rule (hbk .left).1 (hsim .left).1 (hbk .left).2.1 (hsim .left).2 (n := 0) ⟨le_rfl, zero_le_one⟩ ?_ ?_ (hwall .left) (hold .left)
    · rw [N60_4Fin.part_all]; exact g3
    · rw [N60_4Fin.part_all]; exact g5
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a0, a1, a2, -⟩ := hd.1
    obtain ⟨θ, hθ, e1, -⟩ := N60_4Fin.join_split a2.symm
    rw [← a1] at e1
    have hrun : ∀ u ∈ Icc (0 : ℝ) 1, d.lap.run u = (d.old .right).run (θ * u) := fun u hu => by
      conv_lhs => rw [← e1]
      exact N17_1Fin.part_run _ hθ hu
    have hθ0 : θ ≠ 0 := fun e => a0 (by
      show d.lap.run 0 = d.lap.run 1
      rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, e, zero_mul, zero_mul])
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, θ * u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨mul_nonneg hθ.1 hu.1, (mul_le_of_le_one_right hθ.1 hu.2).trans hθ.2⟩
    have hlap : d.lap.Simple := fun u hu v hv e => by
      rw [hrun u hu, hrun v hv] at e
      exact mul_left_cancel₀ hθ0 ((hsim .right).1 (hI u hu) (hI v hv) e)
    obtain ⟨u, hu, hq⟩ := g6.1
    rw [hrun u hu] at hq
    have e2 := tail_split a2.symm (a1 ▸ (hsim .right).1) hlap (hI u hu) (a1 ▸ hq) g6.1
    rw [← a1] at e2
    refine join_rule (hbk .right).1 (hsim .right).1 (hbk .right).2.1 (hsim .right).2 (n := θ * u) (hI u hu) ?_ ?_ (hwall .right) (hold .right)
    · rw [N60_4Fin.part_start, hq]; exact g1
    · rw [e2]; exact g4

end IGBlueprint.Lib.N72_6Fin.Cel
