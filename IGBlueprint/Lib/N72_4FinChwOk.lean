import IGBlueprint.Lib.N72_4FinChwDet

/-!
# Node 72.4, part 3 (the chord world): the clauses of `ChdOk`

At a visit `τ₀` of the chord to `y₀ < -m` there are two cases. When `τ₀` is isolated from the left among the contacts, it is the end of a left pocket, and the starts near the exit of
that pocket are used (`exit_set`). Otherwise the bases of small pockets before `τ₀` are used (`small_set`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (heightOf height_order)
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N5_3Fin (contacts contact_order)
open IGBlueprint.Lib.N62_6Fin (run_c)
open IGBlueprint.Lib.N62_6Fin.Qk (base_free base_cross)
open IGBlueprint.Lib.N65_1Fin

variable {k m h : ℝ} {p : Pocket} {c : Curve} {U : TestFamily} {F : HField} {O : Set Sph} {τ₀ y₀ : ℝ}

theorem off_null' {S N : Set ℝ} (hS : volume S ≠ 0) (hN : volume N = 0) {P : ℝ → Prop} (hP : ∀ᵐ ξ : ℝ, P ξ) : ∃ ξ ∈ S, ξ ∉ N ∧ P ξ := by
  obtain ⟨ξ, h1, h2⟩ := off_null hS (measure_union_null hN (ae_iff.1 hP))
  exact ⟨ξ, h1, fun h => h2 (Or.inl h), by by_contra h; exact h2 (Or.inr h)⟩

theorem ioo_pos {a b : ℝ} (hab : a < b) : volume (Ioo a b) ≠ 0 := by
  rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'

theorem mem_con {t y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hy : y < 0) (he : c.run t = realPt y) : t ∈ contacts .left c :=
  ⟨ht, by rw [mem_preimage, he]; exact subset_closure ⟨y, (by show 0 < -1 * y; linarith), rfl⟩⟩

theorem con_real (hc : N4_5I.Good c) {t : ℝ} (ht : t ∈ contacts .left c) (h1 : t < 1) : ∃ y ≤ (0:ℝ), c.run t = realPt y := by
  rcases N5_3Fin.shore_cases ht.2 with h | ⟨y, hy, h⟩
  · exact absurd (hc.1 ht.1 ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.2.1.symm)) h1.ne
  · have : 0 ≤ -1 * y := hy
    exact ⟨y, by linarith, h⟩

theorem height_le {x y : ℝ} (_ : x ≤ 0) (h : heightOf (realPt x) < heightOf (realPt y)) : y < x ∨ 0 < y := by
  by_contra hn
  push Not at hn
  rcases hn.1.eq_or_lt with h1 | h1
  · rw [h1] at h; exact lt_irrefl _ h
  · exact lt_asymm h (height_order hn.2 h1)

/-- The earlier contacts are right of the later ones. -/
theorem con_lt (hc : N4_5I.Good c) {s t x y : ℝ} (hs : s ∈ contacts .left c) (ht : t ∈ contacts .left c) (hst : s < t) (hx : x ≤ 0) (hy : y ≤ 0)
    (hsx : c.run s = realPt x) (hty : c.run t = realPt y) : y < x := by
  have h1 : heightOf (c.run s) < heightOf (c.run t) := contact_order (good3 hc) hs ht hst
  rw [hsx, hty] at h1
  exact (height_le hx h1).resolve_right (not_lt.2 hy)

/-- Between the exit and a point of the base, all points are in the base. -/
theorem base_right (hc : N4_5I.Good c) (hp : p.ofChord c) (hs : p.side = .left) (he : c.run p.last = realPt y₀) {q y : ℝ} (hq : realPt q ∈ p.base)
    (h1 : y₀ < y) (h2 : y ≤ q) : realPt y ∈ p.base := by
  have hq0 := base_neg hp hs hq
  have e := N5_3Fin.height_base (good3 hc) hp hs
  have h3 : heightOf (realPt q) ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := e ▸ mem_image_of_mem _ hq
  have h4 : heightOf (realPt y) ∈ heightOf '' p.base := by
    rw [e]
    refine ⟨h3.1.trans_le ?_, ?_⟩
    · rcases h2.eq_or_lt with h | h
      · rw [h]
      · exact (height_order hq0.le h).le
    · rw [he]; exact height_order (h2.trans hq0.le) h1
  obtain ⟨z, hz, hze⟩ := h4
  rw [← N5_3Fin.height_inj (N5_3Fin.left_base hp hs hz) (subset_closure ⟨y, (by show 0 < -1 * y; linarith), rfl⟩) hze]
  exact hz

/-- **A contact isolated from the left is the end of a left pocket.** -/
theorem pocket_last (hc : N4_5I.Good c) (ht : τ₀ ∈ Ioo (0:ℝ) 1) (hy : y₀ < 0) (he : c.run τ₀ = realPt y₀) {ε : ℝ} (hε : 0 < ε)
    (H : ∀ t ∈ contacts .left c, t ∉ Ioo (τ₀ - ε) τ₀) : ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.last = τ₀ := by
  have hG := good3 hc
  have hτ : τ₀ ∈ contacts .left c := mem_con ⟨ht.1.le, ht.2.le⟩ hy he
  set t := max (τ₀/2) (τ₀ - ε/2) with htd
  have t1 : t < τ₀ := max_lt (by linarith [ht.1]) (by linarith)
  have t2 : τ₀ - ε < t := (by linarith : τ₀ - ε < τ₀ - ε/2).trans_le (le_max_right _ _)
  have t3 : 0 < t := (by linarith [ht.1] : 0 < τ₀/2).trans_le (le_max_left _ _)
  obtain ⟨a, ha, b, hb, hab, hd⟩ := N5_3Fin.gap_ends hG ⟨t3.le, (t1.trans ht.2).le⟩ fun h => H t h ⟨t2, t1⟩
  have haτ : a < τ₀ := hab.1.trans t1
  have hbτ : b = τ₀ := by
    refine le_antisymm (not_lt.1 fun h => disjoint_left.1 hd ⟨haτ, h⟩ hτ) (not_lt.1 fun h => H b hb ⟨t2.trans hab.2, h⟩)
  subst hbτ
  obtain ⟨x, hx, hax⟩ := con_real hc ha (haτ.trans ht.2)
  have hxy : y₀ < x := con_lt hc ha hb haτ hx hy.le hax he
  have hm1 : y₀ < (y₀+x)/2 := by linarith
  have hm2 : (y₀+x)/2 < x := by linarith
  have hh1 : heightOf (c.run a) < heightOf (realPt ((y₀+x)/2)) := by rw [hax]; exact height_order hx hm2
  have hh2 : heightOf (realPt ((y₀+x)/2)) < heightOf (c.run b) := by rw [he]; exact height_order (by linarith) hm1
  have hmo := contact_order (σ := .left) hG
  have hn : realPt ((y₀+x)/2) ∉ c.trace := by
    rintro ⟨u, hu, hue⟩
    have hu' : u ∈ contacts .left c := mem_con hu (by linarith) hue
    rw [← hue] at hh1 hh2
    exact disjoint_left.1 hd ⟨(hmo.lt_iff_lt ha hu').1 hh1, (hmo.lt_iff_lt hu' hb).1 hh2⟩ hu'
  obtain ⟨p, hp, hs, h1, h2, -⟩ := N62_6Fin.pocket_between hG ha hb (show 0 < Side.left.sign * ((y₀+x)/2) by show 0 < -1 * _; linarith) hn hh1 hh2
  refine ⟨p, hp, hs, h2.eq_or_lt.resolve_right fun h => ?_⟩
  exact disjoint_left.1 hd ⟨h1.trans_lt hp.2.1, h⟩ (N5_3Fin.left_contacts hp hs).2

/-- **The starts near the exit of a pocket.** -/
theorem exit_set (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (W : Wld k m h U c F) (hp : p.ofChord c) (hs : p.side = .left) (hl : p.last < 1)
    (he : c.run p.last = realPt y₀) (hy : y₀ < -m) (hO : O ∈ 𝓝 (realPt y₀)) {q : ℚ} (hq : realPt q ∈ p.base) (hqm : (q:ℝ) < -m) :
    ∃ S : Set ℝ, volume S ≠ 0 ∧ S ⊆ Ioo y₀ q ∧ ∀ᵐ ξ : ℝ, ξ ∈ S → Cl k h m U c F O y₀ p.first p.last ξ := by
  have hy0 : y₀ < 0 := by linarith
  obtain ⟨V, hV, hxV, hVU⟩ := bas_basis.exists_closure_subset hO
  have hE := W.exit q V hV ⟨W.good, W.cln, p, y₀, hp, hs, hl, he, hy, mem_of_superset ((bas_basis.isOpen hV).mem_nhds hxV) subset_closure, hq,
    base_gt W.good hp hs he hy0 hq⟩
  have hb : ∀ ξ : ℝ, ξ < q → (∃ q' : ℚ, (q':ℝ) < ξ ∧ N62_6Fin.Qk.Fre q' q c) → realPt ξ ∈ p.base := by
    rintro ξ a1 ⟨q', a2, a3⟩
    exact base_btw hp (base_cross hp hq a3) hq a2.le a1.le
  refine ⟨_, hE, fun ξ hξ => ⟨base_gt W.good hp hs he hy0 (hb ξ hξ.1 hξ.2.1), hξ.1⟩, ?_⟩
  filter_upwards [W.lok] with ξ a1 ⟨b1, b2, b3⟩
  exact cl_nic hk hm h1 h2 W.good W.cln hp hs hl he hy0 le_rfl (hb ξ b1 b2) (b1.trans hqm) (a1 (b1.trans hqm)) hVU b3

/-- **The starts on the bases of small pockets.** -/
theorem small_set (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (W : Wld k m h U c F) (ht : τ₀ ∈ Ioo (0:ℝ) 1) (hy : y₀ < -m) (he : c.run τ₀ = realPt y₀)
    (hO : O ∈ 𝓝 (realPt y₀)) (H : ∀ ε > 0, ∃ t ∈ contacts .left c, t ∈ Ioo (τ₀ - ε) τ₀) :
    ∃ y₁, y₀ < y₁ ∧ y₁ ≤ 0 ∧ ∀ ξ ∈ Ioo y₀ y₁, realPt ξ ∉ c.trace → ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.last ≤ τ₀ ∧ realPt ξ ∈ p.base ∧
      ∀ᵐ ξ' : ℝ, realPt ξ' ∈ p.base → y₀ < ξ' ∧ Cl k h m U c F O y₀ p.first p.last ξ' := by
  have hc := W.good
  have hG := good3 hc
  have hy0 : y₀ < 0 := by linarith
  have hτ : τ₀ ∈ contacts .left c := mem_con ⟨ht.1.le, ht.2.le⟩ hy0 he
  obtain ⟨δ, hδ, hsm⟩ := N5_3Fin.small_disk hG hτ (U := O) (by rw [he]; exact hO)
  have hcR : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hW : (realPt '' Icc (-m) 0)ᶜ ∈ 𝓝 (c.run τ₀) := by
    refine ((isCompact_Icc.image hcR).isClosed).isOpen_compl.mem_nhds ?_
    rw [he]
    rintro ⟨x, hx, hxe⟩
    have h3 : x = y₀ := by exact_mod_cast OnePoint.coe_injective hxe
    linarith [hx.1]
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 ((run_c c).continuousAt.preimage_mem_nhds hW)
  obtain ⟨t₁, ht₁, h3⟩ := H (min δ ε) (lt_min hδ hε)
  obtain ⟨y₁, hy₁, he₁⟩ := con_real hc ht₁ (h3.2.trans ht.2)
  have h4 : y₁ < -m := by
    by_contra hn
    refine hεW (show t₁ ∈ ball τ₀ ε from ?_) ⟨y₁, ⟨not_lt.1 hn, hy₁⟩, he₁.symm⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h3.2, min_le_right δ ε]
  have h5 : y₀ < y₁ := con_lt hc ht₁ hτ h3.2 hy₁ hy0.le he₁ he
  refine ⟨y₁, h5, hy₁, fun ξ hξ hξc => ?_⟩
  have hξ0 : ξ < 0 := hξ.2.trans_le hy₁
  obtain ⟨p, hp, hs, a1, a2, a3⟩ := N62_6Fin.pocket_between hG ht₁ hτ (show 0 < Side.left.sign * ξ by show 0 < -1 * _; linarith) hξc
    (by rw [he₁]; exact height_order hy₁ hξ.2) (by rw [he]; exact height_order hξ0.le hξ.1)
  have hl : p.last < 1 := a2.trans_lt ht.2
  have hlc := (N5_3Fin.left_contacts hp hs).2
  obtain ⟨y₂, hy₂, he₂⟩ := con_real hc hlc hl
  have h02 : y₀ ≤ y₂ := by
    rcases a2.eq_or_lt with h | h
    · rw [h, he] at he₂
      exact (show y₀ = y₂ by exact_mod_cast OnePoint.coe_injective he₂).le
    · exact (con_lt hc hlc hτ h hy₂ hy0.le he₂ he).le
  have h20 : y₂ < 0 := by
    refine lt_of_le_of_ne hy₂ fun h => ?_
    have := hc.1 hlc.1 ⟨le_rfl, zero_le_one⟩ (he₂.trans (by rw [h, hc.2.1]; simp [realPt]))
    linarith [hp.1, hp.2.1]
  have hO' := hsm p hp hs (by linarith [h3.1, min_le_left δ ε]) (by linarith)
  have hbm : ∀ y : ℝ, realPt y ∈ p.base → y < -m := fun y hy => (base_lt hc hp hs ht₁ a1 he₁ hy).trans h4
  refine ⟨p, hp, hs, a2, a3, ?_⟩
  filter_upwards [W.lok, ae_all_iff.2 fun q₁ : ℚ => ae_all_iff.2 fun q₂ : ℚ => (eventually_imp_distrib_left.2 (W.hit q₁ q₂))] with ξ' b1 b2 b3
  obtain ⟨q₁, q₂, d1, d2, d3, d4⟩ := base_rat hp b3
  have hm' := hbm ξ' b3
  exact ⟨h02.trans_lt (base_gt hc hp hs he₂ h20 b3), cl_hits hk hm h1 h2 hc W.cln hp hs hl he₂ h20 h02 b3 hm' (b1 hm') hO' (b2 q₁ q₂ ⟨p, hp, hs, hl, hbm, d3, d4⟩ d1 d2)⟩

/-- **The clauses of the chord world.** -/
theorem chdOk (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (W : Wld k m h U c F) : ChdOk k h m U c F := by
  have hc := W.good
  have hG := good3 hc
  have hcase : ∀ τ₀ : ℝ, (∃ ε > 0, ∀ t ∈ contacts .left c, t ∉ Ioo (τ₀ - ε) τ₀) ∨ ∀ ε > 0, ∃ t ∈ contacts .left c, t ∈ Ioo (τ₀ - ε) τ₀ := fun τ₀ => by
    by_cases H : ∃ ε > 0, ∀ t ∈ contacts .left c, t ∉ Ioo (τ₀ - ε) τ₀
    · exact Or.inl H
    · push Not at H; exact Or.inr H
  have hq0 : ∀ (p : Pocket) (y₀ : ℝ), p.ofChord c → p.side = .left → c.run p.last = realPt y₀ → y₀ < -m → ∀ z > y₀,
      ∃ q : ℚ, realPt q ∈ p.base ∧ (q:ℝ) < -m ∧ (q:ℝ) < z := by
    intro p y₀ hp hs he hy z hz
    have hx : realPt (p.atReal (-1)) ∈ p.base := base_atReal hp (neg_ray hs (by norm_num))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (lt_min (lt_min hy hz) (base_gt hc hp hs he (by linarith) hx))
    exact ⟨q, base_right hc hp hs he hx q1 (q2.le.trans (min_le_right _ _)), q2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      q2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  refine ⟨hc.1, hc.2.2.2.1, hc.2.1, hc.2.2.1, fun h0 η hη => ?_, fun τ₀ ht y₀ hy he O hO => ?_, fun τ₀ ht y₀ hy he O hO N hN => ?_⟩
  · obtain ⟨t, ht, x, hx, hxe⟩ := W.acc h0 η hη
    have : 0 < -1 * x := hx
    exact ⟨t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, x, by linarith, hxe.symm⟩
  · have hy0 : y₀ < 0 := by linarith
    rcases hcase τ₀ with ⟨ε, hε, H⟩ | H
    · obtain ⟨p, hp, hs, rfl⟩ := pocket_last hc ht hy0 he hε H
      obtain ⟨q₀, a1, a2, -⟩ := hq0 p y₀ hp hs he hy (y₀+1) (by linarith)
      obtain ⟨S, s1, s2, s3⟩ := exit_set hk hm h1 h2 W hp hs ht.2 he hy hO a1 a2
      obtain ⟨δ, hδ, s4⟩ := right_pos (S := S) (y := y₀) (by rwa [inter_eq_left.2 (show S ⊆ Ioi y₀ from fun x hx => (s2 hx).1)])
      refine ⟨δ, hδ, fun ξ hξ _ N hN => ⟨p.first, p.last, hp.1, hp.2.1, le_rfl, arc_half hc W.cln hm hp hs, ?_, ?_⟩⟩
      · obtain ⟨q, b1, b2, b3⟩ := hq0 p y₀ hp hs he hy ξ hξ.1
        obtain ⟨S', r1, r2, r3⟩ := exit_set hk hm h1 h2 W hp hs ht.2 he hy hO b1 b2
        obtain ⟨ξ', e1, e2, e3⟩ := off_null' r1 hN r3
        exact ⟨ξ', ⟨(r2 e1).1, (r2 e1).2.trans b3⟩, e2, e3 e1⟩
      · obtain ⟨ξ', e1, e2, e3⟩ := off_null' s4 hN s3
        exact ⟨ξ', hξ.2.trans e1.2, e2, e3 e1.1⟩
    · obtain ⟨y₁, a1, a2, a3⟩ := small_set hk hm h1 h2 W ht hy he hO H
      refine ⟨y₁ - y₀, by linarith, fun ξ hξ hξc N hN => ?_⟩
      have hξ1 : ξ < y₁ := by linarith [hξ.2]
      have hn : realPt ξ ∉ c.trace := by
        rintro ⟨u, hu, hue⟩
        have h3 : τ₀ < u := not_le.1 fun h => hξc ⟨u, ⟨hu.1, h⟩, hue⟩
        exact lt_asymm hξ.1 (con_lt hc (mem_con ⟨ht.1.le, ht.2.le⟩ hy0 he) (mem_con hu (by linarith) hue) h3 hy0.le (by linarith) he hue)
      obtain ⟨p, hp, hs, b1, b2, b3⟩ := a3 ξ ⟨hξ.1, hξ1⟩ hn
      obtain ⟨q₁, q₂, d1, d2, d3, d4⟩ := base_rat hp b2
      refine ⟨p.first, p.last, hp.1, hp.2.1, b1, arc_half hc W.cln hm hp hs, ?_, ?_⟩
      · obtain ⟨ξ', e1, e2, e3⟩ := off_null' (ioo_pos d1) hN b3
        have e4 := e3 (base_btw hp d3 b2 e1.1.le e1.2.le)
        exact ⟨ξ', ⟨e4.1, e1.2⟩, e2, e4.2⟩
      · obtain ⟨ξ', e1, e2, e3⟩ := off_null' (ioo_pos d2) hN b3
        exact ⟨ξ', e1.1, e2, (e3 (base_btw hp b2 d4 e1.1.le e1.2.le)).2⟩
  · have hy0 : y₀ < 0 := by linarith
    rcases hcase τ₀ with ⟨ε, hε, H⟩ | H
    · obtain ⟨p, hp, hs, rfl⟩ := pocket_last hc ht hy0 he hε H
      obtain ⟨q₀, a1, a2, -⟩ := hq0 p y₀ hp hs he hy (y₀+1) (by linarith)
      obtain ⟨S, s1, s2, s3⟩ := exit_set hk hm h1 h2 W hp hs ht.2 he hy hO a1 a2
      obtain ⟨ξ', e1, e2, e3⟩ := off_null' s1 hN s3
      exact ⟨p.first, p.last, hp.1, hp.2.1, le_rfl, arc_half hc W.cln hm hp hs, ξ', (s2 e1).1, e2, e3 e1⟩
    · obtain ⟨y₁, a1, a2, a3⟩ := small_set hk hm h1 h2 W ht hy he hO H
      obtain ⟨ξ, f1, -, f2⟩ := off_null' (ioo_pos a1) (measure_empty (μ := volume)) W.nul
      obtain ⟨p, hp, hs, b1, b2, b3⟩ := a3 ξ f1 (f2 (by linarith [f1.2]))
      obtain ⟨q₁, q₂, d1, d2, d3, d4⟩ := base_rat hp b2
      obtain ⟨ξ', e1, e2, e3⟩ := off_null' (ioo_pos d1) hN b3
      have e4 := e3 (base_btw hp d3 b2 e1.1.le e1.2.le)
      exact ⟨p.first, p.last, hp.1, hp.2.1, b1, arc_half hc W.cln hm hp hs, ξ', e4.1, e2, e4.2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
