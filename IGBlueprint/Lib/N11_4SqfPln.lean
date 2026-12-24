import IGBlueprint.Lib.N11_4SqfArc

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the order on the two sides

`Pl D H P F X`: the domain `D` of a state, in the plane. The path `P`, the flank `F` and the middle `X` start at one point; `F` and `X` end at one point; the line
`H` goes for `r ≥ 0` along `P` and `X`, for `r ≤ 0` along `P` and `F`, from the end of `P` to the end of `X`. The path may touch `F` in any way.
`x₁`, `x₂`: the order on the side of the middle. `f₁` to `f₄`: the order on the side of the flank: from the last point of `F` on `P` on the path and the flank do not
meet (`last_free`), and the side does not see what lies before (`last_sub`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib

local notation "I" => Icc (0 : ℝ) 1

structure Pl (D : Set Sph) (H P F X : ℝ → Sph) : Prop where
  ln : Ln D H
  cP : ContinuousOn P I
  cF : ContinuousOn F I
  cX : ContinuousOn X I
  iP : InjOn P I
  iF : InjOn F I
  iX : InjOn X I
  P0 : P 0 = X 0
  F0 : F 0 = X 0
  F1 : F 1 = X 1
  PX : ∀ p ∈ I, ∀ q ∈ I, P p = X q → p = 0 ∧ q = 0
  FX : ∀ p ∈ I, ∀ q ∈ I, F p = X q → (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1)
  H0 : H 0 = P 1
  H1 : H 1 = X 1
  dP : ∀ p ∈ I, P p ∉ D
  dF : ∀ p ∈ I, F p ∉ D
  dX : ∀ p ∈ I, X p ∉ D
  bX : ∀ r ∈ I, (∃ p ∈ I, H r = P p) ∨ ∃ q ∈ I, H r = X q
  bF : ∀ r ∈ I, (∃ p ∈ I, H (-r) = P p) ∨ ∃ q ∈ I, H (-r) = F q

variable {D : Set Sph} {H P F X : ℝ → Sph}

theorem i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

namespace Pl

theorem onX (h : Pl D H P F X) : On D H (gl P X 0 0) (0 - 1) (1 - 0) :=
  On.gl h.ln h.cP h.cX h.iP h.iX h.dP h.dX i0 i0 h.P0 h.PX h.H0 h.H1 h.bX

theorem x₁ (h : Pl D H P F X) {r r' p : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hrr : r ≤ r') (hp : p ∈ I) (e : H r' = P p) : ∃ p' ∈ Icc p 1, H r = P p' := by
  obtain ⟨x, hx, k⟩ := h.onX.sub r hr
  have h1 := h.onX.mono hr.1 hrr hr'.2 hx (p' := -p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ k (by rw [gl_neg (by linarith [hp.1]), e]; congr 1; ring)
  exact ⟨0 - x, ⟨by linarith, by linarith [hx.1]⟩, by rw [k, gl_neg (by linarith [hp.1])]⟩

theorem x₂ (h : Pl D H P F X) {r r' q : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hrr : r ≤ r') (hq : q ∈ I) (e : H r = X q) : ∃ q' ∈ Icc q 1, H r' = X q' := by
  obtain ⟨x, hx, k⟩ := h.onX.sub r' hr'
  have h1 := h.onX.mono hr.1 hrr hr'.2 (p := q) ⟨by linarith [hq.1], by linarith [hq.2]⟩ hx (by rw [gl_pos h.P0 hq.1, e]; congr 1; ring) k
  exact ⟨0 + x, ⟨by linarith, by linarith [hx.2]⟩, by rw [k, gl_pos h.P0 (by linarith [hq.1])]⟩

/-- The last point of the flank on the path. -/
theorem exists_last (h : Pl D H P F X) : ∃ s ∈ I, ∃ t ∈ I, P s = F t ∧ t < 1 ∧ ∀ q ∈ I, t < q → F q ∉ P '' I := by
  have hc : IsCompact (I ∩ F ⁻¹' (P '' I)) :=
    isCompact_Icc.of_isClosed_subset (h.cF.preimage_isClosed_of_isClosed isClosed_Icc (arc_cl h.cP le_rfl le_rfl)) inter_subset_left
  obtain ⟨t, ⟨ht, s, hs, e⟩, hm⟩ := hc.exists_isGreatest ⟨0, i0, 0, i0, h.P0.trans h.F0.symm⟩
  refine ⟨s, hs, t, ht, e, ht.2.lt_of_ne fun k => ?_, fun q hq hlt hP => not_le.2 hlt (hm ⟨hq, hP⟩)⟩
  subst k
  exact zero_ne_one (h.PX s hs 1 i1 (e.trans h.F1)).2.symm

/-- The rest of the boundary without the last point is connected. -/
theorem rest (h : Pl D H P F X) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (e : P s = F t) (h1 : t < 1) :
    ∃ K : Set Sph, IsPreconnected K ∧ Disjoint K D ∧ P s ∉ K ∧ H 1 ∈ K ∧ P '' Ico 0 s ⊆ K ∧ F '' Ico 0 t ⊆ K := by
  have m1 : H 1 = F 1 := h.H1.trans h.F1.symm
  have c1 : IsPreconnected (F '' Ioc t 1) := isPreconnected_Ioc.image _ (h.cF.mono fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩)
  have o1 : F '' Ioc t 1 ⊆ (P '' I ∪ F '' I ∪ X '' I) := by rintro _ ⟨x, hx, rfl⟩; exact .inl (.inr ⟨x, ⟨ht.1.trans hx.1.le, hx.2⟩, rfl⟩)
  have n1 : P s ∉ F '' Ioc t 1 := by
    rintro ⟨x, hx, k⟩
    exact hx.1.ne (h.iF ht ⟨ht.1.trans hx.1.le, hx.2⟩ (by rw [← e, k]))
  have off : ∀ K ⊆ (P '' I ∪ F '' I ∪ X '' I), Disjoint K D := fun K hK => disjoint_left.2 fun q hq hD => by
    rcases hK hq with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact h.dP x hx hD
    · exact h.dF x hx hD
    · exact h.dX x hx hD
  have f1 : F 1 ∈ F '' Ioc t 1 := ⟨1, ⟨h1, le_rfl⟩, rfl⟩
  rcases ht.1.eq_or_lt with rfl | t0
  · have s0 : s = 0 := (h.PX s hs 0 i0 (e.trans h.F0)).1
    exact ⟨_, c1, off _ o1, n1, m1 ▸ f1, by rw [s0]; simp, by simp⟩
  · have s0 : 0 < s := hs.1.lt_of_ne fun k => t0.ne (h.iF i0 ht (by rw [← e, ← k, h.P0, h.F0]))
    have cx : IsPreconnected (X '' I) := isPreconnected_Icc.image _ h.cX
    have x0 : X 0 ∈ X '' I := ⟨0, i0, rfl⟩
    have cp : IsPreconnected (P '' Ico 0 s) := isPreconnected_Ico.image _ (h.cP.mono fun x hx => ⟨hx.1, hx.2.le.trans hs.2⟩)
    have cf : IsPreconnected (F '' Ico 0 t) := isPreconnected_Ico.image _ (h.cF.mono fun x hx => ⟨hx.1, hx.2.le.trans ht.2⟩)
    have k1 := c1.union (F 1) f1 (show F 1 ∈ X '' I from ⟨1, i1, h.F1.symm⟩) cx
    have k2 := k1.union (X 0) (.inr x0) (show X 0 ∈ P '' Ico 0 s from ⟨0, ⟨le_rfl, s0⟩, h.P0⟩) cp
    have k3 := k2.union (X 0) (.inl (.inr x0)) (show X 0 ∈ F '' Ico 0 t from ⟨0, ⟨le_rfl, t0⟩, h.F0⟩) cf
    refine ⟨_, k3, off _ ?_, ?_, m1 ▸ .inl (.inl (.inl f1)), fun q hq => .inl (.inr hq), fun q hq => .inr hq⟩
    · rintro q (((hq | hq) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact o1 hq
      · exact .inr hq
      · exact .inl (.inl ⟨x, ⟨hx.1, hx.2.le.trans hs.2⟩, rfl⟩)
      · exact .inl (.inr ⟨x, ⟨hx.1, hx.2.le.trans ht.2⟩, rfl⟩)
    · rintro (((hq | ⟨x, hx, k⟩) | ⟨x, hx, k⟩) | ⟨x, hx, k⟩)
      · exact n1 hq
      · exact s0.ne' (h.PX s hs x hx k.symm).1
      · exact hx.2.ne (h.iP ⟨hx.1, hx.2.le.trans hs.2⟩ hs k)
      · exact hx.2.ne (h.iF ⟨hx.1, hx.2.le.trans ht.2⟩ ht (k.trans e))

/-- After the last point of the flank on the path the path is off the flank. -/
theorem last_free (h : Pl D H P F X) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (e : P s = F t) (h1 : t < 1) (hl : ∀ q ∈ I, t < q → F q ∉ P '' I) :
    ∀ p ∈ Ioc s 1, ∀ q ∈ I, P p ≠ F q := by
  intro p hp q hq k
  have hpI : p ∈ I := ⟨hs.1.trans hp.1.le, hp.2⟩
  have s1 : s < 1 := hp.1.trans_le hp.2
  have ne1 : P s ≠ P 1 := fun k => s1.ne (h.iP hs i1 k)
  obtain ⟨K, c, d, n, b, -, f⟩ := h.rest hs ht e h1
  have hqt : q < t := by
    rcases lt_trichotomy q t with k' | rfl | k'
    · exact k'
    · exact absurd (h.iP hs hpI (e.trans k.symm)) hp.1.ne
    · exact absurd ⟨p, hpI, k⟩ (hl q hq k')
  -- the point is seen from both sides
  obtain ⟨u, hu, e1⟩ := h.onX.surj (q := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [gl_neg (by linarith [hs.1]), show 0 - -s = s by ring] at e1
  obtain ⟨w, hw, hw', x, hx, ex⟩ := meet (H := fun r => H (-r)) (S := P '' I ∪ F '' Icc 0 t) (T := F '' Icc t 1) zero_le_one
    (h.ln.neg.cont.mono (Icc_subset_Icc (by norm_num) le_rfl)) ((arc_cl h.cP le_rfl le_rfl).union (arc_cl h.cF le_rfl ht.2)) (arc_cl h.cF ht.1 le_rfl)
    (fun r hr => by
      rcases h.bF r hr with ⟨x, hx, k⟩ | ⟨x, hx, k⟩
      · exact .inl (.inl ⟨x, hx, k.symm⟩)
      · rcases le_total x t with k' | k'
        · exact .inl (.inr ⟨x, ⟨hx.1, k'⟩, k.symm⟩)
        · exact .inr ⟨x, ⟨k', hx.2⟩, k.symm⟩)
    (.inl ⟨1, i1, by rw [neg_zero, h.H0]⟩) ⟨1, ⟨ht.2, le_rfl⟩, by rw [h.F1, ← h.H1, ← h.ln.ends]⟩
  have e2 : H (-w) = P s := by
    have hxI : x ∈ I := ⟨ht.1.trans hx.1, hx.2⟩
    have : x = t := by
      rcases hw' with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
      · exact le_antisymm (not_lt.1 fun k => hl x hxI k ⟨y, hy, ey.trans ex.symm⟩) hx.1
      · have := h.iF ⟨hy.1, hy.2.trans ht.2⟩ hxI (ey.trans ex.symm)
        exact le_antisymm (this ▸ hy.2) hx.1
    rw [← ex, this, e]
  have w0 : 0 < w := hw.1.lt_of_ne fun k => ne1 (by rw [← e2, ← k, neg_zero, h.H0])
  have u0 : 0 < u := hu.1.lt_of_ne fun k => ne1 (by rw [← e1, ← k, h.H0])
  have cp : IsPreconnected (P '' Ioc s 1) := isPreconnected_Ioc.image _ (h.cP.mono fun x hx => ⟨hs.1.trans hx.1.le, hx.2⟩)
  refine h.ln.sep (-w) 0 u (by linarith [hw.2]) (by linarith) u0 hu.2 (e2.trans e1.symm) (P '' Ioc s 1 ∪ K)
    (cp.union (P p) ⟨p, hp, rfl⟩ (f ⟨q, ⟨hq.1, hqt⟩, k.symm⟩) c) (disjoint_union_left.2 ⟨disjoint_left.2 ?_, d⟩) ?_ (.inl ⟨1, ⟨s1, le_rfl⟩, h.H0.symm⟩) (.inr b)
  · rintro _ ⟨x, hx, rfl⟩
    exact h.dP x ⟨hs.1.trans hx.1.le, hx.2⟩
  · rw [e2]
    rintro (⟨x, hx, k⟩ | k)
    · exact hx.1.ne' (h.iP ⟨hs.1.trans hx.1.le, hx.2⟩ hs k)
    · exact n k

/-- The side of the flank does not see what lies before the last point. -/
theorem last_sub (h : Pl D H P F X) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (e : P s = F t) (h1 : t < 1) (hl : ∀ q ∈ I, t < q → F q ∉ P '' I) :
    ∀ r ∈ I, (∃ p ∈ Icc s 1, H (-r) = P p) ∨ ∃ q ∈ Icc t 1, H (-r) = F q := by
  intro r hr
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨K, c, d, n, b, g, f⟩ := h.rest hs ht e h1
  have hfr := h.last_free hs ht e h1 hl
  have hc : ContinuousOn (fun r => H (-r)) I := h.ln.neg.cont.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hR : H (-r) ∈ P '' Ico 0 s ∪ F '' Ico 0 t := by
    rcases h.bF r hr with ⟨x, hx, k⟩ | ⟨x, hx, k⟩
    · exact .inl ⟨x, ⟨hx.1, not_le.1 fun k' => n1 x ⟨k', hx.2⟩ k⟩, k.symm⟩
    · exact .inr ⟨x, ⟨hx.1, not_le.1 fun k' => n2 x ⟨k', hx.2⟩ k⟩, k.symm⟩
  have hK : H (-r) ∈ K := hR.elim (fun k => g k) fun k => f k
  have cP1 := arc_cl h.cP hs.1 le_rfl
  have cP2 := arc_cl h.cP le_rfl hs.2
  have cPI := arc_cl h.cP le_rfl le_rfl
  have cF1 := arc_cl h.cF ht.1 le_rfl
  have cF2 := arc_cl h.cF le_rfl ht.2
  -- before `r`
  obtain ⟨u, hu, ⟨x, hx, ex⟩, k1⟩ := meet hr.1 (hc.mono (Icc_subset_Icc le_rfl hr.2)) cP1 (cP2.union (arc_cl h.cF le_rfl le_rfl)) (fun v hv => by
      rcases h.bF v ⟨hv.1, hv.2.trans hr.2⟩ with ⟨x, hx, k⟩ | ⟨x, hx, k⟩
      · rcases le_total x s with k' | k'
        · exact .inr (.inl ⟨x, ⟨hx.1, k'⟩, k.symm⟩)
        · exact .inl ⟨x, ⟨k', hx.2⟩, k.symm⟩
      · exact .inr (.inr ⟨x, hx, k.symm⟩))
    ⟨1, ⟨hs.2, le_rfl⟩, by rw [neg_zero, h.H0]⟩
    (hR.imp (fun ⟨x, hx, k⟩ => ⟨x, ⟨hx.1, hx.2.le⟩, k⟩) fun ⟨x, hx, k⟩ => ⟨x, ⟨hx.1, hx.2.le.trans ht.2⟩, k⟩)
  have e1 : H (-u) = P s := by
    have : x = s := by
      by_contra k
      have hx' : x ∈ Ioc s 1 := ⟨hx.1.lt_of_ne' k, hx.2⟩
      rcases k1 with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
      · exact absurd (h.iP ⟨hy.1, hy.2.trans hs.2⟩ ⟨hs.1.trans hx.1, hx.2⟩ (ey.trans ex.symm)) (hy.2.trans_lt hx'.1).ne
      · exact hfr x hx' y hy (ex.trans ey.symm)
    rw [← ex, this]
  -- after `r`
  obtain ⟨w, hw, k2, x, hx, ex⟩ := meet (S := P '' I ∪ F '' Icc 0 t) hr.2 (hc.mono (Icc_subset_Icc hr.1 le_rfl)) (cPI.union cF2) cF1 (fun v hv => by
      rcases h.bF v ⟨hr.1.trans hv.1, hv.2⟩ with ⟨x, hx, k⟩ | ⟨x, hx, k⟩
      · exact .inl (.inl ⟨x, hx, k.symm⟩)
      · rcases le_total x t with k' | k'
        · exact .inl (.inr ⟨x, ⟨hx.1, k'⟩, k.symm⟩)
        · exact .inr ⟨x, ⟨k', hx.2⟩, k.symm⟩)
    (hR.imp (fun ⟨x, hx, k⟩ => ⟨x, ⟨hx.1, hx.2.le.trans hs.2⟩, k⟩) fun ⟨x, hx, k⟩ => ⟨x, ⟨hx.1, hx.2.le⟩, k⟩)
    ⟨1, ⟨ht.2, le_rfl⟩, by rw [h.F1, ← h.H1, ← h.ln.ends]⟩
  have e2 : H (-w) = P s := by
    have hxI : x ∈ I := ⟨ht.1.trans hx.1, hx.2⟩
    have : x = t := by
      rcases k2 with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
      · exact le_antisymm (not_lt.1 fun k => hl x hxI k ⟨y, hy, ey.trans ex.symm⟩) hx.1
      · have := h.iF ⟨hy.1, hy.2.trans ht.2⟩ hxI (ey.trans ex.symm)
        exact le_antisymm (this ▸ hy.2) hx.1
    rw [← ex, this, e]
  have hur : u < r := hu.2.lt_of_ne fun k => n (by rw [← e1, k]; exact hK)
  have hrw : r < w := hw.1.lt_of_ne fun k => n (by rw [← e2, ← k]; exact hK)
  exact h.ln.sep (-w) (-r) (-u) (by linarith [hw.2]) (by linarith) (by linarith) (by linarith [hu.1]) (e2.trans e1.symm) K c d (e2 ▸ n) hK b

end Pl

end IGBlueprint.Lib.N11_4Sqf
