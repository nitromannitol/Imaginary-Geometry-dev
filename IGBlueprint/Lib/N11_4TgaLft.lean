import IGBlueprint.Lib.N11_4TgaDom

/-! # Node 11.4, `TrimGateStmt`: a gate of one side in the chart

`Lf`: the gate over the half plane, with its two rails on the line on the side `s`: `u` along the crossing (nearer to `0`), `v` along the flank. `lf_of`: it exists. The line is
read off by `Seat.order`: a point of the line whose picture lies on the crossing off `N` and `C` is the one of the crossing. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (Pair Arc)
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4Sqo (rl rl_long)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

/-- **The gate in the chart.** -/
structure Lf (d : ChordData) (c : ℝ) (N₀ : Set Sph) (A : Curve) (s : Side) (q G : ℂ → Sph) (u v : ℝ → ℝ) : Prop where
  cont : ContinuousOn G long
  inj : InjOn G long
  up : ∀ z ∈ N11_4Scw.inner, G z ∈ half
  cl : ∀ z ∈ long, G z ∈ closure half
  pic : ∀ z ∈ long, d.f (G z) = q z
  fa : ∀ t ∈ Icc (-4 : ℝ) 4, G (rl (!ori s) t) = realPt (s.sign * u t)
  fb : ∀ t ∈ Icc (-4 : ℝ) 4, G (rl (ori s) t) = realPt (s.sign * v t)
  um : StrictMonoOn u (Icc (-4) 4)
  vm : StrictAntiOn v (Icc (-4) 4)
  pos : ∀ t ∈ Icc (-4 : ℝ) 4, 0 < u t
  lt : ∀ t ∈ Icc (-4 : ℝ) 4, ∀ t' ∈ Icc (-4 : ℝ) 4, u t < v t'
  /-- from the tip to the lower rail the line runs along the crossing -/
  seg : ∀ t ∈ Icc (-4 : ℝ) 4, ∀ y ∈ Icc 0 (u t), d.f (realPt (s.sign * y)) ∈ dilation c '' A.trace
  /-- the hull lies between the rails -/
  cap : ∀ y, 0 ≤ y → d.f (realPt (s.sign * y)) ∈ dilation c '' N₀ → y ∈ Ioo (u 0) (v 0)

section
variable {d : ChordData} {X Y P : Set Sph} {c : ℝ} {N C : Set Sph} {A B : Curve} {s : Side}

theorem anti_onto {ρ : ℝ → ℝ} (hc : ContinuousOn ρ unitInterval) (h1 : ρ 1 = 0) {y : ℝ} (h : 0 ≤ y) (h' : y ≤ ρ 0) : ∃ r ∈ unitInterval, ρ r = y :=
  intermediate_value_Icc' zero_le_one hc ⟨h1 ▸ h, h'⟩

theorem mono_onto {σ : ℝ → ℝ} (hc : ContinuousOn σ unitInterval) {y : ℝ} (h : σ 0 ≤ y) (h' : y ≤ σ 1) : ∃ r ∈ unitInterval, σ r = y :=
  intermediate_value_Icc zero_le_one hc ⟨h, h'⟩

theorem lf_of (S : Seat d X Y P c N C A B s) (hY0 : pt 0 ∈ Y) (hY1 : pole ∈ Y) {N₀ N' C' : Set Sph} (hN₀ : N₀ ⊆ N) (hN : N ⊆ N') (hC : C ⊆ C')
    (lA : ∀ r ∈ Ioc (0 : ℝ) 1, A.run r ∉ N₀) (lB : ∀ r ∈ Ioc (0 : ℝ) 1, B.run r ∉ N₀) {q : ℂ → Sph} (H : Gp X P c N' C' A B s q) :
    ∃ G u v, Lf d c N₀ A s q G u v := by
  have hin := dom S hY0 hY1 hN hC H
  obtain ⟨G, Gc, Gm, Gl, Ge⟩ := N11_4Sqa.exists_lift_long S.good.2.1 S.good.2.2 H.cont fun z hz => hin z (N11_4Scw.rect_inner hz)
  have Ge : ∀ z ∈ long, d.f (G z) = q z := Ge
  have Gi : InjOn G long := fun x hx y hy h => H.inj hx hy (by rw [← Ge x hx, ← Ge y hy, h])
  have up : ∀ z ∈ N11_4Scw.inner, G z ∈ half := fun z hz => by
    by_contra k
    exact N77_3Fin.Sup.ext_out S.good.2.1 (Gl hz.1) k (by rw [Ge z hz.1]; exact hin z hz)
  obtain ⟨α, a1, a2, a3⟩ := H.ra
  obtain ⟨β, b1, b2, b3⟩ := H.rb
  obtain ⟨ρ, σ, ρc, ρa, ρ1, ρe, σc, σm, ρσ, σe, hNl, hCl⟩ := S.order
  have U : N ∪ C ⊆ N' ∪ C' := union_subset_union hN hC
  have I0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have qC : ∀ p ∈ long, q p ∉ dilation c '' C := fun p hp ⟨v, hv, e⟩ => H.off p hp ⟨v, Or.inr (hC hv), e⟩
  have ofA : ∀ t ∈ Icc (-4 : ℝ) 4, A.run (α t) ∉ N ∪ C := fun t ht k => H.off _ (rl_long _ ht) (by rw [a3 t ht]; exact ⟨_, U k, rfl⟩)
  have ofB : ∀ t ∈ Icc (-4 : ℝ) 4, B.run (β t) ∉ N ∪ C := fun t ht k => H.off _ (rl_long _ ht) (by rw [b3 t ht]; exact ⟨_, U k, rfl⟩)
  have mA : ∀ t ∈ Icc (-4 : ℝ) 4, α t ∈ unitInterval := fun t ht => Ioo_subset_Icc_self (a2 ht)
  have mB : ∀ t ∈ Icc (-4 : ℝ) 4, β t ∈ unitInterval := fun t ht => Ioo_subset_Icc_self (b2 ht)
  -- the line, read at a point off `N` and `C`
  have read : ∀ y, 0 ≤ y → ∀ p, d.f (realPt (s.sign * y)) = dilation c p → p ∉ N ∪ C → (∃ r ∈ unitInterval, ρ r = y ∧ A.run r = p) ∨ ∃ r ∈ unitInterval, σ r = y ∧ B.run r = p := by
    intro y hy p hp hn
    rcases le_total y (ρ 0) with h | h
    · obtain ⟨r, hr, e⟩ := anti_onto ρc ρ1 hy h
      exact Or.inl ⟨r, hr, e, S.dinj (by rw [← ρe r hr, e, hp])⟩
    rcases le_total y (σ 0) with h' | h'
    · obtain ⟨w, hw, e⟩ := hNl y ⟨h, h'⟩
      exact absurd (Or.inl (S.dinj (e.trans hp) ▸ hw)) hn
    rcases le_total y (σ 1) with h2 | h2
    · obtain ⟨r, hr, e⟩ := mono_onto σc h' h2
      exact Or.inr ⟨r, hr, e, S.dinj (by rw [← σe r hr, e, hp])⟩
    · obtain ⟨w, hw, e⟩ := hCl y h2
      exact absurd (Or.inr (S.dinj (e.trans hp) ▸ hw)) hn
  have offR : ∀ t ∈ Icc (-4 : ℝ) 4, d.f (G (rl (ori s) t)) ∉ d.region := fun t ht => by
    rw [Ge _ (rl_long _ ht), b3 t ht]; exact S.off_reg (Or.inl (Or.inl (S.railB ⟨_, ⟨_, mB t ht, rfl⟩, rfl⟩)))
  have offR' : ∀ t ∈ Icc (-4 : ℝ) 4, d.f (G (rl (!ori s) t)) ∉ d.region := fun t ht => by
    rw [Ge _ (rl_long _ ht), a3 t ht]; exact S.off_reg (Or.inr (S.railA ⟨_, ⟨_, mA t ht, rfl⟩, rfl⟩))
  have fb0 : ∀ t ∈ Icc (-4 : ℝ) 4, ∃ r : ℝ, G (rl (ori s) t) = realPt r ∧ 0 < s.sign * r := fun t ht => by
    refine side_of S (Gl (rl_long _ ht)) (offR t ht) (by rw [Ge _ (rl_long _ ht)]; exact qC _ (rl_long _ ht)) (t := s) S.opp ?_
    rw [Ge _ (rl_long _ ht), b3 t ht]
    exact S.offB _ ⟨_, mB t ht, rfl⟩ (ofB t ht)
  have fb : ∀ t ∈ Icc (-4 : ℝ) 4, G (rl (ori s) t) = realPt (s.sign * σ (β t)) := fun t ht => by
    obtain ⟨r, hr, hs⟩ := fb0 t ht
    have e : r = s.sign * (s.sign * r) := (sgn_sq s r).symm
    have h1 : d.f (realPt (s.sign * (s.sign * r))) = dilation c (B.run (β t)) := by rw [← e, ← hr, Ge _ (rl_long _ ht), b3 t ht]
    rcases read _ hs.le _ h1 (ofB t ht) with ⟨r', hr', -, k⟩ | ⟨r', hr', k, k'⟩
    · exact absurd (Or.inr (S.meet ⟨k ▸ ⟨r', hr', rfl⟩, ⟨_, mB t ht, rfl⟩⟩)) (ofB t ht)
    · rw [hr, ← S.arcB.simple hr' (mB t ht) k', k, ← e]
  have fa0 : ∀ t ∈ Icc (-4 : ℝ) 4, ∃ r : ℝ, G (rl (!ori s) t) = realPt r ∧ 0 < s.sign * r := fun t ht => by
    have hl := rl_long (!ori s) ht
    have h1 : G (rl (!ori s) t) ∉ half := fun k => offR' t ht (S.good.2.1.1.2.2.1.mapsTo k)
    have nC : d.f (G (rl (!ori s) t)) ∉ dilation c '' C := by rw [Ge _ hl]; exact qC _ hl
    rcases N11_4Sqq.two_cases (Gl hl) h1 with k | ⟨r, k⟩
    · exact absurd S.ends.2 (k ▸ nC)
    refine ⟨r, k, ?_⟩
    have h0 : r ≠ 0 := by rintro rfl; rw [k, realPt_zero] at nC; exact nC S.ends.1
    by_contra hs
    obtain ⟨r', hr', hs'⟩ := fb0 t ht
    obtain ⟨D, Dc, Dh, DC, D0, Dp⟩ := S.far
    have m : ∀ y ∈ Icc (0 : ℝ) 1, (⟨t, y⟩ : ℂ) ∈ long := fun y hy => ⟨abs_le.2 ht, hy⟩
    have kc : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
      have : (fun y : ℝ => (⟨t, y⟩ : ℂ)) = fun y : ℝ => (t : ℂ) + y * Complex.I := by funext y; apply Complex.ext <;> simp
      rw [this]; fun_prop
    set J := (fun y : ℝ => G ⟨t, y⟩) '' Icc 0 1 with hJ
    have jc : ContinuousOn (fun y : ℝ => G ⟨t, y⟩) (Icc 0 1) := Gc.comp kc.continuousOn m
    have rJ : ∀ b, G (rl b t) ∈ J := fun b => ⟨if b then 1 else 0, by cases b <;> simp, rfl⟩
    have hd : Disjoint D J := disjoint_left.2 (by rintro _ hp ⟨y, hy, rfl⟩; exact qC _ (m y hy) (Ge _ (m y hy) ▸ DC _ hp))
    have j0 := rJ (!ori s)
    have j1 := rJ (ori s)
    rw [k] at j0
    rw [hr'] at j1
    rw [← realPt_zero] at D0
    have Jcl : IsClosed J := (isCompact_Icc.image_of_continuousOn jc).isClosed
    have Jc : IsPreconnected J := isPreconnected_Icc.image _ jc
    have Jh : J ⊆ closure half := by rintro _ ⟨y, hy, rfl⟩; exact Gl (m y hy)
    cases s <;> simp only [Side.sign] at hs hs'
    · exact N11_4Sqo.unlink Jcl Jc Jh Dc Dh hd (by linarith) (lt_of_le_of_ne (by linarith) h0.symm) j1 j0 D0 Dp
    · exact N11_4Sqo.unlink Jcl Jc Jh Dc Dh hd (lt_of_le_of_ne (by linarith) h0) (by linarith) j0 j1 D0 Dp
  have fa : ∀ t ∈ Icc (-4 : ℝ) 4, G (rl (!ori s) t) = realPt (s.sign * ρ (α t)) := fun t ht => by
    obtain ⟨r, hr, hs⟩ := fa0 t ht
    have e : r = s.sign * (s.sign * r) := (sgn_sq s r).symm
    have h1 : d.f (realPt (s.sign * (s.sign * r))) = dilation c (A.run (α t)) := by rw [← e, ← hr, Ge _ (rl_long _ ht), a3 t ht]
    rcases read _ hs.le _ h1 (ofA t ht) with ⟨r', hr', k, k'⟩ | ⟨r', hr', -, k⟩
    · rw [hr, ← S.arcA.simple hr' (mA t ht) k', k, ← e]
    · exact absurd (Or.inr (S.meet ⟨⟨_, mA t ht, rfl⟩, k ▸ ⟨r', hr', rfl⟩⟩)) (ofA t ht)
  have u1 : ∀ t ∈ Icc (-4 : ℝ) 4, 0 < ρ (α t) ∧ ρ (α t) < ρ 0 := fun t ht => ⟨ρ1 ▸ ρa (mA t ht) I1 (a2 ht).2, ρa I0 (mA t ht) (a2 ht).1⟩
  have v1 : ∀ t ∈ Icc (-4 : ℝ) 4, σ 0 < σ (β t) := fun t ht => σm I0 (mB t ht) (b2 ht).1
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have dj : ∀ p, p ∈ dilation c '' N₀ → p ∉ dilation c '' C := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact disjoint_left.1 S.pair.disj (hN₀ hw) (S.dinj e ▸ hw')
  refine ⟨G, fun t => ρ (α t), fun t => σ (β t), ⟨Gc, Gi, up, fun z hz => Gl hz, Ge, fa, fb, fun x hx y hy h => ρa (mA y hy) (mA x hx) (a1 hx hy h),
    fun x hx y hy h => σm (mB y hy) (mB x hx) (b1 hx hy h), fun t ht => (u1 t ht).1, fun t ht t' ht' => (u1 t ht).2.trans_le (ρσ.trans (v1 t' ht').le), ?_, ?_⟩⟩
  · intro t ht y hy
    obtain ⟨r, hr, e⟩ := anti_onto ρc ρ1 hy.1 (hy.2.trans (u1 t ht).2.le)
    rw [← e, ρe r hr]; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · intro y hy hp
    have hA := (u1 0 m0).2
    have hB := v1 0 m0
    rcases le_total y (ρ 0) with h | h
    · obtain ⟨r, hr, e⟩ := anti_onto ρc ρ1 hy h
      have r0 : r = 0 := by
        by_contra k
        rw [← e, ρe r hr] at hp
        obtain ⟨w, hw, e'⟩ := hp
        exact lA r ⟨lt_of_le_of_ne hr.1 (Ne.symm k), hr.2⟩ (S.dinj e' ▸ hw)
      subst r0
      exact ⟨by rw [← e]; exact hA, by rw [← e]; exact ρσ.trans_lt hB⟩
    rcases le_total y (σ 0) with h' | h'
    · exact ⟨hA.trans_le h, h'.trans_lt hB⟩
    rcases le_total y (σ 1) with h2 | h2
    · obtain ⟨r, hr, e⟩ := mono_onto σc h' h2
      have r0 : r = 0 := by
        by_contra k
        rw [← e, σe r hr] at hp
        obtain ⟨w, hw, e'⟩ := hp
        exact lB r ⟨lt_of_le_of_ne hr.1 (Ne.symm k), hr.2⟩ (S.dinj e' ▸ hw)
      subst r0
      exact ⟨by rw [← e]; exact hA.trans_le ρσ, by rw [← e]; exact hB⟩
    · exact absurd (hCl y h2) (dj _ hp)

end

end IGBlueprint.Lib.N11_4Tga
