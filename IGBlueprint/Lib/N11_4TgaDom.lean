import IGBlueprint.Lib.N11_4TgaSid
import IGBlueprint.Lib.N11_4TgaFce
import IGBlueprint.Lib.N11_4SqoDom

/-! # Node 11.4, `TrimGateStmt`: a gate between the two strands lies in the region of the chord

`Gp`: what is used of the gate in the picture. `dom`: the gate starts at the strand of the flank beside the region (`near_in`). If it left the region, it would do so at the other
flank, and a line through the gate would join the two sides of the chord and part the tip from the goal, which are joined over `C`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Faces Face RefGate lft rgt)
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4Sqo (rl rl_long)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

theorem dl_cont {c : ℝ} (hc : 0 < c) : Continuous (dilation c) := N17_2Rev.continuous_dilation hc

/-- **The gate in the picture**, for the larger pair `N`, `C`. -/
structure Gp (X P : Set Sph) (c : ℝ) (N C : Set Sph) (A B : Curve) (s : Side) (q : ℂ → Sph) : Prop where
  cont : ContinuousOn q long
  inj : InjOn q long
  top : ∀ p ∈ N11_4Scw.inner, q p ∈ half ∧ q p ∉ X ∪ P
  off : ∀ p ∈ long, q p ∉ dilation c '' (N ∪ C)
  ra : ∃ α : ℝ → ℝ, StrictAntiOn α (Icc (-4) 4) ∧ MapsTo α (Icc (-4) 4) (Ioo 0 1) ∧ ∀ x ∈ Icc (-4 : ℝ) 4, q (rl (!ori s) x) = dilation c (A.run (α x))
  rb : ∃ β : ℝ → ℝ, StrictAntiOn β (Icc (-4) 4) ∧ MapsTo β (Icc (-4) 4) (Ioo 0 1) ∧ ∀ x ∈ Icc (-4 : ℝ) 4, q (rl (ori s) x) = dilation c (B.run (β x))

section
variable {d : ChordData} {X Y P : Set Sph} {c : ℝ} {N C : Set Sph} {A B : Curve} {s : Side}

theorem Seat.dinj (S : Seat d X Y P c N C A B s) : Function.Injective (dilation c) := fun p q h => by rw [← S.back p, h, S.back]

theorem gate_cut {N C : Set Sph} {o : Bool} {a b : Curve} {δ : ℝ} {g : ℂ → Sph} (h : N11_4Sqg.Good N C (lft o a b) (rgt o a b) δ g) {p : ℂ} (hp : p ∈ N11_4Scw.inner) :
    g p ∈ half ∧ g p ∉ N ∪ C ∧ g p ∉ a.trace ∪ b.trace := by
  have k := h.inside p hp.1 hp.2
  have e : N11_4Sqg.cutOf N C (lft o a b) (rgt o a b) = halfᶜ ∪ N ∪ C ∪ (a.trace ∪ b.trace) := by
    unfold N11_4Sqg.cutOf lft rgt
    cases o
    · simp only [Bool.false_eq_true, ite_false]; rw [union_assoc, union_comm b.trace]
    · simp only [ite_true]; rw [union_assoc]
  rw [e] at k
  exact ⟨by_contra fun h => k (Or.inl (Or.inl (Or.inl h))), fun h => k (Or.inl (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)), fun h => k (Or.inr h)⟩

theorem gp_of (S : Seat d X Y P c N C A B s) {δ : ℝ} {g : ℂ → Sph} (h : RefGate N C (lft (ori s) A B) (rgt (ori s) A B) δ g) :
    ∃ N' C', N ⊆ N' ∧ C ⊆ C' ∧ Gp X P c N' C' A B s (dilation c ∘ g) := by
  obtain ⟨N', C', -, hN, hC, G⟩ := h
  have U : N ∪ C ⊆ N' ∪ C' := union_subset_union hN hC
  obtain ⟨⟨s₀, s₁, a, α, a1, a2, a3⟩, t₀, t₁, b, β, b1, b2, b3⟩ := N11_4Sqo.rails_split G.rails
  have offg : ∀ p ∈ long, g p ∉ N' ∪ C' := fun p hp => by
    rcases N11_4Sqo.inner_or hp with h | h
    · exact (gate_cut G h).2.1
    · rcases N11_4Sqo.rl_cases (ori s) h with k | k
      · rw [k, a3 _ (abs_le.1 hp.1)]; exact a.off _ (a2 (abs_le.1 hp.1))
      · rw [k, b3 _ (abs_le.1 hp.1)]; exact b.off _ (b2 (abs_le.1 hp.1))
  refine ⟨N', C', hN, hC, ?_, fun x hx y hy e => G.inj hx hy (S.dinj e), fun p hp => ?_, ?_, ⟨α, a1, fun x hx => ?_, fun x hx => congrArg _ (a3 x hx)⟩,
    ⟨β, b1, fun x hx => ?_, fun x hx => congrArg _ (b3 x hx)⟩⟩
  · exact (dl_cont S.pos).comp_continuousOn G.cont
  · obtain ⟨h1, h2, h3⟩ := gate_cut G hp
    have h4 : dilation c (g p) ∈ half := (N16_1Fin.mob_dilation S.pos).half.mapsTo h1
    refine ⟨h4, fun k => ?_⟩
    obtain ⟨w, hw, e⟩ := S.cover ⟨h4, k⟩
    rw [S.dinj e] at hw
    rcases hw with (hw | hw) | hw
    exacts [h2 (U hw), h3 (Or.inl hw), h3 (Or.inr hw)]
  · rintro p hp ⟨w, hw, e⟩
    exact offg p hp (S.dinj e ▸ hw)
  · exact ⟨a.lo.trans_lt (a2 hx).1, (a2 hx).2.trans_le a.hi⟩
  · exact ⟨b.lo.trans_lt (b2 hx).1, (b2 hx).2.trans_le b.hi⟩

/-! ### The line of the chord -/

theorem Seat.img_cl (S : Seat d X Y P c N C A B s) {p : Sph} (hp : p ∈ closure half) : d.f p ∈ closure d.region :=
  ((S.good.2.1.2 _ hp).mono subset_closure).mem_closure hp S.good.2.1.1.2.2.1.mapsTo

theorem Seat.ends (S : Seat d X Y P c N C A B s) : d.f (pt 0) ∈ dilation c '' C ∧ d.f pole ∈ dilation c '' C := by
  obtain ⟨D, -, -, h, h0, h1⟩ := S.far
  exact ⟨h _ h0, h _ h1⟩

theorem Seat.region_open (S : Seat d X Y P c N C A B s) : IsOpen d.region := S.good.2.1.1.2.1.1

/-- A point of the line whose picture is not on the banks of the other side lies on this side. -/
theorem side_of (S : Seat d X Y P c N C A B s) {p : Sph} (hp : p ∈ closure half) (hR : d.f p ∉ d.region) (hC : d.f p ∉ dilation c '' C) {t : Side} {Z : Set Sph}
    (hZ : bank d.f t.opp ⊆ Z) (hn : d.f p ∉ Z) : ∃ r : ℝ, p = realPt r ∧ 0 < t.sign * r := by
  have h1 : p ∉ half := fun k => hR (S.good.2.1.1.2.2.1.mapsTo k)
  rcases N11_4Sqq.two_cases hp h1 with rfl | ⟨r, rfl⟩
  · exact absurd S.ends.2 hC
  refine ⟨r, rfl, ?_⟩
  have h0 : r ≠ 0 := by rintro rfl; rw [realPt_zero] at hC; exact hC S.ends.1
  rcases N11_4Sqo.real_side h0 t with k | k
  · exact k
  · exact absurd (hZ ⟨realPt r, ⟨r, k, rfl⟩, rfl⟩) hn

/-! ### The gate lies in the region -/

/-- Near the strand of the flank the gate lies in the region. -/
theorem near_rail (S : Seat d X Y P c N C A B s) (hY0 : pt 0 ∈ Y) (hY1 : pole ∈ Y) {N' C' : Set Sph} (hN : N ⊆ N') (hC : C ⊆ C') {q : ℂ → Sph}
    (G : Gp X P c N' C' A B s q) {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) : ∃ U ∈ 𝓝[long] (rl (ori s) t), ∀ z ∈ U, z ∈ N11_4Scw.inner → q z ∈ d.region := by
  obtain ⟨X', hX, hXs, e⟩ := S.chord
  obtain ⟨ρ, σ, -, -, -, ρe, -, -, -, σe, -, -⟩ := S.order
  obtain ⟨α, -, a2, a3⟩ := G.ra
  obtain ⟨β, -, b2, b3⟩ := G.rb
  have U : N ∪ C ⊆ N' ∪ C' := union_subset_union hN hC
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hb := b3 t ht
  have ha := a3 0 m0
  have mb : β t ∈ unitInterval := Ioo_subset_Icc_self (b2 ht)
  have ma : α 0 ∈ unitInterval := Ioo_subset_Icc_self (a2 m0)
  have offN : ∀ {p : ℂ} {v : Sph}, p ∈ long → q p = dilation c v → v ∉ N ∪ C := fun {p v} hp e k => G.off p hp (e ▸ ⟨v, U k, rfl⟩)
  have b4 := S.offB _ ⟨_, mb, rfl⟩ (offN (rl_long _ ht) hb)
  have a4 := S.offA _ ⟨_, ma, rfl⟩ (offN (rl_long _ m0) ha)
  rw [← hb] at b4
  rw [← ha] at a4
  have b5 : q (rl (ori s) t) ∈ X'.trace := by rw [← e, hb]; exact S.railB ⟨_, ⟨_, mb, rfl⟩, rfl⟩
  have cR : IsComp (half \ (X'.trace ∪ (Y ∪ P))) d.region := by rw [← e, ← union_assoc]; exact S.region
  obtain ⟨O, hO, hO'⟩ := near_in hX hXs (S.closedY.union S.closedP) cR b5 (fun k => b4 (Or.inl (k ▸ hY0))) (fun k => b4 (Or.inl (k ▸ hY1))) b4
    (by rw [hb, ← σe _ mb]; exact S.img_cl (realPt_mem _)) (E := q '' N11_4Scw.inner) (N11_4Sqo.im_conn G.cont)
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(G.top p hp).1, fun k => (G.top p hp).2 (Or.inl (e ▸ k))⟩) (N11_4Sqo.im_cl G.cont (rl_long (!ori s) m0))
    (by rw [ha, ← ρe _ ma]; exact S.img_cl (realPt_mem _)) (fun k => a4 (Or.inl (e ▸ k)))
  exact ⟨_, G.cont _ (rl_long _ ht) hO, fun z hz hz' => hO' ⟨⟨z, hz', rfl⟩, hz⟩⟩

/-- The rectangle between two heights. -/
def lam (y₀ y₁ : ℝ) (z : ℂ) : ℂ := ⟨z.re, y₀ + (y₁ - y₀) * z.im⟩

theorem lam_cont (y₀ y₁ : ℝ) : Continuous (lam y₀ y₁) := by
  have h : lam y₀ y₁ = fun z => ((z.re : ℝ) : ℂ) + (((y₀ + (y₁ - y₀) * z.im : ℝ)) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [lam]
  rw [h]; fun_prop

theorem lam_mem {y₀ y₁ : ℝ} (h0 : 0 ≤ y₀) (h : y₀ < y₁) (h1 : y₁ ≤ 1) : MapsTo (lam y₀ y₁) long long := fun z hz => by
  have := hz.2.1; have := hz.2.2
  refine ⟨hz.1, ?_, ?_⟩ <;> simp only [lam] <;> nlinarith

/-- **A chord of the rectangle**: no gate off `C` joins the two sides of the line. -/
theorem no_join (S : Seat d X Y P c N C A B s) {q : ℂ → Sph} (qc : ContinuousOn q long) (hq : ∀ p ∈ long, q p ∉ dilation c '' C) {y₀ y₁ : ℝ} (h0 : 0 ≤ y₀) (h : y₀ < y₁)
    (h1 : y₁ ≤ 1) (hR : ∀ z ∈ long, z.im ∈ Ioo y₀ y₁ → q z ∈ d.region) {x : ℝ} (hx : x ∈ Icc (-4 : ℝ) 4) {t : Side}
    (e0 : q ⟨x, y₀⟩ ∉ d.region ∧ ∃ Z, bank d.f t.opp ⊆ Z ∧ q ⟨x, y₀⟩ ∉ Z) (e1 : q ⟨x, y₁⟩ ∉ d.region ∧ ∃ Z, bank d.f t ⊆ Z ∧ q ⟨x, y₁⟩ ∉ Z) : False := by
  have lm := lam_mem h0 h h1
  obtain ⟨G, Gc, -, Gl, Ge⟩ := N11_4Sqa.exists_lift_long S.good.2.1 S.good.2.2 (q := q ∘ lam y₀ y₁) (qc.comp (lam_cont _ _).continuousOn lm) fun z hz => by
    have hz' : z ∈ long := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have := hz.2.1; have := hz.2.2
    refine hR _ (lm hz') ⟨?_, ?_⟩ <;> simp only [lam] <;> nlinarith
  have Ge : ∀ z ∈ long, d.f (G z) = q (lam y₀ y₁ z) := Ge
  have m : ∀ y ∈ Icc (0 : ℝ) 1, (⟨x, y⟩ : ℂ) ∈ long := fun y hy => ⟨abs_le.2 hx, hy⟩
  have m0 := m 0 ⟨le_rfl, zero_le_one⟩
  have m1 := m 1 ⟨zero_le_one, le_rfl⟩
  have E0 : d.f (G ⟨x, 0⟩) = q ⟨x, y₀⟩ := by rw [Ge _ m0]; congr 1; simp [lam]
  have E1 : d.f (G ⟨x, 1⟩) = q ⟨x, y₁⟩ := by rw [Ge _ m1]; congr 1; simp [lam]
  have offC : ∀ z ∈ long, d.f (G z) ∉ dilation c '' C := fun z hz => by rw [Ge z hz]; exact hq _ (lm hz)
  obtain ⟨Z, hZ, nZ⟩ := e0.2
  obtain ⟨Z', hZ', nZ'⟩ := e1.2
  obtain ⟨r, hr, sr⟩ := side_of S (Gl m0) (by rw [E0]; exact e0.1) (offC _ m0) hZ (by rw [E0]; exact nZ)
  obtain ⟨r', hr', sr'⟩ := side_of S (Gl m1) (by rw [E1]; exact e1.1) (offC _ m1) (t := t.opp) (by cases t <;> exact hZ') (by rw [E1]; exact nZ')
  have kc : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := by funext y; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have jc : ContinuousOn (fun y : ℝ => G ⟨x, y⟩) (Icc 0 1) := Gc.comp kc.continuousOn m
  set J := (fun y : ℝ => G ⟨x, y⟩) '' Icc 0 1 with hJ
  have Jcl : IsClosed J := (isCompact_Icc.image_of_continuousOn jc).isClosed
  have Jc : IsPreconnected J := isPreconnected_Icc.image _ jc
  have Jh : J ⊆ closure half := by rintro _ ⟨y, hy, rfl⟩; exact Gl (m y hy)
  obtain ⟨D, Dc, Dh, DC, D0, Dp⟩ := S.far
  have hd : Disjoint D J := disjoint_left.2 (by rintro _ hp ⟨y, hy, rfl⟩; exact offC _ (m y hy) (DC _ hp))
  have j0 : realPt r ∈ J := ⟨0, ⟨le_rfl, zero_le_one⟩, hr⟩
  have j1 : realPt r' ∈ J := ⟨1, ⟨zero_le_one, le_rfl⟩, hr'⟩
  rw [← realPt_zero] at D0
  cases t <;> simp only [Side.sign, Side.opp] at sr sr'
  · exact N11_4Sqo.unlink Jcl Jc Jh Dc Dh hd (by linarith) (by linarith) j0 j1 D0 Dp
  · exact N11_4Sqo.unlink Jcl Jc Jh Dc Dh hd (by linarith) (by linarith) j1 j0 D0 Dp

/-- The distance from the rail of the flank. -/
def ht (o : Bool) (z : ℂ) : ℝ := if o then 1 - z.im else z.im

theorem ht_cont (o : Bool) : Continuous (ht o) := by
  cases o
  · exact Complex.continuous_im
  · exact continuous_const.sub Complex.continuous_im

/-- **The gate lies in the region.** -/
theorem dom (S : Seat d X Y P c N C A B s) (hY0 : pt 0 ∈ Y) (hY1 : pole ∈ Y) {N' C' : Set Sph} (hN : N ⊆ N') (hC : C ⊆ C') {q : ℂ → Sph}
    (G : Gp X P c N' C' A B s q) : ∀ p ∈ N11_4Scw.inner, q p ∈ d.region := by
  by_contra hn
  push Not at hn
  obtain ⟨z₀, hz₀, hz₀'⟩ := hn
  set F : Set ℂ := {z | z ∈ N11_4Scw.inner ∧ q z ∉ d.region} with hF
  have cl_long : closure F ⊆ long := closure_minimal (fun z hz => hz.1.1) N11_4Sqa.long_compact.isClosed
  obtain ⟨w, hw, hmin⟩ := (N11_4Sqa.long_compact.of_isClosed_subset isClosed_closure cl_long).exists_isMinOn ⟨z₀, subset_closure ⟨hz₀, hz₀'⟩⟩ (ht_cont (ori s)).continuousOn
  have hmin : ∀ z ∈ closure F, ht (ori s) w ≤ ht (ori s) z := fun z hz => hmin hz
  have wl := cl_long hw
  have qC : ∀ p ∈ long, q p ∉ dilation c '' C := fun p hp ⟨v, hv, e⟩ => G.off p hp ⟨v, Or.inr (hC hv), e⟩
  -- `w` is not in the region
  have wR : q w ∉ d.region := fun k => by
    have n1 : q ⁻¹' d.region ∈ 𝓝[long] w := G.cont w wl (S.region_open.mem_nhds k)
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
    obtain ⟨z, h1, h2⟩ := mem_closure_iff_nhds.1 hw O hO
    exact h2.2 (hO' ⟨h1, h2.1.1⟩)
  -- `w` is not on the rail of the flank
  have w0 : ht (ori s) w ≠ 0 := fun k => by
    have e : w = rl (ori s) w.re := N11_4Sqo.on_rail (by
      cases ho : ori s <;> rw [ho] at k <;> simp only [ht] at k
      · simpa using k
      · have : 1 - w.im = 0 := by simpa using k
        simp; linarith)
    obtain ⟨U, hU, hU'⟩ := near_rail S hY0 hY1 hN hC G (abs_le.1 wl.1)
    rw [← e] at hU
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨z, h1, h2⟩ := mem_closure_iff_nhds.1 hw O hO
    exact h2.2 (hU' z (hO' ⟨h1, h2.1.1⟩) h2.1)
  have w1 : ht (ori s) w ≤ ht (ori s) z₀ := hmin _ (subset_closure ⟨hz₀, hz₀'⟩)
  have below : ∀ z ∈ N11_4Scw.inner, ht (ori s) z < ht (ori s) w → q z ∈ d.region := fun z hz h => by
    by_contra k
    exact absurd (hmin z (subset_closure ⟨hz, k⟩)) (not_le.2 h)
  have wi : w ∈ N11_4Scw.inner := by
    refine ⟨wl, ?_⟩
    have a1 := wl.2; have a2 := hz₀.2
    cases ho : ori s <;> rw [ho] at w0 w1 <;> simp only [ht, Bool.false_eq_true, ite_false, ite_true] at w0 w1
    · exact ⟨lt_of_le_of_ne a1.1 (Ne.symm w0), w1.trans_lt a2.2⟩
    · exact ⟨by linarith [a2.1], lt_of_le_of_ne a1.2 fun k => w0 (by linarith)⟩
  obtain ⟨hh, hXP⟩ := G.top w wi
  -- `w` comes to the region
  have wcl : q w ∈ closure d.region := by
    have e : w = ⟨w.re, w.im⟩ := rfl
    have kc : Continuous fun y : ℝ => (⟨w.re, y⟩ : ℂ) := by
      have : (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) = fun y : ℝ => (w.re : ℂ) + y * Complex.I := by funext y; apply Complex.ext <;> simp
      rw [this]; fun_prop
    have key : ∀ u v : ℝ, u < v → w.im ∈ Icc u v → (∀ y ∈ Ioo u v, y ∈ Ioo (0 : ℝ) 1 ∧ q ⟨w.re, y⟩ ∈ d.region) → q w ∈ closure d.region := fun u v huv hm hy => by
      have h1 : w.im ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hm
      have h2 : ContinuousWithinAt (fun y : ℝ => q ⟨w.re, y⟩) (Ioo u v) w.im :=
        ContinuousWithinAt.comp (t := long) (f := fun y : ℝ => (⟨w.re, y⟩ : ℂ)) (G.cont w wl) kc.continuousWithinAt
          fun y h => (show (⟨w.re, y⟩ : ℂ) ∈ long from ⟨wl.1, Ioo_subset_Icc_self (hy y h).1⟩)
      exact h2.mem_closure h1 fun y h => (hy y h).2
    cases ho : ori s <;> rw [ho] at below <;> simp only [ht, Bool.false_eq_true, ite_false, ite_true] at below
    · refine key 0 w.im wi.2.1 ⟨wi.2.1.le, le_rfl⟩ fun y hy => ⟨⟨hy.1, hy.2.trans wi.2.2⟩, below _ ⟨⟨wl.1, hy.1.le, (hy.2.trans wi.2.2).le⟩, hy.1, hy.2.trans wi.2.2⟩ hy.2⟩
    · refine key w.im 1 wi.2.2 ⟨le_rfl, wi.2.2.le⟩ fun y hy => ⟨⟨wi.2.1.trans hy.1, hy.2⟩,
        below _ ⟨⟨wl.1, (wi.2.1.trans hy.1).le, hy.2.le⟩, wi.2.1.trans hy.1, hy.2⟩ (by show 1 - y < 1 - w.im; linarith [hy.1])⟩
  have wY : q w ∈ Y := by
    by_contra k
    have cR := S.region
    obtain ⟨z, -, e⟩ := cR
    have hcut : IsClosed (X ∪ Y ∪ P) := by
      obtain ⟨X', -, -, e⟩ := S.chord
      rw [e]; exact ((tr_cl _).union S.closedY).union S.closedP
    rw [e] at wcl
    have n1 := N11_4Tff.comp_nhds hcut wcl (fun h => h.elim (fun h => h.elim (fun h => hXP (Or.inl h)) k) fun h => hXP (Or.inr h))
    rw [← e] at n1
    exact wR (mem_of_mem_nhdsWithin hh n1)
  obtain ⟨β, -, b2, b3⟩ := G.rb
  have hx : w.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 wl.1
  have mb : β w.re ∈ unitInterval := Ioo_subset_Icc_self (b2 hx)
  have b4 := S.offB _ ⟨_, mb, rfl⟩ (fun k => G.off _ (rl_long (ori s) hx) (by rw [b3 _ hx]; exact ⟨_, union_subset_union hN hC k, rfl⟩))
  rw [← b3 _ hx] at b4
  have b5 : q (rl (ori s) w.re) ∉ d.region := by rw [b3 _ hx]; exact S.off_reg (Or.inl (Or.inl (S.railB ⟨_, ⟨_, mb, rfl⟩, rfl⟩)))
  have ew : q ⟨w.re, w.im⟩ = q w := rfl
  cases ho : ori s <;> rw [ho] at below b4 b5 <;> simp only [ht, Bool.false_eq_true, ite_false, ite_true] at below
  · exact no_join S G.cont qC le_rfl wi.2.1 wi.2.2.le (fun z hz h => below z ⟨hz, h.1, h.2.trans wi.2.2⟩ h.2) hx (t := s) ⟨b5, _, S.opp, b4⟩ ⟨wR, _, S.own, hXP⟩
  · exact no_join S G.cont qC wi.2.1.le wi.2.2 le_rfl (fun z hz h => below z ⟨hz, wi.2.1.trans h.1, h.2⟩ (by linarith [h.1])) hx (t := s.opp)
      ⟨wR, _, by cases s <;> exact S.own, hXP⟩ ⟨b5, _, S.opp, b4⟩

end

end IGBlueprint.Lib.N11_4Tga
