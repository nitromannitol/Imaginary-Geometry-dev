import IGBlueprint.Lib.N10_7FinWts
import IGBlueprint.Lib.N10_7FinInP

/-!
# Node 10.7: a ladder of levels along the bank

`Lad`: points `y 0, y 1, …` of the bank such that the bank is high before `y j` and low after it, at levels
that decrease by fixed factors. `gate_next`: a cursor launched before `y j` has an admissible scale, when
the part already drawn is high.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf step_past piece_facts OnPiece Rim rim_cases rim_real)

/-- The level number `a`. -/
def lev (ρ L a : ℝ) : ℝ := Real.exp (-(a * L)) * ρ

theorem lev_pos {ρ : ℝ} (hρ : 0 < ρ) (L a : ℝ) : 0 < lev ρ L a := mul_pos (Real.exp_pos _) hρ

theorem lev_mono {ρ L a b : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (h : a ≤ b) : lev ρ L b ≤ lev ρ L a :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hL))) hρ

theorem lev_add (ρ L a b : ℝ) : Real.exp (-(b * L)) * lev ρ L a = lev ρ L (a + b) := by
  unfold lev
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem lev_sub {ρ L a b : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (h : a ≤ b) {q : Sph} (hq : q ∉ lowC (lev ρ L a)) :
    q ∉ lowC (lev ρ L b) := fun h' => hq (lowC_mono (lev_mono hρ hL h) h')

/-- The bank is high before `y j` and low after it. -/
structure Lad (s : Side) (Φ : SphereMap) (ρ L : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop where
  nn : ∀ j ≤ N, 0 ≤ y j
  hi : ∀ j ≤ N, ∀ x, 0 ≤ x → x ≤ y j → Φ (realPt (s.sign * x)) ∉ lowC (lev ρ L (8 * j + 4))
  lo : ∀ j ≤ N, ∀ x, y j ≤ x → Φ (realPt (s.sign * x)) ∈ lowC (lev ρ L (8 * j))

variable {s : Side} {Φ f : SphereMap} {ρ L : ℝ} {N : ℕ} {y : ℕ → ℝ} {P : Curve}

theorem Lad.lt (h : Lad s Φ ρ L N y) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {j : ℕ} (hj : j + 1 ≤ N) :
    y j < y (j + 1) := by
  by_contra hc
  have h1 := h.hi j (by omega) _ (h.nn _ hj) (not_lt.1 hc)
  refine h1 (lowC_mono (lev_mono hρ hL ?_) (h.lo (j + 1) hj _ le_rfl))
  push_cast; linarith

theorem Lad.mono (h : Lad s Φ ρ L N y) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    y i ≤ y j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.lt hρ hL hj).le

/-- The chart of a walk maps the bank onto the bank beyond its tip. -/
theorem order_onto (h : Trav s f P) : ∃ g : ℝ → ℝ, (∀ x, 0 ≤ x → f (realPt (s.sign * x)) =
    realPt (s.sign * g x)) ∧ StrictMonoOn g (Ici 0) ∧ 0 ≤ g 0 ∧
    ∀ z, g 0 ≤ z → ∃ x, 0 ≤ x ∧ g x = z := by
  obtain ⟨g, g1, g2, g3⟩ := Trav.order h
  refine ⟨g, g1, g2, g3, fun z hz => ?_⟩
  have hc : ContinuousOn g (Ici 0) := by
    have h1 : ContinuousOn (fun x : ℝ => s.sign * (value (f (realPt (s.sign * x)))).re) (Ici 0) := by
      intro x hx
      have h0 : Continuous fun x : ℝ => realPt (s.sign * x) :=
        ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)
      have h2 : ContinuousWithinAt (fun x : ℝ => f (realPt (s.sign * x))) (Ici 0) x :=
        ContinuousWithinAt.comp (g := f) (f := fun x : ℝ => realPt (s.sign * x))
          (h.emb.cont _ (realPt_mem _)) h0.continuousWithinAt fun z _ => realPt_mem _
      have h3 : ContinuousAt value (f (realPt (s.sign * x))) := by
        rw [g1 x hx]; exact N1_1.continuousAt_value _
      have h4 : ContinuousWithinAt (fun x : ℝ => value (f (realPt (s.sign * x)))) (Ici 0) x :=
        ContinuousAt.comp_continuousWithinAt (g := value) (f := fun x : ℝ => f (realPt (s.sign * x))) h3 h2
      exact continuousWithinAt_const.mul
        (ContinuousAt.comp_continuousWithinAt (g := Complex.re)
          (f := fun x : ℝ => value (f (realPt (s.sign * x)))) Complex.continuous_re.continuousAt h4)
    refine h1.congr fun x hx => ?_
    show g x = s.sign * (value (f (realPt (s.sign * x)))).re
    rw [g1 x hx]
    exact (sgn s _).symm
  have hlim : Tendsto (fun z : ℝ => f (realPt (s.sign * z))) atTop (𝓝 pole) := by
    have h1 := h.emb.cont pole (N9_3Fin.rim_sub s (Or.inr (Or.inl rfl)))
    rw [ContinuousWithinAt, h.emb.inf] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨far_pole s, Eventually.of_forall fun z => realPt_mem _⟩)
  obtain ⟨b, hb, hb0⟩ := ((hlim.eventually ((isClosed_lowC |z|).isOpen_compl.mem_nhds
    (pole_lowC _))).and (eventually_ge_atTop 0)).exists
  have hzb : z ≤ g b := by
    rw [g1 b hb0] at hb
    have h2 : ¬ ‖((s.sign * g b : ℝ) : ℂ)‖ ≤ |z| := fun h => hb (mem_lowC.2 h)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, not_le, abs_of_nonneg
      (g3.trans (g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hb0) hb0))] at h2
    exact (le_abs_self z).trans h2.le
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc hb0 (hc.mono Icc_subset_Ici_self) ⟨hz, hzb⟩
  exact ⟨x, hx.1, e⟩

/-- The points of the other side before a point of the past are in the past. -/
theorem rear_past (h : Trav s f P) {m x : ℝ} (hm : f (realPt (s.opp.sign * m)) ∈ P.trace)
    (hx : 0 ≤ x) (hxm : x ≤ m) : f (realPt (s.opp.sign * x)) ∈ P.trace := by
  let e : ↥(closure half : Set Sph) → Sph := fun p => f p
  have hce : Continuous e := continuousOn_iff_continuous_domRestrict.1 h.emb.cont
  have hie : Function.Injective e := fun p q hpq => Subtype.ext (h.emb.inj p.2 q.2 hpq)
  have hcl : Topology.IsClosedEmbedding e := by
    have : CompactSpace ↥(closure half : Set Sph) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    exact hce.isClosedEmbedding hie
  have hrange : P.trace ⊆ range e := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ : q ∈ f '' shut s := by rw [h.left]; exact Or.inr hq
    exact ⟨⟨p, shut_sub s hp⟩, hpq⟩
  have hcon : IsPreconnected P.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run P).continuousOn
  have h1 : IsPreconnected (e ⁻¹' P.trace) := hcl.toIsInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hrange])
  have h2 : IsPreconnected ((fun p : ↥(closure half : Set Sph) => (p : Sph)) '' (e ⁻¹' P.trace)) :=
    h1.image _ continuous_subtype_val.continuousOn
  have hsub : ∀ p ∈ (fun p : ↥(closure half : Set Sph) => (p : Sph)) '' (e ⁻¹' P.trace),
      p ∈ shut s ∧ f p ∈ P.trace := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, hp⟩
    obtain ⟨p', hp', hpq⟩ : f p ∈ f '' shut s := by rw [h.left]; exact Or.inr hp
    have h5 := h.emb.inj (shut_sub s hp') p.2 hpq
    show (p : Sph) ∈ shut s
    rwa [← h5]
  have h3 : IsPreconnected ((fun p : Sph => s.opp.sign * (value p).re) ''
      ((fun p : ↥(closure half : Set Sph) => (p : Sph)) '' (e ⁻¹' P.trace))) := by
    refine h2.image _ fun p hp => ?_
    obtain ⟨z, -, rfl⟩ := (hsub p hp).1
    exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (N1_1.continuousAt_value _))).continuousWithinAt
  have mem : ∀ z : ℝ, f (realPt (s.opp.sign * z)) ∈ P.trace → z ∈ (fun p : Sph =>
      s.opp.sign * (value p).re) '' ((fun p : ↥(closure half : Set Sph) => (p : Sph)) ''
        (e ⁻¹' P.trace)) := fun z hz =>
    ⟨realPt (s.opp.sign * z), ⟨⟨_, realPt_mem _⟩, hz, rfl⟩, sgn s.opp z⟩
  have h4 := h3.ordConnected.out (mem 0 (by
    rw [mul_zero, realPt_zero, ← h.tip]; exact finish_mem P)) (mem m hm) ⟨hx, hxm⟩
  obtain ⟨p, hp, hpx⟩ := h4
  obtain ⟨h5, h6⟩ := hsub p hp
  obtain ⟨z, -, rfl⟩ := h5
  have h7 : s.opp.sign * z = x := hpx
  rwa [← h7, sgn]

theorem Cht.comp_emb (hΦ : Cht Φ) (h : Trav s f P) : Cht (Φ ∘ f) := N9_3Fin.Cht.comp hΦ h.emb.cht

/-- The ladder read in the chart of a cursor. -/
theorem Lad.pull {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p)
    (hy : Lad p.side Φ ρ L N y) {n : ℕ} {t : ℝ} (h0 : (p.cursor n).done = false) (hp : Pos p n t)
    {j : ℕ} (hj : j ≤ N) (ht : t ≤ y j) : ∃ β : ℝ, 0 ≤ β ∧ (t < y j → 0 < β) ∧
      (∀ x, 0 ≤ x → x ≤ β → (Φ ∘ (p.cursor n).chart) (realPt (p.side.sign * x)) ∉
        lowC (lev ρ L (8 * j + 4))) ∧
      (∀ x, β ≤ x → (Φ ∘ (p.cursor n).chart) (realPt (p.side.sign * x)) ∈ lowC (lev ρ L (8 * j))) ∧
      ∀ x z, 0 ≤ x → z ≤ y j → (p.cursor n).chart (realPt (p.side.sign * x)) = realPt (p.side.sign * z) →
        x ≤ β := by
  obtain ⟨g, g1, g2, g3, g4⟩ := order_onto (st_all hk hu hR n h0).1.trav
  have e0 : t = g 0 := by
    have h1 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, hp.tip] at h1
    exact mul_left_cancel₀ (sign_ne _) (realPt_inj h1)
  obtain ⟨β, hβ, e⟩ := g4 (y j) (e0 ▸ ht)
  refine ⟨β, hβ, fun h => ?_, fun x hx hxβ => ?_, fun x hx => ?_, fun x z hx hz he => ?_⟩
  · rcases hβ.eq_or_lt with h1 | h1
    · rw [← h1, ← e0] at e; exact absurd e h.ne
    · exact h1
  · show Φ ((p.cursor n).chart _) ∉ _
    rw [g1 x hx]
    exact hy.hi j hj _ (g3.trans (g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx))
      (e ▸ g2.monotoneOn (mem_Ici.2 hx) (mem_Ici.2 hβ) hxβ)
  · show Φ ((p.cursor n).chart _) ∈ _
    rw [g1 x (hβ.trans hx)]
    exact hy.lo j hj _ (e ▸ g2.monotoneOn (mem_Ici.2 hβ) (mem_Ici.2 (hβ.trans hx)) hx)
  · rw [g1 x hx] at he
    have h1 := mul_left_cancel₀ (sign_ne _) (realPt_inj he)
    by_contra hc
    have h2 := g2 (mem_Ici.2 hβ) (mem_Ici.2 hx) (not_le.1 hc)
    rw [e, h1] at h2
    exact absurd hz (not_le.2 h2)

/-- **An admissible scale.** -/
theorem gate_next {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hΦ : Cht Φ)
    (hρ : 0 < ρ) (hL : Real.pi * eA < L) (hy : Lad p.side Φ ρ L N y) {n : ℕ} {t : ℝ}
    (h0 : (p.cursor n).done = false) (hp : Pos p n t) {j : ℕ} (hj : j + 3 ≤ N) (ht : t ≤ y j)
    (hm : ∀ i ∈ p.data.steps, i.1 ≤ y j)
    (hpast : ∀ q ∈ (p.cursor n).past.trace, Φ q ∉ lowC (lev ρ L (8 * j + 4))) {R : ℝ} (hR0 : 0 < R)
    (hRL : 2 * Real.exp 2 * R ≤ Real.exp (Real.pi * L / eA - 2)) :
    ∃ i, Gate p.side R (lev ρ L (8 * j + 28)) (Φ ∘ (p.cursor n).chart) (p.cursor n).w (bs i) := by
  have hL0 : 0 < L := lt_trans (mul_pos Real.pi_pos eA_pos) hL
  have hT := (st_all hk hu hR n h0).1.trav
  have hord := (st_all hk hu hR n h0).1.ord
  have hc := Cht.comp_emb hΦ hT
  have hlt : t < y (j + 2) := lt_of_le_of_lt (ht.trans (hy.mono hρ.le hL0.le (Nat.le_succ j) (by omega)))
    (hy.lt hρ.le hL0.le (j := j + 1) (by omega))
  obtain ⟨β, hβ0, hβ, b1, b2, b3⟩ := hy.pull hk hu hR h0 hp (j := j + 2) (by omega) hlt.le
  obtain ⟨γ, hγ0, -, c1, c2, c3⟩ := hy.pull hk hu hR h0 hp (j := j + 3) (by omega)
    (hlt.le.trans (hy.lt hρ.le hL0.le (by omega)).le)
  have hβ' := hβ hlt
  have hβγ : β ≤ γ := by
    by_contra h
    refine b1 γ hγ0 (not_le.1 h).le (lowC_mono (lev_mono hρ.le hL0.le ?_) (c2 γ le_rfl))
    push_cast; linarith
  have hγ' := hβ'.trans_le hβγ
  -- the ratio of the two positions
  have hrat : 2 * Real.exp 2 * R * β ≤ γ := by
    have h1 := ratio_up hc (s := p.side) (a := Real.log β - 1) (b := Real.log γ)
      (lev_pos hρ L (8 * (j + 2 : ℕ) + 4)) hL (by linarith [Real.log_le_log hβ' hβγ])
      (fun x hx => b1 _ (Real.exp_pos x).le (by
        rw [← Real.exp_log hβ']; exact Real.exp_le_exp.2 (by linarith [hx.2])))
      (fun x hx => by
        rw [lev_add]
        have := c2 (Real.exp x) (by
          rw [← Real.exp_log hγ']; exact Real.exp_le_exp.2 hx.1.le)
        rwa [show (8 * ((j + 2 : ℕ) : ℝ) + 4 + 4) = 8 * ((j + 3 : ℕ) : ℝ) by push_cast; ring])
    have h2 : Real.pi * L / eA - 2 ≤ Real.log γ - Real.log β := by
      rw [div_sub' eA_pos.ne', div_le_iff₀ eA_pos]
      linarith
    calc 2 * Real.exp 2 * R * β ≤ Real.exp (Real.pi * L / eA - 2) * β := by gcongr
      _ ≤ Real.exp (Real.log γ - Real.log β) * β := by gcongr
      _ = γ := by
          rw [Real.exp_sub, Real.exp_log hγ', Real.exp_log hβ', div_mul_cancel₀ _ hβ'.ne']
  obtain ⟨i, hi1, hi2⟩ := exists_bs (x := Real.exp 1 * β) (by positivity)
  refine ⟨i, fun σ m hmσ => le_trans ?_ hi1, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := hmσ
    have hsg : 0 ≤ σ.sign * m := signs hord σ (m, q) hq
    have habs : |m| = σ.sign * m := by
      rw [← abs_of_nonneg hsg, abs_sgn]
    rw [habs]
    rcases side_cases σ p.side with e | e <;> subst e
    · refine le_trans ?_ (le_mul_of_one_le_left hβ0 (Real.one_le_exp zero_le_one))
      rcases hsg.eq_or_lt with h1 | h1
      · rw [← h1]; exact hβ0
      · obtain ⟨i', hi', -, he⟩ := hp.fwd m ⟨q, hq⟩ h1
        refine b3 _ i'.1 hsg ((hm i' hi').trans (hy.mono hρ.le hL0.le (by omega) (by omega))) ?_
        rw [sgn]; exact he
    · by_contra hcon
      have h1 := hp.rear m ⟨q, hq⟩
      obtain ⟨τ, hτ, h2⟩ := slice_low hc (s := p.side) (a := Real.log β) (r := lev ρ L (8 * j + 4))
        (lev_pos hρ _ _) hL (fun x hx => by
          rw [show -(2 * L) = -((2 : ℝ) * L) by ring, lev_add]
          refine lowC_mono (lev_mono hρ.le hL0.le ?_) (b2 (Real.exp x) (by
            rw [← Real.exp_log hβ']; exact Real.exp_le_exp.2 hx.1.le))
          push_cast; linarith)
      have h3 : realPt (p.side.opp.sign * Real.exp τ) ∈ arcAt τ := by
        refine ⟨realPt_mem _, ?_, OnePoint.coe_ne_infty _, ?_⟩
        · intro h
          rw [← realPt_zero] at h
          exact mul_ne_zero (sign_ne _) (Real.exp_pos τ).ne' (realPt_inj h)
        · rw [level_realPt, abs_sgn, abs_of_pos (Real.exp_pos τ), Real.log_exp]
      refine hpast _ ?_ (h2 _ h3)
      refine rear_past hT (m := p.side.opp.sign * m) (by rwa [sgn]) (Real.exp_pos τ).le ?_
      refine le_trans ?_ (not_le.1 hcon).le
      rw [← Real.exp_log hβ', ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hτ.2])
  · have h1 : x ≤ γ := by
      refine hx.2.trans (le_trans ?_ hrat)
      calc Real.exp 1 * R * bs i ≤ Real.exp 1 * R * (2 * (Real.exp 1 * β)) := by gcongr
        _ = 2 * Real.exp 2 * R * β := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
    have h2 := c1 x hx.1 h1
    rwa [show 8 * ((j + 3 : ℕ) : ℝ) + 4 = 8 * j + 28 by push_cast; ring] at h2

end IGBlueprint.Lib.N10_7Fin
