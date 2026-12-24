import IGBlueprint.Lib.N77_3FinTbs

/-!
# Node 77.3: countably many tubes

`tub l l'`: the composition of finitely many lenses with rational data, on the two sides of the line. `tube_exists`: for a
compact set `K` in the closed half-plane and a compact set `J` of real points, away from `K` and `0`, one of these
countably many embeddings misses `J` and contains `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_not_half)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_4Fin (rl fl sw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Finitely many lenses on the right. -/
def tubR (t : SphereMap × Set ℝ) : List (ℚ × ℚ × ℚ) → SphereMap × Set ℝ
  | [] => t
  | δ :: l => lst (tubR t l) δ

/-- The reflection. -/
def rft (t : SphereMap × Set ℝ) : SphereMap × Set ℝ := (fl .right ∘ t.1 ∘ fl .right, ng t.2)

/-- Finitely many lenses on both sides. -/
def tub (l l' : List (ℚ × ℚ × ℚ)) : SphereMap × Set ℝ := tubR (rft (tubR (id, ∅) l)) l'

theorem cont_real : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem tk_right {ι : Type} (β : ι → SphereMap × Set ℝ) {J₀ : Set ℝ} {K : Set Sph} (hK : IsCompact K) {d δ : ℝ}
    (hδ : 0 < δ) (B : ∀ c, 0 ≤ c → ∃ i, TK (β i) J₀ K c d) (n : ℕ) : ∀ (J : Set ℝ) (c : ℝ), IsClosed J →
      (∀ x, x ∈ J ∧ x < 0 ↔ x ∈ J₀) → (∀ x ∈ J, x ≤ n * δ) → (∀ x ∈ J, ∀ y, y = 0 ∨ realPt y ∈ K → δ ≤ |x - y|) → 0 ≤ c →
      (∀ x ∈ J, x < c) → ∃ i l, TK (tubR (β i) l) J K c d := by
  have none : ∀ (J : Set ℝ) (c : ℝ), (∀ x, x ∈ J ∧ x < 0 ↔ x ∈ J₀) → (∀ x ∈ J, ∀ y, y = 0 ∨ realPt y ∈ K → δ ≤ |x - y|) →
      0 ≤ c → (∀ x ∈ J, x ≤ 0) → ∃ i l, TK (tubR (β i) l) J K c d := by
    intro J c h1 h2 h3 h4
    have e : J = J₀ := by
      ext x
      rw [← h1]
      refine ⟨fun h => ⟨h, lt_of_le_of_ne (h4 x h) fun e => ?_⟩, fun h => h.1⟩
      have := h2 x h 0 (.inl rfl)
      rw [e, sub_zero, abs_zero] at this
      linarith
    obtain ⟨i, hi⟩ := B c h3
    exact ⟨i, [], by rw [e]; exact hi⟩
  induction n with
  | zero =>
    intro J c _ h1 h2 h3 h4 _
    exact none J c h1 h3 h4 fun x hx => by simpa using h2 x hx
  | succ n ih =>
    intro J c hJ h1 h2 h3 h4 h5
    by_cases hpos : ∃ x ∈ J, 0 < x
    swap
    · push Not at hpos
      exact none J c h1 h3 h4 hpos
    obtain ⟨x₀, hx₀, hx₀'⟩ := hpos
    -- the largest point
    have c1 : IsCompact (J ∩ Ici 0) := by
      refine isCompact_Icc.of_isClosed_subset (hJ.inter isClosed_Ici) (s := Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) ?_
      exact fun x hx => ⟨hx.2, h2 x hx.1⟩
    obtain ⟨m, hm, hmax⟩ := c1.exists_isGreatest ⟨x₀, hx₀, hx₀'.le⟩
    have hmpos : 0 < m := hx₀'.trans_le (hmax ⟨hx₀, hx₀'.le⟩)
    -- the last point of the compact set before it
    have c2 : IsCompact ({y : ℝ | y = 0 ∨ realPt y ∈ K} ∩ Icc 0 m) :=
      isCompact_Icc.inter_left (isClosed_singleton.union (hK.isClosed.preimage cont_real))
    obtain ⟨ℓ, hℓ, hℓm⟩ := c2.exists_isGreatest ⟨0, .inl rfl, le_rfl, hmpos.le⟩
    have g1 := h3 m hm.1 ℓ hℓ.1
    have g2 : ℓ ≤ m - δ := by rw [abs_of_nonneg (by linarith [hℓ.2.2])] at g1; linarith
    -- the first point after it
    have c3 : IsCompact (J ∩ Icc ℓ m) := isCompact_Icc.inter_left hJ
    obtain ⟨a', ha', hamin⟩ := c3.exists_isLeast ⟨m, hm.1, hℓ.2.2, le_rfl⟩
    have g3 := h3 a' ha'.1 ℓ hℓ.1
    have g4 : ℓ + δ ≤ a' := by rw [abs_of_nonneg (by linarith [ha'.2.1])] at g3; linarith
    have g5 : ∀ x ∈ J ∩ Iic ℓ, x ≤ ℓ - δ := fun x hx => by
      have := h3 x hx.1 ℓ hℓ.1
      rw [abs_of_nonpos (by linarith [show x ≤ ℓ from hx.2])] at this; linarith
    have hmc := h5 m hm.1
    have hmn := h2 m hm.1
    push_cast at hmn
    obtain ⟨i, l, H⟩ := ih (J ∩ Iic ℓ) ℓ (hJ.inter isClosed_Iic)
      (fun x => by
        rw [← h1]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hℓ.2.1⟩, h.2⟩⟩)
      (fun x hx => by have := g5 x hx; linarith)
      (fun x hx => h3 x hx.1) hℓ.2.1 (fun x hx => by have := g5 x hx; linarith)
    obtain ⟨ε, hε⟩ := tk_step (a := ℓ + δ / 2) (a' := a') (b' := m) (b := min (m + δ / 2) ((m + c) / 2)) (c := c)
      (J₂ := J ∩ Icc ℓ m) hK H hℓ.2.1 (by linarith) (by linarith) ha'.2.2 (lt_min (by linarith) (by linarith))
      ((min_le_right _ _).trans_lt (by linarith)) (fun x hx hxK => by
        rcases le_or_gt x m with h6 | h6
        · have := hℓm ⟨.inr hxK, by linarith [hx.1, hℓ.2.1], h6⟩
          linarith [hx.1]
        · have h7 := h3 m hm.1 x (.inr hxK)
          rw [abs_of_neg (by linarith)] at h7
          have := hx.2.trans (min_le_left _ _)
          linarith) fun x hx => ⟨hamin hx, hx.2.2⟩
    refine ⟨i, ε :: l, ?_⟩
    have e : J ∩ Iic ℓ ∪ J ∩ Icc ℓ m = J := by
      ext x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        rcases le_or_gt x ℓ with h6 | h6
        · exact .inl ⟨h, h6⟩
        · exact .inr ⟨h, h6.le, hmax ⟨h, hℓ.2.1.trans h6.le⟩⟩
    rw [e] at hε
    exact hε

theorem fr (x : ℝ) : fl .right (realPt x) = realPt (-x) := by rw [N6_4Fin.fl_real]; simp [Side.sign]

theorem ff (z : Sph) : fl .right (fl .right z) = z := N6_4Fin.fl_fl .right z

theorem dp_flip (h : SphereMap) : dp (fl .right ∘ h ∘ fl .right) = ng (dp h) := by
  ext z
  show fl .right (h (fl .right (realPt z))) ∈ half ↔ h (realPt (-z)) ∈ half
  rw [fr]
  exact ⟨fun h => by have := N6_4Fin.fl_half .right h; rwa [ff] at this, fun h => N6_4Fin.fl_half .right h⟩

theorem ready_sw {u : Word} (hu : u.ready) : (sw .right u).ready := by
  rw [N42_1Fin.ready_iff] at hu ⊢
  exact ⟨N6_4Fin.sw_ordered hu.1 _, fun s => by rw [cum_sw]; exact hu.2 _⟩

/-- The reflected tube. -/
theorem TK.flip {t : SphereMap × Set ℝ} {J : Set ℝ} {K : Set Sph} {c d : ℝ} (H : TK t J K c d) :
    TK (rft t) (ng J) (fl .right '' K) (-d) (-c) := by
  have hr : ∀ x : ℝ, ∀ y : ℝ, t.1 (realPt (-x)) = realPt y → (rft t).1 (realPt x) = realPt (-y) := fun x y h => by
    show fl .right (t.1 (fl .right (realPt x))) = _
    rw [fr, h, fr]
  refine ⟨Emb.flip H.emb .right, by simp only [rft, Function.comp_apply, N6_4Fin.fl_zero, H.zero], fun x hx => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · obtain ⟨y, hy⟩ := H.real (-x) hx
    exact ⟨-y, hr x y hy⟩
  · obtain ⟨m, hm⟩ := H.lf
    exact ⟨m, by show Rgn m (dp (fl .right ∘ t.1 ∘ fl .right)) (ng t.2); rw [dp_flip]; exact hm⟩
  · obtain ⟨n, hn⟩ := H.rg
    exact ⟨n, by show Rgn n (ng (dp (fl .right ∘ t.1 ∘ fl .right))) (ng (ng t.2)); rw [dp_flip, ng_ng, ng_ng]; exact hn⟩
  · rintro x hx ⟨z, hz, e⟩
    refine H.miss (-x) hx ⟨fl .right z, N6_4Fin.fl_closed _ hz, ?_⟩
    have := congrArg (fl .right) e
    rw [fr] at this
    rw [← this]; exact (ff _).symm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, e⟩ := H.cov hy
    refine ⟨fl .right z, ⟨N6_4Fin.fl_closed _ hz.1, ?_⟩, by
      show fl .right (t.1 (fl .right (fl .right z))) = _; rw [ff, e]⟩
    rintro ⟨x, hx, e'⟩
    refine hz.2 ⟨-x, hx, ?_⟩
    rw [← fr, e', ff]
  · obtain ⟨x, h1, h2, h3⟩ := H.dn
    exact ⟨-x, by linarith, hr _ _ (by rw [neg_neg]; exact h2), fun y hy => by have := h3 (-y) hy; linarith⟩
  · obtain ⟨x, h1, h2, h3⟩ := H.up
    exact ⟨-x, by linarith, hr _ _ (by rw [neg_neg]; exact h2), fun y hy => by have := h3 (-y) hy; linarith⟩
  · obtain ⟨u, u1, u2⟩ := H.wrd _ (ready_sw hv)
    refine ⟨sw .right u, ready_sw u1, fun e r hr' he => ?_⟩
    have h1 : -(e.sign * r) ∉ t.2 := he
    obtain ⟨y, hy⟩ := H.real _ h1
    have h2 : e.opp.sign * r = -(e.sign * r) := by rw [N7_3Fin.sign_opp]; ring
    have h3 := u2 e.opp r hr' (by rw [h2]; exact h1)
    rw [h2, rl_of hy, cum_sw] at h3
    rw [rl_of (hr _ _ hy), abs_neg, cum_sw, ← h3]
    cases e <;> rfl

theorem tk_id {K : Set Sph} {c d : ℝ} (hKh : K ⊆ closure half) (hc : 0 ≤ c) (hd : d ≤ 0) : TK (id, ∅) ∅ K c d where
  emb := Emb.id
  zero := rfl
  real := fun x _ => ⟨x, rfl⟩
  rg := ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  lf := ⟨0, fun x hx => absurd hx (notMem_empty (-x))⟩
  miss := fun x hx => absurd hx (notMem_empty x)
  cov := fun y hy => ⟨y, ⟨hKh hy, by simp⟩, rfl⟩
  up := ⟨c, hc, rfl, fun x hx => absurd hx (notMem_empty x)⟩
  dn := ⟨d, hd, rfl, fun x hx => absurd hx (notMem_empty x)⟩
  wrd := fun v hv => ⟨v, hv, fun e r hr _ => by
    have : rl id (e.sign * r) = e.sign * r := rfl
    rw [this, abs_mul, show |e.sign| = 1 by cases e <;> simp [Side.sign], one_mul, abs_of_nonneg hr]⟩

/-- **One of countably many tubes misses `J` and contains `K`.** -/
theorem tube_exists {J : Set ℝ} {K : Set Sph} (hJ : IsCompact J) (h0 : (0 : ℝ) ∉ J) (hK : IsCompact K)
    (hKh : K ⊆ closure half) (hJK : ∀ x ∈ J, realPt x ∉ K) : ∃ l l' c d, TK (tub l l') J K c d := by
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ x ∈ J, ∀ y, y = 0 ∨ realPt y ∈ K → δ ≤ |x - y| := by
    have h1 : IsClosed {y : ℝ | y = 0 ∨ realPt y ∈ K} := isClosed_singleton.union (hK.isClosed.preimage cont_real)
    have h2 : Disjoint J {y : ℝ | y = 0 ∨ realPt y ∈ K} := disjoint_left.2 fun x hx hx' => by
      rcases hx' with h | h
      · exact h0 (h ▸ hx)
      · exact hJK x hx h
    obtain ⟨δ, hδ, h3⟩ := h2.exists_cthickenings hJ h1
    refine ⟨δ, hδ, fun x hx y hy => ?_⟩
    by_contra h4
    refine disjoint_left.1 h3 (Metric.self_subset_cthickening _ hx) (Metric.mem_cthickening_of_dist_le x y δ _ hy ?_)
    rw [Real.dist_eq]; exact (not_le.1 h4).le
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall 0
  have hR' : ∀ x ∈ J, |x| ≤ R := fun x hx => mem_closedBall_zero_iff.1 (hR hx)
  obtain ⟨n, hn⟩ := exists_nat_ge (R / δ)
  have hnR : R ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  have hKf : IsCompact (fl .right '' K) := hK.image (N6_4Fin.fl_cont _)
  have hKfh : fl .right '' K ⊆ closure half := by rintro _ ⟨z, hz, rfl⟩; exact N6_4Fin.fl_closed _ (hKh hz)
  -- the left side
  set J₁ : Set ℝ := J ∩ Iic 0 with hJ₁
  have B : ∀ c, 0 ≤ c → ∃ l, TK (rft (tubR (id, ∅) l)) J₁ K c (-(|R| + 1)) := by
    intro c hc
    obtain ⟨-, l, H⟩ := tk_right (ι := Unit) (fun _ => (id, ∅)) (J₀ := ∅) hKf (d := -c) hδ
      (fun c' hc' => ⟨(), tk_id hKfh hc' (by linarith)⟩) n (ng J₁) (|R| + 1)
      ((hJ.isClosed.inter isClosed_Iic).preimage continuous_neg) (fun x => by
        constructor
        · rintro ⟨h1, h2⟩
          have : -x ≤ 0 := h1.2
          linarith
        · exact fun h => absurd h (notMem_empty x))
      (fun x hx => by
        have h1 := hR' _ hx.1
        rw [abs_neg] at h1
        exact (le_abs_self x).trans (h1.trans hnR))
      (fun x hx y hy => by
        have h1 := hd (-x) hx.1 (-y) (by
          rcases hy with h | ⟨z, hz, e⟩
          · exact .inl (by linarith)
          · exact .inr (by rw [← fr, ← e, ff]; exact hz))
        rwa [show -x - -y = -(x - y) by ring, abs_neg] at h1) (by positivity) (fun x hx => by
        have h1 := hR' _ hx.1
        rw [abs_neg] at h1
        have := (le_abs_self x).trans h1
        linarith [le_abs_self R])
    refine ⟨l, ?_⟩
    have H' := H.flip
    rw [ng_ng, neg_neg, image_image] at H'
    simpa only [ff, image_id'] using H'
  obtain ⟨l, l', H⟩ := tk_right (fun l => rft (tubR (id, ∅) l)) hK hδ B n J (|R| + 1) hJ.isClosed (fun x => by
      constructor
      · exact fun h => ⟨h.1, h.2.le⟩
      · exact fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e => h0 (e ▸ h.1)⟩)
    (fun x hx => (le_abs_self x).trans ((hR' x hx).trans hnR)) hd (by positivity) fun x hx => by
      have := (le_abs_self x).trans (hR' x hx)
      linarith [le_abs_self R]
  exact ⟨l, l', _, _, H⟩

end IGBlueprint.Lib.N77_3Fin.Sup
