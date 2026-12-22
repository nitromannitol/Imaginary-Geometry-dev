import IGBlueprint.Lib.N13_4FinLim
import IGBlueprint.Lib.N13_4FinNear

/-!
# Node 13.4: the laws `U` converge along every choice of the end segments

`limU`: the limit law, the end exchange of the chordal law of the turned word. `U_test`: the laws `U` of the pairs
`E j`, which lie below the level `-n j` and above the level `n j`, converge to `limU` as `n j → ∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A slit chart close to the identity moves the places by a small amount. -/
theorem place_near {a : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) {η : ℝ} (hn : Nr h η) (s : Side)
    {m : ℝ} (hm : 0 ≤ m) : |r s m - m| ≤ η := by
  obtain ⟨w, h1, h2⟩ := hn ((s.sign * r s m : ℝ) : ℂ) (by simp [Hbar])
  have h3 := hs.val s m hm
  have h4 : w = ((s.sign * m : ℝ) : ℂ) := OnePoint.coe_injective (h1.symm.trans h3)
  rw [h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, N13_1Fin.abs_sign_mul,
    abs_sub_comm] at h2
  exact h2

theorem cutV_rev {n : ℕ} (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1 + 1)) :
    cutV σ j.rev = Fin.snoc (α := fun _ => ℝ) (fun i => σ i.rev) 0 j := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, Fin.rev_last]; rfl
  · rw [Fin.snoc_castSucc, Fin.rev_castSucc]; rfl

theorem at_rev {n : ℕ} (g : Fin (n + 1) → ℝ) (i : Fin n) : g (Fin.rev i.castSucc) = g i.rev.succ := by
  rw [Fin.rev_castSucc]

theorem at_last {n : ℕ} (g : Fin (n + 1) → ℝ) : g (Fin.rev (Fin.last n)) = g 0 := by rw [Fin.rev_last]

/-- The word of the limit. -/
def limW (S : Shp) (σ : Vals S) : Word := S.turn.word (turnV σ)

section
variable {e : StubPair} {A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} {S : Shp} {σ : Vals S}
  (T : Two id e A B a b h₁ h₂ r₁ r₂)
include T

theorem vals_mid : T.σ₂ σ = bV (q := fun s => S.turn.n s) (turnV σ) fun _ => 0 := funext fun s => funext fun j => by
  refine Fin.cases rfl (fun j => ?_) j
  exact cutV_rev (σ s.opp) j

theorem law_wdA (k : ℝ) : T.law k σ =
    chordal k (wdA (m := fun s => S.turn.n s + 2) (T.S₂ S).x (jw (bV (turnV σ) fun _ => 0))) := by
  rw [← vals_mid T]; rfl

theorem str_mid : Str (m := fun s => S.turn.n s + 2) (T.S₂ S).x :=
  ⟨fun s i => .inl ((T.S₂ S).mem s i), (T.S₂ S).mono⟩

theorem posS₂_zero (s : Side) : (T.S₂ S).x s (0 : Fin (S.turn.n s + 1 + 1)) = s.sign * r₂ s 0 := by
  show s.sign * r₂ s |(T.S₁ S).turn.posn s 0| = _
  simp [Shp.posn]

theorem posS₂_mid (s : Side) (i : Fin (S.turn.n s)) :
    (T.S₂ S).x s (i.succ.castSucc : Fin (S.turn.n s + 1 + 1)) = s.sign * r₂ s (r₁ s.opp |S.x s.opp i.rev|)⁻¹ := by
  have e1 : (T.S₁ S).turn.posn s (i.castSucc.succ : Fin (S.turn.n s + 1 + 1)) =
      -(s.opp.sign * r₁ s.opp |S.x s.opp i.rev|)⁻¹ := by
    exact congrArg (fun t : ℝ => -t⁻¹) (at_rev (n := S.n s.opp) ((T.S₁ S).x s.opp) i)
  show s.sign * r₂ s |(T.S₁ S).turn.posn s (i.castSucc.succ : Fin (S.turn.n s + 1 + 1))| = _
  rw [e1, abs_neg, abs_inv, N13_1Fin.abs_sign_mul, abs_of_pos (T.s₁.pos _ _ (abs_nonneg _))]

theorem posS₂_last (s : Side) :
    (T.S₂ S).x s (Fin.last _ : Fin (S.turn.n s + 1 + 1)) = s.sign * r₂ s (r₁ s.opp 0)⁻¹ := by
  have e1 : (T.S₁ S).turn.posn s (Fin.last _ : Fin (S.turn.n s + 1 + 1)) = -(s.opp.sign * r₁ s.opp 0)⁻¹ := by
    refine (congrArg (fun t : ℝ => -t⁻¹) (at_last (n := S.n s.opp) ((T.S₁ S).x s.opp))).trans ?_
    show -(s.opp.sign * r₁ s.opp |S.posn s.opp 0|)⁻¹ = _
    simp [Shp.posn]
  show s.sign * r₂ s |(T.S₁ S).turn.posn s (Fin.last _ : Fin (S.turn.n s + 1 + 1))| = _
  rw [e1, abs_neg, abs_inv, N13_1Fin.abs_sign_mul, abs_of_pos (T.s₁.pos _ _ le_rfl)]

end

/-- The limit law. -/
def limU (S : Shp) (σ : Vals S) (k : ℝ) : Measure Curve := reverseLaw (chordal k (limW S σ))

theorem turnV_ge {S : Shp} {σ : Vals S} {k : ℝ} (h : ∀ s j, avoid k ≤ σ s j) : ∀ s j, avoid k ≤ turnV σ s j :=
  fun s j => h s.opp j.rev

theorem changeEnds_eq : changeEnds = fun c : Curve => N1_1.cmap N6_3.iso_exchange c.rev :=
  funext fun c => N1_1.map_eq_cmap N6_3.iso_exchange c.rev

theorem dist_changeEnds (c d : Curve) : dist (changeEnds c) (changeEnds d) ≤ dist c d := by
  rw [changeEnds_eq]
  show dist (N1_1.cmap N6_3.iso_exchange c.rev) (N1_1.cmap N6_3.iso_exchange d.rev) ≤ _
  rw [N1_1.dist_cmap]
  exact N17_2Rev.dist_rev_le c d

theorem continuous_changeEnds : Continuous changeEnds :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun c d => by simpa using dist_changeEnds c d).continuous

theorem test_ends {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (T : N10_3Fin.Test Φ M) : N10_3Fin.Test (Φ ∘ changeEnds) M where
  cont := T.cont.comp continuous_changeEnds
  uc := fun ε hε => by
    obtain ⟨δ, h1, h2⟩ := T.uc ε hε
    exact ⟨δ, h1, fun a b hab => h2 _ _ ((dist_changeEnds a b).trans hab)⟩
  bdd := fun c => T.bdd _
  fin := T.fin

theorem limU_prob {S : Shp} {σ : Vals S} {k : ℝ} (hk : ordinary k) (hσ : ∀ s j, avoid k ≤ σ s j) :
    IsProbabilityMeasure (limU S σ k) := by
  have : IsProbabilityMeasure (chordal k (limW S σ)) := StageLaw.isProbabilityMeasure_chordal hk.1
    (S.turn.legal fun s j => (avoid_gt' hk).trans_le (turnV_ge hσ s j)).1
  exact (Measure.isProbabilityMeasure_map_iff continuous_changeEnds.measurable.aemeasurable).2 this

theorem tendsto_exp_neg {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) (c : ℝ) :
    Tendsto (fun j => c * Real.exp (-n j)) atTop (𝓝 0) := by
  have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn)).const_mul c
  simpa using this

/-- **The laws `U` converge.** -/
theorem U_test {p : Profile} {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hD : Dat id k (whole.data p k) S σ)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {E : ℕ → StubPair} (hE : ∀ j, (E j).inside half (n j))
    {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (TΦ : N10_3Fin.Test Φ M) :
    Tendsto (fun j => ∫⁻ c, Φ c ∂whole.U p k (E j)) atTop (𝓝 (∫⁻ c, Φ c ∂limU S σ k)) := by
  have hbig : ∀ᶠ j in atTop, 352 ≤ Real.exp (n j) := (Real.tendsto_exp_atTop.comp hn).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbig
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set n' : ℕ → ℝ := fun j => n (j + N) with hn'
  have hn1 : Tendsto n' atTop atTop := hn.comp (tendsto_add_atTop_nat N)
  choose a b h₁ h₂ r₁ r₂ T _ n₁ n₂ _ using fun j => two_near (hN (j + N) (Nat.le_add_left _ _)) (hE (j + N))
  have hG : whole.good := fun s h => by cases h
  have hint : ∀ (Ψ : Curve → ℝ≥0∞), Measurable Ψ → ∀ j, ∫⁻ c, Ψ c ∂whole.U p k (E (j + N)) =
      ∫⁻ C, Ψ ((E (j + N)).attach (C.map (h₁ j ∘ exchange ∘ h₂ j))) ∂(T j).law k σ := fun Ψ hΨ j => by
    have hm := (T j).law_mid hk hD.ge
    rw [(T j).U_eq hG (hE (j + N)) (image_id _) hk hD,
      lintegral_map' hΨ.aemeasurable ((T j).aem_xi hm).2.2]
  -- the middle pieces
  have q1 := fun j s {m : ℝ} (hm : 0 ≤ m) => place_near (T j).s₁ (n₁ j) s hm
  have q2 := fun j s {m : ℝ} (hm : 0 ≤ m) => place_near (T j).s₂ (n₂ j) s hm
  have l2 : ∀ s {u : ℕ → ℝ} {v : ℝ}, (∀ j, 0 ≤ u j) → Tendsto u atTop (𝓝 v) →
      Tendsto (fun j => r₂ j s (u j)) atTop (𝓝 v) := fun s u v hu hl => by
    have h1 : Tendsto (fun j => r₂ j s (u j) - u j) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => q2 j s (hu j)) (tendsto_exp_neg hn1 352)
    simpa using h1.add hl
  have l1 : ∀ s {m : ℝ}, 0 ≤ m → Tendsto (fun j => r₁ j s m) atTop (𝓝 m) := fun s m hm => by
    have h1 : Tendsto (fun j => r₁ j s m - m) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => q1 j s hm) (tendsto_exp_neg hn1 176)
    simpa using h1.add_const m
  have p1 := fun j s => (T j).s₁.pos s
  have hmid := mid_lim hk (S := S.turn) (β := turnV σ) (turnV_ge hD.ge) (x := fun j => ((T j).S₂ S).x)
    (fun j => str_mid (T j)) (fun s i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · have h1 := (l2 s (u := fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds).const_mul s.sign
        rw [mul_zero] at h1
        exact h1.congr fun j => (posS₂_zero (T j) s).symm
      · have hx := S.mem s.opp i.rev
        have hx0 : |S.x s.opp i.rev| ≠ 0 := abs_ne_zero.2 (N7_2Fin.ray_ne hx)
        have h1 := (l2 s (u := fun j => (r₁ j s.opp |S.x s.opp i.rev|)⁻¹)
          (fun j => (inv_pos.2 (p1 j _ _ (abs_nonneg _))).le)
          ((l1 s.opp (abs_nonneg _)).inv₀ hx0)).const_mul s.sign
        have e1 : s.sign * |S.x s.opp i.rev|⁻¹ = S.turn.posn s i.succ := by
          show _ = S.turn.x s i
          have h2 := N7_2Fin.abs_ray (S.turn.mem s i)
          have h3 : |S.turn.x s i| = |S.x s.opp i.rev|⁻¹ := by
            show |-(S.x s.opp i.rev)⁻¹| = _
            rw [abs_neg, abs_inv]
          rw [← h3, h2, ← mul_assoc, N6_6Pocket.sign_mul_self, one_mul]
        rw [e1] at h1
        exact h1.congr fun j => (posS₂_mid (T j) s i).symm)
    (fun s => by
      have h1 : Tendsto (fun j => (r₁ j s.opp 0)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨l1 s.opp le_rfl, .of_forall fun j => p1 j _ _ le_rfl⟩)
      have h2 : Tendsto (fun j => (r₁ j s.opp 0)⁻¹ - 352 * Real.exp (-n' j)) atTop atTop := by
        simpa [sub_eq_add_neg] using h1.atTop_add (tendsto_exp_neg hn1 352).neg
      refine tendsto_atTop_mono (fun j => ?_) h2
      have h3 := (inv_pos.2 (p1 j s.opp _ le_rfl)).le
      rw [posS₂_last, abs_sm s ((T j).s₂.pos _ _ h3)]
      linarith [(abs_le.1 (q2 j s h3)).1])
    (test_ends TΦ)
  have hlim : ∫⁻ c, Φ c ∂limU S σ k = ∫⁻ c, (Φ ∘ changeEnds) c ∂chordal k (S.turn.word (turnV σ)) := by
    unfold limU reverseLaw
    rw [lintegral_map TΦ.meas continuous_changeEnds.measurable]; rfl
  have hPl := limU_prob hk hD.ge
  refine approx_tendsto (((lintegral_mono TΦ.bdd).trans_lt (by
    rw [lintegral_const, measure_univ, mul_one]; exact TΦ.fin.lt_top)).ne) fun ε hε hεt => ⟨_, _, hmid, ?_, ?_, ?_⟩
  · rw [hlim]; exact le_self_add
  · rw [hlim]; exact le_self_add
  · obtain ⟨δ, hδ, hΦ⟩ := TΦ.uc ε hε
    filter_upwards [(tendsto_exp_neg hn1 eK).eventually (gt_mem_nhds hδ)] with j hj
    have hm := (T j).law_mid hk hD.ge
    have hP : IsProbabilityMeasure ((T j).law k σ) := by
      rw [law_wdA]
      exact (av_jw (str_mid (T j)) (fun s => rfl) (by
        rw [← vals_mid (T j)]; exact ((T j).σ₂_ge hk hD.ge).2)).prob hk
    have hd : ∀ᵐ C ∂(T j).law k σ, dist ((E (j + N)).attach (C.map (h₁ j ∘ exchange ∘ h₂ j))) (changeEnds C) ≤ δ :=
      hm.mono fun C hC => (attach_near (hE (j + N)) (T j) (n₁ j) (n₂ j) hC).trans hj.le
    have hc : ∀ Ψ : Curve → ℝ≥0∞, ∫⁻ c, (Ψ c + ε) ∂(T j).law k σ = ∫⁻ c, Ψ c ∂(T j).law k σ + ε := fun Ψ => by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rw [hint Φ TΦ.meas j, ← law_wdA (T j) k, ← hc, ← hc]
    exact ⟨lintegral_mono_ae (hd.mono fun C hC => hΦ _ _ hC),
      lintegral_mono_ae (hd.mono fun C hC => hΦ _ _ (by rw [dist_comm]; exact hC))⟩

end IGBlueprint.Lib.N13_4Fin
