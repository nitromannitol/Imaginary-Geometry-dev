import IGBlueprint.Lib.N29_13FinCst

/-!
# Node 29.13: the ordinary rays of finitely many discs over one conic field

`Fam`: ordinary rays of proper fields which are exactly the conic field on the sheets of finitely many labels,
with the rule 27.5 (exact heights) at the fresh contacts of any two of them at a common logarithm.
`ae_fam`: they exist for almost every conic field and all finite sets of labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- The passage of the ray number `n` of a label. -/
abbrev cp (k φ : ℝ) (L : Lab) (n : ℕ) (γ : Ray) : Passage :=
  Passage.fromRay (wd L) (rs n) γ (.flow k 0 0) φ 0

variable {p : Seed} {S : ℝ → PlaneField → Ray}

structure Fam (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (H : PlaneField) (s : Finset Lab)
    (f : ∀ L : Lab, Fld (wd L)) (δ : Lab → ℕ → Ray) : Prop where
  field : ∀ L ∈ s, restrictField L.win (f L) = L.sh.field L.win p H
  pd : ∀ L ∈ s, ∀ n, rs n ∈ points (wd L) → Pd hk hG φ (rs n) (f L) (δ L n)
  rule : ∀ L ∈ s, ∀ L' ∈ s, ∀ n n', rs n ∈ points (wd L) → rs n' ∈ points (wd L') → ∀ a b,
    (cp p.q φ L n (δ L n)).freshAt (cp p.q φ L' n' (δ L' n')) a b →
    (cp p.q φ L n (δ L n)).pos a ∈ points L.win → (cp p.q φ L n (δ L n)).pos a ∈ points L'.win →
    L.sh.log ((cp p.q φ L n (δ L n)).pos a) = L'.sh.log ((cp p.q φ L n (δ L n)).pos a) →
      ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (cp p.q φ L n (δ L n))
        (cp p.q φ L' n' (δ L' n')) a b

theorem over_pd (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {φ : ℝ} {W : Type} [MeasurableSpace W]
    {J : Measure W} {X : W → PlaneField} {L : Lab} (hL : L.ok ⊤) {Y : W → Std (wd L)}
    (h : Over p S φ J X L Y) : ∀ᵐ e ∂J, ∀ i, Pd hk hG φ (zs L i) ((Y e).1 : Fld (wd L)) (raysOf (Y e) i) := by
  obtain ⟨Λ, C, hΛ⟩ := h
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) (rad_pos hL)
  refine ae_all_iff.2 fun i => ?_
  have h1 := typical_hb hk hG (wd L) (zs L i) φ (zs_mem hL i) g1 g3
  rw [← hΛ i] at h1
  have h2 : ∀ᵐ y ∂Λ, (raysOf y i, moveField (around (wd L) (zs L i)) (zs L i) (φ * chi p.q) y.1) ∈
      hb hk hG (wd L) (zs L i) φ := by
    refine ae_of_ae_map (f := fun y : Std (wd L) => (raysOf y i,
      moveField (around (wd L) (zs L i)) (zs L i) (φ * chi p.q) y.1)) ?_ h1
    exact (((measurable_pi_iff.1 measurable_raysOf i)).prodMk
      ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
  have h3 := ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le h2)
  filter_upwards [h3] with e he
  obtain ⟨b1, b2, b3⟩ := he (by
    rw [wd, points_ball]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall)
  exact ⟨b1, b2, b3⟩

theorem over_rule (h27 : N28_4Fin.Frozen27_5) {φ : ℝ} {W : Type} [MeasurableSpace W]
    {J : Measure W} {X : W → PlaneField} {L L' : Lab} (hL : L.ok ⊤) (hL' : L'.ok ⊤) {Y : W → Std (wd L)}
    {Y' : W → Std (wd L')} (h : Over p S φ J X L Y) (h' : Over p S φ J X L' Y') :
    ∀ᵐ e ∂J, ∀ (i i' : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N N' : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → ballWin (ratC q) ρ ≤ L'.win → zs L i ∉ Metric.ball (ratC q) ρ →
      zs L' i' ∉ Metric.ball (ratC q) ρ →
      restrictField (ballWin (ratC q) ρ) (Y e).1 = restrictField (ballWin (ratC q) ρ) (Y' e).1 → ∀ s t,
      (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).freshAt
        (Passage.fromRay (wd L') (zs L' i') (raysOf (Y' e) i') (.flow p.q 0 0) φ 0) s t →
      (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).pos s ∈
        points (ballWin (ratC q) ρ) →
      (discSheet (zs L i) (ratC q) N).marked (wd L) (raysOf (Y e) i) s 0 →
      (discSheet (zs L' i') (ratC q) N').marked (wd L') (raysOf (Y' e) i') t 0 →
        ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T
          (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0)
          (Passage.fromRay (wd L') (zs L' i') (raysOf (Y' e) i') (.flow p.q 0 0) φ 0) s t := by
  obtain ⟨Λ, C, -⟩ := h
  obtain ⟨Λ', C', -⟩ := h'
  have := C.prob
  simp only [ae_all_iff]
  intro i i' q ρ N N' h1 h2 h2' h3 h3'
  have h4 := helpers_rule' h27 C.mY C'.mY C.lY C'.lY C.fam C'.fam (h2.trans (win_le hL))
    (h2'.trans (win_le hL')) (j₀ := discSheet (zs L i) (ratC q) N) (j₁ := discSheet (zs L' i') (ratC q) N')
    (i₀ := i) (i₁ := i') rfl rfl (discSheet_over h1 h3 N) (discSheet_over h1 h3' N')
  filter_upwards [h4] with e he hf s t c1 c2 c3 c4
  exact ⟨_, _, he hf s t c1 c2 c3 c4⟩

/-- **The rays of finitely many discs.** -/
theorem ae_fam (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {Φ : WPField p.r → PlaneRay} (hS : ∀ α, Smp p Φ α (S α)) (φ : ℝ) :
    ∀ᵐ H ∂plaw p, ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ := by
  refine ae_all_iff.2 fun s => ?_
  by_cases hs : ∀ L ∈ s, L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hs
  obtain ⟨W, mW, J, X, Y, h1, h2, h3, h4, h5⟩ := exists_chain hp hk.2 hS φ s hs
  have a0 : ∀ᵐ e ∂J, ∀ L : s, restrictField L.1.win (Y L.1 e).1 = L.1.sh.field L.1.win p (X e) :=
    ae_all_iff.2 fun L => by
      obtain ⟨Λ, C, -⟩ := h5 L.1 L.2
      exact C.field
  have a1 : ∀ᵐ e ∂J, ∀ L : s, ∀ i, Pd hk hG φ (zs L.1 i) ((Y L.1 e).1 : Fld (wd L.1)) (raysOf (Y L.1 e) i) :=
    ae_all_iff.2 fun L => over_pd hk hG (hs L.1 L.2) (h5 L.1 L.2)
  have a2 := ae_all_iff.2 fun L : s => ae_all_iff.2 fun L' : s =>
    over_rule h27 (hs L.1 L.2) (hs L'.1 L'.2) (h5 L.1 L.2) (h5 L'.1 L'.2)
  filter_upwards [h4 _ (a0.and (a1.and a2))] with H ⟨e, hX, b0, b1, b2⟩ _
  subst hX
  refine ⟨fun L => (Y L e).1, fun L => raysOf (Y L e), fun L hL => b0 ⟨L, hL⟩, fun L hL n hn => ?_,
    fun L hL L' hL' n n' hn hn' a b c1 c2 c3 c4 => ?_⟩
  · have := b1 ⟨L, hL⟩ n
    rwa [zs_eq hn] at this
  · have d1 := b1 ⟨L, hL⟩ n
    have d1' := b1 ⟨L', hL'⟩ n'
    have d3 := b2 ⟨L, hL⟩ ⟨L', hL'⟩ n n'
    dsimp only at d1 d1' d3
    rw [zs_eq hn] at d1 d3
    rw [zs_eq hn'] at d1' d3
    set x := (cp p.q φ L n (raysOf (Y L e) n)).pos a with hx
    have hx' : (cp p.q φ L' n' (raysOf (Y L' e) n')).pos b = x := c1.2.2.symm
    have ha : a ∈ N25_6Fin.Alive (around (wd L) (rs n)) (raysOf (Y L e) n) := c1.1.2.1.1
    have hb : b ∈ N25_6Fin.Alive (around (wd L') (rs n')) (raysOf (Y L' e) n') := c1.2.1.2.1.1
    have n1 : x ≠ rs n := d1.fine.ray_ne ha p.q φ
    have n2 : x ≠ rs n' := by rw [← hx']; exact d1'.fine.ray_ne hb p.q φ
    obtain ⟨q, ρ, r1, r2, r3, r4⟩ := exists_ratball
      ((L.win.isOpen.inter L'.win.isOpen).inter isOpen_compl_singleton)
      (⟨⟨c2, c3⟩, n2⟩ : x ∈ (points L.win ∩ points L'.win) ∩ {rs n'}ᶜ) n1
    have hB : ballWin (ratC q) ρ ≤ L.win := by
      show points (ballWin (ratC q) ρ) ⊆ _
      rw [points_ball]; exact fun w hw => (r2 hw).1.1
    have hB' : ballWin (ratC q) ρ ≤ L'.win := by
      show points (ballWin (ratC q) ρ) ⊆ _
      rw [points_ball]; exact fun w hw => (r2 hw).1.2
    have hxB : x ∈ points (ballWin (ratC q) ρ) := by rw [points_ball]; exact r4
    have o := (hs L hL).over
    have o' := (hs L' hL').over
    have hlog : EqOn L.sh.log L'.sh.log (points (ballWin (ratC q) ρ)) :=
      sheet_eqOn (l := L.sh) (l' := L'.sh) rfl (over_mono hB o) (over_mono hB' o')
        (by rw [points_ball]; exact (convex_ball _ _).isPreconnected) hxB c4
    have e1 : restrictField (ballWin (ratC q) ρ) (Y L e).1 = L.sh.field (ballWin (ratC q) ρ) p (X e) := by
      rw [← restrict_restrict hB (win_le (hs L hL)), b0 ⟨L, hL⟩]
      exact restrict_field hB le_top o p (X e)
    have e2 : restrictField (ballWin (ratC q) ρ) (Y L' e).1 = L'.sh.field (ballWin (ratC q) ρ) p (X e) := by
      rw [← restrict_restrict hB' (win_le (hs L' hL')), b0 ⟨L', hL'⟩]
      exact restrict_field hB' le_top o' p (X e)
    have hf := e1.trans ((field_eq hlog p (X e)).trans e2.symm)
    have r5 : rs n' ∉ Metric.ball (ratC q) ρ := fun h => (r2 h).2 rfl
    obtain ⟨N, hN⟩ := exists_marked r1 r3 d1.fine ha (by
      rw [d1.fine.ray_atPoint ha p.q φ]; exact hxB) 0
    obtain ⟨N', hN'⟩ := exists_marked r1 r5 d1'.fine hb (by
      rw [d1'.fine.ray_atPoint hb p.q φ]; exact hx' ▸ hxB) 0
    exact d3 q ρ N N' r1 hB hB' r3 r5 hf a b c1 hxB hN hN'

end IGBlueprint.Lib.N29_13Fin
