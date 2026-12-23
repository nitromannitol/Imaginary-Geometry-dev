import IGBlueprint.Lib.N72_4FinBxA
import IGBlueprint.Lib.N28_2Fin
import IGBlueprint.Lib.N52_1FinBoxB

/-!
# Node 72.4, `SeenStep`: small gate pairs at all contacts of two rays from one point, with the field

The proofs of `N52_1FinBoxB`. The argument of node 28.2 (`local_pair`, `pair_rule`): near every visit both rays are followed by helpers at fresh visits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin N25_6Fin

/-- **Small gate pairs for two helpers.** -/
theorem helpers_boxF {W S₀ S₁ : Type} [MeasurableSpace W] [MeasurableSpace S₀]
    [MeasurableSpace S₁] {J : Measure W} [IsProbabilityMeasure J] {Λ₀ : Measure S₀}
    {Λ₁ : Measure S₁} {Y₀ : W → S₀} {Y₁ : W → S₁} (m₀ : Measurable Y₀) (m₁ : Measurable Y₁)
    (a₀ : J.map Y₀ ≪ Λ₀) (a₁ : J.map Y₁ ≪ Λ₁) {k : ℝ} {V : Window} {z₀ z₁ : ℕ → ℂ} {φ₀ φ₁ : ℝ}
    {g₀ : S₀ → Fld V} {g₁ : S₁ → Fld V} {δ₀ : S₀ → ℕ → Ray} {δ₁ : S₁ → ℕ → Ray}
    (f₀ : OrdinaryFamily (.proper V 0) k Λ₀ z₀ (fun _ => φ₀) g₀ δ₀)
    (f₁ : OrdinaryFamily (.proper V 0) k Λ₁ z₁ (fun _ => φ₁) g₁ δ₁)
    {T : GatePair → Set HField} (hT : Typical k T) {B : Window} (hB : B ≤ V) {j₀ j₁ : Sheet}
    {i₀ i₁ : ℕ} (e₀ : j₀.z = z₀ i₀) (e₁ : j₁.z = z₁ i₁) (o₀ : j₀.over B) (o₁ : j₁.over B) :
    ∀ᵐ w ∂J, restrictField B (g₀ (Y₀ w)) = restrictField B (g₁ (Y₁ w)) → ∀ s t : ℝ,
      (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀).freshAt
        (Passage.ray V (z₁ i₁) (δ₁ (Y₁ w) i₁) k φ₁) s t →
      (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀).pos s ∈ points B →
      j₀.marked V (δ₀ (Y₀ w) i₀) s 0 → j₁.marked V (δ₁ (Y₁ w) i₁) t 0 →
        BoxRuleF k T (restrictField B (g₀ (Y₀ w)))
          (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀)
          (Passage.ray V (z₁ i₁) (δ₁ (Y₁ w) i₁) k φ₁) s t := by
  have hP₀ : IsProbabilityMeasure Λ₀ := f₀.2.2.1
  have hP₁ : IsProbabilityMeasure Λ₁ := f₁.2.2.1
  have hm : Measurable fun w => (Y₀ w, Y₁ w) := m₀.prodMk m₁
  refine ae_of_ae_map (p := fun e : S₀ × S₁ => restrictField B (g₀ e.1) = restrictField B (g₁ e.2) →
    ∀ s t : ℝ, (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀).freshAt
        (Passage.ray V (z₁ i₁) (δ₁ e.2 i₁) k φ₁) s t →
      (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀).pos s ∈ points B →
      j₀.marked V (δ₀ e.1 i₀) s 0 → j₁.marked V (δ₁ e.2 i₁) t 0 →
        BoxRuleF k T (restrictField B (g₀ e.1)) (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀)
          (Passage.ray V (z₁ i₁) (δ₁ e.2 i₁) k φ₁) s t) hm.aemeasurable
    (ae_of_couplings Λ₀ Λ₁ _ ?_ ?_ fun Q hQ q0 q1 => ?_)
  · rw [Measure.map_map measurable_fst hm]; exact a₀
  · rw [Measure.map_map measurable_snd hm]; exact a₁
  · have hg := N26_1Fin.flow_good k f₀.1
    have s₀ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ₀ (fun e => g₀ e.1) (fun e => δ₀ e.1 i₀) B j₀ :=
      ⟨hg, rfl, f₀.2.1, hasLawOn_comp measurable_fst q0 f₀.2.2.2.1,
        by rw [e₀]; exact raySample_comp measurable_fst q0 (f₀.2.2.2.2.1 i₀), hB, o₀⟩
    have s₁ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ₁ (fun e => g₁ e.2) (fun e => δ₁ e.2 i₁) B j₁ :=
      ⟨hg, rfl, f₁.2.1, hasLawOn_comp measurable_snd q1 f₁.2.2.2.1,
        by rw [e₁]; exact raySample_comp measurable_snd q1 (f₁.2.2.2.2.1 i₁), hB, o₁⟩
    have h1 := fresh_boxesF f₀.1 Q B _ _ _ _ j₀ j₁ φ₀ φ₁ _ _ _ _ hQ s₀ s₁ T hT
    filter_upwards [h1] with e he h2 s t h3 h4 h5 h6
    have u₀ := flow_field f₀.1.1 j₀ B (U := V) (g₀ e.1)
    have u₁ := flow_field f₀.1.1 j₁ B (U := V) (g₁ e.2)
    have h7 : BoxRuleF k T (restrictField B (g₀ e.1))
        (Passage.fromRay V j₀.z (δ₀ e.1 i₀) (.flow k 0 0) φ₀ 0)
        (Passage.fromRay V j₁.z (δ₁ e.2 i₁) (.flow k 0 0) φ₁ 0) s t :=
      u₀ ▸ he (u₀.trans (h2.trans u₁.symm)) 0 0 s t (by rw [e₀, e₁]; exact h3) (by rw [e₀]; exact h4)
        h5 h6
    rw [e₀, e₁] at h7
    exact h7

/-- Both rays are replaced by the helpers which follow them. -/
theorem boxF_det {k : ℝ} {O : Window} {h : Fld O} {a c : Passage} {c₀ c₁ : ℕ → Passage} (pa : IsPath a) (pc : IsPath c)
    (p₀ : ∀ i, IsPath (c₀ i)) (p₁ : ∀ i, IsPath (c₁ i)) (hk : chi k ≠ 0)
    (o₀ : ∀ i, a.offset = (c₀ i).offset) (o₁ : ∀ i, c.offset = (c₁ i).offset) 
    {O' : Set ℂ} {T : GatePair → Set HField} {s t : ℝ} (hs : Followed a c₀ k s O')
    (ht : Followed c c₁ k t O') (hsO : a.pos s ∈ O') (hst : a.pos s = c.pos t)
    (rule : ∀ i₀ i₁ s' t', (c₀ i₀).freshAt (c₁ i₁) s' t' → (c₀ i₀).pos s' ∈ O' →
      BoxRuleF k T h (c₀ i₀) (c₁ i₁) s' t') : BoxRuleF k T h a c s t := by
  obtain ⟨i₀, r, u, τ, h1, h2, h3, h4, h5, -⟩ := hs
  obtain ⟨i₁, r', u', τ', h1', h2', h3', h4', h5', -⟩ := ht
  have hsm : s ∈ Icc r u := ⟨h1.le, h2.le⟩
  have htm : t ∈ Icc r' u' := ⟨h1'.le, h2'.le⟩
  have w₀ := Twin.ofInterior hk h4 (o₀ i₀) ⟨h1, h2⟩ pa (p₀ i₀) h3 (fun y hy => h5.2.1 (h4.maps hy))
  have w₁ := Twin.ofInterior hk h4' (o₁ i₁) ⟨h1', h2'⟩ pc (p₁ i₁) h3' (fun y hy => h5'.2.1 (h4'.maps hy))
  exact boxF_track h4 h4' ⟨h1, h2⟩ ⟨h1', h2'⟩ w₀ w₁ (rule i₀ i₁ (τ s) (τ' t)
    ⟨h5.2.2 _ (h4.maps hsm), h5'.2.2 _ (h4'.maps htm), by rw [h4.pos s hsm, h4'.pos t htm, hst]⟩
    (by rw [h4.pos s hsm]; exact hsO))

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Small gate pairs at the contacts in one disc.** -/
theorem local_boxesF (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : N28_2Fin.Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) {b : Background} {P : Measure Ω} {θ : Fin 2 → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray} (hf : RayFamily b p P (fun _ => 0) θ h γ) {O : Window}
    {l : Sheet} (hO : O ≤ b.U) (hlz : l.z = 0) (hl : l.over O) {T : GatePair → Set HField}
    (hT : Typical p.q T) {q : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (hqO : Metric.closedBall q ρ ⊆ points O)
    (m n : ℤ) :
    ∀ᵐ x ∂P, ∀ s t : ℝ,
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pairedAt (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t →
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ∈ Metric.ball q (ρ / 4) →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
        BoxRuleF p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
          (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t := by
  obtain ⟨zl, lg⟩ := l
  change zl = 0 at hlz
  subst hlz
  set l : Sheet := ⟨0, lg⟩ with hld
  have hP : IsProbabilityMeasure P := hf.2.1
  set V := ballWin q ρ with hVd
  set O₁ := ballWin q (ρ / 2) with hOd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ0
  have hVO : V ≤ O := by
    show points V ⊆ points O
    rw [hVd, points_ball]; exact Metric.ball_subset_closedBall.trans hqO
  have hOV : insideCompactly O₁ V := inside_disc (by linarith)
  have hOV' : O₁ ≤ V := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points O₁).Nonempty := (disc_facts (q := q) (half_pos hρ0)).1.1
  have hO₁ : O₁ ≤ O := hOV'.trans hVO
  obtain ⟨z, hz⟩ := exists_dense_seeds V g1.1
  have hzV : ∀ i, z i ∈ points V := fun i => hz.1 (mem_range_self i)
  have hS : ∀ i, OnSheet P p.q b p (θ i) h (fun x => γ x i) O₁ l := fun i =>
    ⟨hp, rfl, hf.1, hf.2.2.1, hf.2.2.2.1 i, hO₁.trans hO, over_mono hO₁ hl⟩
  have hσ := σ_ne hp hk
  obtain ⟨Λ₀, J₀, C₀, j₀, back₀, -⟩ := exists_cast h22 hk (hS 0) (over_mono hVO hl) g1 g2 g3
    (hVO.trans hO) hOne hOV hzV (θ 0 + m * p.r / p.σ) (J₀ := P) measurable_id Measure.map_id
  have := C₀.prob
  obtain ⟨Λ₁, J₁, C₁, j₁, back₁, -⟩ := exists_cast h22 hk (hS 1) (over_mono hVO hl) g1 g2 g3
    (hVO.trans hO) hOne hOV hzV (θ 1 + n * p.r / p.σ) (J₀ := J₀) measurable_fst j₀
  have := C₁.prob
  have C₂ := C₀.comp (J' := J₁) measurable_fst j₁
  have r₀ := C₂.rep h22 h23 h275 hPe hCo hρ rfl hz m (period_ratio hσ (θ 0) m)
  have r₁ := C₁.rep h22 h23 h275 hPe hCo hρ rfl hz n (period_ratio hσ (θ 1) n)
  have key : ∀ᵐ w ∂J₁, ∀ (i₀ i₁ : ℕ) (q' : ℚ × ℚ) (ρ' : ℚ) (N₀ N₁ : ℤ), 0 < (ρ' : ℝ) →
      Metric.ball (ratC q') ρ' ⊆ points O₁ → z i₀ ∉ Metric.ball (ratC q') ρ' →
      z i₁ ∉ Metric.ball (ratC q') ρ' →
      restrictField (ballWin (ratC q') ρ') w.1.2.1 = restrictField (ballWin (ratC q') ρ') w.2.1 →
      ∀ s t : ℝ, (Passage.ray V (z i₀) (raysOf w.1.2 i₀) p.q (θ 0 + m * p.r / p.σ)).freshAt
          (Passage.ray V (z i₁) (raysOf w.2 i₁) p.q (θ 1 + n * p.r / p.σ)) s t →
        (Passage.ray V (z i₀) (raysOf w.1.2 i₀) p.q (θ 0 + m * p.r / p.σ)).pos s ∈
          points (ballWin (ratC q') ρ') →
        (discSheet (z i₀) (ratC q') N₀).marked V (raysOf w.1.2 i₀) s 0 →
        (discSheet (z i₁) (ratC q') N₁).marked V (raysOf w.2 i₁) t 0 →
          BoxRuleF p.q T (restrictField (ballWin (ratC q') ρ') w.1.2.1)
            (Passage.ray V (z i₀) (raysOf w.1.2 i₀) p.q (θ 0 + m * p.r / p.σ))
            (Passage.ray V (z i₁) (raysOf w.2 i₁) p.q (θ 1 + n * p.r / p.σ)) s t := by
    refine ae_all_iff.2 fun i₀ => ae_all_iff.2 fun i₁ => ae_all_iff.2 fun q' =>
      ae_all_iff.2 fun ρ' => ae_all_iff.2 fun N₀ => ae_all_iff.2 fun N₁ => ?_
    by_cases hc : 0 < (ρ' : ℝ) ∧ Metric.ball (ratC q') ρ' ⊆ points O₁ ∧
        z i₀ ∉ Metric.ball (ratC q') ρ' ∧ z i₁ ∉ Metric.ball (ratC q') ρ'
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      have hB : ballWin (ratC q') ρ' ≤ V := by
        refine le_trans ?_ hOV'
        show points (ballWin (ratC q') ρ') ⊆ points O₁
        rw [points_ball]; exact c2
      filter_upwards [helpers_boxF C₂.mY C₁.mY C₂.lY C₁.lY C₂.fam C₁.fam hT hB (i₀ := i₀)
        (i₁ := i₁) (j₀ := discSheet (z i₀) (ratC q') N₀) (j₁ := discSheet (z i₁) (ratC q') N₁) rfl rfl
        (discSheet_over c1 c3 N₀) (discSheet_over c1 c4 N₁)] with w hw _ _ _ _ using hw
    · exact ae_of_all _ fun w a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc
  have back := back₀ _ (back₁ _ (r₀.and (r₁.and (key.and (C₂.field.and (C₁.field.and
    ((C₂.fine_left h22 h23 hk).and ((C₁.fine_left h22 h23 hk).and
      ((C₂.fine_right h22 h23).and (C₁.fine_right h22 h23)))))))))) 
  refine back.mono fun x ⟨y₀, y₁, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ => ?_
  intro s t hst hsq hms hmt
  have b6' : Fine (around b.U 0) (γ x 0) := b6
  have b7' : Fine (around b.U 0) (γ x 1) := b7
  have hsub : Metric.ball q (ρ / 4) ⊆ points O₁ := by
    rw [hOd, points_ball]; exact Metric.ball_subset_ball (by linarith)
  have hsA : s ∈ Alive (around b.U 0) (γ x 0) := localArc_mem hst.1
  have htA : t ∈ Alive (around b.U 0) (γ x 1) := localArc_mem hst.2.1
  have hχ : chi p.q ≠ 0 := hσ
  refine boxF_det (O' := Metric.ball q (ρ / 4)) b6'.isPath b7'.isPath
    (fun i => (b8 i).isPath) (fun i => (b9 i).isPath) hχ
    (fun i => ?_) (fun i => ?_)
    (b1 s hsA hms _ Metric.isOpen_ball hsub hsq)
    (b2 t htA hmt _ Metric.isOpen_ball hsub (hst.2.2 ▸ hsq)) hsq hst.2.2 ?_
  · show -θ 0 * p.σ - m * p.r = -(θ 0 + m * p.r / p.σ) * p.σ - ((0 : ℤ) : ℝ) * _
    rw [period_ratio hσ]; push_cast; ring
  · show -θ 1 * p.σ - n * p.r = -(θ 1 + n * p.r / p.σ) * p.σ - ((0 : ℤ) : ℝ) * _
    rw [period_ratio hσ]; push_cast; ring
  · intro i₀ i₁ s' t' hfr hpos
    have hs1 : s' ∈ Alive (around V (z i₀)) (raysOf y₀ i₀) := hfr.1.2.1.1
    have ht1 : t' ∈ Alive (around V (z i₁)) (raysOf y₁ i₁) := hfr.2.1.2.1.1
    have n₀ : (Passage.ray V (z i₀) (raysOf y₀ i₀) p.q (θ 0 + m * p.r / p.σ)).pos s' ≠ z i₀ :=
      Fine.ray_ne (b8 i₀) hs1 _ _
    have n₁ : (Passage.ray V (z i₀) (raysOf y₀ i₀) p.q (θ 0 + m * p.r / p.σ)).pos s' ≠ z i₁ := by
      have h1 := Fine.ray_ne (b9 i₁) ht1 p.q (θ 1 + n * p.r / p.σ)
      have h2 : (Passage.ray V (z i₀) (raysOf y₀ i₀) p.q (θ 0 + m * p.r / p.σ)).pos s' =
        (Passage.ray V (z i₁) (raysOf y₁ i₁) p.q (θ 1 + n * p.r / p.σ)).pos t' := hfr.2.2
      exact fun h0 => h1 (h2.symm.trans h0)
    obtain ⟨q', ρ', d1, d2, d3, d4⟩ := exists_ratball (O₁.isOpen.inter isOpen_compl_singleton)
      (⟨hsub hpos, n₁⟩ : _ ∈ points O₁ ∩ {z i₁}ᶜ) n₀
    obtain ⟨N₀, hN₀⟩ := exists_marked d1 d3 (b8 i₀) hs1 (by
      rw [points_ball]
      exact (Fine.ray_atPoint (b8 i₀) hs1 p.q (θ 0 + m * p.r / p.σ)).symm ▸ d4) 0
    have d5 : z i₁ ∉ Metric.ball (ratC q') ρ' := fun h0 => (d2 h0).2 rfl
    obtain ⟨N₁, hN₁⟩ := exists_marked d1 d5 (b9 i₁) ht1 (by
      rw [points_ball]
      exact (Fine.ray_atPoint (b9 i₁) ht1 p.q (θ 1 + n * p.r / p.σ)).symm ▸ hfr.2.2 ▸ d4) 0
    have hB : ballWin (ratC q') ρ' ≤ O₁ := by
      show points (ballWin (ratC q') ρ') ⊆ points O₁
      rw [points_ball]; exact fun w hw => (d2 hw).1
    have e₀ : restrictField (ballWin (ratC q') ρ') y₀.1 =
        restrictField (ballWin (ratC q') ρ') (l.field O p (h x)) := by
      have h1 := congrArg (restrictField (ballWin (ratC q') ρ')) b4
      rw [restrict_restrict hB hOV'] at h1
      rw [h1, restrict_field (hB.trans hO₁) hO hl]
      exact restrict_field hB (hO₁.trans hO) (over_mono hO₁ hl) p (h x)
    have e₁ : restrictField (ballWin (ratC q') ρ') y₁.1 =
        restrictField (ballWin (ratC q') ρ') (l.field O p (h x)) := by
      have h1 := congrArg (restrictField (ballWin (ratC q') ρ')) b5
      rw [restrict_restrict hB hOV'] at h1
      rw [h1, restrict_field (hB.trans hO₁) hO hl]
      exact restrict_field hB (hO₁.trans hO) (over_mono hO₁ hl) p (h x)
    refine BoxRuleF.up (hB.trans hO₁) ?_
    rw [← e₀]
    exact b3 i₀ i₁ q' ρ' N₀ N₁ d1 (fun w hw => (d2 hw).1) d3 d5 (e₀.trans e₁.symm) s' t' hfr
      (by rw [points_ball]; exact d4) hN₀ hN₁

/-- **Small gate pairs at all contacts of two rays from one point, for `ρ < avoid`.** -/
theorem pair_boxesF (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : N28_2Fin.Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : RayFamily b p P (fun _ => 0) θ h γ) {O : Window} {l : Sheet} (hO : O ≤ b.U)
    (hlz : l.z = 0) (hl : l.over O) {T : GatePair → Set HField} (hT : Typical p.q T) :
    ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pairedAt (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t →
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ∈ points O →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
        BoxRuleF p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
          (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t := by
  have h1 : ∀ᵐ x ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (m n : ℤ), 0 < (ρ : ℝ) →
      Metric.closedBall (ratC q) ρ ⊆ points O → ∀ s t : ℝ,
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pairedAt (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t →
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ∈ Metric.ball (ratC q) (ρ / 4) →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
        BoxRuleF p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
          (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ points O
    · filter_upwards [local_boxesF h22 h23 h275 hp hk hρ hPe hCo hf hO hlz hl hT hc.1 hc.2 m n]
        with x hx _ _ using hx
    · exact ae_of_all _ fun x a1 a2 => absurd ⟨a1, a2⟩ hc
  filter_upwards [h1] with x hx m n s t hst hs hm hn
  have hs0 : (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ≠ 0 := by
    show Complex.exp _ + 0 ≠ 0
    rw [add_zero]; exact Complex.exp_ne_zero _
  obtain ⟨q, ρ, h2, h3, -, h4⟩ := exists_ratball4 O.isOpen hs hs0
  exact hx q ρ m n h2 h3 s t hst h4 hm hn

end IGBlueprint.Lib.N72_4Fin
