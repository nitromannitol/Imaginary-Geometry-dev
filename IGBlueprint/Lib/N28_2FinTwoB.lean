import IGBlueprint.Lib.N28_2FinTwo

/-!
# Node 28.2, second clause, on one disc (`local_pair`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-- Both rays are replaced by the helpers which follow them. -/
theorem pair_det {k : ℝ} {a c : Passage} {c₀ c₁ : ℕ → Passage} (pa : IsPath a) (pc : IsPath c)
    (p₀ : ∀ i, IsPath (c₀ i)) (p₁ : ∀ i, IsPath (c₁ i)) (hk : chi k ≠ 0)
    (o₀ : ∀ i, a.offset = (c₀ i).offset) (o₁ : ∀ i, c.offset = (c₁ i).offset) {O : Window}
    {f : Fld O} {O' : Set ℂ} {T : GatePair → Set HField} {s t : ℝ} (hs : Followed a c₀ k s O')
    (ht : Followed c c₁ k t O') (hsO : a.pos s ∈ O') (hst : a.pos s = c.pos t)
    (rule : ∀ i₀ i₁ s' t', (c₀ i₀).freshAt (c₁ i₁) s' t' → (c₀ i₀).pos s' ∈ O' →
      ∃ B ≤ O, LocalRule k T (restrictField B f) (c₀ i₀) (c₁ i₁) s' t') :
    LocalRule k T f a c s t := by
  obtain ⟨i₀, r, u, τ, h1, h2, h3, h4, h5, -⟩ := hs
  obtain ⟨i₁, r', u', τ', h1', h2', h3', h4', h5', -⟩ := ht
  have hsm : s ∈ Icc r u := ⟨h1.le, h2.le⟩
  have htm : t ∈ Icc r' u' := ⟨h1'.le, h2'.le⟩
  have w₀ := Twin.ofInterior hk h4 (o₀ i₀) ⟨h1, h2⟩ pa (p₀ i₀) h3 (fun y hy => h5.2.1 (h4.maps hy))
  have w₁ := Twin.ofInterior hk h4' (o₁ i₁) ⟨h1', h2'⟩ pc (p₁ i₁) h3' (fun y hy => h5'.2.1 (h4'.maps hy))
  obtain ⟨B, hB, hl⟩ := rule i₀ i₁ (τ s) (τ' t)
    ⟨h5.2.2 _ (h4.maps hsm), h5'.2.2 _ (h4'.maps htm), by rw [h4.pos s hsm, h4'.pos t htm, hst]⟩
    (by rw [h4.pos s hsm]; exact hsO)
  exact localRule_tr w₀.symm w₁.symm (fun C hC => gate_restrict hB k f C hC) hl

theorem Fine.ray_ne {V : Window} {z : ℂ} {γ : Ray} (h : Fine (around V z) γ) {t : ℝ}
    (ht : t ∈ Alive (around V z) γ) (k φ : ℝ) : (Passage.ray V z γ k φ).pos t ≠ z := by
  show (Passage.fromRay V z γ (.flow k 0 0) φ 0).pos t ≠ z
  rw [h.pos_eq ht]
  intro h0
  exact h.ne_zero ht (by simpa using h0)

theorem Fine.ray_atPoint {V : Window} {z : ℂ} {γ : Ray} (h : Fine (around V z) γ) {t : ℝ}
    (ht : t ∈ Alive (around V z) γ) (k φ : ℝ) :
    Ray.atPoint V z γ t = (Passage.ray V z γ k φ).pos t :=
  h.atPoint_eq (p := .flow k 0 0) (θ := φ) (j := 0) ht

theorem exists_dense_seeds (V : Window) (hV : (points V).Nonempty) :
    ∃ z : ℕ → ℂ, denseList V z := by
  have h0 : denseList (⊤ : Window) (TopologicalSpace.denseSeq ℂ) :=
    ⟨fun _ _ => trivial, fun w _ => TopologicalSpace.denseRange_denseSeq ℂ w⟩
  obtain ⟨z, hz, -⟩ := exists_seeds h0 le_top hV
  exact ⟨z, hz⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The second clause on one disc.** -/
theorem local_pair (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) {p : Seed}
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
        LocalRule p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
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
          LocalRule p.q T (restrictField (ballWin (ratC q') ρ') w.1.2.1)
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
      filter_upwards [helpers_rule h275 C₂.mY C₁.mY C₂.lY C₁.lY C₂.fam C₁.fam hT hB (i₀ := i₀)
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
  refine pair_det (O' := Metric.ball q (ρ / 4)) b6'.isPath b7'.isPath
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
    refine ⟨ballWin (ratC q') ρ', hB.trans hO₁, ?_⟩
    rw [← e₀]
    exact b3 i₀ i₁ q' ρ' N₀ N₁ d1 (fun w hw => (d2 hw).1) d3 d5 (e₀.trans e₁.symm) s' t' hfr
      (by rw [points_ball]; exact d4) hN₀ hN₁

end IGBlueprint.Lib.N28_2Fin
