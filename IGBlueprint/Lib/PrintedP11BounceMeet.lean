import IGBlueprint.Lib.PrintedP8dEvery

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P11Bounce

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedP8d IGBlueprint.PrintedIV IGBlueprint.PrintedIV.P8d

/-- **The contact rule between two lines from the singularity**, on one disc and one sheet. -/
theorem two_lines_rule_disc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {p : Seed} {h : Ω → Fld b.U} (hp : p.good)
    (hk : p.q < 4) (hb : b.fits p) (hl : HasLawOn P h b.law) (θ₁ θ₂ : ℝ) (γ₁ γ₂ : Ω → Ray)
    (hr₁ : RaySample b p P 0 θ₁ h γ₁) (hr₂ : RaySample b p P 0 θ₂ h γ₂) (l : Sheet)
    (hlz : l.z = 0) {q : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (hqU : Metric.closedBall q ρ ⊆ points b.U)
    (o : l.over (ballWin q ρ)) (m n : ℤ) :
    ∀ᵐ x ∂P, ∀ s t : ℝ,
      let a := Passage.fromRay b.U 0 (γ₁ x) p θ₁ m
      let c := Passage.fromRay b.U 0 (γ₂ x) p θ₂ n
      a.localArc s → c.localArc t → a.pos s = c.pos t → a.pos s ∈ Metric.ball q (ρ / 4) →
        l.marked b.U (γ₁ x) s m → l.marked b.U (γ₂ x) t n →
          Meet p.q a c s t ∧ Meet p.q c a t s := by
  classical
  obtain ⟨lz, llog⟩ := l
  obtain rfl : lz = 0 := hlz
  set l : Sheet := ⟨0, llog⟩ with hld
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  set V0 := ballWin q ρ with hVd
  set O₁ := ballWin q (ρ / 2) with hOd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ0
  have hVU : V0 ≤ b.U := by
    show points V0 ⊆ points b.U
    rw [hVd, points_ball]; exact Metric.ball_subset_closedBall.trans hqU
  have hOV : insideCompactly O₁ V0 := inside_disc (by linarith)
  have hOV' : O₁ ≤ V0 := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points O₁).Nonempty := (disc_facts (q := q) (half_pos hρ0)).1.1
  have hsub : Metric.ball q (ρ / 4) ⊆ points O₁ := by
    rw [hOd, points_ball]; exact Metric.ball_subset_ball (by linarith)
  rcases le_or_gt (avoid p.q) p.ρ with hav | hρ
  · have S1 : OnSheet P p.q b p θ₁ h γ₁ V0 l := ⟨hp, rfl, hb, hl, hr₁, hVU, o⟩
    have S2 : OnSheet P p.q b p θ₂ h γ₂ V0 l := ⟨hp, rfl, hb, hl, hr₂, hVU, o⟩
    have n1 := frozen27_5 P p.q V0 b b p p l l θ₁ θ₂ h h γ₁ γ₂ hk' inferInstance S1 S2 (fun _ => univ)
      (fun _ _ => ae_of_all _ fun _ => trivial)
    have n2 := frozen27_5 P p.q V0 b b p p l l θ₂ θ₁ h h γ₂ γ₁ hk' inferInstance S2 S1 (fun _ => univ)
      (fun _ _ => ae_of_all _ fun _ => trivial)
    filter_upwards [n1, n2, ae_fresh_of_avoid hp hk hb hav hl hr₁,
      ae_fresh_of_avoid hp hk hb hav hl hr₂] with x e1 e2 f1 f2 s t a c ha hc hpos hx m1 m2
    have hB : a.pos s ∈ points V0 := hOV' (hsub hx)
    have r1 := e1 rfl m n s t ⟨f1 m s ha, f2 n t hc, hpos⟩ hB m1 m2
    have r2 := e2 rfl n m t s ⟨f2 n t hc, f1 m s ha, hpos.symm⟩ (hpos ▸ hB) m2 m1
    exact ⟨⟨r1.1, fun h => (r1.2.1 h).2⟩, ⟨r2.1, fun h => (r2.2.1 h).2⟩⟩
  have h22 : IGBlueprint.Lib.N25_6Fin.Frozen22_1 := @IGBlueprint.Lib.N22_1Fin.n22_1_of
  have h23 : Frozen23_1 := @IGBlueprint.Lib.N23_1Fin.n23_1
  have h275 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have hPe : Persistence p.q := IGBlueprint.Lib.N28_2Closing.persistence_open hk'
    (IGBlueprint.Lib.N28_2Proof.cone_land hk') (IGBlueprint.Lib.N28_2P9.gate_ahead hk')
  have hCo : ConicalHelpers p.q := IGBlueprint.Lib.N27_5Cnl.conicalHelpers hk'
  have hσ := σ_ne hp hk
  have hχ : chi p.q ≠ 0 := hσ
  obtain ⟨z', hz⟩ := exists_dense_seeds V0 g1.1
  have hzV : ∀ i, z' i ∈ points V0 := fun i => hz.1 (mem_range_self i)
  have hOU : O₁ ≤ b.U := hOV'.trans hVU
  have S1 : OnSheet P p.q b p θ₁ h γ₁ O₁ l := ⟨hp, rfl, hb, hl, hr₁, hOU, over_mono hOV' o⟩
  have S2 : OnSheet P p.q b p θ₂ h γ₂ O₁ l := ⟨hp, rfl, hb, hl, hr₂, hOU, over_mono hOV' o⟩
  obtain ⟨Λ1, J1, C1, j1, back1, -⟩ := exists_cast h22 hk S1 o g1 g2 g3 hVU hOne hOV hzV
    (θ₁ + m * p.r / p.σ) (J₀ := P) measurable_id Measure.map_id
  have := C1.prob
  have : IsProbabilityMeasure Λ1 := C1.fam.2.2.1
  obtain ⟨Λ2, J2, C2, j2, back2, -⟩ := exists_cast h22 hk S2 o g1 g2 g3 hVU hOne hOV hzV
    (θ₂ + n * p.r / p.σ) (J₀ := J1) (X := Prod.fst) measurable_fst j1
  have := C2.prob
  have : IsProbabilityMeasure Λ2 := C2.fam.2.2.1
  have q1 := C1.rep h22 h23 h275 hPe hCo hρ rfl hz m (period_ratio hσ θ₁ m)
  have q2 := C2.rep h22 h23 h275 hPe hCo hρ rfl hz n (period_ratio hσ θ₂ n)
  have pull : ∀ {Q : Ω × Std V0 → Prop}, (∀ᵐ v ∂J1, Q v) → ∀ᵐ v ∂J2, Q v.1 := fun {Q} hQ => by
    rw [← j2] at hQ
    exact ae_of_ae_map measurable_fst.aemeasurable hQ
  have hg : Measurable fun v : (Ω × Std V0) × Std V0 => (v.1.2, v.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hg' : Measurable fun v : (Ω × Std V0) × Std V0 => (v.2, v.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hY1 : J2.map (fun v => v.1.2) ≪ Λ1 := by
    have e : J2.map (fun v => v.1.2) = J1.map Prod.snd := by
      rw [← j2, Measure.map_map measurable_snd measurable_fst]; rfl
    rw [e]; exact C1.lY
  have m1 : (J2.map fun v => (v.1.2, v.2)).map Prod.fst ≪ Λ1 := by
    rw [Measure.map_map measurable_fst hg]; exact hY1
  have m2 : (J2.map fun v => (v.1.2, v.2)).map Prod.snd ≪ Λ2 := by
    rw [Measure.map_map measurable_snd hg]; exact C2.lY
  have m3 : (J2.map fun v => (v.2, v.1.2)).map Prod.fst ≪ Λ2 := by
    rw [Measure.map_map measurable_fst hg']; exact C2.lY
  have m4 : (J2.map fun v => (v.2, v.1.2)).map Prod.snd ≪ Λ1 := by
    rw [Measure.map_map measurable_snd hg']; exact hY1
  -- the seed flows of the two copies keep the rule, in both orders
  have key : ∀ᵐ v ∂J2, ∀ (i₀ i₁ : ℕ) (q' : ℚ × ℚ) (ρ' : ℚ) (N₀ N₁ : ℤ), 0 < (ρ' : ℝ) →
      Metric.ball (ratC q') ρ' ⊆ points O₁ → z' i₀ ∉ Metric.ball (ratC q') ρ' →
      z' i₁ ∉ Metric.ball (ratC q') ρ' →
      restrictField (ballWin (ratC q') ρ') v.1.2.1 =
        restrictField (ballWin (ratC q') ρ') v.2.1 →
      ∀ (s t : ℝ),
        let d := Passage.ray V0 (z' i₀) (raysOf v.1.2 i₀) p.q (θ₁ + m * p.r / p.σ)
        let e := Passage.ray V0 (z' i₁) (raysOf v.2 i₁) p.q (θ₂ + n * p.r / p.σ)
        (discSheet (z' i₀) (ratC q') N₀).marked V0 (raysOf v.1.2 i₀) s 0 →
        (discSheet (z' i₁) (ratC q') N₁).marked V0 (raysOf v.2 i₁) t 0 →
          (d.freshAt e s t → d.pos s ∈ points (ballWin (ratC q') ρ') → Meet p.q d e s t) ∧
          (e.freshAt d t s → e.pos t ∈ points (ballWin (ratC q') ρ') → Meet p.q e d t s) := by
    refine ae_all_iff.2 fun i₀ => ae_all_iff.2 fun i₁ => ae_all_iff.2 fun q' =>
      ae_all_iff.2 fun ρ' => ae_all_iff.2 fun N₀ => ae_all_iff.2 fun N₁ => ?_
    by_cases hc : 0 < (ρ' : ℝ) ∧ Metric.ball (ratC q') ρ' ⊆ points O₁ ∧
        z' i₀ ∉ Metric.ball (ratC q') ρ' ∧ z' i₁ ∉ Metric.ball (ratC q') ρ'
    swap
    · exact ae_of_all _ fun v a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    set B := ballWin (ratC q') ρ' with hBd
    have hBO : B ≤ O₁ := by
      show points B ⊆ points O₁
      rw [hBd, points_ball]; exact c2
    have hB0 : B ≤ V0 := hBO.trans hOV'
    have o1 : (discSheet (z' i₀) (ratC q') N₀).over B := discSheet_over c1 c3 N₀
    have o2 : (discSheet (z' i₁) (ratC q') N₁).over B := discSheet_over c1 c4 N₁
    have a := flows_rule hk' g1 g2 C1.fam C2.fam m1 m2 hB0 hB0
      (j1 := discSheet (z' i₀) (ratC q') N₀) (j2 := discSheet (z' i₁) (ratC q') N₁)
      (i1 := i₀) (i2 := i₁) rfl o1 rfl o2 0
    have a' := flows_rule hk' g1 g2 C2.fam C1.fam m3 m4 hB0 hB0
      (j1 := discSheet (z' i₁) (ratC q') N₁) (j2 := discSheet (z' i₀) (ratC q') N₀)
      (i1 := i₁) (i2 := i₀) rfl o2 rfl o1 0
    filter_upwards [ae_of_ae_map hg.aemeasurable a, ae_of_ae_map hg'.aemeasurable a']
      with v hv hv' _ _ _ _ hfield s t d e k1 k2
    have e1 := hv (hfield.trans (IGBlueprint.Lib.N25_2Pin.shift_zero _).symm) 0 0 s t
    have e2 := hv' (hfield.symm.trans (IGBlueprint.Lib.N25_2Pin.shift_zero _).symm) 0 0 t s
    dsimp only at e1 e2
    simp only [add_zero] at e1 e2
    refine ⟨fun c5 c6 => ?_, fun c5 c6 => ?_⟩
    · have LR := e1 c5 c6 k1 k2
      exact ⟨LR.1, fun h => (LR.2.1 h).2⟩
    · have LR := e2 c5 c6 k2 k1
      exact ⟨LR.1, fun h => (LR.2.1 h).2⟩
  have all2 := back2 _ ((pull (q1.and (C1.field.and ((C1.fine_left h22 h23 C1.fam.1.2).and
    (C1.fine_right h22 h23))))).and (q2.and (key.and (C2.field.and
      ((C2.fine_left h22 h23 C2.fam.1.2).and (C2.fine_right h22 h23))))))
  have all1 := back1 _ all2
  refine all1.mono fun x ⟨y1, y2, ⟨b1, b3, b5, b6⟩, c1, key, c3, c5, c6⟩ => ?_
  intro s t a c ha hc hpos hx mk1 mk2
  have b5' : Fine (around b.U 0) (γ₁ x) := b5
  have c5' : Fine (around b.U 0) (γ₂ x) := c5
  have hap : IsPath a := b5'.isPath
  have hcp : IsPath c := c5'.isPath
  have hsA : s ∈ a.I := localArc_mem ha
  have htA : t ∈ c.I := localArc_mem hc
  have q1a := b1 s hsA mk1 _ Metric.isOpen_ball hsub hx
  have q2a := c1 t htA mk2 _ Metric.isOpen_ball hsub (hpos ▸ hx)
  obtain ⟨i₀, r1, u1, τ, h1, h2, -, h4, h5, -⟩ := q1a
  obtain ⟨i₁, r2, u2, τ', h1', h2', -, h4', h5', -⟩ := q2a
  set d := Passage.ray V0 (z' i₀) (raysOf y1 i₀) p.q (θ₁ + m * p.r / p.σ) with hdd
  set e := Passage.ray V0 (z' i₁) (raysOf y2 i₁) p.q (θ₂ + n * p.r / p.σ) with hed
  have hsm : s ∈ Icc r1 u1 := ⟨h1.le, h2.le⟩
  have htm : t ∈ Icc r2 u2 := ⟨h1'.le, h2'.le⟩
  have hdf : d.fresh (τ s) := h5.2.2 _ (h4.maps hsm)
  have hef : e.fresh (τ' t) := h5'.2.2 _ (h4'.maps htm)
  have hdI : τ s ∈ d.I := hdf.2.1.1
  have heI : τ' t ∈ e.I := hef.2.1.1
  have hdp : IsPath d := (b6 i₀).isPath
  have hep : IsPath e := (c6 i₁).isPath
  have hdpos : d.pos (τ s) = a.pos s := h4.pos s hsm
  have hepos : e.pos (τ' t) = c.pos t := h4'.pos t htm
  have hde : d.pos (τ s) = e.pos (τ' t) := hdpos.trans (hpos.trans hepos.symm)
  have n0 : d.pos (τ s) ≠ z' i₀ := Fine.ray_ne (b6 i₀) hdI _ _
  have n1 : d.pos (τ s) ≠ z' i₁ := hde ▸ Fine.ray_ne (c6 i₁) heI _ _
  obtain ⟨q', ρ', d1, d2, d3, d4⟩ := exists_ratball (O₁.isOpen.inter isOpen_compl_singleton)
    (⟨by rw [hdpos]; exact hsub hx, n1⟩ : _ ∈ points O₁ ∩ {z' i₁}ᶜ) n0
  have d5 : z' i₁ ∉ Metric.ball (ratC q') ρ' := fun h0 => (d2 h0).2 rfl
  have d6 : Metric.ball (ratC q') ρ' ⊆ points O₁ := fun w hw => (d2 hw).1
  obtain ⟨N₀, hN₀⟩ := exists_marked d1 d3 (b6 i₀) hdI (by
    rw [points_ball]
    exact (Fine.ray_atPoint (b6 i₀) hdI p.q (θ₁ + m * p.r / p.σ)).symm ▸ d4) 0
  obtain ⟨N₁, hN₁⟩ := exists_marked d1 d5 (c6 i₁) heI (by
    rw [points_ball]
    exact (Fine.ray_atPoint (c6 i₁) heI p.q (θ₂ + n * p.r / p.σ)).symm ▸ hde ▸ d4) 0
  have hBO : ballWin (ratC q') ρ' ≤ O₁ := by
    show points (ballWin (ratC q') ρ') ⊆ points O₁
    rw [points_ball]; exact d6
  have e₀ : restrictField (ballWin (ratC q') ρ') y1.1 =
      restrictField (ballWin (ratC q') ρ') y2.1 := by
    have k1 := congrArg (restrictField (ballWin (ratC q') ρ')) b3
    rw [restrict_restrict hBO hOV'] at k1
    have k2 := congrArg (restrictField (ballWin (ratC q') ρ')) c3
    rw [restrict_restrict hBO hOV'] at k2
    exact k1.trans k2.symm
  have k := key i₀ i₁ q' ρ' N₀ N₁ d1 d6 d3 d5 e₀ (τ s) (τ' t) hN₀ hN₁
  have hdB : d.pos (τ s) ∈ points (ballWin (ratC q') ρ') := by rw [points_ball]; exact d4
  have mde : Meet p.q d e (τ s) (τ' t) := k.1 ⟨hdf, hef, hde⟩ hdB
  have med : Meet p.q e d (τ' t) (τ s) := k.2 ⟨hef, hdf, hde.symm⟩ (hde ▸ hdB)
  have hnear : Arg.Near a d p.q s (τ s) := ⟨r1, u1, τ, h1, h2, rfl, h4⟩
  have hnear' : Arg.Near c e p.q t (τ' t) := ⟨r2, u2, τ', h1', h2', rfl, h4'⟩
  exact ⟨Arg.meet_near hχ hdp hap hep hcp hdI hsA heI htA hnear hnear' mde,
    Arg.meet_near hχ hep hcp hdp hap heI htA hdI hsA hnear' hnear med⟩

/-- **The contact rule between two lines from the singularity** at every contact of the
logarithms where both are simple arcs. -/
theorem two_lines_rule_log {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {p : Seed} {h : Ω → Fld b.U} (hp : p.good)
    (hk : p.q < 4) (hb : b.fits p) (hl : HasLawOn P h b.law) (θ₁ θ₂ : ℝ) (γ₁ γ₂ : Ω → Ray)
    (hr₁ : RaySample b p P 0 θ₁ h γ₁) (hr₂ : RaySample b p P 0 θ₂ h γ₂) :
    ∀ᵐ x ∂P, Fine (around b.U 0) (γ₁ x) → Fine (around b.U 0) (γ₂ x) → ∀ (m n : ℤ) (s t : ℝ),
      let a := Passage.fromRay b.U 0 (γ₁ x) p θ₁ m
      let c := Passage.fromRay b.U 0 (γ₂ x) p θ₂ n
      a.localArc s → c.localArc t →
        deck m (Ray.logPath (around b.U 0) (γ₁ x) s) =
          deck n (Ray.logPath (around b.U 0) (γ₂ x) t) →
          Meet p.q a c s t ∧ Meet p.q c a t s := by
  classical
  have disc : ∀ᵐ x ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (N m n : ℤ), 0 < (ρ : ℝ) →
      Metric.closedBall (ratC q) ρ ⊆ points b.U → (0 : ℂ) ∉ Metric.ball (ratC q) ρ →
      ∀ s t : ℝ,
      let a := Passage.fromRay b.U 0 (γ₁ x) p θ₁ m
      let c := Passage.fromRay b.U 0 (γ₂ x) p θ₂ n
      a.localArc s → c.localArc t → a.pos s = c.pos t → a.pos s ∈ Metric.ball (ratC q) (ρ / 4) →
        (discSheet 0 (ratC q) N).marked b.U (γ₁ x) s m →
        (discSheet 0 (ratC q) N).marked b.U (γ₂ x) t n →
          Meet p.q a c s t ∧ Meet p.q c a t s := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N =>
      ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ points b.U ∧
        (0 : ℂ) ∉ Metric.ball (ratC q) ρ
    · filter_upwards [two_lines_rule_disc hp hk hb hl θ₁ θ₂ γ₁ γ₂ hr₁ hr₂
        (discSheet 0 (ratC q) N) rfl hc.1 hc.2.1 (discSheet_over hc.1 hc.2.2 N) m n]
        with x hx _ _ _ using hx
    · exact ae_of_all _ fun x a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [disc] with x hx f1 f2 m n s t a c ha hc hlog
  have hsA : s ∈ a.I := localArc_mem ha
  have htA : t ∈ c.I := localArc_mem hc
  have hpos : a.pos s = c.pos t := by
    show Complex.exp (deck m (Ray.logPath (around b.U 0) (γ₁ x) s)) + 0 =
      Complex.exp (deck n (Ray.logPath (around b.U 0) (γ₂ x) t)) + 0
    rw [hlog]
  have h0 : a.pos s ≠ 0 := by
    show Complex.exp _ + 0 ≠ 0
    rw [add_zero]; exact Complex.exp_ne_zero _
  have e1 : Ray.atPoint b.U 0 (γ₁ x) s = a.pos s := f1.ray_atPoint hsA p.q θ₁ |>.trans (by
    show Complex.exp (deck 0 _) + 0 = Complex.exp (deck m _) + 0
    rw [IGBlueprint.Lib.N29_11.exp_deck, IGBlueprint.Lib.N29_11.exp_deck])
  have e2 : Ray.atPoint b.U 0 (γ₂ x) t = c.pos t := f2.ray_atPoint htA p.q θ₂ |>.trans (by
    show Complex.exp (deck 0 _) + 0 = Complex.exp (deck n _) + 0
    rw [IGBlueprint.Lib.N29_11.exp_deck, IGBlueprint.Lib.N29_11.exp_deck])
  have hU : a.pos s ∈ points b.U := by
    rw [← e1]
    have h1 := f1.walks.pos_mem hsA
    show IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ₁ x) s + 0 ∈ points b.U
    by_cases hT : b.U = ⊤
    · rw [hT]; trivial
    · rw [IGBlueprint.Lib.N25_6Fin.points_around hT] at h1
      simpa using h1
  obtain ⟨q, ρ, h2, h3, h4, h5⟩ := exists_ratball4 b.U.isOpen hU h0
  obtain ⟨N, hN⟩ := exists_marked (z := 0) h2 h4 f1 hsA (by
    rw [points_ball, e1]; exact Metric.ball_subset_ball (by linarith) h5) m
  have hN' : (discSheet 0 (ratC q) N).marked b.U (γ₂ x) t n := by
    show (discSheet 0 (ratC q) N).log (Ray.atPoint b.U 0 (γ₂ x) t) = _
    rw [e2, ← hpos, ← e1]
    exact hN.trans hlog
  exact hx q ρ N m n h2 h3 h4 s t ha hc hpos h5 hN hN'

end IGBlueprint.Lib.P11Bounce
