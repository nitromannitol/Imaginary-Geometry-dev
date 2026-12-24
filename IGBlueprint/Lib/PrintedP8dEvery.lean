import IGBlueprint.Lib.PrintedP8dZero
import IGBlueprint.Lib.N28_2Closing
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N28_2P9
import IGBlueprint.Lib.N27_5CnlAll
import IGBlueprint.Lib.N30_1FinFamily
import IGBlueprint.Lib.N25_2Pin

/-!
# The contact rule at every contact

`conic_zero_off_rule_every`: the rule of `conic_zero_off_rule` at every time pair at which both
lines are simple arcs, fresh or not. Where `ρ < avoid`, the line from `0` is followed near the
contact by flow lines from seeds of a small disc, and these keep the rule with the seed flows of
the other line. Where `avoid ≤ ρ`, the line from `0` is simple and every visit is fresh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedP8d

/-- Where `avoid ≤ ρ` the line from `0` is simple: a visit with a simple arc is fresh. -/
theorem ae_fresh_of_avoid {b : Background} {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (hav : avoid p.q ≤ p.ρ) {W : Type} [MeasurableSpace W] {J : Measure W}
    [IsProbabilityMeasure J] {h : W → Fld b.U} {θ : ℝ} {γ : W → Ray}
    (hl : HasLawOn J h b.law) (hr : RaySample b p J 0 θ h γ) :
    ∀ᵐ w ∂J, ∀ (m : ℤ) (s : ℝ), (Passage.fromRay b.U 0 (γ w) p θ m).localArc s →
      (Passage.fromRay b.U 0 (γ w) p θ m).fresh s := by
  classical
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  obtain ⟨F, hF⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good @h27 h28 hp hk
  have hG := IGBlueprint.Lib.N29_8Prop.planeGraph_of @h27 h28 hp hk
  have hQ : ∀ᵐ g ∂plaw p, Function.Injective (IGBlueprint.Lib.N30_1Fin.rp F 0 θ g).η ∧
      IGBlueprint.Lib.N28_4Fin.Nice (IGBlueprint.Lib.N30_1Fin.rp F 0 θ g) := by
    filter_upwards [IGBlueprint.Lib.N30_1Fin.ae_rp hp hF 0 θ
        (IGBlueprint.Lib.N23_1.ae_simple_lift_of_avoid hp hk hav),
      IGBlueprint.Lib.N30_1Fin.ae_rp_nice hp hk hF 0 θ] with g h1 h2 using ⟨h1.2.1, h2⟩
  have main : ∀ᵐ w ∂J, Fine (around b.U 0) (γ w) ∧ ∀ T : ℝ, Ray.live (around b.U 0) (γ w) T →
      ∃ e : PlaneRay, Function.Injective e.η ∧
        ∀ q ≤ T, e.η q = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ w) q := by
    rcases IGBlueprint.Lib.N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
    · have hh : HasLawOn J h (gffLaw U m) :=
        ⟨hl.1, hl.2.trans (ite_eq_right hU : (Background.proper U m).law = gffLaw U m)⟩
      filter_upwards [IGBlueprint.Lib.N30_1Fin.ae_proper (n := 1) (γ := fun w _ => γ w)
        (z := fun _ => 0) (θ := fun _ => θ) hp hk hG hF h1 hU h3 h2 hh (fun _ => hr)
        (Q := fun e => Function.Injective (e 0).η) (hQ.mono fun _ hg => hg.1)] with w hw
      refine ⟨hw.1 0, fun T hT => ?_⟩
      obtain ⟨e, he, h4⟩ := hw.2 (fun _ => T) (fun _ => hT)
      exact ⟨e 0, he, h4 0⟩
    · have hQ' := hQ
      rw [show plaw p = J.map h from hl.2.symm] at hQ'
      filter_upwards [ae_of_ae_map hl.1 hQ',
        IGBlueprint.Lib.N30_1Fin.sample_read hF hr] with w h1 h2
      obtain ⟨j, hj⟩ := h2
      refine ⟨?_, fun T _ => ⟨_, h1.1, fun q _ => ?_⟩⟩
      · show Fine (around ⊤ 0) (γ w)
        rw [hj]; exact h1.2.fine j 0
      · show _ = IGBlueprint.Lib.N25_6Fin.posAt (around ⊤ 0) (γ w) q
        rw [hj, h1.2.posAt]
  filter_upwards [main] with w ⟨hf, hw⟩ m s hs
  set A := Passage.fromRay b.U 0 (γ w) p θ m with hA
  have hAp : IsPath A := hf.isPath
  obtain ⟨d, hd, hI, -, hinj, -⟩ := hs
  have hsI : s ∈ A.I := hI ⟨by linarith, by linarith⟩
  have hrI : s - d ∈ A.I := hI ⟨le_rfl, by linarith⟩
  refine fresh_of hAp (r := s - d) (by linarith) hrI hsI
    (hinj.mono (Icc_subset_Icc le_rfl (by linarith))) fun he => ?_
  rcases hf.earlier_subset (p := p) (θ := θ) (j := m) hrI he with h0 | ⟨q, hq, hqs⟩
  · exact Complex.exp_ne_zero (deck m (Ray.logPath (around b.U 0) (γ w) s))
      ((add_zero _).symm.trans h0)
  · obtain ⟨e, he, h4⟩ := hw s hsI
    have hqs' : q ≤ s := le_trans hq (by linarith)
    have hqI : q ∈ A.I := low_alive (show s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U 0) (γ w) from hsI) hqs'
    have h5 : ∀ t ∈ A.I, A.pos t = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ w) t := by
      intro t ht
      have := hf.pos_eq (p := p) (θ := θ) (j := m) ht
      rwa [add_zero] at this
    have h6 : q = s := he (by rw [h4 q hqs', h4 s le_rfl, ← h5 q hqI, ← h5 s hsI]; exact hqs)
    have : q ≤ s - d := hq
    linarith

/-- The rule between a conic line from the cone and the seed flows of a disc chart, at contacts in
a small disc: the line need only be a simple arc, the seed flow must be fresh. -/
theorem rule_line_disc {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (hρ : p.ρ < avoid p.q) (H : DiskSeeds J b p φ h V z Λ Y) (θ : ℝ) (γ : W → Ray)
    (hr : RaySample b p J 0 θ h γ) {L : Lab} (hL : L.ok b.U) (m : ℤ) {q : ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hqO : Metric.closedBall q ρ ⊆ points L.win) :
    ∀ᵐ w ∂J, ∀ (i : ℕ) (n : ℤ) (s t : ℝ),
      let M := Passage.fromRay b.U 0 (γ w) p θ m
      let c := seedLine p.q φ (z L i) (Y L w) i n
      M.localArc s → c.fresh t → M.pos s = c.pos t → M.pos s ∈ Metric.ball q (ρ / 4) →
        L.sh.marked b.U (γ w) s m → Meet p.q M c s t ∧ Meet p.q c M t s := by
  classical
  have := H.prob
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have h22 : IGBlueprint.Lib.N25_6Fin.Frozen22_1 := @IGBlueprint.Lib.N22_1Fin.n22_1_of
  have h23 : Frozen23_1 := @IGBlueprint.Lib.N23_1Fin.n23_1
  have h275 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have hPe : Persistence p.q := IGBlueprint.Lib.N28_2Closing.persistence_open hk'
    (IGBlueprint.Lib.N28_2Proof.cone_land hk') (IGBlueprint.Lib.N28_2P9.gate_ahead hk')
  have hCo : ConicalHelpers p.q := IGBlueprint.Lib.N27_5Cnl.conicalHelpers hk'
  have hσ := σ_ne hp hk
  have hχ : chi p.q ≠ 0 := hσ
  obtain ⟨g1L, g2L, hLV⟩ := H.disc L hL
  have f := H.family L hL
  have : IsProbabilityMeasure (Λ L) := f.2.2.1
  set V0 := ballWin q ρ with hVd
  set O₁ := ballWin q (ρ / 2) with hOd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ0
  have hVO : V0 ≤ L.win := by
    show points V0 ⊆ points L.win
    rw [hVd, points_ball]; exact Metric.ball_subset_closedBall.trans hqO
  have hOV : insideCompactly O₁ V0 := inside_disc (by linarith)
  have hOV' : O₁ ≤ V0 := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points O₁).Nonempty := (disc_facts (q := q) (half_pos hρ0)).1.1
  have hO₁ : O₁ ≤ L.win := hOV'.trans hVO
  obtain ⟨z', hz⟩ := exists_dense_seeds V0 g1.1
  have hzV : ∀ i, z' i ∈ points V0 := fun i => hz.1 (mem_range_self i)
  have hS : OnSheet J p.q b p θ h γ O₁ L.sh :=
    ⟨hp, rfl, hb, H.law, hr, hO₁.trans hL.le, over_mono hO₁ hL.over⟩
  obtain ⟨Λc, J1, C, j1, back, -⟩ := exists_cast h22 hk hS (over_mono hVO hL.over) g1 g2 g3
    (hVO.trans hL.le) hOne hOV hzV (θ + m * p.r / p.σ) (J₀ := J) measurable_id Measure.map_id
  have := C.prob
  have : IsProbabilityMeasure Λc := C.fam.2.2.1
  have r := C.rep h22 h23 h275 hPe hCo hρ rfl hz m (period_ratio hσ θ m)
  have hfineS : ∀ᵐ w ∂J, ∀ i, Fine (around (V L) (z L i)) (raysOf (Y L w) i) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := ae_fine h22 h23 (IGBlueprint.Lib.N26_1Fin.flow_good p.q f.1) f.1.2 f.2.1
      (f.2.2.2.2.1 i)
    exact ae_of_ae_map (H.measurable L).aemeasurable ((H.ac L hL).ae_le h1)
  have pull : ∀ {Q : W → Prop}, (∀ᵐ x ∂J, Q x) → ∀ᵐ v ∂J1, Q v.1 := fun {Q} hQ => by
    rw [← j1] at hQ
    exact ae_of_ae_map measurable_fst.aemeasurable hQ
  have hg : Measurable fun v : W × Std V0 => (v.2, Y L v.1) :=
    measurable_snd.prodMk ((H.measurable L).comp measurable_fst)
  have hg' : Measurable fun v : W × Std V0 => (Y L v.1, v.2) :=
    ((H.measurable L).comp measurable_fst).prodMk measurable_snd
  have hY : J1.map (fun v => Y L v.1) ≪ Λ L := by
    have e : J1.map (fun v => Y L v.1) = J.map (Y L) := by
      rw [← j1, Measure.map_map (H.measurable L) measurable_fst]; rfl
    rw [e]; exact H.ac L hL
  have m1 : (J1.map fun v => (v.2, Y L v.1)).map Prod.fst ≪ Λc := by
    rw [Measure.map_map measurable_fst hg]; exact C.lY
  have m2 : (J1.map fun v => (v.2, Y L v.1)).map Prod.snd ≪ Λ L := by
    rw [Measure.map_map measurable_snd hg]; exact hY
  have m3 : (J1.map fun v => (Y L v.1, v.2)).map Prod.fst ≪ Λ L := by
    rw [Measure.map_map measurable_fst hg']; exact hY
  have m4 : (J1.map fun v => (Y L v.1, v.2)).map Prod.snd ≪ Λc := by
    rw [Measure.map_map measurable_snd hg']; exact C.lY
  -- the helpers and the seed flows keep the rule, in both orders
  have key : ∀ᵐ v ∂J1, ∀ (i₀ i : ℕ) (q' : ℚ × ℚ) (ρ' : ℚ) (N₀ N₁ : ℤ), 0 < (ρ' : ℝ) →
      Metric.ball (ratC q') ρ' ⊆ points O₁ → z' i₀ ∉ Metric.ball (ratC q') ρ' →
      z L i ∉ Metric.ball (ratC q') ρ' →
      restrictField (ballWin (ratC q') ρ') v.2.1 =
        restrictField (ballWin (ratC q') ρ') (Y L v.1).1 →
      ∀ (n : ℤ) (s t : ℝ),
        let d := Passage.ray V0 (z' i₀) (raysOf v.2 i₀) p.q (θ + m * p.r / p.σ)
        let c := seedLine p.q φ (z L i) (Y L v.1) i n
        (discSheet (z' i₀) (ratC q') N₀).marked V0 (raysOf v.2 i₀) s 0 →
        (discSheet (z L i) (ratC q') N₁).marked (V L) (raysOf (Y L v.1) i) t n →
          (d.freshAt c s t → d.pos s ∈ points (ballWin (ratC q') ρ') → Meet p.q d c s t) ∧
          (c.freshAt d t s → c.pos t ∈ points (ballWin (ratC q') ρ') → Meet p.q c d t s) := by
    refine ae_all_iff.2 fun i₀ => ae_all_iff.2 fun i => ae_all_iff.2 fun q' =>
      ae_all_iff.2 fun ρ' => ae_all_iff.2 fun N₀ => ae_all_iff.2 fun N₁ => ?_
    by_cases hc : 0 < (ρ' : ℝ) ∧ Metric.ball (ratC q') ρ' ⊆ points O₁ ∧
        z' i₀ ∉ Metric.ball (ratC q') ρ' ∧ z L i ∉ Metric.ball (ratC q') ρ'
    swap
    · exact ae_of_all _ fun v a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    set B := ballWin (ratC q') ρ' with hBd
    have hBO : B ≤ O₁ := by
      show points B ⊆ points O₁
      rw [hBd, points_ball]; exact c2
    have hB0 : B ≤ V0 := hBO.trans hOV'
    have hBL : B ≤ V L := (hBO.trans hO₁).trans hLV
    have o1 : (discSheet (z' i₀) (ratC q') N₀).over B := discSheet_over c1 c3 N₀
    have o2 : (discSheet (z L i) (ratC q') N₁).over B := discSheet_over c1 c4 N₁
    have a := flows_rule hk' g1L g2L C.fam f m1 m2 hB0 hBL
      (j1 := discSheet (z' i₀) (ratC q') N₀) (j2 := discSheet (z L i) (ratC q') N₁)
      (i1 := i₀) (i2 := i) rfl o1 rfl o2 0
    have a' := flows_rule hk' g1 g2 f C.fam m3 m4 hBL hB0
      (j1 := discSheet (z L i) (ratC q') N₁) (j2 := discSheet (z' i₀) (ratC q') N₀)
      (i1 := i) (i2 := i₀) rfl o2 rfl o1 0
    filter_upwards [ae_of_ae_map hg.aemeasurable a, ae_of_ae_map hg'.aemeasurable a']
      with v hv hv' _ _ _ _ hfield n s t d c k1 k2
    have e1 := hv (hfield.trans (IGBlueprint.Lib.N25_2Pin.shift_zero _).symm) 0 n s t
    have e2 := hv' (hfield.symm.trans (IGBlueprint.Lib.N25_2Pin.shift_zero _).symm) n 0 t s
    dsimp only at e1 e2
    simp only [add_zero] at e1 e2
    refine ⟨fun c5 c6 => ?_, fun c5 c6 => ?_⟩
    · have LR := e1 c5 c6 k1 k2
      exact ⟨LR.1, fun h => (LR.2.1 h).2⟩
    · have LR := e2 c5 c6 k2 k1
      exact ⟨LR.1, fun h => (LR.2.1 h).2⟩
  have all := back _ (r.and (key.and (C.field.and ((pull (H.field L hL)).and
    ((C.fine_left h22 h23 C.fam.1.2).and ((C.fine_right h22 h23).and (pull hfineS)))))))
  refine all.mono fun x ⟨y, b1, b2, b3, b4, b5, b6, b7⟩ => ?_
  intro i n s t M c hM hc hpos hsq hmk
  have b5' : Fine (around b.U 0) (γ x) := b5
  have hMp : IsPath M := b5'.isPath
  have hsA : s ∈ M.I := localArc_mem hM
  have htc : t ∈ c.I := hc.2.1.1
  have hcp : IsPath c := (b7 i).isPath
  have hsub : Metric.ball q (ρ / 4) ⊆ points O₁ := by
    rw [hOd, points_ball]; exact Metric.ball_subset_ball (by linarith)
  obtain ⟨i₀, r1, u1, τ, h1, h2, -, h4, h5, -⟩ :=
    b1 s hsA hmk _ Metric.isOpen_ball hsub hsq
  set d := Passage.ray V0 (z' i₀) (raysOf y i₀) p.q (θ + m * p.r / p.σ) with hdd
  have hsm : s ∈ Icc r1 u1 := ⟨h1.le, h2.le⟩
  have hdf : d.fresh (τ s) := h5.2.2 _ (h4.maps hsm)
  have hdI : τ s ∈ d.I := hdf.2.1.1
  have hdp : IsPath d := (b6 i₀).isPath
  have hdpos : d.pos (τ s) = M.pos s := h4.pos s hsm
  have n0 : d.pos (τ s) ≠ z' i₀ := Fine.ray_ne (b6 i₀) hdI _ _
  have hcray : c.pos t = (Passage.ray (V L) (z L i) (raysOf (Y L x) i) p.q φ).pos t := by
    show Complex.exp (deck n (Ray.logPath (around (V L) (z L i)) (raysOf (Y L x) i) t)) + z L i
      = Complex.exp (deck 0 (Ray.logPath (around (V L) (z L i)) (raysOf (Y L x) i) t)) + z L i
    rw [IGBlueprint.Lib.N29_11.exp_deck, IGBlueprint.Lib.N29_11.exp_deck]
  have n1 : d.pos (τ s) ≠ z L i := by
    rw [hdpos, hpos, hcray]
    exact (b7 i).ray_ne htc p.q φ
  obtain ⟨q', ρ', d1, d2, d3, d4⟩ := exists_ratball (O₁.isOpen.inter isOpen_compl_singleton)
    (⟨by rw [hdpos]; exact hsub hsq, n1⟩ : _ ∈ points O₁ ∩ {z L i}ᶜ) n0
  have d5 : z L i ∉ Metric.ball (ratC q') ρ' := fun h0 => (d2 h0).2 rfl
  have d6 : Metric.ball (ratC q') ρ' ⊆ points O₁ := fun w hw => (d2 hw).1
  obtain ⟨N₀, hN₀⟩ := exists_marked d1 d3 (b6 i₀) hdI (by
    rw [points_ball]
    exact (Fine.ray_atPoint (b6 i₀) hdI p.q (θ + m * p.r / p.σ)).symm ▸ d4) 0
  obtain ⟨N₁, hN₁⟩ := exists_marked d1 d5 (b7 i) htc (by
    rw [points_ball, Fine.ray_atPoint (b7 i) htc p.q φ, ← hcray, ← hpos, ← hdpos]
    exact d4) n
  have hBO : ballWin (ratC q') ρ' ≤ O₁ := by
    show points (ballWin (ratC q') ρ') ⊆ points O₁
    rw [points_ball]; exact d6
  have e₀ : restrictField (ballWin (ratC q') ρ') y.1 =
      restrictField (ballWin (ratC q') ρ') (Y L x).1 := by
    have k1 := congrArg (restrictField (ballWin (ratC q') ρ')) b3
    rw [restrict_restrict hBO hOV'] at k1
    have k2 := congrArg (restrictField (ballWin (ratC q') ρ')) b4
    rw [restrict_restrict (hBO.trans hO₁) hLV] at k2
    rw [k1, k2, restrict_field (hBO.trans hO₁) hL.le hL.over]
    exact restrict_field hBO (hO₁.trans hL.le) (over_mono hO₁ hL.over) p (h x)
  have k := b2 i₀ i q' ρ' N₀ N₁ d1 d6 d3 d5 e₀ n (τ s) t hN₀ hN₁
  have hdc : d.pos (τ s) = c.pos t := hdpos.trans hpos
  have hdB : d.pos (τ s) ∈ points (ballWin (ratC q') ρ') := by rw [points_ball]; exact d4
  have mdc : Meet p.q d c (τ s) t := k.1 ⟨hdf, hc, hdc⟩ hdB
  have mcd : Meet p.q c d t (τ s) := k.2 ⟨hc, hdf, hdc.symm⟩ (hdc ▸ hdB)
  have hnear : Arg.Near M d p.q s (τ s) := ⟨r1, u1, τ, h1, h2, rfl, h4⟩
  exact ⟨Arg.meet_near hχ hdp hMp hcp hcp hdI hsA htc htc hnear (Arg.near_refl hcp htc _) mdc,
    Arg.meet_near hχ hcp hcp hdp hMp htc htc hdI hsA (Arg.near_refl hcp htc _) hnear mcd⟩

/-- **The rule between a conic line from the cone and the seed flows**, at every visit of the line
with a simple arc. -/
theorem diskSeeds_rule_line_every {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (H : DiskSeeds J b p φ h V z Λ Y) (θ : ℝ) (γ : W → Ray)
    (hr : RaySample b p J 0 θ h γ) :
    ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ (i : ℕ) (m n : ℤ) (s t : ℝ),
      let M := Passage.fromRay b.U 0 (γ w) p θ m
      let c := seedLine p.q φ (z L i) (Y L w) i n
      M.pos s ∈ points L.win → L.sh.marked b.U (γ w) s m → M.localArc s → c.fresh t →
        M.pos s = c.pos t → Meet p.q M c s t ∧ Meet p.q c M t s := by
  classical
  have := H.prob
  rcases le_or_gt (avoid p.q) p.ρ with hav | hρ
  · filter_upwards [ae_fresh_of_avoid hp hk hb hav H.law hr,
      diskSeeds_rule_line hp hk hb H θ γ hr] with w h1 h2 L hL i m n s t M c hx hmk hM hc hpos
    have h3 := h2 L hL i m n s t hx hmk
    exact ⟨h3.1 ⟨h1 m s hM, hc, hpos⟩, h3.2 ⟨hc, h1 m s hM, hpos.symm⟩⟩
  have disc : ∀ᵐ w ∂J, ∀ (L : Lab) (m : ℤ) (q : ℚ × ℚ) (ρ : ℚ), L.ok b.U → 0 < (ρ : ℝ) →
      Metric.closedBall (ratC q) ρ ⊆ points L.win → ∀ (i : ℕ) (n : ℤ) (s t : ℝ),
      let M := Passage.fromRay b.U 0 (γ w) p θ m
      let c := seedLine p.q φ (z L i) (Y L w) i n
      M.localArc s → c.fresh t → M.pos s = c.pos t → M.pos s ∈ Metric.ball (ratC q) (ρ / 4) →
        L.sh.marked b.U (γ w) s m → Meet p.q M c s t ∧ Meet p.q c M t s := by
    refine ae_all_iff.2 fun L => ae_all_iff.2 fun m => ae_all_iff.2 fun q =>
      ae_all_iff.2 fun ρ => ?_
    by_cases hc : L.ok b.U ∧ 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ points L.win
    · filter_upwards [rule_line_disc hp hk hb hρ H θ γ hr hc.1 m hc.2.1 hc.2.2]
        with w hw _ _ _ using hw
    · exact ae_of_all _ fun w a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [disc] with w hw L hL i m n s t M c hx hmk hM hc hpos
  have h0 : M.pos s ≠ 0 := by
    show Complex.exp _ + 0 ≠ 0
    rw [add_zero]; exact Complex.exp_ne_zero _
  obtain ⟨q, ρ, h2, h3, -, h4⟩ := exists_ratball4 L.win.isOpen hx h0
  exact hw L m q ρ hL h2 h3 i n s t hM hc hpos h4 hmk

/-- **The contact rule at every contact.** A line from `0` (angle `θ`) and a line from `exp u ≠ 0`
(height `v`) of one field. A contact is two times at which the two logarithms agree after `m` turns of
the line from `0`, both lines being simple arcs around their times; neither time need be fresh. One
integer `j` fixes the chosen arguments of the second line. -/
theorem conic_zero_off_rule_every (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, ∃ j : ℤ, ∀ m : ℤ,
      let A := Passage.fromRay b.U 0 (γ x) p θ m
      let F := offGraph b p u v (h x)
      let B : Passage := { F.passage with offset := -v + j * period p.q }
      let z := fun s => deck m (Ray.logPath (around b.U 0) (γ x) s)
      (∀ s t, A.pairedAt B s t → z s = F.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      (∀ s t, B.pairedAt A s t → F.u s = z t →
        (B.sameIn A s t → B.matchedIn A p.q s t ∧ B.matchedOut A p.q s t) ∧
        (¬ B.sameIn A s t → B.rule A p.q s t)) := by
  classical
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have hχ : chi p.q ≠ 0 := by
    have h2 : p.σ ≠ 0 := σ_ne hp hk
    exact fun e => h2 (by simp [Seed.σ, e])
  obtain ⟨V, z0, Λ, J, hfst, hback, H⟩ := exists_diskSeeds b p hp hk hb (v / (sd p.q).σ) P h hl
  have := H.prob
  have hr' : RaySample b p J 0 θ (fun e => h e.1) (fun e => γ e.1) :=
    raySample_comp measurable_fst hfst hr
  have key : ∀ᵐ e ∂J, ∃ j : ℤ, ∀ m : ℤ,
      let A := Passage.fromRay b.U 0 (γ e.1) p θ m
      let F := offGraph b p u v (h e.1)
      let B : Passage := { F.passage with offset := -v + j * period p.q }
      let z := fun s => deck m (Ray.logPath (around b.U 0) (γ e.1) s)
      (∀ s t, A.pairedAt B s t → z s = F.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t)) ∧
      (∀ s t, B.pairedAt A s t → F.u s = z t →
        (B.sameIn A s t → B.matchedIn A p.q s t ∧ B.matchedOut A p.q s t) ∧
        (¬ B.sameIn A s t → B.rule A p.q s t)) := by
    have hfine := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr'
    filter_upwards [hfine, off_integer u v hp hk hb h₀ hu H,
      diskSeeds_rule_line_every hp hk hb H θ (fun e => γ e.1) hr',
      diskSeeds_isPath hp hk H] with e hf hint hrule hpath
    obtain ⟨j, hB, hcov⟩ := hint
    refine ⟨j, fun m => ?_⟩
    intro A F B zz
    have hA : IsPath A := hf.isPath
    -- the mark of the disc on the line from `0`
    have mark : ∀ (L : Lab) (s : ℝ), s ∈ A.I →
        L.sh.log (Complex.exp (zz s)) = zz s → L.sh.marked b.U (γ e.1) s m := by
      intro L s hs hlog
      have h1 : Ray.atPoint b.U 0 (γ e.1) s = Complex.exp (Ray.logPath (around b.U 0) (γ e.1) s) := by
        rw [hf.atPoint_eq (p := p) (θ := θ) (j := 0) hs]
        show Complex.exp (deck 0 (Ray.logPath (around b.U 0) (γ e.1) s)) + 0 = _
        simp [deck]
      have h2 : Complex.exp (zz s) = Complex.exp (Ray.logPath (around b.U 0) (γ e.1) s) := by
        show Complex.exp (deck m _) = _
        rw [deck, Complex.exp_add]
        have : Complex.exp (fullTurn * m * Complex.I) = 1 := by
          rw [show (fullTurn * m * Complex.I : ℂ) = m * (2 * π * Complex.I) by
            simp [fullTurn]; ring]
          exact Complex.exp_int_mul_two_pi_mul_I m
        rw [this, mul_one]
      show L.sh.log (Ray.atPoint b.U 0 (γ e.1) s) = zz s
      rw [h1, ← h2]
      exact hlog
    have posA : ∀ s, A.pos s = Complex.exp (zz s) := fun s => by
      show Complex.exp (deck m (Ray.logPath (around b.U 0) (γ e.1) s)) + 0 = _
      rw [add_zero]
    refine ⟨fun s t hfr hz => ?_, fun s t hfr hz => ?_⟩
    · have hsA : s ∈ A.I := localArc_mem hfr.1
      have htB : t ∈ B.I := localArc_mem hfr.2.1
      obtain ⟨L, hL, hwin, hlog, i, t', hc, hnear⟩ := hcov t htB
      set c := seedLine p.q (v / (sd p.q).σ) (z0 L i) (e.2 L) i 0 with hcd
      have hct : c.pos t' = Complex.exp (F.u t) := hc.germ.pos
      have hpos : A.pos s = c.pos t' := by rw [posA, hz, hct]
      have hm := (hrule L hL i m 0 s t' (by rw [posA, hz]; exact hwin)
        (mark L s hsA (by rw [hz]; exact hlog)) hfr.1 hc.fresh hpos).1
      exact Arg.meet_near hχ hA hA (hpath L hL i 0) hB hsA hsA hc.time htB
        (Arg.near_refl hA hsA _) hnear hm
    · have hsB : s ∈ B.I := localArc_mem hfr.1
      have htA : t ∈ A.I := localArc_mem hfr.2.1
      obtain ⟨L, hL, hwin, hlog, i, s', hc, hnear⟩ := hcov s hsB
      set c := seedLine p.q (v / (sd p.q).σ) (z0 L i) (e.2 L) i 0 with hcd
      have hcs : c.pos s' = Complex.exp (F.u s) := hc.germ.pos
      have hpos : A.pos t = c.pos s' := by rw [posA, ← hz, hcs]
      have hm := (hrule L hL i m 0 t s' (by rw [posA, ← hz]; exact hwin)
        (mark L t htA (by rw [← hz]; exact hlog)) hfr.2.1 hc.fresh hpos).2
      exact Arg.meet_near hχ (hpath L hL i 0) hB hA hA hc.time hsB htA htA
        hnear (Arg.near_refl hA htA _) hm
  exact (hback _ key).mono fun x ⟨_, hx⟩ => hx

end IGBlueprint.PrintedIV.P8d
