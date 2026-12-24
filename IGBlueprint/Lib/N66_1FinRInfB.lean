import IGBlueprint.Lib.N66_1FinRInf
import IGBlueprint.Lib.N66_1FinRFarC
import IGBlueprint.Lib.N66_1FinRExc

/-!
# Node 66.1, `ReadStep`: the bank which goes to infinity has the heights of the strand, without extra turns

`inf_cbk`: the bank `J` of the cover near its end is, in the chart `f`, the end of a strand `X` with heights. Then `J` has heights in the cover, with the same
offset.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)

theorem to_inf {Y : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto (fun t => pt (Y t)) l (𝓝 pole)) : Tendsto (fun t => ‖Y t‖) l atTop := by
  have h1 : Tendsto Y l (comap (fun z : ℂ => pt z) (𝓝 pole)) := tendsto_comap_iff.2 h
  rw [show comap (fun z : ℂ => pt z) (𝓝 pole) = coclosedCompact ℂ from OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact] at h1
  exact tendsto_norm_cobounded_atTop.comp h1

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ}

theorem Bnk.inj (B : Bnk u J a) : InjOn (cp J a).pos (Ico 0 1) := fun r hr s hs e =>
  B.simple (Ico_subset_Icc_self hr) (Ico_subset_Icc_self hs) (by rw [← B.pt hr, ← B.pt hs, e])

/-- The bank as a curve to infinity. -/
theorem Bnk.go (B : Bnk u J a) : Go (cp J a).pos a := by
  refine ⟨B.pos_cont, by show value (J.run 0) = 0; rw [B.zero]; rfl, to_inf ?_, B.sec.1, B.sec.2⟩
  have h1 : Tendsto J.run (𝓝[<] 1) (𝓝 pole) := by
    rw [← B.fin]; exact ((N17_2Window.continuous_run J).tendsto 1).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using (B.pt ht).symm

/-- **The heights at the end of the bank.** -/
theorem inf_cbk {k : ℝ} (hu : u ∈ H) (B : Bnk u J a) {f : ℂ → ℂ} {θ : ℂ → ℝ} (hf : Plate f θ) (hft : ∀ e, FarTame e f θ) {X : ℝ → ℂ} {b : ℝ → ℝ → ℝ}
    (hY : Go X b) (iX : InjOn X (Ico 0 1)) {ρ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (hρ0 : ∀ t ∈ Ico t₀ 1, ρ t ∈ Ico (0 : ℝ) 1)
    (hρm : StrictMonoOn ρ (Ico t₀ 1)) (hρc : ContinuousOn ρ (Ico t₀ 1)) (hρ1 : Tendsto ρ (𝓝[<] 1) (𝓝[<] 1))
    (e : ∀ t ∈ Ico t₀ 1, cov u ((cp J a).pos t) = f (X (ρ t))) (hH : ∀ t ∈ Ico t₀ 1, (cp J a).pos t ∈ H ∧ 0 ≤ (X (ρ t)).im) {ω : HField} {c : ℝ}
    (hb : ∀ r ∈ Ioo (0 : ℝ) 1, X r ∈ H → Banked k (coordField hWin f θ (chi k) ω) ⟨Ioo 0 1, X, b, c⟩ r) :
    ∀ᶠ t in 𝓝[<] 1, Cbk k u ω (reoff (cp J a) c) t := by
  obtain ⟨R₀, hR₀, F₁⟩ := far_cover hu
  obtain ⟨R₁, F₂⟩ := far_plate hf hft
  obtain ⟨T, hT, dT, lT⟩ := far_lift F₁
  obtain ⟨U, hU, dU, lU⟩ := far_lift F₂
  set P := farH (2 * R₀) with hP
  set Q := farH (2 * R₁) with hQ
  have hPo : IsOpen P := farH_open _
  have hQo : IsOpen Q := farH_open _
  have dc : DifferentiableOn ℂ (cov u) P := F₁.dif.mono (farH_mono (by linarith))
  have ic : InjOn (cov u) P := F₁.inj.mono (show P ⊆ {z | 0 ≤ z.im ∧ R₀ < ‖z‖} from fun z hz => ⟨le_of_lt hz.1, lt_trans (by linarith) hz.2⟩)
  have df : DifferentiableOn ℂ f Q := hf.hol.mono fun z hz => hz.1
  have if' : InjOn f Q := hf.inj.mono fun z hz => hz.1
  -- a time after which both curves are far
  obtain ⟨t₁, ht₁, h1⟩ : ∃ t₁ ∈ Ico t₀ 1, ∀ t ∈ Ico t₁ 1, (cp J a).pos t ∈ P ∧ X (ρ t) ∈ Q := by
    have a1 := B.go.inf.eventually (eventually_gt_atTop (2 * R₀))
    have a2 := (hY.inf.comp hρ1).eventually (eventually_gt_atTop (2 * R₁))
    obtain ⟨l, hl, h2⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 ((a1.and a2).and (Ico_mem_nhdsLT ht₀.2))
    refine ⟨max l t₀, ⟨le_max_right _ _, max_lt hl ht₀.2⟩, fun t ht => ?_⟩
    have h3 : (2 * R₀ < ‖(cp J a).pos t‖ ∧ 2 * R₁ < ‖X (ρ t)‖) ∧ t ∈ Ico t₀ 1 := h2 (show t ∈ Ico l 1 from ⟨(le_max_left _ _).trans ht.1, ht.2⟩)
    obtain ⟨h4, h5⟩ := hH t h3.2
    have h6 : (cp J a).pos t ∈ P := ⟨h4, h3.1.1⟩
    refine ⟨h6, ⟨lt_of_le_of_ne h5 fun h7 => ?_, h3.1.2⟩⟩
    have h8 : X (ρ t) = (((X (ρ t)).re : ℝ) : ℂ) := Complex.ext rfl h7.symm
    have h9 : 0 < (cov u ((cp J a).pos t)).im := F₁.up (farH_mono (by linarith) h6)
    have h10 := h3.1.2
    have hR₁ := F₂.pos
    rw [h8, Complex.norm_real, Real.norm_eq_abs] at h10
    rw [e t h3.2, h8, F₂.real _ (by linarith)] at h9
    exact lt_irrefl _ h9
  have hs : Ico t₁ 1 ⊆ Ico t₀ 1 := Ico_subset_Ico_left ht₁.1
  have ht₁0 : t₁ ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1.trans ht₁.1, ht₁.2⟩
  have key := go_eq B.go hY B.inj iX hT hU lT lU ht₁0 (fun t ht => hρ0 t (hs ht)) (hρm.mono hs) (hρc.mono hs) hρ1 (fun t ht => (h1 t ht).1)
    (fun t ht => (h1 t ht).2) fun t ht => e t (hs ht)
  -- the change of charts
  have hfQ : IsOpen (f '' Q) := N24_3Fin.isOpen_image hQo df if'
  set g := Function.invFunOn f Q with hg
  have g1 : ∀ w ∈ f '' Q, g w ∈ Q ∧ f (g w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have g2 : DifferentiableOn ℂ g (f '' Q) := N11_1FinGeo.inv_diff hQo df if'
  set V := P ∩ cov u ⁻¹' (f '' Q) with hV
  have hVo : IsOpen V := dc.continuousOn.isOpen_inter_preimage hPo hfQ
  set ψ : ℂ → ℂ := fun z => g (cov u z) with hψ
  have ψ1 : ∀ z ∈ V, ψ z ∈ Q ∧ f (ψ z) = cov u z := fun z hz => g1 _ hz.2
  have ψd : DifferentiableOn ℂ ψ V := g2.comp (dc.mono inter_subset_left) fun z hz => hz.2
  have ψi : InjOn ψ V := fun z hz w hw e => ic hz.1 hw.1 (by rw [← (ψ1 z hz).2, ← (ψ1 w hw).2, e])
  let W : ℂ → ℂ → ℝ := fun z w => T z w - U (ψ z) (ψ w)
  have hW : PairLift V ψ W := by
    refine ⟨(hT.1.mono fun q hq => ⟨hq.1.1, hq.2.1.1, hq.2.2⟩).sub (hU.1.comp (f := fun q : ℂ × ℂ => (ψ q.1, ψ q.2))
      ((ψd.continuousOn.comp continuousOn_fst fun q hq => hq.1).prodMk (ψd.continuousOn.comp continuousOn_snd fun q hq => hq.2.1))
      fun q hq => ⟨(ψ1 _ hq.1).1, (ψ1 _ hq.2.1).1, fun e => hq.2.2 (ψi hq.1 hq.2.1 e)⟩), fun z hz w hw hzw => ?_⟩
    have hne : ψ z ≠ ψ w := fun e => hzw (ψi hz hw e)
    obtain ⟨b1, b2⟩ := hT.2 z hz.1 w hw.1 hzw
    obtain ⟨b3, b4⟩ := hU.2 _ (ψ1 z hz).1 _ (ψ1 w hw).1 hne
    refine ⟨?_, by show T z w - _ = T w z - _; rw [b2, b4]⟩
    have b5 := N27_1Fin.argOf_div' b1 b3
    rw [(ψ1 z hz).2, (ψ1 w hw).2] at b5
    convert b5 using 1
    have c1 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have c2 : ψ w - ψ z ≠ 0 := sub_ne_zero.2 hne.symm
    have c3 : cov u w - cov u z ≠ 0 := sub_ne_zero.2 fun e => hzw (ic hw.1 hz.1 e).symm
    field_simp
  let β : ℂ → ℝ := fun z => coverArgument z - θ (ψ z)
  have hdiag : ∀ z ∈ V, Tendsto (W z) (𝓝[≠] z) (𝓝 (β z)) := fun z hz => by
    refine (dT z hz.1).sub ((dU _ (ψ1 z hz).1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact ((ψd.differentiableAt (hVo.mem_nhds hz)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hVo.mem_nhds hz)] with w c1 c2 using fun e => c1 (ψi c2 hz e)
  have hβ : ContinuousOn β V := ((N59_2Fin.lift_cover hu).1.mono fun z hz => hz.1.1).sub (hf.lift.1.comp ψd.continuousOn fun z hz => (ψ1 z hz).1.1)
  have posV : ∀ t ∈ Ico t₁ 1, (cp J a).pos t ∈ V ∧ ψ ((cp J a).pos t) = X (ρ t) := fun t ht => by
    have b1 := h1 t ht
    have b2 : cov u ((cp J a).pos t) ∈ f '' Q := ⟨_, b1.2, (e t (hs ht)).symm⟩
    exact ⟨⟨b1.1, b2⟩, if' (g1 _ b2).1 b1.2 (by rw [(g1 _ b2).2, e t (hs ht)])⟩
  -- one time
  filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
  obtain ⟨η, hη, hη1⟩ : ∃ η > 0, Icc (t - η) (t + η) ⊆ Ioo t₁ 1 := by
    refine ⟨min (t - t₁) (1 - t) / 2, half_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])), fun x hx => ?_⟩
    have h2 := min_le_left (t - t₁) (1 - t); have h3 := min_le_right (t - t₁) (1 - t)
    exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  set I := Icc (t - η) (t + η) with hI
  have hII : I ⊆ Ico t₁ 1 := hη1.trans Ioo_subset_Ico_self
  have hle : t - η ≤ t + η := by linarith
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have σc : ContinuousOn ρ I := hρc.mono (hII.trans hs)
  have σm : StrictMonoOn ρ I := hρm.mono (hII.trans hs)
  set κ := Function.invFunOn ρ I with hκ
  have k1 : ∀ y ∈ ρ '' I, κ y ∈ I ∧ ρ (κ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have k2 : ∀ r ∈ I, κ (ρ r) = r := fun r hr => σm.injOn (k1 _ ⟨r, hr, rfl⟩).1 hr (k1 _ ⟨r, hr, rfl⟩).2
  have k3 : StrictMonoOn κ (ρ '' I) := fun y hy y' hy' h => (σm.lt_iff_lt (k1 y hy).1 (k1 y' hy').1).1 (by rwa [(k1 y hy).2, (k1 y' hy').2])
  have hρ01 : ∀ r ∈ I, ρ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨(hρ0 t₁ (hs ⟨le_rfl, ht₁.2⟩)).1.trans_lt (hρm (hs ⟨le_rfl, ht₁.2⟩) (hs (hII hr)) (hη1 hr).1), (hρ0 r (hs (hII hr))).2⟩
  have hIim : ρ '' I ∈ 𝓝 (ρ t) :=
    mem_of_superset (Icc_mem_nhds (σm (left_mem_Icc.2 hle) htI (by linarith)) (σm htI (right_mem_Icc.2 hle) (by linarith))) (intermediate_value_Icc hle σc)
  have C : Carries k 0 V ψ W ⟨Ioo 0 1, X, b, c⟩ (reoff (cp J a) c) (ρ '' I) κ := by
    refine ⟨?_, fun y hy => ?_, k3, cont_inv isCompact_Icc σc σm.injOn, fun y hy => ?_, fun y hy y' hy' hyy => ?_⟩
    · rintro _ ⟨r, hr, rfl⟩; exact hρ01 r hr
    · exact ⟨ht₁0.1.trans_lt (hη1 (k1 y hy).1).1, (hη1 (k1 y hy).1).2⟩
    · obtain ⟨b1, b2⟩ := posV _ (hII (k1 y hy).1)
      exact ⟨b1, by show ψ ((cp J a).pos (κ y)) = X y; rw [b2, (k1 y hy).2]⟩
    · have b1 := key _ (hII (k1 y hy).1) _ (hII (k1 y' hy').1) (k3 hy hy' hyy)
      rw [(k1 y hy).2, (k1 y' hy').2] at b1
      show c + 0 + chi k * b y y' = c + chi k * (a (κ y) (κ y') + (T ((cp J a).pos (κ y)) ((cp J a).pos (κ y')) - U (ψ ((cp J a).pos (κ y))) (ψ ((cp J a).pos (κ y')))))
      rw [(posV _ (hII (k1 y hy).1)).2, (posV _ (hII (k1 y' hy').1)).2, (k1 y hy).2, (k1 y' hy').2]
      linear_combination (-chi k) * b1
  exact cbk_of hVo hf.hol hf.inj hf.up hf.lift.1 ψd ψi (fun z hz => (ψ1 z hz).1.1) hW hdiag hβ (fun z hz => (ψ1 z hz).2) (fun z _ => sub_add_cancel _ _) C hIim
    (k2 t htI) (hb _ (hρ01 t htI) (h1 t (hII htI)).2.1)

end IGBlueprint.Lib.N66_1Fin
