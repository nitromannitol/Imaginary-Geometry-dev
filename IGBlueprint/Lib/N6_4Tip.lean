import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N14_1BankAgreement
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N1_1Curve

/-! Node 6.4, the deterministic continuation at a real tip. Two simple curves
agreeing through a matched chart up to a common prefix whose tip lies over an
admissible affine cap continue to agree, as soon as the two bank views of the
cap agree past every common incoming piece (the conclusion of the frozen
second clause of 4.6). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem trace_eq_run (X : Curve) : X.trace = X.run '' Icc 0 1 := by
  rw [← N15_1.trace_part X le_rfl zero_le_one le_rfl, N1_1.part_zero_one]

theorem part_trace_sub {X : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    (X.part u t).trace ⊆ X.trace := by
  rw [N15_1.trace_part X hu hut ht, trace_eq_run]
  exact image_mono (Icc_subset_Icc hu ht)

/-! ### Clocks of read curves -/

/-- **Pieces under a clock.** For the clock of an injectively read simple
curve, the read piece between two times is the piece of the read curve between
the clocked times. -/
theorem piece_of_clock {X : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    {φ : I → I} (hφm : StrictMono φ) (hφs : Function.Surjective φ)
    (hrun : ∀ u : I, (X.map Φ).run (φ u) = Φ (X.run u)) {u t : I} (hut : u < t) :
    (X.part u t).map Φ = (X.map Φ).part (φ u) (φ t) := by
  have hc := map_simple_ends hK hXK hΦ hΦi hX
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hut' : (u : ℝ) < t := hut
  have hpK : (X.part u t).trace ⊆ K := (part_trace_sub hu0 hut'.le ht1).trans hXK
  have hps := N4_5B.simple_part hX hu0 hut' ht1
  obtain ⟨hzs, hz0, hz1⟩ := map_simple_ends hK hpK hΦ hΦi hps
  have hφut : (φ u : ℝ) < φ t := hφm hut
  refine eq_of_trace hzs (N4_5B.simple_part hc.1 (φ u).2.1 hφut (φ t).2.2) ?_ ?_ ?_
  · rw [N4_1.trace_map_compact hK hpK hΦ, N15_1.trace_part X hu0 hut'.le ht1,
      N15_1.trace_part _ (φ u).2.1 hφut.le (φ t).2.2]
    ext y
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      have hσI : σ ∈ I := ⟨hu0.trans hσ.1, hσ.2.trans ht1⟩
      refine ⟨φ ⟨σ, hσI⟩, ⟨hφm.monotone (show u ≤ ⟨σ, hσI⟩ from hσ.1),
        hφm.monotone (show (⟨σ, hσI⟩ : I) ≤ t from hσ.2)⟩, hrun _⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hτI : τ ∈ I := ⟨(φ u).2.1.trans hτ.1, hτ.2.trans (φ t).2.2⟩
      obtain ⟨σ, hσ⟩ := hφs ⟨τ, hτI⟩
      have hσu : u ≤ σ := by
        by_contra hn
        have hlt := hφm (lt_of_not_ge hn)
        rw [hσ] at hlt
        exact absurd hτ.1 (not_le.2 hlt)
      have hσt : σ ≤ t := by
        by_contra hn
        have hlt := hφm (lt_of_not_ge hn)
        rw [hσ] at hlt
        exact absurd hτ.2 (not_le.2 hlt)
      refine ⟨X.run σ, ⟨σ, ⟨hσu, hσt⟩, rfl⟩, ?_⟩
      rw [← hrun σ, hσ]
  · rw [hz0, N1_1J.part_start, N1_1J.part_start, hrun]
  · rw [hz1, N1_1J.part_finish, N1_1J.part_finish, hrun]

/-- The clocked prefix of a read curve. -/
theorem prefix_of_clock {X : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    {φ : I → I} (hφm : StrictMono φ) (hφs : Function.Surjective φ) (hφ0 : φ 0 = 0)
    (hrun : ∀ u : I, (X.map Φ).run (φ u) = Φ (X.run u)) {t : I} (ht : 0 < t) :
    (X.part 0 t).map Φ = (X.map Φ).part 0 (φ t) := by
  have h := piece_of_clock hK hXK hΦ hΦi hX hφm hφs hrun ht
  rw [hφ0] at h
  exact h

/-- **Joining read pieces.** A read prefix agreement followed by a read piece
agreement is a longer read prefix agreement. -/
theorem prefix_join {X Y : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    (hY : Y.Simple) {t b s e : ℝ} (ht : 0 < t) (htb : t < b) (hb : b ≤ 1) (hs : 0 < s)
    (hse : s < e) (he : e ≤ 1) (hpre : (X.part 0 t).map Φ = Y.part 0 s)
    (hpiece : (X.part t b).map Φ = Y.part s e) : (X.part 0 b).map Φ = Y.part 0 e := by
  obtain ⟨φ, hφm, -, hφs, hφ0, -, hrun, -⟩ :=
    exists_map_clock hK hXK hΦ hΦi (not_subsingleton_of_simple hX)
  have hc := (map_simple_ends hK hXK hΦ hΦi hX).1
  let T : I := ⟨t, ht.le, htb.le.trans hb⟩
  let B : I := ⟨b, (ht.trans htb).le, hb⟩
  have h0T : (0 : I) < T := ht
  have hTB : T < B := htb
  have e1 := prefix_of_clock hK hXK hΦ hΦi hX hφm hφs hφ0 hrun h0T
  have e2 := piece_of_clock hK hXK hΦ hΦi hX hφm hφs hrun hTB
  have e3 := prefix_of_clock hK hXK hΦ hΦi hX hφm hφs hφ0 hrun (h0T.trans hTB)
  have hT0 : (0 : ℝ) < φ T := by
    have h := hφm h0T
    rw [hφ0] at h
    exact h
  change (X.part 0 t).map Φ = _ at e1
  change (X.part t b).map Φ = _ at e2
  change (X.part 0 b).map Φ = _ at e3
  rw [e1] at hpre
  rw [e2] at hpiece
  rw [e3]
  exact N14_1.prefix_eq_of_piece_eq hc hY hT0 hs (hφm hTB) hse (φ B).2.2 he hpre hpiece

/-- **The tail of a read prefix agreement.** -/
theorem tail_of_prefix {X Y : Curve} {Φ : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K) (hX : X.Simple)
    (hY : Y.Simple) {t s u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hut : u < t) (hpre : (X.part 0 t).map Φ = Y.part 0 s) :
    ∃ r, 0 ≤ r ∧ r < s ∧ Y.part r s = (X.part u t).map Φ := by
  obtain ⟨φ, hφm, -, hφs, hφ0, -, hrun, -⟩ :=
    exists_map_clock hK hXK hΦ hΦi (not_subsingleton_of_simple hX)
  have hc := (map_simple_ends hK hXK hΦ hΦi hX).1
  let T : I := ⟨t, ht.le, ht1⟩
  let U : I := ⟨u, hu, hut.le.trans ht1⟩
  have h0T : (0 : I) < T := ht
  have hUT : U < T := hut
  have e1 := prefix_of_clock hK hXK hΦ hΦi hX hφm hφs hφ0 hrun h0T
  have e2 := piece_of_clock hK hXK hΦ hΦi hX hφm hφs hrun hUT
  change (X.part 0 t).map Φ = _ at e1
  change (X.part u t).map Φ = _ at e2
  rw [e1] at hpre
  have hT0 : (0 : ℝ) < φ T := by
    have h := hφm h0T
    rw [hφ0] at h
    exact h
  obtain ⟨ψ, hψm, hψmaps, hψs, -, hψ1, hψrun⟩ :=
    retime hc hY le_rfl hT0 (φ T).2.2 le_rfl hs hs1 hpre
  have hUT' : (φ U : ℝ) < φ T := hφm hUT
  obtain ⟨hp, -⟩ := retime_part hc hY hψm hψmaps hψs le_rfl hs1 le_rfl (φ T).2.2 hψrun
    (φ U).2.1 hUT' le_rfl
  rw [hψ1] at hp
  refine ⟨ψ (φ U), (hψmaps ⟨(φ U).2.1, hUT'.le⟩).1, ?_, hp.trans e2.symm⟩
  have h := hψm ⟨(φ U).2.1, hUT'.le⟩ ⟨(φ T).2.1, le_rfl⟩ hUT'
  rw [hψ1] at h
  exact h

/-! ### The cap neighbourhoods -/

theorem inverseOn_self {f : SphereMap} {K : Set Sph} {q : Sph} (hq : q ∈ K) (hi : InjOn f K) :
    InverseOn f K (f q) = q := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (mem_image_of_mem f hq)
  exact hi h1 hq h2

theorem nbhd_bankA (v : Word) (x ρ : ℝ) :
    (bankA v x ρ).neighborhood stdCap = pt '' (aff x ρ '' N6_3Nest.cdisk 1) := by
  unfold BankView.neighborhood
  rw [closure_stdCap, image_image, image_image]
  rfl

theorem nbhd_bankB {v w : Word} (M : MatchChart v w) (x ρ : ℝ) :
    (bankB M x ρ).neighborhood stdCap = M.Φ '' (bankA v x ρ).neighborhood stdCap := by
  unfold BankView.neighborhood
  rw [← image_comp]
  rfl

section Fits

variable {v w : Word} {M : MatchChart v w} {s : Side} {x ρ : ℝ}

theorem CapFits.continuousOn_Φ (h : CapFits M s x ρ) :
    ContinuousOn M.Φ ((bankA v x ρ).neighborhood stdCap) := by
  rw [nbhd_bankA]
  have hS : aff x ρ '' N6_3Nest.cdisk 1 ⊆ points M.W ∪ Complex.ofReal '' M.I := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.aff_cdisk hq
  refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
    (g := M.Φ) (s := aff x ρ '' N6_3Nest.cdisk 1)).2 ?_
  refine (OnePoint.continuous_coe.comp_continuousOn (M.cont.mono hS)).congr ?_
  intro z hz
  exact M.Φ_pt z (hS hz)

theorem isCompact_nbhd (v : Word) (x ρ : ℝ) :
    IsCompact ((bankA v x ρ).neighborhood stdCap) := by
  rw [nbhd_bankA]
  exact ((N6_3Nest.isCompact_cdisk 1).image (continuous_aff x ρ)).image OnePoint.continuous_coe

/-- **Matched pieces are equal bank pieces.** -/
theorem CapFits.bank_piece_eq (h : CapFits M s x ρ) (hv : v.ready) (hw : w.ready)
    {X Y : Curve} {u t r q : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1)
    (hX : X.run '' Icc u t ⊆ (bankA v x ρ).neighborhood stdCap)
    (he : Y.part r q = (X.part u t).map M.Φ) :
    (bankB M x ρ).piece stdCap Y r q = (bankA v x ρ).piece stdCap X u t := by
  have hA := bankA_good hv h.pos h.ray h.free
  have hB := bankB_good hv.1 hw h
  set Kc := closure (onSphere stdCap.inside) with hKc
  have hKcc : IsCompact Kc := isClosed_closure.isCompact
  set N := (bankA v x ρ).neighborhood stdCap with hN
  have hNc : IsCompact N := isCompact_nbhd v x ρ
  have hPN : (X.part u t).trace ⊆ N := by
    rw [N15_1.trace_part X hu hut ht]
    exact hX
  have hΦN := h.continuousOn_Φ
  have hBc : ContinuousOn (bankB M x ρ).f Kc := hB.2.1
  have hBi : InjOn (bankB M x ρ).f Kc := hB.2.2.1
  have hAi : InjOn (bankA v x ρ).f Kc := hA.2.2.1
  have hΦNimg : M.Φ '' N = (bankB M x ρ).f '' Kc := by
    rw [hN, ← nbhd_bankB]
    rfl
  unfold BankView.piece
  rw [he, N17_2Chart.map_map hNc (hNc.image_of_continuousOn hΦN) hPN hΦN
    (mapsTo_image _ _) (by rw [hΦNimg]; exact N14_1.continuousOn_inverseOn hKcc hBc hBi)]
  apply N17_2Chart.map_congr hPN
  rintro _ ⟨p, hp, rfl⟩
  change InverseOn (bankB M x ρ).f Kc ((bankB M x ρ).f p) =
    InverseOn (bankA v x ρ).f Kc ((bankA v x ρ).f p)
  rw [inverseOn_self hp hBi, inverseOn_self hp hAi]

/-- A tip over the cap has a clear incoming piece. -/
theorem exists_clear_start {X : Curve} (hXh : X.trace ⊆ closure half) (hρ : 0 < ρ)
    {y0 : ℝ} (hy0 : |y0 - x| < ρ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hrun : X.run t = realPt y0) :
    ∃ u, 0 ≤ u ∧ u < t ∧ X.run '' Icc u t ⊆ (bankA v x ρ).neighborhood stdCap := by
  set δ := ρ - |y0 - x| with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hO : IsOpen (pt '' Metric.ball (y0 : ℂ) δ) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hmem : X.run t ∈ pt '' Metric.ball (y0 : ℂ) δ :=
    ⟨y0, Metric.mem_ball_self hδ0, hrun.symm⟩
  have hcw : ContinuousWithinAt X.run (Icc 0 1) t :=
    N1_2.continuousOn_run X t ⟨ht.le, ht1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcw (hO.mem_nhds hmem))
  refine ⟨max 0 (t - ε / 2), le_max_left _ _, max_lt ht (by linarith), ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hσ.1, hσ.2.trans ht1⟩
  have hd : dist σ t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right 0 (t - ε / 2)).trans hσ.1]
    · linarith [hσ.2]
  obtain ⟨z, hz, hzr⟩ := hball ⟨hd, hσI⟩
  have hzh : 0 ≤ z.im := by
    have h1 : pt z ∈ closure half := by
      rw [hzr]
      exact hXh ((trace_eq_run X).symm ▸ ⟨σ, hσI, rfl⟩)
    exact N1_1.mem_closure_half h1
  rw [nbhd_bankA, ← hzr]
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine ⟨z, ⟨(z - x) / ρ, ⟨?_, ?_⟩, ?_⟩, rfl⟩
  · rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg hzh hρ.le
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_le_one hρ]
    have h1 : ‖z - (y0 : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact hz
    have h2 : ‖(y0 : ℂ) - x‖ = |y0 - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (y0 : ℂ) (x : ℂ)
    linarith
  · unfold aff
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hρ']
    ring

end Fits

/-- **Continuation at a real tip.** A read prefix agreement whose tip lies
over an admissible cap extends, when the two bank views agree past. -/
theorem real_tip_next {v w : Word} {M : MatchChart v w} {s : Side} {x ρ : ℝ}
    (h : CapFits M s x ρ) (hv : v.ready) (hw : w.ready) {X Y : Curve} {K : Set Sph}
    (hK : IsCompact K) (hXK : X.trace ⊆ K) (hΦ : ContinuousOn M.Φ K) (hΦi : InjOn M.Φ K)
    (hX : X.Simple) (hY : Y.Simple) (hXh : X.trace ⊆ closure half)
    (hagree : BankView.agreesPast stdCap (bankB M x ρ) (bankA v x ρ) Y X)
    {t s' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s' ∈ Ioo (0 : ℝ) 1)
    (hpre : (X.part 0 t).map M.Φ = Y.part 0 s') {y0 : ℝ} (hy0 : |y0 - x| < ρ)
    (hrun : X.run t = realPt y0) :
    ∃ b e, t < b ∧ b ≤ 1 ∧ s' < e ∧ e ≤ 1 ∧ (X.part 0 b).map M.Φ = Y.part 0 e := by
  have hρ := h.pos
  have hA := bankA_good hv hρ h.ray h.free
  have hB := bankB_good hv.1 hw h
  obtain ⟨u, hu0, hut, hXn⟩ := exists_clear_start (v := v) hXh hρ hy0 ht.1 ht.2.le hrun
  obtain ⟨r, hr0, hrs, hYr⟩ :=
    tail_of_prefix hK hXK hΦ hΦi hX hY ht.1 ht.2.le hs.1 hs.2.le hu0 hut hpre
  set yc := (y0 - x) / ρ with hyc
  have hycI : yc ∈ Ioo stdCap.l stdCap.r := by
    change -1 < yc ∧ yc < 1
    rw [hyc, lt_div_iff₀ hρ, div_lt_iff₀ hρ]
    constructor <;> linarith [abs_lt.1 hy0]
  have hAy : (bankA v x ρ).f (realPt yc) = realPt y0 := by
    change pt (aff x ρ (yc : ℂ)) = pt (y0 : ℂ)
    rw [aff_real, hyc]
    congr 2
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hρ.ne']
    ring
  have hXt : X.run t ∉ X.run '' Icc 0 u := by
    rintro ⟨σ, hσ, he⟩
    have := hX ⟨hσ.1, hσ.2.trans (hut.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ he
    linarith [hσ.2]
  have hcA : (bankA v x ρ).clear stdCap X u t yc :=
    ⟨hu0, hut, ht.2, by rw [hAy, hrun], hXn, by rw [hAy, ← hrun]; exact hXt,
      N4_5B.simple_part hX hu0 hut ht.2.le⟩
  -- the end of the second prefix
  have hpK : (X.part 0 t).trace ⊆ K := (part_trace_sub le_rfl ht.1.le ht.2.le).trans hXK
  have hYs : Y.run s' = M.Φ (X.run t) := by
    have e1 := congrArg Curve.finish hpre
    rw [(map_simple_ends hK hpK hΦ hΦi (N4_5B.simple_part hX le_rfl ht.1 ht.2.le)).2.2,
      N1_1J.part_finish, N1_1J.part_finish] at e1
    exact e1.symm
  have hBy : (bankB M x ρ).f (realPt yc) = Y.run s' := by
    change M.Φ ((bankA v x ρ).f (realPt yc)) = _
    rw [hAy, hYs, hrun]
  have hYn : Y.run '' Icc r s' ⊆ (bankB M x ρ).neighborhood stdCap := by
    have hqK : (X.part u t).trace ⊆ K := (part_trace_sub hu0 hut.le ht.2.le).trans hXK
    rw [← N15_1.trace_part Y hr0 hrs.le hs.2.le, hYr, N4_1.trace_map_compact hK hqK hΦ,
      N15_1.trace_part X hu0 hut.le ht.2.le, nbhd_bankB]
    exact image_mono hXn
  have hYt : Y.run s' ∉ Y.run '' Icc 0 r := by
    rintro ⟨σ, hσ, he⟩
    have := hY ⟨hσ.1, hσ.2.trans (hrs.le.trans hs.2.le)⟩ ⟨hs.1.le, hs.2.le⟩ he
    linarith [hσ.2]
  have hcB : (bankB M x ρ).clear stdCap Y r s' yc :=
    ⟨hr0, hrs, hs.2, hBy.symm, hYn, by rw [hBy]; exact hYt,
      N4_5B.simple_part hY hr0 hrs hs.2.le⟩
  have hpiece := h.bank_piece_eq hv hw hu0 hut.le ht.2.le hXn hYr
  obtain ⟨b, e, hs'b, hb1, hte, he1, hphys⟩ :=
    N14_1.physical_extension_of_bank_agreement hB hA h.continuousOn_Φ
      (fun _ _ => rfl) hagree hycI hcB hcA hpiece
  exact ⟨e, b, hte, he1, hs'b, hb1,
    prefix_join hK hXK hΦ hΦi hX hY ht.1 hte he1 hs.1 hs'b hb1 hpre hphys.symm⟩

end IGBlueprint.Lib.N6_4
