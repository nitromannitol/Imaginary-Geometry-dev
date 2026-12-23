import IGBlueprint.Lib.N77_3FinFirstBar
import IGBlueprint.Lib.N77_3FinFirstCut
import IGBlueprint.Lib.N77_3FinFirstAcc
import IGBlueprint.Lib.N14_2Null

/-!
# Node 77.3, first clause: removal of the weights at the origin

`supp_step`: if the chords of all legal words with the weights of `w` and with sum zero at the origin are close to each
path with positive probability, then the chord of `w` is so. The chord is stopped at the first visit of a small circle
around the origin; a logarithmic spiral joins the tip with the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem closed_cases)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N8_2Fin (join_assoc')
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem fd_ball {ε : ℝ} (hε : 0 < ε) (p : Sph) {P : Set Sph} (hP : P ⊆ ball p (ε / Real.pi)) {c c' : Curve}
    (h : c.trace ⊆ P) (h' : c'.trace ⊆ P) : c.fd c' ≤ ε := by
  have h0 := (small_nbhd (Q := univ) isOpen_univ hε p).2.2
  have h1 : ∀ x ∈ P, ∀ y ∈ P, sdist x y ≤ ε := fun x hx y hy => h0 x ⟨mem_univ _, hP hx⟩ y ⟨mem_univ _, hP hy⟩
  refine (N17_2Glue.fd_le_sDiam h h' ⟨ε, ?_⟩).trans (Real.sSup_le ?_ hε.le)
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h1 x hx y hy
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact h1 x hx y hy

/-- The disk around the origin. -/
def disk (ρ : ℝ) : Set Sph := pt '' closedBall (0 : ℂ) ρ

theorem disk_closed (ρ : ℝ) : IsClosed (disk ρ) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem pt_disk {ρ : ℝ} {z : ℂ} : pt z ∈ disk ρ ↔ ‖z‖ ≤ ρ := by
  rw [← not_lt, ← pt_far]; exact not_not.symm

theorem disk_small {O : Set Sph} (hO : IsOpen O) (h : pt 0 ∈ O) : ∃ ρ > 0, disk ρ ⊆ O := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.preimage (OnePoint.continuous_coe (X := ℂ))).mem_nhds (show (0 : ℂ) ∈ pt ⁻¹' O from h))
  exact ⟨ρ, hρ, by rintro _ ⟨z, hz, rfl⟩; exact h1 hz⟩

/-- **The last visit of a disk and a connector.** -/
theorem connector {a : Curve} (ha : Middle a) {ρ δ t₁ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    (hoff : ∀ t ∈ Icc t₁ 1, a.run t ∉ disk ρ) {z : ℂ} (hz : z ∈ H) (hzδ : ‖z‖ = δ) :
    ∃ u ∈ Ioo (0 : ℝ) t₁, ∃ e : Curve, e.start = pt z ∧ e.finish = (a.part u 1).start ∧ e.trace ⊆ disk ρ ∧
      (e.join (a.part u 1)).Simple ∧
      ∀ p ∈ (e.join (a.part u 1)).trace, p = pt z ∨ p = pole ∨ ∃ y ∈ H, p = pt y ∧ δ < ‖y‖ := by
  have hρ : 0 < ρ := hδ.trans hδρ
  have hac := N17_2Window.continuous_run a
  set T : Set ℝ := {t ∈ Icc 0 1 | a.run t ∈ disk ρ} with hT
  have hTc : IsClosed T := isClosed_Icc.inter ((disk_closed ρ).preimage hac)
  have hb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by
    rw [show a.run 0 = pt 0 from ha.1.1, pt_disk, norm_zero]; exact hρ.le⟩
  have hu := hTc.csSup_mem ⟨0, h0T⟩ hb
  set u := sSup T with hud
  have hlast : ∀ t ∈ Ioc u 1, a.run t ∉ disk ρ := fun t ht h =>
    not_lt.2 (le_csSup hb ⟨⟨hu.1.1.trans ht.1.le, ht.2⟩, h⟩) ht.1
  obtain ⟨⟨hu0, hu1'⟩, w, hw, hwu⟩ := hu
  have hut : u < t₁ := by
    by_contra h
    exact hoff u ⟨not_lt.1 h, hu1'⟩ ⟨w, hw, hwu⟩
  have hu1 : u < 1 := hut.trans ht₁.2
  have hwρ : ‖w‖ = ρ := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hlt => ?_)
    have h1 : ∀ᶠ t in 𝓝[>] u, a.run t ∈ pt '' ball (0 : ℂ) ρ :=
      (hac.tendsto u).mono_left nhdsWithin_le_nhds
        ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds (by rw [← hwu]; exact ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩))
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioc_mem_nhdsGT hu1)).exists
    exact hlast t ht' (image_mono ball_subset_closedBall ht)
  have hu0' : 0 < u := hu0.lt_of_ne fun e => by
    rw [← e, show a.run 0 = pt 0 from ha.1.1] at hwu
    rw [pt_injective hwu, norm_zero] at hwρ
    exact hρ.ne hwρ
  have hwH : w ∈ H := mem_half.1 (hwu ▸ ha.2.2 ⟨u, ⟨hu0', hu1⟩, rfl⟩)
  have hz0 : 0 < ‖z‖ := by rw [hzδ]; exact hδ
  have hw0 : 0 < ‖w‖ := by rw [hwρ]; exact hρ
  have hlog : Real.log ‖z‖ < Real.log ‖w‖ := Real.log_lt_log hz0 (by rw [hzδ, hwρ]; exact hδρ)
  have hsmono : StrictMono fun t => ‖sp z w t‖ := fun x y hxy => by
    simp only [sp_norm]
    exact Real.exp_lt_exp.2 (by nlinarith)
  have hsp0 : sp z w 0 = z := by simp [sp, sg, Complex.exp_log (norm_pos_iff.1 hz0)]
  have hsp1 : sp z w 1 = w := by simp [sp, sg, Complex.exp_log (norm_pos_iff.1 hw0)]
  set e := cv _ (sp_cont z w) with he
  have te : e.trace = pt '' (sp z w '' Icc 0 1) := cv_trace _
  have e0 : e.start = pt z := by rw [he, cv_start, hsp0]
  have e1 : e.finish = (a.part u 1).start := by rw [he, cv_finish, hsp1, hwu, N31_6.start_part]
  have es : e.Simple := cv_simple _ fun x _ y _ exy => hsmono.injective (congrArg norm exy)
  have heρ : e.trace ⊆ disk ρ := by
    rw [te]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [pt_disk]
    have := hsmono.monotone ht.2
    simp only [hsp1, hwρ] at this
    exact this
  have t3 : (a.part u 1).trace = a.run '' Icc u 1 := N15_1.trace_part a hu0 hu1.le le_rfl
  refine ⟨u, ⟨hu0', hut⟩, e, e0, e1, heρ, simple_join e1 es (N4_5B.simple_part ha.2.1 hu0 hu1 le_rfl) ?_, ?_⟩
  · intro p hp hp'
    rw [t3] at hp'
    obtain ⟨t, ht, rfl⟩ := hp'
    rw [N31_6.start_part]
    rcases ht.1.eq_or_lt with h' | h'
    · rw [h']
    · exact absurd (heρ hp) (hlast t ⟨h', ht.2⟩)
  · rw [trace_join e1, t3, te]
    rintro p (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases ht.1.eq_or_lt with h' | h'
      · left; rw [← h', hsp0]
      · refine .inr (.inr ⟨_, sp_mem hz hwH ht, rfl, ?_⟩)
        have h3 := hsmono h'
        simp only [hsp0, hzδ] at h3
        exact h3
    · right
      rcases ht.2.eq_or_lt with h' | h'
      · left; rw [h']; exact ha.1.2.1
      · right
        obtain ⟨y, hy, e'⟩ := ha.2.2 ⟨t, ⟨hu0'.trans_le ht.1, h'⟩, rfl⟩
        refine ⟨y, hy, e'.symm, ?_⟩
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [← h2, ← hwu] at e'
          rw [pt_injective e', hwρ]; exact hδρ
        · have h3 := hlast t ⟨h2, ht.2⟩
          rw [← e', pt_disk, not_le] at h3
          exact hδρ.trans h3

/-- The first visit of a small circle. -/
theorem circle_first {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ X ∂chordal k w, X.firstTime (pt '' ball (0 : ℂ) δ)ᶜ ∈ Ioo (0 : ℝ) 1 ∧
      X.run (X.firstTime (pt '' ball (0 : ℂ) δ)ᶜ) ∈ (pt '' ball (0 : ℂ) δ)ᶜ ∧
      (X.through (pt '' ball (0 : ℂ) δ)ᶜ).Simple ∧ (X.through (pt '' ball (0 : ℂ) δ)ᶜ).start = pt 0 ∧
      (X.through (pt '' ball (0 : ℂ) δ)ᶜ).trace ⊆ disk δ ∧
      ∃ z ∈ H, (X.through (pt '' ball (0 : ℂ) δ)ᶜ).finish = pt z ∧ ‖z‖ = δ := by
  set K : Set Sph := (pt '' ball (0 : ℂ) δ)ᶜ with hK
  have hO : IsOpen (pt '' ball (0 : ℂ) δ) := OnePoint.isOpenMap_coe _ isOpen_ball
  have hKc : IsClosed K := hO.isClosed_compl
  filter_upwards [N5_3Fin.legal_good hk hw, N14_2.ordinary_polar hk hw hδ.ne',
    N14_2.ordinary_polar hk hw (neg_ne_zero.2 hδ.ne')] with X hX p1 p2
  obtain ⟨hs, x0, x1, xt⟩ := hX
  have hXc := N17_2Window.continuous_run X
  have hm := N15_4Fin.ft_mem K X
  set τ := X.firstTime K with hτ
  have hpK : pole ∈ K := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  have hin : X.run τ ∈ K := by
    have := N15_4Fin.rep_ft hKc (c := X) ⟨1, by
      rw [← N1_2.run_eq_rep]; show X.run 1 ∈ K; rw [show X.run 1 = pole from x1]; exact hpK⟩
    rw [← N1_2.run_eq_rep] at this
    exact this
  have h0 : 0 < τ := hm.1.lt_of_ne fun h => by
    rw [← h, show X.run 0 = pt 0 from x0] at hin
    exact hin ⟨0, mem_ball_self hδ, rfl⟩
  have hbef : ∀ v ∈ Ico (0 : ℝ) τ, X.run v ∈ pt '' ball (0 : ℂ) δ := fun v hv => by
    by_contra hc
    exact absurd (csInf_le (N2_9.bdd_first X K) (.inr ⟨⟨hv.1, hv.2.le.trans hm.2⟩, hc⟩)) (not_le.2 hv.2)
  have hdisk : X.run τ ∈ disk δ := by
    refine (disk_closed δ).mem_of_tendsto ((hXc.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))) ?_
    filter_upwards [Ico_mem_nhdsLT h0] with v hv using image_mono ball_subset_closedBall (hbef v hv)
  have h1 : τ < 1 := hm.2.lt_of_ne fun h => by
    rw [h, show X.run 1 = pole from x1] at hdisk
    obtain ⟨z, -, e⟩ := hdisk
    exact OnePoint.coe_ne_infty z e
  obtain ⟨z, hz, e⟩ := hdisk
  have hzδ : ‖z‖ = δ := le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h =>
    hin (by rw [← e]; exact ⟨z, mem_ball_zero_iff.2 h, rfl⟩))
  have hτm : X.run τ ∈ X.trace := ⟨τ, hm, rfl⟩
  refine ⟨⟨h0, h1⟩, hin, N4_5B.simple_part hs le_rfl h0 h1.le, by rw [Curve.through, N31_6.start_part]; exact x0, ?_,
    z, ?_, by rw [Curve.through, N31_6.finish_part]; exact e.symm, hzδ⟩
  · rw [Curve.through, N15_1.trace_part X le_rfl h0.le h1.le]
    rintro _ ⟨v, hv, rfl⟩
    rcases hv.2.lt_or_eq with h | h
    · exact image_mono ball_subset_closedBall (hbef v ⟨hv.1, h⟩)
    · rw [h, ← e]; exact ⟨z, hz, rfl⟩
  · rcases closed_cases (xt hτm) with h | h | ⟨x, h⟩
    · rw [← e] at h; exact mem_half.1 h
    · rw [h] at e; exact absurd e (OnePoint.coe_ne_infty z)
    · exfalso
      rw [h] at e hτm
      have hzx : z = (x : ℂ) := OnePoint.coe_injective e
      rw [hzx, Complex.norm_real, Real.norm_eq_abs] at hzδ
      rcases abs_eq hδ.le |>.1 hzδ with h2 | h2
      · exact p1 (by rw [← h2]; exact hτm)
      · exact p2 (by rw [← h2]; exact hτm)

/-- The outside of the disk is in the domain of the chart. -/
theorem out_sub {b : Curve} {U : Set Sph} {f : SphereMap} {δ : ℝ} (hb : b.trace ⊆ disk δ)
    (hU : IsComp (half \ b.trace) U) (hf : ChordChart f U b.finish pole) {y : ℂ} (hy : y ∈ H) (hyδ : δ < ‖y‖) :
    pt y ∈ f '' half := by
  have hUe : f '' half = U := hf.1.1.2.2.1.image_eq
  rw [hUe]
  set D : Set Sph := pt '' {z : ℂ | 0 < z.im ∧ δ < ‖z‖} with hD
  have h1 : IsPreconnected D := (N4_5ZA.isPreconnected_out δ).image _ OnePoint.continuous_coe.continuousOn
  have h2 : D ⊆ half \ b.trace := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_half.2 hz.1, fun h => absurd (pt_disk.1 (hb h)) (not_le.2 hz.2)⟩
  have h3 : pole ∈ closure U := by
    have h4 := hf.1.2.image_closure ⟨pole, N17_2Chart.pole_mem, rfl⟩
    rw [hf.2.2, hUe] at h4
    exact h4
  obtain ⟨q, hq, hqU⟩ := mem_closure_iff.1 h3 (disk δ)ᶜ (disk_closed δ).isOpen_compl (by
    rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
  obtain ⟨z₀, -, e⟩ := hU
  have hqh : q ∈ half \ b.trace := by rw [e] at hqU; exact connectedComponentIn_subset _ _ hqU
  have hqD : q ∈ D := by
    obtain ⟨z, hz, rfl⟩ := hqh.1
    exact ⟨z, ⟨hz, not_le.1 fun h => hq (pt_disk.2 h)⟩, rfl⟩
  rw [e] at hqU ⊢
  rw [connectedComponentIn_eq hqU]
  exact h1.subset_connectedComponentIn hqD h2 ⟨y, ⟨hy, hyδ⟩, rfl⟩

/-- **Removal of the weights at the origin.** -/
theorem supp_step {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (H0 : ∀ v : Word, v.legal → (∀ s, v.cum s 0 = 0) →
      (∀ s, (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd) → Supp k v) : Supp k w := by
  intro a ha ε hε
  set e₀ := ε / 2 with he₀
  have he0 : 0 < e₀ := by positivity
  have hac := N17_2Window.continuous_run a
  obtain ⟨η, hη, hηs⟩ := disk_small (O := ball (pt 0) (e₀ / Real.pi)) isOpen_ball (mem_ball_self (by positivity))
  -- the beginning of the path
  obtain ⟨t₁, ht₁, htη⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, a.run '' Icc 0 t ⊆ disk η := by
    have h1 : ∀ᶠ v in 𝓝 (0 : ℝ), a.run v ∈ pt '' ball (0 : ℂ) η :=
      (hac.tendsto 0).eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds (by
        rw [show a.run 0 = pt 0 from ha.1.1]; exact ⟨0, mem_ball_self hη, rfl⟩))
    obtain ⟨ζ, hζ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (1 / 2) (ζ / 2), ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine image_mono ball_subset_closedBall (h2 ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
    have := hv.2.trans (min_le_right _ _); linarith
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := disk_small (O := (a.run '' Icc t₁ 1)ᶜ) (isCompact_Icc.image hac).isClosed.isOpen_compl (by
    rintro ⟨v, hv, e'⟩
    have := ha.2.1 ⟨ht₁.1.le.trans hv.1, hv.2⟩ ⟨le_rfl, zero_le_one⟩ (e'.trans ha.1.1.symm)
    linarith [hv.1, ht₁.1])
  set ρ := min ρ₀ η with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ hη
  have hdm : ∀ {x y : ℝ}, x ≤ y → disk x ⊆ disk y := fun h => image_mono (closedBall_subset_closedBall h)
  set δ := ρ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ < ρ := by rw [hδ]; linarith
  set K : Set Sph := (pt '' ball (0 : ℂ) δ)ᶜ with hK
  have hO : IsOpen (pt '' ball (0 : ℂ) δ) := OnePoint.isOpenMap_coe _ isOpen_ball
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set G : Set Curve := {b | b.Simple ∧ b.start = pt 0 ∧ b.trace ⊆ disk δ ∧ ∃ z ∈ H, b.finish = pt z ∧ ‖z‖ = δ} with hG
  refine restart_ex hk hw (K := K) hO.isClosed_compl (fun h => h ⟨0, mem_ball_self hδ0, rfl⟩) (G := G)
    (fun hnull => ?_) ?_ ?_
  · have h0 : ∀ᵐ X ∂chordal k w, ¬ (X.firstTime K ∈ Ioo (0 : ℝ) 1 ∧
        X.run (X.firstTime K) ∈ K ∧ X.through K ∈ G) := by
      rw [ae_iff]; simp only [not_not]; exact hnull
    have h1 : ∀ᵐ X ∂chordal k w, False := by
      filter_upwards [circle_first hk hw hδ0, h0] with X h1 h2
      exact h2 ⟨h1.1, h1.2.1, h1.2.2⟩
    exact absurd h1.exists (by rintro ⟨_, h⟩; exact h)
  swap
  · rintro b ⟨-, -, -, z, hz, e, -⟩; rw [e]; exact mem_half.2 hz
  rintro b ⟨bs, b0, bd, z, hz, bz, hzδ⟩ hbh U f hU hf v hv hv0 hvw
  have hbp : pole ∉ b.trace := fun h => by
    obtain ⟨y, -, e⟩ := bd h; exact OnePoint.coe_ne_infty y e
  have hfine := low_fine bs hbh hbp hU hf
  obtain ⟨u, hu, e, e0, e1, eρ, js, jt⟩ := connector ha hδ0 hδρ ht₁
    (fun t ht h => hρ₀s (hdm (min_le_left _ _) h) ⟨t, ht, rfl⟩) hz hzδ
  have hu1 : u < 1 := hu.2.trans ht₁.2
  set a' := e.join (a.part u 1) with ha'
  have s0 : a'.start = pt z := by rw [ha', start_join e1, e0]
  have s1 : a'.finish = pole := by rw [ha', finish_join e1, N31_6.finish_part]; exact ha.1.2.1
  have ho : a'.openTrace ⊆ f '' half := by
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    rcases jt _ ⟨t, htI, rfl⟩ with h | h | ⟨y, hy, h, hyδ⟩
    · exact absurd (js htI ⟨le_rfl, zero_le_one⟩ (h.trans s0.symm)) ht.1.ne'
    · exact absurd (js htI ⟨zero_le_one, le_rfl⟩ (h.trans s1.symm)) ht.2.ne
    · rw [h]; exact out_sub bd hU hf hy hyδ
  obtain ⟨m1, m2⟩ := hfine.lift_mid js (by rw [s0, hf.2.1, bz]) (by rw [s1, hf.2.2]) ho
  obtain ⟨ζ, hζ, h8⟩ := map_near hfine.cont m1.1.2.2 he0
  rw [m2] at h8
  have hPv : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  refine fun hz' => H0 v hv hv0 hvw _ m1 ζ hζ (measure_mono_null (fun Z hZ => ?_)
    (measure_union_null hz' (ae_iff.1 ((N3_2.ae_trace hk.1 hv.1).and (N5_3Fin.legal_good hk hv)))))
  by_cases hZg : Z.trace ⊆ closure half ∧ N5_3Fin.Good Z
  swap; · exact Or.inr hZg
  refine Or.inl ?_
  obtain ⟨hZt, -, hZh⟩ := hZg
  have hZm := map_facts hZt hfine.cont
  have hbe : b.finish = e.start := by rw [e0, bz]
  have hba : b.finish = a'.start := by rw [s0, bz]
  have hbZ : b.finish = (Z.map f).start := by rw [hZm.1, hZh.1, hf.2.1]
  obtain ⟨p1, p2⟩ := split_simple ha.2.1 le_rfl hu.1 hu1
  rw [N1_1.part_zero_one] at p2
  have hdη : ∀ p ∈ disk ρ, p ∈ disk η := fun p hp => hdm (min_le_right _ _) hp
  have f1 : a.fd (b.join a') ≤ e₀ := by
    rw [ha', ← join_assoc' hbe e1]
    have h9 := fd_join (b := a.part u 1) (b' := a.part u 1) p1 (show (b.join e).finish = _ by rw [finish_join hbe, e1])
      (fd_ball he0 (pt 0) hηs ?_ ?_) (by rw [Lib.fd_self]; exact he0.le)
    · rwa [← p2] at h9
    · rw [N15_1.trace_part a le_rfl hu.1.le hu1.le]
      exact (image_mono (Icc_subset_Icc_right hu.2.le)).trans htη
    · rw [trace_join hbe]
      exact union_subset (fun p hp => hdη p (hdm hδρ.le (bd hp))) fun p hp => hdη p (eρ hp)
  have h9 := h8 Z hZt hZ
  have f2 : (b.join a').fd (b.join (Z.map f)) ≤ a'.fd (Z.map f) :=
    fd_join hba hbZ (by rw [Lib.fd_self]; exact Lib.fd_nonneg _ _) le_rfl
  show a.fd (b.join (Z.map f)) < ε
  have := Lib.fd_triangle a (b.join a') (b.join (Z.map f))
  linarith

end IGBlueprint.Lib.N77_3Fin.Sup
