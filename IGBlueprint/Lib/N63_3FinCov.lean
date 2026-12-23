import IGBlueprint.Lib.N63_3FinFld
import IGBlueprint.Lib.N63_1FinFix

/-!
# Node 63.3: a chord follows the curves of the field, in a fixed chart

`strand_fix`: let `F` be conformal from the half-plane into the window `U`. Almost every stage of a legal word whose field is `h` at the angle `φ`,
read through `F`, is carried by `F` to stretches of the curves (`cds`) of `h`, for all fields `h` on `U` at once. `chord_fix`: the same for the
chord of the field and for its mirror image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N43_1Fin (Conf Basis ChartOk Hits RepW)
open IGBlueprint.Lib.N63_1Fin (Cvd cvd_of_fol back_half sh_sh)

variable {k φ : ℝ} {w : Word}

theorem law_shift {b : Steps} (hb : b.valid) (c : ℝ) : b.law.map (fun g => shift g c) = (b.withHeight c).law :=
  ((N62_5Fin.fol_law hb).shift c).2.eq (S := ∅) (fun x hx => (hb x hx).mono fun _ hz => congrArg (· + c) hz) finite_empty fun _ _ => rfl

/-- **A chord in a fixed chart.** -/
theorem strand_fix (hk : flowing k) (hw : w.legal) {U V : Window} (hV : V ≤ U) {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf hWin V F G A)
    {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure half)) (hF : ∀ z ∈ H, Ψ (pt z) = pt (F z)) {ι : Type} [Countable ι] {q : ℕ → ℂ}
    (hq : denseList U q) {ws : ι → Window × Window} (hws : Basis (points U) ws) (φ : ℝ) :
    ∀ᵐ p ∂coupled k w, ∀ h : Fld U, shift p.2 (-(φ * chi k)) = pullAdd hWin F (fun v => -chi k * A v) h →
      Cvd p.1.path Ψ (cds k φ q ws h) := by
  have hPv := N47_2Fin.Pie.planeVersion hk
  have hS : ShortHelpers k := N47_2Fin.Pie.shortHelpers hk
  have hr := N5_2.ready_of_legal hw
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
  set b : Steps := N7_1H.stepsOf k w with hbd
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have hbs : (b.withHeight (-(φ * chi k))).valid := fun x hx => (hb x hx).mono fun _ hz => congrArg (· + -(φ * chi k)) hz
  have hHm : Harmonic (points hWin) (b.withHeight (-(φ * chi k))).mean := (N25_6Fin.mean_spec hbs).1
  have f1 := N43_1Fin.ae_chart hk hPv C hHG hHt hHc le_rfl hHm φ hws hV (q := q) (e := en)
  have hbl : gffLaw hWin (b.withHeight (-(φ * chi k))).mean = (b.withHeight (-(φ * chi k))).law := rfl
  rw [hbl, ← law_shift hb, show b.law = w.field k from N43_2Fin.law_stepsOf w] at f1
  have f1' := ae_of_ae_map (N42_1Fin.measurable_shift _).aemeasurable f1
  rw [← N37_3.coupled_snd hk.1 hr.1] at f1'
  have f1'' := ae_of_ae_map measurable_snd.aemeasurable f1'
  have f2 := N43_1Fin.chord_claims hk hS hPv hr (C.pull_dense hq hV hen) (C.pull_basis hws hV)
  have f4 : ∀ᵐ a ∂coupled k w, a.1.life = ⊤ := by
    have h2 := N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with a ha using ha.2.2.2.2.2 hw
  have : Nonempty (Ix q ws) := N47_2Fin.Pie.ix_nonempty hq hws
  obtain ⟨en', hen'⟩ := exists_surjective_nat (Ix q ws)
  filter_upwards [f1'', f2, f4] with p g1 ⟨a1, a2, a3⟩ a5 h hh
  set a := p.1 with had
  set g₀ := shift p.2 (-(φ * chi k)) with hg0
  have hfi : InjOn Ψ half := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hF x hx, hF y hy] at h
    exact congrArg pt (C.bij.injOn hx hy (OnePoint.coe_injective h))
  -- the codes of `h`
  have hch : ChartOk k (φ * (Seed.flow k 0 0).σ) hWin V F _ q en ws g₀ h :=
    g1 U h hV fun O hO1 hO2 => by
      show restrictField O g₀ = _
      rw [hh]
      exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun z hz => hV (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
  have hpc : a.interiorPieces Ψ fun _ n => cds k φ q ws h (en' n) := by
    refine N43_1Fin.stage_pieces a1 a2 C.fd.continuousOn C.bij.injOn hF fun T r v n B' hB' c1 c2 c3 c4 c5 c6 => ?_
    have h1 := a3 T r v n B' hB' c1 c2 c3 c4 c5 c6
    have h2 : Hits RepW (.flow k 0 0) (φ * (Seed.flow k 0 0).σ) _ _ g₀ B' (points hWin) _ :=
      N43_1Fin.Hits.shift (h := g₀) subset_rfl (by
        have e1 : φ * (Seed.flow k 0 0).σ = φ * chi k := rfl
        have e2 : shift g₀ (φ * chi k) = p.2 := by rw [hg0, sh_sh, neg_add_cancel, N25_2Pin.shift_zero]
        rw [e1, e2]; exact h1)
    have hη : Continuous a.η := N4_3Start.eta_continuous a1
    have hα : Continuous (N43_1Fin.tr a) := hη.comp continuous_real_toNNReal
    have hrv : (N43_1Fin.qn r : ℝ) ≤ N43_1Fin.qn v := NNReal.coe_le_coe.2 c3.le
    have him := N43_1Fin.im_all hη (NNReal.coe_lt_coe.2 (c2.trans c3)) c5
    have hKH : N43_1Fin.tr a '' Icc (N43_1Fin.qn r : ℝ) (N43_1Fin.qn v) ⊆ points hWin := by
      rintro _ ⟨y, hy, rfl⟩
      exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
        (him y ⟨(NNReal.coe_le_coe.2 c2.le).trans hy.1, hy.2⟩)
    have hKT : (N43_1Fin.cut a (N43_1Fin.qn r) (N43_1Fin.qn v)).trace ⊆ pt '' (N43_1Fin.tr a '' Icc (N43_1Fin.qn r : ℝ) (N43_1Fin.qn v)) := by
      rw [N43_1Fin.cut_eq a1 a2 (c1.trans c2) c3 c4, N43_1Fin.trace_arc hrv hα.continuousOn]
    obtain ⟨j, l, j1, -, j3⟩ := hch.push C hws hV hen (isCompact_Icc.image hα) hKH hKT h2
    obtain ⟨m, hm⟩ := hen' ⟨(j, l), j1⟩
    refine ⟨0, m, ?_⟩
    show RepW _ _ (cds k φ q ws h (en' m))
    rw [hm]
    exact j3
  have hγ : ContinuousOn a.fromTime unitInterval := N4_3Start.fromTime_continuousOn a1
  have hηc : ∀ t, pt (a.η t) ∈ closure half := fun t => N8_4Fin.half_pt.2 (N4_6PathTip.eta_mem_Hbar a1 t)
  show Cvd (Curve.ofFun a.fromTime) Ψ _
  refine cvd_of_fol hγ (hΨ.mono ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine N4_1.trace_path_subset a1 ?_
    rw [N9_2Path.trace_path a1]; exact ⟨x, hx, rfl⟩
  · refine N47_2Fin.Pie.fol_strand (a := a) (N4_3Start.eta_continuous a1) a2 hΨ hfi hpc (fun _ n => ⟨_, rfl⟩)
      (τ := fun x => (x / (1 - x)).toNNReal) ?_ ?_ (fun x _ => by rw [a5]; exact ENNReal.coe_lt_top) (fun x hx => ?_) fun t _ _ hin => ?_
    · intro x hx y hy hxy
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      refine (Real.toNNReal_lt_toNNReal_iff (div_pos hy.1 h2)).2 ?_
      rw [div_lt_div_iff₀ h1 h2]; nlinarith
    · refine continuous_real_toNNReal.comp_continuousOn (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_)
      have h1 : 0 < 1 - x := by linarith [hx.2]
      exact h1.ne'
    · show Ψ (a.fromTime x) = _
      unfold Stage.fromTime
      rw [ite_eq_left hx.2]
    · obtain ⟨z, hz, h2⟩ := back_half C hΨ hF (hηc t) hin
      rw [← OnePoint.coe_injective h2]; exact hz

/-- Two arguments of one function differ by full turns. -/
theorem lift_turns {F : ℂ → ℂ} {A B : ℂ → ℝ} (hA : Lift H F A) (hB : Lift H F B) : ∃ m : ℤ, ∀ z ∈ H, A z = B z + m * (2 * π) := by
  have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, A Complex.I = B Complex.I + m * (2 * π) := by
    have h1 := N5_3LiftDivide.argOf_quotient (hA.2 _ hi) (hB.2 _ hi)
    rw [div_self (hA.2 _ hi).1] at h1
    have h2 := h1.2
    rw [norm_one, Complex.ofReal_one, one_mul] at h2
    unfold cis at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2.symm
    refine ⟨n, ?_⟩
    have : ((A Complex.I - B Complex.I : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      push_cast
      have h4 := mul_right_cancel₀ Complex.I_ne_zero (show ((A Complex.I - B Complex.I : ℝ) : ℂ) * Complex.I = (n * (2 * π) : ℂ) * Complex.I by rw [hn]; ring)
      push_cast at h4; exact h4
    linarith [Complex.ofReal_injective this]
  have hH : IsPreconnected H := (N43_1Fin.half_greenian.2.2.1).isPreconnected
  refine ⟨m, N5_3LiftBase.arg_lifts_eqOn hH hA.1 (hB.1.add continuousOn_const) hA.2 (fun z hz => ⟨(hB.2 z hz).1, ?_⟩) hi hm⟩
  rw [N34_5FinDsk.cis_turn]; exact (hB.2 z hz).2

/-- **The chord of a field and its mirror image**, in a fixed chart. -/
theorem chord_fix (hk : flowing k) (hw : w.legal) (s : Side) {U : Window} {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F H) (hFi : InjOn F H)
    (hFm : MapsTo F H (points U)) {A₀ : ℂ → ℝ} (hA₀ : Lift H F A₀) {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure half)) (hF : ∀ z ∈ H, Ψ (pt z) = pt (F z))
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList U q) {ws : ι → Window × Window} (hws : Basis (points U) ws) (φ : ℝ) :
    ∀ᵐ g ∂w.field k, ∀ h : Fld U, Rdg (chi k) φ F (N63_6Fin.flp s g) h →
      Cvd ((jointGraph ((k, w), g)).map s.toRight) Ψ (cds k φ q ws h) := by
  have hr := N5_2.ready_of_legal hw
  -- one stage
  have key : ∀ w' : Word, w'.legal → ∀ᵐ p ∂coupled k w', ∀ h : Fld U, Rdg (chi k) φ F p.2 h → Cvd p.1.path Ψ (cds k φ q ws h) := fun w' hw' => by
    have h1 : ∀ᵐ p ∂coupled k w', ∀ m : ℤ, ∀ h : Fld U, shift p.2 (-(φ * chi k)) = pullAdd hWin F (fun v => -chi k * (A₀ v + m * (2 * π))) h →
        Cvd p.1.path Ψ (cds k φ q ws h) := by
      refine ae_all_iff.2 fun m => ?_
      obtain ⟨hV, C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hFd hFi (hA₀.1.add (continuousOn_const (c := (m : ℝ) * (2 * π)))) fun z hz =>
        ⟨(hA₀.2 z hz).1, by rw [Pi.add_apply, N34_5FinDsk.cis_turn]; exact (hA₀.2 z hz).2⟩
      refine strand_fix hk hw' ?_ C hΨ hF hq hws φ
      show points _ ⊆ points U
      rw [hV]; rintro _ ⟨z, hz, rfl⟩; exact hFm hz
    filter_upwards [h1] with p hp h hh
    obtain ⟨A, hA, e⟩ := hh.ex
    obtain ⟨m, hm⟩ := lift_turns hA hA₀
    refine hp m h ?_
    rw [e]
    unfold coordField
    rw [← N21_2.pullAdd_shift_window (U := U) (V := hWin) hFd hFi hFm (c_mul hA.1 (chi k)), sh_sh, add_neg_cancel, N25_2Pin.shift_zero]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => by show -chi k * A z = _; rw [hm z hz]) h
  -- the graph
  have h2 : ∀ᵐ p ∂coupled k w, jointGraph ((k, w), p.2) = p.1.path :=
    ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 hr.1).2
  have h3 : ∀ᵐ p ∂coupled k w, ∀ h : Fld U, Rdg (chi k) φ F (N63_6Fin.flp s p.2) h → Cvd ((jointGraph ((k, w), p.2)).map s.toRight) Ψ (cds k φ q ws h) := by
    cases s with
    | right =>
      filter_upwards [key w hw, h2] with p a1 a2 h hh
      rw [show Side.right.toRight = id from rfl, N1_1.map_id, a2]; exact a1 h hh
    | left =>
      have h4 := key w.swap (N19_1Cor.legal_swap hw)
      rw [← coupled_swap hk.1 hw.1] at h4
      filter_upwards [ae_of_ae_map meas_turnover.aemeasurable h4, h2, N63_1Fin.gd_ae hk.1 hw.1] with p a1 a2 a3 h hh
      have a1 := a1 h hh
      have a4 : (turnover p).1.path = p.1.path.map mirror := (N1_1.path_refl a3).trans (N1_1.map_eq_cmap N1_1.iso_mirror _).symm
      rw [a4] at a1
      rw [a2]; exact a1
  have hsm := N7_3Fin.smp_law ⟨hk.1, hk.2.le⟩ hr
  rw [← hsm] at h3
  exact ae_of_ae_map ((((N7_3Fin.measurable_smp k).comp (measurable_const.prodMk measurable_id)).prodMk measurable_id).aemeasurable) h3

end IGBlueprint.Lib.N63_3Fin
