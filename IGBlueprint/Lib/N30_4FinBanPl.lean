import IGBlueprint.Lib.N30_4FinBanOwn
import IGBlueprint.Lib.N30_2FinB2

/-!
# Node 30.4, banks: the mean given one request in the plane is the individual mean

`own_plane`: the mean of the plane field given one stopped ray, with the integer of the field, is the individual mean of the
ray moved to its seed, without the constant of its angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin LQGMetric
open IGBlueprint.Lib.N30_2FinB2
open IGBlueprint.Lib.N21_3Fin (r_pos)
open IGBlueprint.Lib.N25_1Fin (Full align_idx exists_turn_rep Rg bg_cases ae_rg)
open IGBlueprint.Lib.N27_1Q1 (angT meas_angT angT_eq)
open IGBlueprint.Lib.N27_3K8 (pres h21 h22)

/-- The value of a plane field moved to a seed. -/
theorem hvalue_tb {g : PlaneField} {K : Set ℂ} (hK : IsClosed K) (z : ℂ) (c : ℝ) {u : ℂ → ℝ} (hu : Harmonic Kᶜ u)
    (hr : Represents g Kᶜ u) {w : ℂ} (hw : w ∈ ((· + z) '' K)ᶜ) : hvalue (tb z c g) w = u (w - z) - c := by
  have hmv : ∀ w : ℂ, w ∈ ((· + z) '' K)ᶜ → w - z ∈ Kᶜ := fun w hw hK =>
    hw ⟨w - z, hK, sub_add_cancel w z⟩
  have huv : Harmonic ((· + z) '' K)ᶜ fun w => u (w - z) := fun w hw => by
    have h3 : InnerProductSpace.HarmonicAt (fun w => u (w + -z)) w :=
      N30_2Around.harmonicAt_comp_add_const (by rw [← sub_eq_add_neg]; exact hu _ (hmv w hw))
    simp only [← sub_eq_add_neg] at h3
    exact h3
  have hKo : IsOpen ((· + z) '' K)ᶜ := ((Homeomorph.addRight z).isClosedMap _ hK).isOpen_compl
  refine N26_2.hvalue_eq (U := ⊤) hKo (subset_univ _) (g := fun w => u (w - z) - c)
    (fun w hw => (huv w hw).sub (InnerProductSpace.harmonicAt_const _)) (fun φ hφ => ?_) hw
  have h1 : tsupport (sh z φ : ℂ → ℝ) ⊆ Kᶜ := by
    rw [tsupport_sh]
    intro w hw
    have := hmv _ (hφ hw)
    rwa [add_sub_cancel_right] at this
  have i2 : Integrable fun w => u (w - z) * φ w := N26_1Fin.integrable_mul_test φ fun w hw =>
    (HarmonicAt.analyticAt (huv w (hφ hw))).continuousAt
  have i3 : Integrable fun w => c * φ w :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  have e1 : ∫ w, u w * sh z φ w = ∫ w, u (w - z) * φ w := by
    rw [← integral_sub_right_eq_self (fun w => u w * sh z φ w) z]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [sh_apply, sub_add_cancel]
  rw [tb_apply, hr _ h1, e1, show mass φ = ∫ w, φ w from rfl]
  simp only [sub_mul]
  rw [integral_sub i2 i3, integral_const_mul]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {p : Seed} {z : ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {e : Ω → PlaneRay} {I : Ω → ℤ}
  (S : Smp P p z c h γ e I) {W : Window} {k : ℕ}

include S

/-- **The mean given one request in the plane**, as in node 30.2, with its value. -/
theorem smp_mean (hW : exitWindow W ⊤) (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    ∃ (M : Ω → PlaneField) (f : ℝ × Ray → PlaneField), Measurable f ∧ AEMeasurable M P ∧
      (∀ᵐ x ∂P, HarmonicDist (M x) ((· + z) '' (e x).trace (stp o W (e x)))ᶜ) ∧
      GreenGiven P (readSigma P fun x => (stp o W (γ x k), Ray.history ⊤ (γ x) (stp o W (γ x k))))
        (fun x => h x - M x) (fun _ => 0) (fun x => ((· + z) '' (e x).trace (stp o W (e x)))ᶜ) ∧
      (∀ᵐ x ∂P, M x = f (stp o W (γ x k), Ray.history ⊤ (γ x) (stp o W (γ x k))) +
        (((γ x 0).index (min (stp o W (γ x k)) (Ray.endTime ⊤ (γ x) 0)) : ℝ) * p.r) • regular ⊤ (fun _ => 1)) ∧
      ∀ᵐ x ∂P, (γ x k).hasBanks p (stp o W (γ x k)) ∧ (γ x k).trace (stp o W (γ x k)) = (e x).trace (stp o W (e x)) ∧
        ∀ w ∈ ((· + z) '' (e x).trace (stp o W (e x)))ᶜ,
          hvalue (M x) w = (γ x k).mean p (stp o W (γ x k)) (w - z) - c := by
  have hp := S.good
  have hprob := S.prob
  have hJ := pres hp
  have := hJ.1
  have hr := r_pos hp
  have hτ := Smp.stop_stp hp hW o
  obtain ⟨B, hB⟩ := stp_bdd hW o
  have hfull := (N25_1Fin.entLaws_of N27_3K8.h21 hp).full
  have hB' : ∀ᵐ y ∂entrance p, stp o W y.1 ≤ max B 0 := hfull.mono fun y hy => (hB _ hy).trans (le_max_left _ _)
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData hJ hτ
  obtain ⟨M', h'⟩ := relift hp hJ h₁ 0 hB' 0
  obtain ⟨M₀, n₀, h₀⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) 0)
  obtain ⟨M₂, n₂, h₂⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) (max B 0))
  -- the integer
  have hidx : ∀ᵐ y ∂entrance p, ∀ i m : ℤ, (y.1.addIndex i).aligned p (shift y.2.rep (m * p.r)) →
      m + ni p M' y = i + turn (y.1.U (min 0 (stp o W y.1))) := by
    filter_upwards [align_idx hp hJ h₀, idx_const hp hJ h₀ h₂ (ae_of_all _ fun _ => le_max_right _ _),
      idx_const hp hJ h' h₂ hB'] with y y1 y2 y3 i m him
    have h1 := y1 i m him
    have h2 : idx M' (fun x => 0 - turn (x.1.U (min 0 (stp o W x.1)))) y =
        ni p M' y + (0 - turn (y.1.U (min 0 (stp o W y.1)))) := rfl
    rw [y2, ← y3, h2] at h1
    omega
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hne : Nonempty PlaneField := ⟨0⟩
  obtain ⟨gM, hgM, hM⟩ := known_factor (F := hist (p := p) (stp o W)) (M := M') fun B hB =>
    known_read (h'.green.2.1 B hB)
  let Φ : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))
  have hΦ : AEMeasurable Φ P := S.law.1
  have hR : AEMeasurable (fun x => tb z 0 (rsd p M' (Φ x))) P := by
    have h1 := aem_rsd hp h'
    rw [← S.law.2] at h1
    exact (measurable_tb z 0).comp_aemeasurable (h1.comp_aemeasurable hΦ)
  -- the mean in terms of the plane pair
  choose m hm using fun x => exists_turn_rep hr (moveField ⊤ z c (h x))
  have hMx : ∀ x, h x - tb z 0 (rsd p M' (Φ x)) =
      tb z (c - ((m x + ni p M' (Φ x) : ℤ) : ℝ) * p.r) (M' (Φ x)) := fun x => by
    refine N25_2.fld_ext fun φ => ?_
    have h1 := congrArg (fun g : PlaneField => g (sh z φ)) (hm x)
    beta_reduce at h1
    rw [N25_2Pin.shift_apply, seen_apply, mass_sh] at h1
    show h x φ - tb z 0 _ φ = _
    rw [tb_apply, tb_apply, rsd_apply, mass_sh]
    have h2 : h x φ = (Φ x).2.rep (sh z φ) + m x * p.r * mass φ - c * mass φ := by
      rw [← h1]; ring
    rw [h2]
    push_cast
    ring
  refine ⟨fun x => h x - tb z 0 (rsd p M' (Φ x)), fr p z c k gM, measurable_fr p z c k hgM, measurable_dfld.comp_aemeasurable (S.mh.prodMk hR), ?_, ?_, ?_, ?_⟩
  · filter_upwards [S.pull h'.rep] with x x1
    rw [hMx]
    exact harm_tb z _ ⟨_, fun w hw => (x1.1.1 w hw).add (InnerProductSpace.harmonicAt_const _), x1.2⟩
  · rw [← S.sig_eq hW hk o]
    have h1 := green_seed hp hJ h' hΦ S.law.2 z
    have h2 : (fun x => h x - (h x - tb z 0 (rsd p M' (Φ x)))) = fun x => tb z 0 (rsd p M' (Φ x)) :=
      funext fun x => sub_sub_cancel _ _
    rw [h2]
    exact h1
  · filter_upwards [S.full, S.seq, S.time_eq hW hk o, S.pull hM, S.pull hidx, S.ali] with x x1 x2 x3 x4 x5 x6
    rw [hm x] at x6
    have h1 := x5 (I x) (m x) x6
    have hle := stp_le_lv x1 hW.1 hk o
    rw [hMx, x3]
    simp only [x2]
    rw [ix_seq x1]
    set T := stp o W (e x)
    have hg : Ray.history ⊤ ((e x).addIndex (I x)).sequence T k ∈ Good := by
      rw [hist_k x1 (I x) hle]
      exact good_absolute (N26_1Fin.good_addIndex x1.st.1 _) _
    have hc : N20_0.planeContinuous (Ray.history ⊤ ((e x).addIndex (I x)).sequence T k) =
        Ray.history ⊤ ((e x).addIndex (I x)).sequence T k := ite_eq_left ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
    have h2 : fr p z c k gM (T, Ray.history ⊤ ((e x).addIndex (I x)).sequence T) =
        tb z c (shift (M' (Φ x)) (((turn ((e x).U (min 0 T)) - turn ((e x).U (min (lv 0 (e x)) T)) : ℤ) : ℝ) * p.r)) := by
      unfold fr
      dsimp only
      rw [hc, angT_eq hg, turn_seq x1 (I x) hle, record_seq x1 (I x) hle, x4]
      rfl
    rw [h2]
    refine N25_2.fld_ext fun φ => ?_
    show _ = tb z c _ φ + ((_ * p.r) • regular ⊤ (fun _ => 1) : PlaneField) φ
    rw [one_apply, tb_apply, tb_apply, N25_2Pin.shift_apply, mass_sh, h1]
    push_cast
    ring
  · filter_upwards [S.full, S.seq, S.time_eq hW hk o, S.pull h'.rep, S.pull hidx, S.ali] with x x1 x2 x3 x4 x5 x6
    rw [hm x] at x6
    have h1 := x5 (I x) (m x) x6
    have hle := stp_le_lv x1 hW.1 hk o
    rw [hMx, x3]
    set T := stp o W (e x)
    have hcl : IsClosed ((e x).trace T) := (N21_3.isCompact_trace_of_admissible (full_adm x1) T).isClosed
    have hgk : γ x k = ((e x).addIndex (I x)).absolute (lv k (e x)) := by rw [x2]; rfl
    have hsp : SamePast ((e x).addIndex (I x)) (γ x k) T := by
      rw [hgk]
      exact (SamePast.absolute _ (lv k (e x))).mono hle
    have h0 : Tendsto ((e x).addIndex (I x)).η atBot (𝓝 0) :=
      show Tendsto (e x).η atBot (𝓝 0) from Starts.tendsto x1.st
    have hco : ContinuousOn ((e x).addIndex (I x)).η (Iic T) := x1.st.1.2.1.continuousOn
    have hbk := N26_1Fin.hasBanks_addIndex (e x) (I x) p hp.1 x4.1 hcl.isOpen_compl
    refine ⟨hsp.hasBanks h0 hco le_rfl p hbk, (hsp.trace le_rfl).symm, fun w hw => ?_⟩
    have hwK : w - z ∈ (e x).outside T := fun hK => hw ⟨w - z, hK, sub_add_cancel w z⟩
    have hw0 : w - z ≠ 0 := ne_zero_of_outside hwK
    rw [hvalue_tb hcl z _ (u := fun v => (e x).mean p T v + ((0 - turn ((e x).U (min 0 T)) : ℤ) : ℝ) * p.r) (fun w hw => (x4.1.1 w hw).add (InnerProductSpace.harmonicAt_const _)) x4.2 hw,
      ← hsp.mean h0 le_rfl p hw0, N26_1Fin.mean_addIndex (e x) (I x) p hp.1 x4.1 hwK, h1]
    push_cast
    ring

omit S in
/-- **One request in the plane, with its banks.** -/
theorem own_plane {n : ℕ} (d : Survey n) (hU : d.b.U = ⊤) {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
    (hs : d.samples P h γ) (i : Fin n) (o : Option ℝ) {W : Window} {k : ℕ}
    (hW : exitWindow W (around d.b.U (d.z i))) (hk : points W ⊆ points (exhauster (around d.b.U (d.z i)) k)) :
    ∃ M : Ω → Fld d.b.U, SplitMean d.b P
        (readSigma P fun x => Schedule.record d.b.U d.z (γ x) (oneCut i o W k (γ x)) .all) h
        (fun x => Schedule.outside d.b.U d.z (γ x) (oneCut i o W k (γ x))) M ∧
      ∀ᵐ x ∂P, points (Schedule.outside d.b.U d.z (γ x) (oneCut i o W k (γ x))) =
          points d.b.U \ (· + d.z i) '' (γ x i k).trace (stp o W (γ x i k)) ∧
        OwnAt d.b.U (d.z i) (d.θ i * d.p.σ) d.p (γ x i k) (stp o W (γ x i k)) (M x) := by
  obtain ⟨b, p, z, θ⟩ := d
  obtain ⟨hp, -, -, hf⟩ := hs
  change p.good at hp
  change RayFamily b p P z θ h γ at hf
  rcases bg_cases hf.1 with ⟨hU', -⟩ | ⟨-, rfl⟩
  · exact absurd hU hU'
  have hprob : IsProbabilityMeasure P := hf.2.1
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr := N21_3Fin.r_pos hp
  change exitWindow W (around ⊤ (z i)) at hW
  change points W ⊆ points (exhauster (around ⊤ (z i)) k) at hk
  rw [N25_1Fin.around_top rfl] at hW hk
  obtain ⟨e, I, S⟩ := exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
  obtain ⟨M, f, hfm, hM, hharm, hG, hMf, hv⟩ := smp_mean S hW hk o
  have hA := outside_one (z := z) S hW hk o
  have had : Schedule.adapted ⊤ z P γ (fun x => oneCut i o W k (γ x)) .all := adapted i S.mg S.rg hW.1 hk o
  have hrec := N25_1Fin.recovers_record (b := .plane p.r) (ae_rg h21 h22 hp hf) had .all
  have hR : AEMeasurable (fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) P := hrec.1
  have hsig : readSigma P (fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) =
      readSigma P fun x => (stp o W (γ x i k), Ray.history ⊤ (γ x i) (stp o W (γ x i k))) :=
    le_antisymm (N42_1Fin.readSigma_mono_of (measurable_wr i) (ae_of_all _ fun x => record_one z (γ x) i o W k .all))
      (N42_1Fin.readSigma_mono_of measurable_rd (ae_of_all _ fun x => (rd_record z (γ x) i o W k .all).symm))
  refine ⟨M, ⟨?_, hM, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, u, hu, hue⟩ := hrec
    exact recorded_of hR hu (hue.mono fun x hx => hx.symm)
  · refine recorded_of (f := fun L => (reduceField p.r (f (rd L))).rep) hR
      ((N21_2.measurable_rep hr).comp ((N22_1Fin.measurable_reduceField p.r).comp (hfm.comp measurable_rd))) ?_
    filter_upwards [hMf] with x hx
    show (reduceField p.r (M x)).rep = (reduceField p.r (f (rd (Schedule.record ⊤ z (γ x) _ .all)))).rep
    rw [rd_record, hx]
    refine congrArg ModField.rep (Quot.sound
      ⟨(γ x i 0).index (min (stp o W (γ x i k)) (Ray.endTime ⊤ (γ x i) 0)), ?_⟩).symm
    refine N25_2.fld_ext fun φ => ?_
    show f _ φ + ((_ * p.r) • regular ⊤ (fun _ => 1) : PlaneField) φ = _
    rw [one_apply, N25_2Pin.shift_apply]
  · filter_upwards [hharm, hA] with x x1 x2
    show HarmonicDist (M x) (points (Schedule.outside ⊤ z (γ x) (oneCut i o W k (γ x))))
    rw [x2]
    exact x1
  · show GreenGiven P (readSigma P fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) _ _ _
    rw [hsig]
    exact N26_1Fin.greenGiven_congr hG (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)
  · filter_upwards [hA, hv] with x x1 ⟨x2, x3, x4⟩
    refine ⟨x1.trans ?_, x2, fun f R hf hr hT y hy => ?_⟩
    · show _ = points ⊤ \ (· + z i) '' (γ x i k).trace (stp o W (γ x i k))
      rw [x3, compl_eq_univ_sdiff]; rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [halfDisk_mem_nhdsWithin hy] with w hw
      have h1 : f w ∈ ((· + z i) '' (e x).trace (stp o W (e x)))ᶜ := by
        have h2 := (hT hw).2
        rwa [x3] at h2
      exact (sub_eq_zero.2 (x4 _ h1)).symm

omit S in
/-- **One request with its banks**, for every survey. -/
theorem own {n : ℕ} (d : Survey n) {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
    (hs : d.samples P h γ) (i : Fin n) (o : Option ℝ) {W : Window} {k : ℕ}
    (hW : exitWindow W (around d.b.U (d.z i))) (hk : points W ⊆ points (exhauster (around d.b.U (d.z i)) k)) :
    ∃ M : Ω → Fld d.b.U, SplitMean d.b P
        (readSigma P fun x => Schedule.record d.b.U d.z (γ x) (oneCut i o W k (γ x)) .all) h
        (fun x => Schedule.outside d.b.U d.z (γ x) (oneCut i o W k (γ x))) M ∧
      ∀ᵐ x ∂P, points (Schedule.outside d.b.U d.z (γ x) (oneCut i o W k (γ x))) =
          points d.b.U \ (· + d.z i) '' (γ x i k).trace (stp o W (γ x i k)) ∧
        OwnAt d.b.U (d.z i) (d.θ i * d.p.σ) d.p (γ x i k) (stp o W (γ x i k)) (M x) := by
  by_cases hU : d.b.U = ⊤
  · exact own_plane d hU hs i o hW hk
  obtain ⟨b, p, z, θ⟩ := d
  obtain ⟨hp, -, -, hf⟩ := hs
  rcases bg_cases hf.1 with ⟨-, U, m, hb, h1, h2, h3⟩ | ⟨hU', -⟩
  swap
  · exact absurd hU' hU
  change b = .proper U m at hb
  subst hb
  have := hf.2.1
  exact own_proper hp ⟨h1, h3, hU, h2⟩ hf.2.2.1.1 (hf.2.2.2.1 i) hW.1 hk o

end IGBlueprint.Lib.N30_4Fin
