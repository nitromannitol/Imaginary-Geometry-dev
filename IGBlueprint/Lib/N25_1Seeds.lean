import IGBlueprint.Lib.N25_1Dichotomy
import IGBlueprint.Lib.N25_1Grid
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N21_1DiskJointStop

/-! Regularity of the rays in an ordinary family, and triviality of the
labelled germ when every request has zero duration (Node 25.1). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N25_1

/-- The statement of Node 22.1, taken as a hypothesis by the modules below. -/
abbrev N22_1Hyp : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m)

/-- Continuity, `Tendsto η atBot (𝓝 0)`, and consistency of every ray `γ x i`
in an `OrdinaryFamily`, deduced from `n21_2`/`n21_3` (plane) or `h22` (proper). -/
theorem ordinaryFamily_ray_regularity {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {b : Background} {k : ℝ} {P : Measure Ω} {z : Fin n → ℂ} {θ : Fin n → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) (h22 : N22_1Hyp) :
    (∀ᵐ x ∂P, ∀ i : Fin n, ∀ m : ℕ, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0)) ∧
    (∀ᵐ x ∂P, ∀ i : Fin n, Ray.consistent (exhauster (around b.U (z i))) (γ x i)) ∧
    (∀ i : Fin n, Exhausts (around b.U (z i)) (exhauster (around b.U (z i)))) := by
  obtain ⟨hk, ⟨hfits, hProb, hh, hSam, hInd⟩⟩ := hf
  let p : Seed := .flow k 0 0
  have hp : p.good := by
    refine ⟨hk.1, ?_⟩
    simp [p, Seed.flow]
    linarith [hk.2]
  have hExh : ∀ i : Fin n, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) := fun i => by
    by_cases htop : b.U = ⊤
    · have har : around b.U (z i) = ⊤ := by simp [around, htop]
      rw [har]
      exact Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) isConnected_univ (Set.mem_univ 0))
    · have hprop := properData_around hfits.1 hfits.2.1 htop (hSam i).1 (θ i * p.σ)
      exact Classical.epsilon_spec (h22 p (around b.U (z i)) _ hp hprop).2.1
  have hper : ∀ i : Fin n,
      (∀ᵐ x ∂P, ∀ m : ℕ, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0)) ∧
      (∀ᵐ x ∂P, Ray.consistent (exhauster (around b.U (z i))) (γ x i)) := fun i => by
    by_cases htop : b.U = ⊤
    · have hSi := hSam i
      simp only [RaySample, htop, ↓reduceIte] at hSi
      obtain ⟨_, _, e, heLaw, hseq⟩ := hSi
      have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical :=
        (N24_5.isEntrance hp).2.2.1
      have heCan : ∀ᵐ x ∂P, (e x).canonical := ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hEnt)
      have hExhTop : Exhausts ⊤ (exhauster ⊤) := by
        simpa [around, htop] using hExh i
      have hhar : around b.U (z i) = ⊤ := by simp [around, htop]
      rw [hhar]
      have hboth : ∀ᵐ x ∂P, (∀ m : ℕ, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0)) ∧
          Ray.consistent (exhauster ⊤) (γ x i) := by
        filter_upwards [heCan, hseq] with x hx ⟨j, _, hγx⟩
        have hadm : (e x).admissible := ⟨hx.1, fun T => ⟨(hx.2 T).1, (hx.2 T).2.1⟩⟩
        have hgen : (e x).generated := fun T => (hx.2 T).1
        have hcont_e : e x ∈ N20_0.planeCont := N21_3.admissible_cont hadm
        have hcont_j : (e x).addIndex j ∈ N20_0.planeCont := by
          refine ⟨⟨hcont_e.1.1.add continuous_const, hcont_e.1.2⟩, hcont_e.2⟩
        have hlim_j : Tendsto ((e x).addIndex j).η atBot (𝓝 0) := (hgen 0).1
        have hhit : ∀ m : ℕ, ∃ t, ((e x).addIndex j).η t ∉ points (exhauster ⊤ m) := fun m => by
          have hx0 := N22_1.generated_has_exit hgen (hExhTop.1 m).1.1
            ((hExhTop.1 m).1.2.2.1.isBounded.subset subset_closure)
          exact hx0
        rw [hγx]
        refine ⟨fun m => ?_, fun m => ?_⟩
        · refine ⟨⟨⟨hcont_j.1.1.comp (continuous_const.min continuous_id),
            hcont_j.1.2.comp (continuous_const.min continuous_id)⟩,
            hcont_j.2.comp (continuous_const.min continuous_id)⟩, ?_⟩
          exact hlim_j.comp (tendsto_min_atBot _)
        · obtain ⟨hTm, hst⟩ := N22_1.exitRay_stopped_of_hit (hExhTop.1 m).1.1 hcont_j.1.2 hlim_j (hhit m)
          obtain ⟨hTm1, hst1⟩ := N22_1.exitRay_stopped_of_hit (hExhTop.1 (m + 1)).1.1 hcont_j.1.2 hlim_j (hhit (m + 1))
          refine ⟨hst, ?_⟩
          set e₀ := (e x).addIndex j
          set tm := e₀.exitTime (exhauster ⊤ m)
          set tm1 := e₀.exitTime (exhauster ⊤ (m + 1))
          have hsub_m : points (exhauster ⊤ m) ⊆ points (exhauster ⊤ (m + 1)) :=
            subset_closure.trans (hExhTop.1 m).2.2
          have hhit_m : e₀.η tm ∉ points (exhauster ⊤ m) := by
            have h1 := hst.1; rw [hTm] at h1
            change e₀.η (min tm tm) ∉ points (exhauster ⊤ m) at h1; rwa [min_self] at h1
          have hprev_m : ∀ u < tm, e₀.η u ∈ points (exhauster ⊤ m) := fun u hu => by
            have h1 := hst.2.1 u (by rwa [hTm])
            change e₀.η (min tm u) ∈ points (exhauster ⊤ m) at h1; rwa [min_eq_right hu.le] at h1
          have hhit_m1 : e₀.η tm1 ∉ points (exhauster ⊤ (m + 1)) := by
            have h1 := hst1.1; rw [hTm1] at h1
            change e₀.η (min tm1 tm1) ∉ points (exhauster ⊤ (m + 1)) at h1; rwa [min_self] at h1
          have htm_le : tm ≤ tm1 := by
            by_contra hlt; push_neg at hlt
            exact hhit_m1 (hsub_m (hprev_m tm1 hlt))
          have hT_abs : (e₀.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m) = tm :=
            N22_1.exitTime_absolute_of_first htm_le hhit_m hprev_m
          change (e₀.exitRay (exhauster ⊤ (m + 1))).absolute
              ((e₀.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m)) =
            e₀.absolute tm
          rw [hT_abs]
          change (e₀.absolute tm1).absolute tm = e₀.absolute tm
          rw [N22_1.absolute_absolute, min_eq_right htm_le]
      exact ⟨hboth.mono fun _ h => h.1, hboth.mono fun _ h => h.2⟩
    · have hSi := hSam i
      simp only [RaySample, htop, ↓reduceIte] at hSi
      obtain ⟨hzU, _, hLaw⟩ := hSi
      set V := around b.U (z i)
      set mV := fun w => b.m (w + z i) + θ i * p.σ
      have hprop := properData_around hfits.1 hfits.2.1 htop hzU (θ i * p.σ)
      have h22i := h22 p V mV hp hprop
      have hExhi : Exhausts V (exhauster V) := hExh i
      have hMax : Maximal p V mV (exhauster V) (maximal p V mV) := by
        obtain ⟨J, hJ, _⟩ := h22i.2.2.1 (exhauster V) hExhi
        exact Classical.epsilon_spec ⟨J, hJ⟩
      have hPres : ∀ m : ℕ, ExitPrescription p mV (exhauster V m) (exitJoint p mV (exhauster V m) V) := fun m => by
        obtain ⟨⟨J', hJ', _⟩, _, _⟩ := h22i.1 (exhauster V m) (hExhi.1 m).1
        exact Classical.epsilon_spec ⟨J', hJ'⟩
      have hcont_m : ∀ m : ℕ, ∀ᵐ y ∂(maximal p V mV),
          y.1 m ∈ N20_0.planeCont ∧ Tendsto (y.1 m).η atBot (𝓝 0) := fun m => by
        have hJ := hPres m
        have h1 : ∀ᵐ q ∂(exitJoint p mV (exhauster V m) V),
            q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
          filter_upwards [N22_1.exit_continuous hJ, hJ.2.1] with q hqc hq
          exact ⟨hqc, hq.2.1.1.1⟩
        exact ae_of_ae_map (hMax.2.2 m).1 ((hMax.2.2 m).2.symm ▸ h1)
      have hboth : ∀ᵐ y ∂(maximal p V mV),
          (∀ m : ℕ, y.1 m ∈ N20_0.planeCont ∧ Tendsto (y.1 m).η atBot (𝓝 0)) ∧
          Ray.consistent (exhauster V) y.1 := by
        filter_upwards [ae_all_iff.2 hcont_m, hMax.2.1] with y h1 h2
        exact ⟨h1, h2⟩
      have hP_both := ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ hboth)
      exact ⟨hP_both.mono fun _ h => h.1, hP_both.mono fun _ h => h.2⟩
  exact ⟨ae_all_iff.2 fun i => (hper i).1, ae_all_iff.2 fun i => (hper i).2, hExh⟩

/-! ## Grid windows -/

/-- Union of the selected closed dyadic squares of level `n`. -/
abbrev gridSet (K : Set ℂ) (n : ℕ) : Set ℂ :=
  {w | ∃ i j : ℤ, w ∈ {z : ℂ | z.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧
      z.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)} ∧
    ((∃ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧
        z.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)}, ∃ u ∈ K,
      max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ n) ∨
    (¬ Bornology.IsBounded K ∧ ∀ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧
        z.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ n ≤ max |v.re| |v.im|))}

/-- The relative grid neighborhood of `K` in `U`, equal to the frozen `grid` by `rfl`. -/
abbrev gridWin (U : Window) (K : Set ℂ) (n : ℕ) : Window := win (points U ∩ gridSet K n)

theorem points_gridWin_subset (U : Window) (K : Set ℂ) (n : ℕ) :
    points (gridWin U K n) ⊆ points U ∩ gridSet K n :=
  interior_subset

theorem gridWin_antitone (U : Window) (K : Set ℂ) : Antitone (gridWin U K) :=
  rawGrid_win_antitone U K

theorem abs_sub_le_quarter {a c d i : ℝ} (hd : 4 ≤ d) (h1 : i ≤ a * d) (h2 : a * d ≤ i + 1)
    (k1 : i ≤ c * d) (k2 : c * d ≤ i + 1) : |a - c| ≤ 1 / 4 := by
  have hd0 : 0 < d := by linarith
  have h : |(a - c) * d| ≤ 1 := by
    rw [abs_le, sub_mul]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hd0] at h
  have h' := mul_nonneg (sub_nonneg.2 hd) (abs_nonneg (a - c))
  nlinarith

/-- Fine grid neighborhoods of a finite set stay in one ball. -/
theorem gridWin_finite_ball (U : Window) (S : Finset ℂ) :
    ∃ R > 0, ∀ n ≥ 2, points (gridWin U (S : Set ℂ) n) ⊆ Metric.ball (0 : ℂ) R := by
  refine ⟨(∑ w ∈ S, ‖w‖) + 2,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) two_pos,
    fun n hn w hw => ?_⟩
  obtain ⟨i, j, ⟨⟨h1, h2⟩, h3, h4⟩, hc⟩ := (points_gridWin_subset U (S : Set ℂ) n hw).2
  have hd : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h ⊢
    exact h
  rcases hc with ⟨v, ⟨⟨k1, k2⟩, k3, k4⟩, u, huS, hvu⟩ | ⟨hunb, _⟩
  · have hq : 2 / (2 : ℝ) ^ n ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have a1 : |v.re - u.re| ≤ 1 / 2 := (le_max_left _ _).trans (hvu.trans hq)
    have a2 : |v.im - u.im| ≤ 1 / 2 := (le_max_right _ _).trans (hvu.trans hq)
    have b1 : |w.re - v.re| ≤ 1 / 4 := abs_sub_le_quarter hd h1 h2 k1 k2
    have b2 : |w.im - v.im| ≤ 1 / 4 := abs_sub_le_quarter hd h3 h4 k3 k4
    have hu : ‖u‖ ≤ ∑ x ∈ S, ‖x‖ :=
      Finset.single_le_sum (f := fun x : ℂ => ‖x‖) (fun x _ => norm_nonneg x) (Finset.mem_coe.1 huS)
    have hn1 := Complex.norm_le_abs_re_add_abs_im (w - u)
    rw [Complex.sub_re, Complex.sub_im] at hn1
    have e1 := abs_sub_le w.re v.re u.re
    have e2 := abs_sub_le w.im v.im u.im
    have hn2 := norm_add_le (w - u) u
    rw [sub_add_cancel] at hn2
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  · exact absurd S.finite_toSet.isBounded hunb

theorem wall_win_sdiff {b : Background} {S : Set ℂ} (hS : IsClosed S) (hSU : S ⊆ points b.U) :
    b.wall (win (points b.U \ S)) = S := by
  have h : points (win (points b.U \ S)) = points b.U \ S := (b.U.isOpen.sdiff hS).interior_eq
  unfold Background.wall
  rw [h]
  ext w
  simp only [mem_diff, not_and, not_not]
  exact ⟨fun hw => hw.2 hw.1, fun hw => ⟨hSU hw, fun _ => hw⟩⟩

/-! ## The seed-only germ -/

theorem measurable_patch_mk (O : Window) : Measurable (fun T : Fld O => (⟨O, T⟩ : Patch)) := by
  refine measurable_iff_comap_le.2 ?_
  change MeasurableSpace.comap (fun T : Fld O => (⟨O, T⟩ : Patch))
    (MeasurableSpace.comap (fun p : Patch => (p.dom, p.read)) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  change Measurable (fun T : Fld O => (O, Patch.read ⟨O, T⟩))
  refine measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_)
  by_cases hsub : tsupport (φ : ℂ → ℝ) ⊆ points O
  · have h : (fun T : Fld O => Patch.read ⟨O, T⟩ φ) = fun T => T (asTest O φ) :=
      funext fun T => if_pos hsub
    rw [h]
    exact measurable_distOn_apply _
  · have h : (fun T : Fld O => Patch.read ⟨O, T⟩ φ) = fun _ => 0 := funext fun T => if_neg hsub
    rw [h]
    exact measurable_const

/-- With deterministic record and wall the labelled germ reads only the
field in the grid neighborhoods of that wall. -/
theorem iInf_readSigma_patch_le {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {b : Background} {h : Ω → Fld b.U} {Z : Ω → Y} {A : Ω → Window} {Z₀ : Y}
    {S : Set ℂ} (hZ : ∀ᵐ x ∂P, Z x = Z₀) (hA : ∀ᵐ x ∂P, b.wall (A x) = S) :
    (⨅ m : ℕ, readSigma P (fun x => (Z x, (⟨gridWin b.U (b.wall (A x)) m,
      b.gauge.localize (gridWin b.U (b.wall (A x)) m) (h x)⟩ : Patch)))) ≤
    ⨅ m : ℕ, readSigma P (fun x => b.gauge.localize (gridWin b.U S m) (h x)) := by
  refine iInf_mono fun m => ?_
  have heq : (fun x => (Z x, (⟨gridWin b.U (b.wall (A x)) m,
      b.gauge.localize (gridWin b.U (b.wall (A x)) m) (h x)⟩ : Patch))) =ᵐ[P]
      (fun T : Fld (gridWin b.U S m) => (Z₀, (⟨gridWin b.U S m, T⟩ : Patch))) ∘
        fun x => b.gauge.localize (gridWin b.U S m) (h x) := by
    filter_upwards [hZ, hA] with x hz ha
    exact Prod.ext hz (congrArg (fun K : Set ℂ => (⟨gridWin b.U K m,
      b.gauge.localize (gridWin b.U K m) (h x)⟩ : Patch)) ha)
  rw [N21_1Pair.disk_readSigma_congr heq]
  exact readSigma_mono' P (observed_comp_le' (measurable_const.prodMk (measurable_patch_mk _)))

theorem trivial_of_finite_wall {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    [IsProbabilityMeasure P] (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    (S : Finset ℂ) {B : Set Ω}
    (hB : Known P (⨅ m : ℕ, readSigma P
      (fun x => b.gauge.localize (gridWin b.U (S : Set ℂ) m) (h x))) B) :
    P B = 0 ∨ P Bᶜ = 0 := by
  obtain ⟨U, m, g⟩ := b
  rcases hb with ⟨hG, hne, hm, hg⟩ | ⟨ht, _, hg⟩
  · change U ≠ ⊤ at hne
    change g = .absolute at hg
    subst hg
    have hh' : HasLawOn P h (gffLaw U m) := by
      simpa only [Background.law, if_neg hne] using hh
    refine zero_only_trivial_proper hG.2 hm hh' S (gridWin_antitone U (S : Set ℂ))
      (fun k w hw => (points_gridWin_subset U _ k hw).1) (fun C hC hCS => ?_) B hB
    obtain ⟨k, hk⟩ := exists_disjoint_rawGrid_of_compact
      (U.isOpen.sdiff S.finite_toSet.isClosed) hC hCS
    exact ⟨k, hk.mono_right fun w hw => (points_gridWin_subset U _ k hw).2⟩
  · change U = ⊤ at ht
    subst ht
    have hh' : HasLawOn P h (g.planeLaw ⊤) := by
      simpa [Background.law] using hh
    obtain ⟨R, hR, hball⟩ := gridWin_finite_ball ⊤ S
    refine zero_only_trivial_plane hg hh' S (gridWin_antitone ⊤ (S : Set ℂ)) hR
      ⟨2, fun n hn => hball n hn⟩ (fun C hC hCS => ?_) B hB
    obtain ⟨k, hk⟩ := exists_disjoint_rawGrid_of_compact (U := ⊤) (K := (S : Set ℂ))
      ((⊤ : Window).isOpen.sdiff S.finite_toSet.isClosed) hC fun w hw => ⟨mem_univ w, hCS hw⟩
    exact ⟨k, hk.mono_right fun w hw => (points_gridWin_subset ⊤ _ k hw).2⟩

/-- If every request has zero duration the labelled germ is trivial. -/
theorem trivial_of_all_seed {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {b : Background}
    {P : Measure Ω} [IsProbabilityMeasure P] (hb : b.valid) {z : Fin n → ℂ}
    (hz : ∀ i, z i ∈ points b.U) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l} {s₀ : Schedule n l}
    (hs₀ : ∀ j, (s₀ j).atCut = .seed) (hae : ∀ᵐ x ∂P, s x = s₀) (d : Disclosure) {B : Set Ω}
    (hB : Known P (⨅ m : ℕ, readSigma P (fun x => (Schedule.record b.U z (γ x) (s x) d,
      (⟨gridWin b.U (b.wall (Schedule.outside b.U z (γ x) (s x))) m,
        b.gauge.localize (gridWin b.U (b.wall (Schedule.outside b.U z (γ x) (s x))) m)
          (h x)⟩ : Patch)))) B) :
    P B = 0 ∨ P Bᶜ = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ w, w ∈ (S : Set ℂ) ↔ ∃ j, z (s₀ j).label = w :=
    ⟨Finset.univ.image fun j : Fin l => z (s₀ j).label, fun w => by simp⟩
  have hSU : (S : Set ℂ) ⊆ points b.U := fun w hw => by
    obtain ⟨j, rfl⟩ := (hS w).1 hw
    exact hz _
  have hZ : ∀ᵐ x ∂P, Schedule.record b.U z (γ x) (s x) d =
      List.ofFn fun j : Fin l => ((s₀ j).label, RayCut.seed, (s₀ j).shows d, (default : Ray)) := by
    filter_upwards [hae] with x hx
    rw [hx]
    change List.map _ (List.ofFn s₀) = _
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp [hs₀ j]
  have hA : ∀ᵐ x ∂P, b.wall (Schedule.outside b.U z (γ x) (s x)) = (S : Set ℂ) := by
    filter_upwards [hae] with x hx
    have hseen : ∀ j, (s₀ j).seen b.U z (γ x) = {z (s₀ j).label} := fun j => by
      simp only [Request.seen, hs₀ j, RayCut.pointsSeen]
    have hun : Schedule.union b.U z (γ x) (s x) = (S : Set ℂ) := by
      have h1 : (⋃ j : Fin l, (s₀ j).seen b.U z (γ x)) = (S : Set ℂ) := by
        ext w
        rw [mem_iUnion, hS w]
        exact exists_congr fun j => by rw [hseen j, mem_singleton_iff, eq_comm]
      rw [hx, Schedule.union, h1, S.finite_toSet.isClosed.closure_eq, inter_eq_right.2 hSU]
    rw [Schedule.outside, hun]
    exact wall_win_sdiff S.finite_toSet.isClosed hSU
  obtain ⟨B', h1, h2⟩ := hB
  exact trivial_of_finite_wall hb hh S ⟨B', iInf_readSigma_patch_le hZ hA _ h1, h2⟩

end IGBlueprint.Lib.N25_1
