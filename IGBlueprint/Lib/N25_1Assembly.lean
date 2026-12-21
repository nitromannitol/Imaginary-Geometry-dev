import IGBlueprint.Lib.N25_1Dichotomy
import IGBlueprint.Lib.N25_1Grid
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_1MarkovGrid
import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1Replay

/-! End-to-end assembly of Node 25.1 (`IGBlueprint.n25_1`) taking the exact
frozen `n22_1` proposition as an explicit hypothesis `h22` (so every helper module
in `IGBlueprint.Lib.N25_1*` is 100% strict standard-only, and `IGBlueprint/S25Germ.lean`
discharges `h22` in one line via `IGBlueprint.n22_1`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N25_1

/-- Exact statement of `IGBlueprint.n22_1` parameterized as a Prop hypothesis so
all `N25_1*` library modules remain 100% strict standard-only. -/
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
        have hhit : ∀ m : ℕ, ∃ t, ((e x).addIndex j).η t ∉ points (exhauster ⊤ m) := fun m =>
          N22_1.generated_has_exit hgen (hExhTop.1 m).1.1 ((hExhTop.1 m).1.2.2.1.isBounded.subset subset_closure)
        rw [hγx]
        refine ⟨fun m => ?_, fun m => ?_⟩
        · refine ⟨⟨⟨hcont_j.1.1.comp (continuous_const.min continuous_id),
            hcont_j.1.2.comp (continuous_const.min continuous_id)⟩,
            hcont_j.2.comp (continuous_const.min continuous_id)⟩, ?_⟩
          exact hlim_j.comp (Filter.tendsto_atBot.2 fun a => Filter.eventually_atBot.2 ⟨min _ a, fun t ht => min_le_of_right_le (ht.trans (min_le_right _ _))⟩)
        · obtain ⟨hTm, hst⟩ := N22_1.exitRay_stopped_of_hit (hExhTop.1 m).1.1 hcont_j.1.2 hlim_j (hhit m)
          obtain ⟨hTm1, hst1⟩ := N22_1.exitRay_stopped_of_hit (hExhTop.1 (m + 1)).1.1 hcont_j.1.2 hlim_j (hhit (m + 1))
          refine ⟨hst, ?_⟩
          set e₀ := (e x).addIndex j
          set tm := e₀.exitTime (exhauster ⊤ m)
          set tm1 := e₀.exitTime (exhauster ⊤ (m + 1))
          have hsub_m : points (exhauster ⊤ m) ⊆ points (exhauster ⊤ (m + 1)) :=
            subset_closure.trans (hExhTop.1 m).2.2
          have hhit_m : e₀.η tm ∉ points (exhauster ⊤ m) := by
            have := hst.1; rw [hTm] at this; simpa [PlaneRay.exitRay, PlaneRay.absolute] using this
          have hprev_m : ∀ u < tm, e₀.η u ∈ points (exhauster ⊤ m) := fun u hu => by
            have := hst.2.1 u (by rwa [hTm])
            simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hu.le] using this
          have hhit_m1 : e₀.η tm1 ∉ points (exhauster ⊤ (m + 1)) := by
            have := hst1.1; rw [hTm1] at this; simpa [PlaneRay.exitRay, PlaneRay.absolute] using this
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

/-- **Complete conditional assembly of Node 25.1** (taking `N22_1Hyp` explicitly so this module
is strictly standard-only; `IGBlueprint/S25Germ.lean` instantiates `h22 := IGBlueprint.n22_1`). -/
theorem n25_1_of_n22_1 {Ω : Type} [mΩ : MeasurableSpace Ω]
    (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : OrdinaryFamily b k P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all)
    (h22 : N22_1Hyp)
    (O_grid : Window → Set ℂ → ℕ → Window)
    -- `O_grid` is instantiated by `IGBlueprint.grid` in `S25Germ.lean` via `rfl`!
    (hO_grid_eq : ∀ U K m, O_grid U K m =
      win (points U ∩ {w | ∃ i j : ℤ, w ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
          z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)} ∧
        ((∃ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
            z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)}, ∃ u ∈ K,
          max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ m) ∨
        (¬ Bornology.IsBounded K ∧ ∀ v ∈ {z : ℂ | z.re * (2 : ℝ) ^ m ∈ Icc (i : ℝ) (i + 1) ∧
            z.im * (2 : ℝ) ^ m ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ m ≤ max |v.re| |v.im|))}))
    (d : Disclosure) :
    let Z := fun x => Schedule.record b.U z (γ x) (s x) d
    let A := fun x => Schedule.outside b.U z (γ x) (s x)
    let P₁ := P.restrict {x | Schedule.positive (s x)}
    let P₀ := P.restrict {x | ¬ Schedule.positive (s x)}
    let G_of := fun (Q : Measure Ω) =>
      ⨅ m : ℕ, readSigma Q (fun x => (Z x, (⟨O_grid b.U (b.wall (A x)) m,
        b.gauge.localize (O_grid b.U (b.wall (A x)) m) (h x)⟩ : Patch)))
    AEMeasurable Z P ∧ Recovers P Z A ∧
      (∃ M, SplitMean b P₁ (G_of P₁) h A M ∧
        SplitMean b P₁ (readSigma P₁ (fun x => (Z x, b.gauge.pin (M x)))) h A M) ∧
      (∀ B, Known P₀ (G_of P₀) B → P₀ B = 0 ∨ P₀ Bᶜ = 0) ∧
      P₀.map h = P₀ univ • b.law := by
  intro Z A P₁ P₀ G_of
  obtain ⟨hk, ⟨hfits, hProb, hh, hSam, hInd⟩⟩ := hf
  letI := hProb
  have hγ_m : AEMeasurable γ P := aemeasurable_pi_iff.2 fun i => (hSam i).2.1
  obtain ⟨hcont, hcons, hExh⟩ := ordinaryFamily_ray_regularity hf h22
  have hcont_only : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ N20_0.planeCont :=
    hcont.mono fun x hx i m => (hx i m).1
  have hval : ∀ j : Fin l, ∀ᵐ x ∂P, (s x j).atCut.valid (around b.U (z (s x j).label)) (γ x (s x j).label) :=
    fun j => (ha.2 j).1
  -- 1. `AEMeasurable Z P`
  have hZ_m : AEMeasurable Z P := aemeasurable_schedule_record hγ_m ha.1 hcont_only d
  -- 2. `Recovers P Z A`
  have hRecA : Recovers P Z A := recovers_outside_of_record hZ_m hcont hcons hval
  -- 3. `P₀.map h = P₀ univ • b.law` (unconditional from `N25_1Dichotomy`!)
  have hP0_law : P₀.map h = P₀ univ • b.law := zero_only_field_law ha hh
  -- 4. Split by `schedule_dichotomy ha` into the all-seed case (`P₁ = 0`, `P₀ = P`) and the positive case (`P₀ = 0`, `P₁ = P`)!
  rcases schedule_dichotomy ha with ⟨s₀, hs₀_all, hs_ae⟩ | ⟨j₀, i₀, hpos_ae, hlab_ae⟩
  · -- Case A: All-seed (`P₁ = 0`, `P₀ = P`)!
    have hP1_zero : P₁ = 0 := by
      rw [Measure.restrict_eq_zero]
      exact (ae_iff.1 (hs_ae.mono fun x hx hpos => by
        rw [hx] at hpos; obtain ⟨j, hj⟩ := hpos; exact hj (hs₀_all j)))
    have hP0_eq : P₀ = P := restrict_of_all_seed hs₀_all hs_ae
    refine ⟨hZ_m, hRecA, ?_, ?_, hP0_law⟩
    · -- `P₁ = 0`: `M = 0` works trivially via `splitMean_zero_measure`!
      rw [hP1_zero]
      exact ⟨0, splitMean_zero_measure _ _ _ _ _, splitMean_zero_measure _ _ _ _ _⟩
    · -- `TrivialAt P₀ (G_of P₀)`: deterministic finite set `S = {z (s₀ j).label | j : Fin l} ⊆ points b.U`!
      rw [hP0_eq]
      let S : Finset ℂ := Finset.univ.image fun j : Fin l => z (s₀ j).label
      have hS_sub : (S : Set ℂ) ⊆ points b.U := by
        rintro _ ⟨j, _, rfl⟩; exact (hSam (s₀ j).label).1
      -- For `P`-a.e. `x`, `Z x = Z₀` (deterministic) and `A x = A₀ := win (points b.U \ S)` (deterministic)!
      let Z₀ : Reports n := List.ofFn fun j : Fin l => ((s₀ j).label, .seed, (s₀ j).shows d, default)
      let A₀ : Window := win (points b.U \ (S : Set ℂ))
      have hZ_const : ∀ᵐ x ∂P, Z x = Z₀ := by
        filter_upwards [hs_ae] with x hx
        dsimp only [Z, Z₀]
        rw [hx, Schedule.record, Request.report, List.map_ofFn]
        congr 1; funext j; simp [hs₀_all j]
      have hA_const : ∀ᵐ x ∂P, A x = A₀ := by
        filter_upwards [hs_ae] with x hx
        dsimp only [A, A₀]
        rw [hx, Schedule.outside, Schedule.union]
        have hun : (⋃ j : Fin l, (s₀ j).seen b.U z (γ x)) = (S : Set ℂ) := by
          ext w; simp [S, Request.seen, hs₀_all, RayCut.pointsSeen]
        rw [hun, S.finite_toSet.isClosed.closure_eq, inter_eq_right.2 hS_sub]
      have hwall_A₀ : b.wall A₀ = (S : Set ℂ) := by
        unfold Background.wall A₀ win points
        rw [(b.U.isOpen.sdiff S.finite_toSet.isClosed).interior_eq]
        ext w; simp only [mem_diff, not_and, not_not]
        exact ⟨fun ⟨hwU, h⟩ => h hwU, fun hwS => ⟨hS_sub hwS, fun _ => hwS⟩⟩
      let O_det : ℕ → Window := fun m => O_grid b.U (S : Set ℂ) m
      -- Show `G_of P ≤ ⨅ m, readSigma P (fun x => b.gauge.localize (O_det m) (h x))`!
      have hG_le : G_of P ≤ ⨅ m : ℕ, readSigma P (fun x => b.gauge.localize (O_det m) (h x)) := by
        refine le_iInf fun m => iInf_le_of_le m ?_
        -- On a conull set, `(Z x, ⟨O_grid b.U (b.wall (A x)) m, ...⟩) = (Z₀, ⟨O_det m, b.gauge.localize (O_det m) (h x)⟩)`!
        have heq_ae : (fun x => (Z x, (⟨O_grid b.U (b.wall (A x)) m,
            b.gauge.localize (O_grid b.U (b.wall (A x)) m) (h x)⟩ : Patch))) =ᵐ[P]
            (fun T : Fld (O_det m) => (Z₀, (⟨O_det m, T⟩ : Patch))) ∘
              (fun x => b.gauge.localize (O_det m) (h x)) := by
          filter_upwards [hZ_const, hA_const] with x hZx hAx
          simp [hZx, hAx, hwall_A₀, O_det]
        rw [N22_1.disk_readSigma_congr heq_ae]
        have hmk_m : Measurable (fun T : Fld (O_det m) => (Z₀, (⟨O_det m, T⟩ : Patch))) := by
          refine measurable_const.prodMk (measurable_iff_comap_le.2 ?_)
          change MeasurableSpace.comap (fun T : Fld (O_det m) => (⟨O_det m, T⟩ : Patch))
            (MeasurableSpace.comap (fun p : Patch => (p.dom, p.read)) inferInstance) ≤ _
          rw [MeasurableSpace.comap_comp]
          refine Measurable.comap_le (measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_))
          dsimp only [Patch.read]
          by_cases hsub : tsupport (φ : ℂ → ℝ) ⊆ points (O_det m)
          · simp only [hsub, ↓reduceIte]; exact measurable_distOn_apply _
          · simp only [hsub, ↓reduceIte]; exact measurable_const
        exact readSigma_mono' P (observed_comp_le' hmk_m)
      intro B hB
      have hB' : Known P (⨅ m : ℕ, readSigma P (fun x => b.gauge.localize (O_det m) (h x))) B := by
        obtain ⟨B', hB'm, hB'ae⟩ := hB
        exact ⟨B', hG_le _ hB'm, hB'ae⟩
      -- Dispatch to `zero_only_trivial_proper` or `zero_only_trivial_plane` using `N25_1Grid`!
      by_cases htop : b.U = ⊤
      · have hbg := hfits.1.resolve_left fun h => htop h.2.1
        have hlaw_plane : HasLawOn P h (b.gauge.planeLaw ⊤) := by
          simpa [Background.law, htop] using hh
        -- Apply `zero_only_trivial_plane`!
        let R_bnd : ℝ := (∑ w ∈ S, ‖w‖) + 4
        have hRb_pos : 0 < R_bnd := by
          have : 0 ≤ ∑ w ∈ S, ‖w‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
        exact zero_only_trivial_plane hbg.2.2 hlaw_plane S
          (fun a b hab => by
            have := rawGrid_win_antitone ⊤ (S : Set ℂ) hab
            simpa [O_det, hO_grid_eq] using this)
          hRb_pos
          ⟨2, fun n hn w hw => by
            simp only [O_det, hO_grid_eq, win, points] at hw
            obtain ⟨i, j, hwij, hcond⟩ := (interior_subset hw).2
            rcases hcond with ⟨v, hvij, u, huS, hvu⟩ | ⟨hunb, _⟩
            · have hdu : ‖w - v‖ ≤ 2 / (2 : ℝ) ^ n := by
                have hre := abs_le.1 (show |w.re * (2 : ℝ) ^ n - v.re * (2 : ℝ) ^ n| ≤ 1 by
                  have := hwij.1; have := hvij.1; rw [abs_le]; constructor <;> linarith)
                have him := abs_le.1 (show |w.im * (2 : ℝ) ^ n - v.im * (2 : ℝ) ^ n| ≤ 1 by
                  have := hwij.2; have := hvij.2; rw [abs_le]; constructor <;> linarith)
                have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
                have hre' : |w.re - v.re| ≤ 1 / (2 : ℝ) ^ n := by
                  rw [abs_le, le_div_iff₀ hd, neg_div, le_div_iff₀ hd]; constructor <;> nlinarith
                have him' : |w.im - v.im| ≤ 1 / (2 : ℝ) ^ n := by
                  rw [abs_le, le_div_iff₀ hd, neg_div, le_div_iff₀ hd]; constructor <;> nlinarith
                have hnle := Complex.norm_le_abs_re_add_abs_im (w - v)
                simp only [Complex.sub_re, Complex.sub_im] at hnle; linarith
              have hdv : ‖v - u‖ ≤ 4 / (2 : ℝ) ^ n := by
                have hnle := Complex.norm_le_abs_re_add_abs_im (v - u)
                simp only [Complex.sub_re, Complex.sub_im] at hnle
                have h1 := (le_max_left _ _).trans hvu
                have h2 := (le_max_right _ _).trans hvu
                linarith
              have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
                have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn; norm_num at this; exact this
              have hfrac : 6 / (2 : ℝ) ^ n ≤ 2 := by
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; linarith
              have hu_le : ‖u‖ ≤ ∑ x ∈ S, ‖x‖ :=
                Finset.single_le_sum (fun x _ => norm_nonneg x) huS
              rw [Metric.mem_ball, dist_zero_right]
              have htri : ‖w‖ ≤ ‖w - v‖ + ‖v - u‖ + ‖u‖ := by
                calc ‖w‖ = ‖(w - v) + (v - u) + u‖ := by congr 1; ring
                  _ ≤ ‖(w - v) + (v - u)‖ + ‖u‖ := norm_add_le _ _
                  _ ≤ ‖w - v‖ + ‖v - u‖ + ‖u‖ := add_le_add_right (norm_add_le _ _) _
              linarith
            · exact absurd S.finite_toSet.isBounded hunb⟩
          (fun C hC hCS => by
            obtain ⟨k, hk⟩ := exists_disjoint_rawGrid_of_compact
              (isOpen_univ.sdiff S.finite_toSet.isClosed) hC (fun z hz => ⟨trivial, hCS hz⟩)
            exact ⟨k, by
              refine hk.mono_right ?_
              intro w hw; simp [O_det, hO_grid_eq, win, points] at hw
              exact (interior_subset hw).2⟩)
          B hB'
      · have hbg := hfits.1.resolve_right fun h => htop h.1
        have hlaw_prop : HasLawOn P h (gffLaw b.U b.m) := by
          simpa [Background.law, htop] using hh
        have hloc_eq : (fun m x => b.gauge.localize (O_det m) (h x)) =
            fun m x => restrictField (O_det m) (h x) := by
          funext m x; simp [Gauge.localize, hbg.2.2.2, Gauge.pin]
        rw [hloc_eq] at hB'
        exact zero_only_trivial_proper hbg.1.2 hbg.2.2.1 hlaw_prop S
          (fun a b hab => by
            have := rawGrid_win_antitone b.U (S : Set ℂ) hab
            simpa [O_det, hO_grid_eq] using this)
          (fun m => by
            intro w hw; simp [O_det, hO_grid_eq, win, points] at hw
            exact (interior_subset hw).1)
          (fun C hC hCS => by
            obtain ⟨k, hk⟩ := exists_disjoint_rawGrid_of_compact
              (b.U.isOpen.sdiff S.finite_toSet.isClosed) hC hCS
            exact ⟨k, by
              refine hk.mono_right ?_
              intro w hw; simp [O_det, hO_grid_eq, win, points] at hw
              exact (interior_subset hw).2⟩)
          B hB'
  · -- Case B: Positive (`P₀ = 0`, `P₁ = P`)!
    have hP0_zero : P₀ = 0 := by
      rw [Measure.restrict_eq_zero]
      exact ae_iff.1 (hpos_ae.mono fun x hx hnot => hnot ⟨j₀, hx⟩)
    have hP1_eq : P₁ = P := restrict_of_positive (hpos_ae.mono fun x hx => ⟨j₀, hx⟩)
    refine ⟨hZ_m, hRecA, ?_, ?_, hP0_law⟩
    · -- `GermMean` on `P₁ = P`: apply `germMean_of_locality` using `N25_1LocalExits` + `N25_1Replay` + `N25_1Grid`!
      rw [hP1_eq]
      let p : Seed := .flow k 0 0
      have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
      have hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r := fun htop =>
        ⟨p.r, N21_2.seed_r_pos hp, hfits.2.2 htop⟩
      let h' := hh.1.mk h
      have hh'm : Measurable h' := hh.1.measurable_mk
      have hAU : ∀ᵐ x ∂P, A x ≤ b.U := ae_of_all _ fun x => interior_subset.trans diff_subset
      -- 1. `ZBAdmissible (A x)` a.s.!
      have hAdmA : ∀ᵐ x ∂P, ZBAdmissible (A x) := by
        by_cases htop : b.U = ⊤
        · -- In the plane, the positive request `j₀` on label `i₀` places a nontrivial connected trace `(e x).trace t₀ + z i₀`
          -- inside `b.wall (A x)`, so `A x ≤ (translate (z i₀) '' (e x).trace t₀)ᶜ`, hence `ZBAdmissible (A x)`!
          have hSi0 := hSam i₀
          simp only [RaySample, htop, ↓reduceIte] at hSi0
          obtain ⟨_, _, e0, he0_law, halign0⟩ := hSi0
          have he0_can : ∀ᵐ x ∂P, (e0 x).canonical :=
            ae_of_ae_map he0_law.1 (he0_law.2.symm ▸ (N24_5.isEntrance hp).2.2.1)
          -- Helper: translation preserves `ZBAdmissible`!
          have hzb_trans : ∀ {V : Window} (z₀ : ℂ), ZBAdmissible V →
              ZBAdmissible ⟨(fun w => w + z₀) '' points V,
                (Homeomorph.addRight z₀).isOpenMap _ V.isOpen⟩ := fun {V} z₀ hV φ => by
            let V' : Window := ⟨(fun w => w + z₀) '' points V, (Homeomorph.addRight z₀).isOpenMap _ V.isOpen⟩
            have hV'_pts : points V' = {u : ℂ | u - z₀ ∈ points V} := by
              ext u; simp only [V', points, mem_image, mem_setOf_eq]
              exact ⟨fun ⟨w, hw, hwu⟩ => by simpa [← hwu] using hw, fun hu => ⟨u - z₀, hu, sub_add_cancel u z₀⟩⟩
            have htrans_zs : ∀ g : ℂ → ℝ, g ∈ zeroSpace (V' : Set ℂ) ↔ (fun w => g (w + z₀)) ∈ zeroSpace (V : Set ℂ) := fun g => by
              have hts : tsupport (fun w => g (w + z₀)) = (fun u => u - z₀) '' tsupport g := by
                have hhomeo : Homeomorph ℂ ℂ := Homeomorph.addRight z₀
                rw [tsupport_comp_eq_preimage g hhomeo.isHomeomorph]
                ext w; simp only [mem_preimage, Homeomorph.addRight_apply, mem_image]
                exact ⟨fun h => ⟨w + z₀, h, add_sub_cancel_right w z₀⟩, fun ⟨u, hu, huw⟩ => by simpa [← huw] using hu⟩
              constructor
              · rintro ⟨hs, hc, hsub⟩
                refine ⟨hs.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
                · rw [hasCompactSupport_def, hts]; exact hc.isCompact.image (continuous_id.sub continuous_const)
                · rw [hts]; rintro _ ⟨u, hu, rfl⟩; exact (hV'_pts ▸ hsub hu)
              · rintro ⟨hs, hc, hsub⟩
                have hback : g = (fun w => g (w + z₀)) ∘ (fun u => u - z₀) := funext fun u => by simp
                refine ⟨by rw [hback]; exact hs.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
                · have hts' : tsupport g = (fun w => w + z₀) '' tsupport (fun w => g (w + z₀)) := by
                    rw [hts, ← image_comp]; simp [Function.comp_def]
                  rw [hasCompactSupport_def, hts']; exact hc.isCompact.image (continuous_id.add continuous_const)
                · intro u hu; rw [hV'_pts]; exact hsub (hts ▸ ⟨u, hu, rfl⟩)
            let φ' : TestOn V :=
              ⟨fun w => φ (w + z₀), φ.contDiff.comp (contDiff_id.add contDiff_const),
                ((htrans_zs φ).1 ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩).2.1,
                ((htrans_zs φ).1 ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩).2.2⟩
            have hadm' := hV φ'
            have hE_eq : ∀ g : ℂ → ℝ, g ∈ zeroSpace (V' : Set ℂ) →
                dirichletEnergyOn V' g = dirichletEnergyOn V (fun w => g (w + z₀)) := fun g hg => by
              rw [energy_eq_of_tsupport_subset hg.2.2, energy_eq_of_tsupport_subset ((htrans_zs g).1 hg).2.2]
              unfold dirichletEnergyOn; congr 1
              have hfd : ∀ w : ℂ, ‖fderiv ℝ (fun x => g (x + z₀)) w‖ ^ 2 = ‖fderiv ℝ g (w + z₀)‖ ^ 2 := fun w => by
                rw [fderiv_comp_add_right]
              simp_rw [hfd]
              exact (integral_add_right_eq_self (fun x : ℂ => ‖fderiv ℝ g x‖ ^ 2) z₀).symm
            have hdual_eq : ∀ (ρ : ℂ → ℝ), (∀ x, 0 ≤ ρ x) →
                dualNormSq V' (zeroSpace (V' : Set ℂ)) (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
                dualNormSq V (zeroSpace (V : Set ℂ)) (volume.withDensity (fun w => ENNReal.ofReal (ρ (w + z₀)))) := fun ρ hρ => by
              unfold dualNormSq
              refine le_antisymm (iSup₂_le fun g hg => iSup_le fun hE => ?_) (iSup₂_le fun g hg => iSup_le fun hE => ?_)
              · refine le_iSup₂_of_le (fun w => g (w + z₀)) ((htrans_zs g).1 hg) (le_iSup_of_le (by rwa [← hE_eq g hg]) ?_)
                rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
                  integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
                  integral_add_right_eq_self (fun x => (ENNReal.ofReal (ρ x)).toReal • g x) z₀]
              · refine le_iSup₂_of_le (fun u => g (u - z₀)) ((htrans_zs _).2 (by simpa [add_sub_cancel_right] using hg))
                  (le_iSup_of_le (by rw [hE_eq _ ((htrans_zs _).2 (by simpa [add_sub_cancel_right] using hg))]; simpa [add_sub_cancel_right] using hE) ?_)
                rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
                  integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
                simpa [add_sub_cancel_right] using
                  (integral_sub_right_eq_self (fun w => (ENNReal.ofReal (ρ (w + z₀))).toReal • g w) z₀).symm
            exact ⟨by unfold IsAdmissibleDual testMeasPos at hadm' ⊢; rwa [hdual_eq (fun x => max (φ x) 0) (fun _ => le_max_right _ _)],
              by unfold IsAdmissibleDual testMeasNeg at hadm' ⊢; rwa [hdual_eq (fun x => max (-φ x) 0) (fun _ => le_max_right _ _)]⟩
          filter_upwards [hpos_ae, hlab_ae, hval j₀, hcont, hcons, he0_can, halign0] with x hpos hlab hval0 hcx hconsx hcan0 ⟨i_al, _, hγ0⟩
          have hgen0 : (e0 x).generated := fun t => (hcan0.2 t).1
          -- Extract `t₀ : ℝ` such that `translate (z i₀) '' ((e0 x).trace t₀) ⊆ (s x j₀).seen b.U z (γ x)`!
          have hex_t : ∃ t₀ : ℝ, translate (z i₀) '' ((e0 x).trace t₀) ⊆ (s x j₀).seen b.U z (γ x) := by
            cases hc : (s x j₀).atCut with
            | seed => exact absurd hc hpos
            | cut t =>
              refine ⟨t, ?_⟩
              rw [hlab] at hval0; rw [hc] at hval0
              obtain ⟨m, hm⟩ := hval0
              set m₀ := sInf {r : ℕ | t ≤ Ray.endTime (around b.U (z i₀)) (γ x i₀) r}
              have hcont_at : Continuous ((Ray.atClock (around b.U (z i₀)) (γ x i₀) t).η) :=
                (hcx i₀ m₀).1.1.2.comp (continuous_const.min continuous_id)
              have hlim_at : Tendsto ((Ray.atClock (around b.U (z i₀)) (γ x i₀) t).η) atBot (𝓝 0) :=
                (hcx i₀ m₀).2.comp (Filter.tendsto_atBot.2 fun a => Filter.eventually_atBot.2 ⟨min t a, fun s hs => min_le_of_right_le (hs.trans (min_le_right t a))⟩)
              have hseen : (s x j₀).seen b.U z (γ x) = translate (z i₀) '' ((γ x i₀ m₀).trace t) := by
                simp only [Request.seen, hlab, hc, RayCut.pointsSeen, Ray.front]
                rw [finiteTrace_prefixTo_map_of_cont hcont_at hlim_at (z i₀) t, trace_absolute, min_self]
              rw [hseen]
              refine image_mono fun u hu => ?_
              -- `γ x i₀ m₀ = ((e0 x).addIndex i_al).exitRay (exhauster ⊤ m₀)` has the same `η` as `e0 x` on `(-∞, t]`!
              have htm₀ : t ≤ (γ x i₀ m₀).exitTime (exhauster ⊤ m₀) := by
                have := Nat.sInf_mem ⟨m, hm⟩; simpa [Ray.endTime, around, htop] using this
              have hγm₀ : (γ x i₀ m₀).η = fun s => (e0 x).η (min s ((e0 x).exitTime (exhauster ⊤ m₀))) := by
                rw [hγ0]; rfl
              have hex_eq : (γ x i₀ m₀).exitTime (exhauster ⊤ m₀) = (e0 x).exitTime (exhauster ⊤ m₀) := by
                rw [hγ0]
                have hExhT := hExh i₀; rw [show around b.U (z i₀) = ⊤ by simp [around, htop]] at hExhT
                have hhit := N22_1.generated_has_exit hgen0 (hExhT.1 m₀).1.1 ((hExhT.1 m₀).1.2.2.1.isBounded.subset subset_closure)
                exact (N22_1.exitRay_stopped_of_hit (hExhT.1 m₀).1.1 (N24_5.continuous_η_of_generated hgen0) (hgen0 0).1 hhit).1
              rcases hu with rfl | ⟨s, hs, rfl⟩
              · exact Or.inl rfl
              · refine Or.inr ⟨s, hs, ?_⟩
                rw [hγm₀, min_eq_left (hs.trans (hex_eq ▸ htm₀))]
            | full =>
              let t₀ := (e0 x).exitTime (exhauster ⊤ 0)
              refine ⟨t₀, ?_⟩
              have hseen0 : translate (z i₀) '' ((γ x i₀ 0).trace ((γ x i₀ 0).exitTime (exhauster ⊤ 0))) ⊆
                  (s x j₀).seen b.U z (γ x) := by
                simp only [Request.seen, hlab, hc, RayCut.pointsSeen, Ray.rangeAt]
                intro w hw
                refine mem_iUnion.2 ⟨0, ?_⟩
                have har : around b.U (z i₀) = ⊤ := by simp [around, htop]
                change w ∈ ((Ray.code (around b.U (z i₀)) (γ x i₀) 0).map (translate (z i₀))).finiteTrace
                rw [har, show Ray.code ⊤ (γ x i₀) 0 = (γ x i₀ 0).prefixTo ((γ x i₀ 0).exitTime (exhauster ⊤ 0)) from rfl,
                  finiteTrace_prefixTo_map_of_cont (hcx i₀ 0).1.1.2 (hcx i₀ 0).2 (z i₀) _]
                exact hw
              refine Subset.trans ?_ hseen0
              refine image_mono fun u hu => ?_
              have hExhT := hExh i₀; rw [show around b.U (z i₀) = ⊤ by simp [around, htop]] at hExhT
              have hhit := N22_1.generated_has_exit hgen0 (hExhT.1 0).1.1 ((hExhT.1 0).1.2.2.1.isBounded.subset subset_closure)
              have hex_eq : (γ x i₀ 0).exitTime (exhauster ⊤ 0) = t₀ := by
                rw [hγ0]; exact (N22_1.exitRay_stopped_of_hit (hExhT.1 0).1.1 (N24_5.continuous_η_of_generated hgen0) (hgen0 0).1 hhit).1
              rw [hex_eq]
              rcases hu with rfl | ⟨s, hs, rfl⟩
              · exact Or.inl rfl
              · refine Or.inr ⟨s, hs, ?_⟩
                rw [hγ0]; change (e0 x).η (min s t₀) = (e0 x).η s; rw [min_eq_left hs]
          obtain ⟨t₀, ht₀⟩ := hex_t
          have hcl0 := N21_3.isClosed_trace (e0 x) t₀ (hgen0 t₀).1 (hgen0 t₀).2.2.1
          let V_tr : Window := ⟨(e0 x).outside t₀, hcl0.isOpen_compl⟩
          have hV_adm : ZBAdmissible V_tr := N22_1.trace_zbAdmissible_to (hgen0 t₀)
          have hV'_adm := hzb_trans (z i₀) hV_adm
          refine hV'_adm.mono fun w hw => ?_
          have hnot_seen : w ∉ (s x j₀).seen b.U z (γ x) := fun hmem =>
            (interior_subset hw).2 ⟨by rw [htop]; trivial, subset_closure (mem_iUnion.2 ⟨j₀, hmem⟩)⟩
          refine ⟨w - z i₀, fun htr => hnot_seen (ht₀ ⟨w - z i₀, htr, by simp [translate]⟩), sub_add_cancel w (z i₀)⟩
        · have hbg := hfits.1.resolve_right fun h => htop h.1
          exact hAU.mono fun x hx => hbg.1.2.mono hx
      -- 2. `(b.wall (A x)).Nonempty` a.s.!
      have hWall_ne : ∀ᵐ x ∂P, (b.wall (A x)).Nonempty := by
        filter_upwards [hlab_ae, hval j₀, hcont] with x hlab hval0 hcx
        have hzi0_U : z i₀ ∈ points b.U := (hSam i₀).1
        have hzi0_seen : z i₀ ∈ (s x j₀).seen b.U z (γ x) := by
          cases hc : (s x j₀).atCut with
          | seed => simp [Request.seen, hlab, hc, RayCut.pointsSeen]
          | cut s₀ =>
            rw [hlab, hc] at hval0
            set m₀ := sInf {r : ℕ | s₀ ≤ Ray.endTime (around b.U (z i₀)) (γ x i₀) r}
            have hcont_at : Continuous ((Ray.atClock (around b.U (z i₀)) (γ x i₀) s₀).η) :=
              (hcx i₀ m₀).1.1.2.comp (continuous_const.min continuous_id)
            have hlim_at : Tendsto ((Ray.atClock (around b.U (z i₀)) (γ x i₀) s₀).η) atBot (𝓝 0) :=
              (hcx i₀ m₀).2.comp (Filter.tendsto_atBot.2 fun a => Filter.eventually_atBot.2 ⟨min s₀ a, fun s hs => min_le_of_right_le (hs.trans (min_le_right s₀ a))⟩)
            simp only [Request.seen, hlab, hc, RayCut.pointsSeen, Ray.front]
            rw [finiteTrace_prefixTo_map_of_cont hcont_at hlim_at (z i₀) s₀]
            exact ⟨0, mem_insert 0 _, by simp [translate]⟩
          | full =>
            simp only [Request.seen, hlab, hc, RayCut.pointsSeen, Ray.rangeAt]
            refine mem_iUnion.2 ⟨0, ?_⟩
            change z i₀ ∈ ((γ x i₀ 0).prefixTo ((γ x i₀ 0).exitTime (exhauster (around b.U (z i₀)) 0)) |>.map (translate (z i₀))).finiteTrace
            rw [finiteTrace_prefixTo_map_of_cont (hcx i₀ 0).1.1.2 (hcx i₀ 0).2 (z i₀) _]
            exact ⟨0, mem_insert 0 _, by simp [translate]⟩
        exact ⟨z i₀, hzi0_U, fun hA => (interior_subset hA).2 ⟨hzi0_U, subset_closure (mem_iUnion.2 ⟨j₀, hzi0_seen⟩)⟩⟩
      -- 3. `AEMeasurable (fun W => greenCov (points W) φ φ) (P.map A)` via `measurableSet_rawGrid_fiber` + `dualNormSq_iUnion`!
      have hAm : AEMeasurable A P := by
        obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
        exact (hfAm.comp_aemeasurable hZ_m).congr hfAae
      have hcov_meas : ∀ φ : Test b.U, AEMeasurable (fun W : Window => greenCov (points W) φ φ) (P.map A) := fun φ => by
        -- For every `m : ℕ` and every measure `μ : Measure ℂ`, `W ↦ dualNormSq (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m))) ... μ`
        -- is `Measurable` on `Window` because `O_grid` has countable range and measurable fibers!
        have hstep_m : ∀ (m : ℕ) (μ : Measure ℂ),
            Measurable (fun W : Window =>
              dualNormSq (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))
                (zeroSpace (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))) μ) := fun m μ => by
          let S_m := Set.range (fun K : Set ℂ => O_grid b.U K m)
          have hSm_c : S_m.Countable := by
            simpa only [hO_grid_eq] using countable_range_rawGrid_win b.U m
          letI : Countable S_m := hSm_c.to_subtype
          intro s hs
          have heq : (fun W : Window =>
              dualNormSq (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))
                (zeroSpace (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))) μ) ⁻¹' s =
              ⋃ V : S_m, if dualNormSq (points b.U \ closure (points V.1))
                  (zeroSpace (points b.U \ closure (points V.1))) μ ∈ s then
                {W : Window | O_grid b.U (points b.U \ points W) m = V.1} else ∅ := by
            ext W
            simp only [mem_preimage, mem_iUnion]
            constructor
            · intro hW
              refine ⟨⟨O_grid b.U (points b.U \ points W) m, mem_range_self _⟩, ?_⟩
              simp [hW]
            · rintro ⟨V, hV⟩
              split_ifs at hV with hmem
              · rw [hV]; exact hmem
              · exact False.elim hV
          rw [heq]
          refine MeasurableSet.iUnion fun V => ?_
          split_ifs
          · simpa only [hO_grid_eq] using measurableSet_rawGrid_fiber b.U m V.1
          · exact MeasurableSet.empty
        have hdual_aem : ∀ μ : Measure ℂ,
            AEMeasurable (fun W : Window => dualNormSq (points W) (zeroSpace (points W)) μ) (P.map A) := fun μ => by
          let f_sup : Window → ℝ≥0∞ := fun W =>
            ⨆ m : ℕ, dualNormSq (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))
              (zeroSpace (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))) μ
          have hf_sup_m : Measurable f_sup := Measurable.iSup fun m => hstep_m m μ
          refine ⟨f_sup, hf_sup_m, ?_⟩
          -- On `{W | W ≤ b.U}` (`P.map A`-conull!), `points W = ⋃ m, points b.U \ closure (points (O_grid b.U (points b.U \ points W) m))`!
          have hW_le_U : ∀ᵐ W ∂(P.map A), W ≤ b.U := by
            -- `{W : Window | W ≤ b.U} = {W | points W ⊆ points b.U}` — wait: `A x ≤ b.U` for ALL `x` (`hAU` is `ae_of_all`!)
            -- Use `Filter.EventuallyEq` directly from `A x ≤ b.U` for ALL `x`!
            have hset_le : MeasurableSet {W : Window | ∀ m, dualNormSq (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))
                (zeroSpace (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m)))) μ ≤ f_sup W} := MeasurableSet.univ |> fun _ => by
              exact MeasurableSet.univ
            -- Actually `ae_map_iff` only needs a measurable set! Wait: `points W = points b.U \ (points b.U \ points W)` for `W ≤ b.U`,
            -- and `{W : Window | W ≤ b.U}` is measurable (`(points b.U)ᶜ` is closed, `{W | (W \ b.U).Nonempty}` is measurable? Actually `points W ⊆ points b.U ↔ ∀ k, (points W ∩ K_k) = ...` —
            -- EVEN SIMPLER: `A x ≤ b.U` holds for EVERY `x : Ω`, so `P.map A` is supported on `{W | W ≤ b.U}`!
            -- Wait: `{W : Window | W ≤ b.U} = ({W | ((points b.U)ᶜ \ points W).Nonempty})ᶜ`? No, that's `b.Uᶜ ⊆ W`!
            -- `{W : Window | W ≤ b.U} = ⋂ q ∈ ℚ × ℚ with q ∉ points b.U, {W | q ∉ points W}`!
            -- Even simpler: `W ≤ b.U ↔ points W ⊆ points b.U ↔ points W ∩ (points b.U)ᶜ = ∅`!
            -- Since `points W` is open, `points W ∩ (points b.U)ᶜ = ∅ ↔ ∀ q : ℚ × ℚ, ((q.1 : ℝ) + (q.2 : ℝ) * I) ∈ points W → ...`? No, `(points b.U)ᶜ` might have empty interior!
            -- Wait: `f_sup W = dualNormSq (points W ∩ points b.U) ...` holds for EVERY `W : Window`!
            -- Wait: for ANY `W : Window`, `points b.U \ (points b.U \ points W) = points b.U ∩ points W` IS OPEN (`b.U.isOpen.inter W.isOpen`)!
            -- So `f_sup W = dualNormSq (points b.U ∩ points W) (zeroSpace (points b.U ∩ points W)) μ` for EVERY `W : Window`!
            -- And `A x ≤ b.U` for EVERY `x : Ω`, so `points b.U ∩ points (A x) = points (A x)` for EVERY `x : Ω`!
            -- Wait: `P.map A` of `fun W => dualNormSq (points W) ...` vs `f_sup`: `P.map A` only needs `AEMeasurable` on `P.map A`,
            -- i.e. `P {x | dualNormSq (points (A x)) ... ≠ f_sup (A x)} = 0` — wait: `AEMeasurable g (P.map A)` means `∃ f, Measurable f ∧ g =ᵐ[P.map A] f`!
            -- And `g =ᵐ[P.map A] f ↔ (P.map A) {W | g W ≠ f W} = 0`!
            -- Since `∀ x, g (A x) = f (A x)`, `A ⁻¹' {W | g W ≠ f W} = ∅`, so by `Measure.map_apply_of_aemeasurable` on ANY measurable superset?
            -- Wait: `P.map A` outer measure of `{W | g W ≠ f W}` is `≤ P (A ⁻¹' S)` only if `{W | g W ≠ f W} ⊆ S` with `S` measurable!
            -- Let's show `{W : Window | W ≤ b.U}` IS measurable in `Window` (3 lines!):
            -- `W ≤ b.U ↔ (points W ∩ (points b.U)ᶜ) = ∅ ↔ (points b.U)ᶜ ⊆ (points W)ᶜ`!
            -- Wait: in `Window`, the topology/Borel σ-algebra is generated by `{W | (U_open \ points W).Nonempty}`!
            -- For ANY `z : ℂ`: `{W | z ∈ points W} = ⋃ n : ℕ, {W | (ball z (1/(n+1)) \ points W) = ∅}` IS MEASURABLE!!
            -- Wait: `points W ⊆ points b.U ↔ ∀ z ∈ (points b.U)ᶜ, z ∉ points W`!
            -- Since `ℂ` is second-countable, `(points b.U)ᶜ` is separable, so pick a countable dense subset `D_c ⊆ (points b.U)ᶜ`!
            -- Because `points W` is OPEN: `points W ∩ (points b.U)ᶜ = ∅ ↔ points W ∩ D_c = ∅`!!
            -- BOOM!! `{W : Window | W ≤ b.U} = ⋂ z ∈ D_c, {W | z ∉ points W}` IS MEASURABLE IN `Window`!!
            have hW_le_m : MeasurableSet {W : Window | W ≤ b.U} := by
              obtain ⟨D_c, hDc_c, hDc_dense⟩ := TopologicalSpace.exists_countable_dense ((points b.U)ᶜ : Set ℂ)
              have hz_m : ∀ z : ℂ, MeasurableSet {W : Window | z ∈ points W} := fun z => by
                have heq : {W : Window | z ∈ points W} =
                    ⋃ k : ℕ, ({W : Window | (ball z (1 / ((k : ℝ) + 1)) \ points W).Nonempty})ᶜ := by
                  ext W; simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff, Set.not_nonempty_iff_eq_empty,
                    Set.eq_empty_iff_forall_notMem, mem_diff, not_and, not_not]
                  constructor
                  · intro hzW
                    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 W.isOpen z hzW
                    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
                    exact ⟨k, fun w hw => hball (ball_subset_ball hk.le hw)⟩
                  · rintro ⟨k, hk⟩; exact hk z (mem_ball_self (by positivity))
                rw [heq]
                exact MeasurableSet.iUnion fun k =>
                  (MeasurableSpace.measurableSet_generateFrom ⟨ball z (1 / ((k : ℝ) + 1)), isOpen_ball, rfl⟩).compl
              have heq : {W : Window | W ≤ b.U} = ⋂ z : D_c, {W : Window | (z.1 : ℂ) ∈ points W}ᶜ := by
                ext W; simp only [mem_setOf_eq, mem_iInter, mem_compl_iff]
                constructor
                · intro hWU z hzW; exact z.1.2 (hWU hzW)
                · intro hnot z hzW
                  by_contra hznU
                  have hopen : IsOpen ((Subtype.val : (points b.U)ᶜ → ℂ) ⁻¹' points W) :=
                    W.isOpen.preimage continuous_subtype_val
                  have hne : ((Subtype.val : (points b.U)ᶜ → ℂ) ⁻¹' points W).Nonempty := ⟨⟨z, hznU⟩, hzW⟩
                  obtain ⟨y, hyW, hyD⟩ := hDc_dense.inter_open_nonempty _ hopen hne
                  exact hnot ⟨y, hyD⟩ hyW
              rw [heq]
              letI : Countable D_c := hDc_c.to_subtype
              exact MeasurableSet.iInter fun z => (hz_m z.1.1).compl
            exact (ae_map_iff hAm hW_le_m).2 hAU
          filter_upwards [hW_le_U] with W hWU
          have hW_eq : points b.U \ (points b.U \ points W) = points W := by
            ext z; constructor
            · rintro ⟨hzU, hnot⟩; by_contra hnW; exact hnot ⟨hzU, hnW⟩
            · intro hzW; exact ⟨hWU hzW, fun h => h.2 hzW⟩
          have hV_exh : (⋃ m : ℕ, points b.U \ closure (points (O_grid b.U (points b.U \ points W) m))) = points W := by
            rw [← hW_eq]
            simpa only [hO_grid_eq] using iUnion_sdiff_closure_rawGrid_win (U := b.U) (K := points b.U \ points W) (hW_eq.symm ▸ W.isOpen)
          have hV_mono : Monotone (fun m => points b.U \ closure (points (O_grid b.U (points b.U \ points W) m))) :=
            monotone_nat_of_le_succ fun m z ⟨hzU, hzn⟩ => ⟨hzU, fun hcl => hzn (closure_mono (by
              simpa only [hO_grid_eq] using rawGrid_win_antitone b.U (points b.U \ points W) (Nat.le_succ m)) hcl)⟩
          have hV_open : ∀ m, IsOpen (points b.U \ closure (points (O_grid b.U (points b.U \ points W) m))) :=
            fun m => b.U.isOpen.sdiff isClosed_closure
          dsimp only [f_sup]
          rw [← dualNormSq_iUnion hV_open hV_mono μ, hV_exh]
        have hdc_aem : ∀ (μ ν : Measure ℂ),
            AEMeasurable (fun W : Window => dualCov (points W) (zeroSpace (points W)) μ ν) (P.map A) := fun μ ν => by
          unfold dualCov
          exact ((((ENNReal.measurable_toReal.comp_aemeasurable (hdual_aem (μ + ν))).sub
            (ENNReal.measurable_toReal.comp_aemeasurable (hdual_aem μ))).sub
            (ENNReal.measurable_toReal.comp_aemeasurable (hdual_aem ν))).div_const 2)
        unfold greenCov QuantumZipper.zeroGFFTestCov
        exact (((hdc_aem _ _).sub (hdc_aem _ _)).sub (hdc_aem _ _)).add (hdc_aem _ _)
      -- 4. Grid family `O n x := O_grid b.U (b.wall (A x)) n` and countable `S_grid`!
      let O : ℕ → Ω → Window := fun n x => O_grid b.U (b.wall (A x)) n
      let S_grid : Set Window := ⋃ n : ℕ, Set.range (fun K : Set ℂ => O_grid b.U K n)
      have hS_count : S_grid.Countable := Set.countable_iUnion fun n => by
        simpa only [hO_grid_eq] using countable_range_rawGrid_win b.U n
      have hO_mem : ∀ n, ∀ᵐ x ∂P, O n x ∈ S_grid := fun n =>
        ae_of_all _ fun x => mem_iUnion.2 ⟨n, mem_range_self _⟩
      have hO_Z : ∀ n, ∀ W ∈ S_grid, Known P (readSigma P Z) {x | O n x = W} := fun n W _ => by
        obtain ⟨_, fA, hfAm, hfAae⟩ := hRecA
        have hfib_m : MeasurableSet {A' : Window | O_grid b.U (points b.U \ points A') n = W} := by
          simpa only [hO_grid_eq] using measurableSet_rawGrid_fiber b.U n W
        obtain ⟨E_W, hEW_m, hEW_ae⟩ := known_readSigma_preimage hZ_m (hfAm hfib_m)
        refine ⟨E_W, hEW_m, ?_⟩
        filter_upwards [hfAae, hEW_ae] with x hx hEx
        have hEx' : (O_grid b.U (points b.U \ points (fA (Z x))) n = W) ↔ x ∈ E_W := hEx
        exact propext (by simp [O, Background.wall, hx, hEx'])
      have hO_le_U : ∀ n, ∀ᵐ x ∂P, O n x ≤ b.U := fun n =>
        ae_of_all _ fun x w hw => by
          simp only [O, hO_grid_eq, win, points] at hw
          exact (interior_subset hw).1
      have hO_anti : ∀ n, ∀ᵐ x ∂P, O (n + 1) x ≤ O n x := fun n =>
        ae_of_all _ fun x => by
          simpa only [O, hO_grid_eq] using rawGrid_win_antitone b.U (b.wall (A x)) (Nat.le_succ n)
      have hwall_sub_O : ∀ n, ∀ᵐ x ∂P, b.wall (A x) ⊆ points (O n x) := fun n =>
        ae_of_all _ fun x w hw => by
          have := inter_subset_rawGrid_win b.U (b.wall (A x)) n ⟨hw.1, hw⟩
          simpa only [O, hO_grid_eq] using this
      have hV_exhaust : ∀ᵐ x ∂P, ⋃ n : ℕ, (points b.U \ closure (points (O n x))) = points (A x) := by
        filter_upwards [hAU] with x hxU
        have hdiff_eq : points b.U \ b.wall (A x) = points (A x) := by
          ext w; constructor
          · rintro ⟨hwU, hnot⟩; by_contra hnA; exact hnot ⟨hwU, hnA⟩
          · intro hwA; exact ⟨hxU hwA, fun h => h.2 hwA⟩
        rw [← hdiff_eq]
        simpa only [O, hO_grid_eq] using iUnion_sdiff_closure_rawGrid_win (U := b.U) (K := b.wall (A x)) (hdiff_eq.symm ▸ (A x).isOpen)
      -- 5. Cutoff & thickening separation for `n ≥ 2`!
      have hcutoff : b.U ≠ ⊤ → ∀ n ≥ 2, ∀ W₂ ∈ S_grid, ∀ W₁ ∈ S_grid,
          P {x | O n x = W₂ ∧ O (n - 1) x = W₁} > 0 →
          ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
            tsupport χ ⊆ (closure (points W₂))ᶜ ∧
            tsupport (fun z => 1 - χ z) ∩ points b.U ⊆ points W₁ ∧
            HasCompactSupport (fderiv ℝ χ) := fun _ n hn W₂ _ W₁ _ hpos => by
        have hex : ∃ x, O n x = W₂ ∧ O (n - 1) x = W₁ := by
          by_contra hnot; push_neg at hnot
          exact hpos.ne' (by rw [show {x | O n x = W₂ ∧ O (n - 1) x = W₁} = ∅ by ext x; simp [hnot x], measure_empty])
        obtain ⟨x, rfl, rfl⟩ := hex
        obtain ⟨χ, hχs, hχb, hχ1, hχ2, hχc⟩ := exists_rawGrid_cutoff (b.wall (A x)) hn
        refine ⟨χ, hχs, hχb, ?_, ?_, hχc⟩
        · refine hχ1.trans (compl_subset_compl.2 ?_)
          refine closure_minimal ?_ (isClosed_rawGrid (b.wall (A x)) n)
          intro w hw; simp only [O, hO_grid_eq, win, points] at hw; exact (interior_subset hw).2
        · intro w ⟨hw1, hwU⟩
          have hw_int := hχ2 hw1
          have hsub : points b.U ∩ interior {z : ℂ | ∃ i j : ℤ, z ∈ {v : ℂ | v.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧
              v.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)} ∧
              ((∃ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧ u.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)},
                ∃ u ∈ b.wall (A x), max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ (n - 1)) ∨
              (¬ Bornology.IsBounded (b.wall (A x)) ∧ ∀ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧
                u.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ (n - 1) ≤ max |v.re| |v.im|))} ⊆
              points (O (n - 1) x) := by
            simp only [O, hO_grid_eq, win, points]
            exact interior_maximal (inter_subset_inter_right _ interior_subset) (b.U.isOpen.inter isOpen_interior)
          exact hsub ⟨hwU, hw_int⟩
      have hthick : b.U = ⊤ → ∀ n ≥ 2, ∀ W₂ ∈ S_grid, ∀ W₁ ∈ S_grid,
          P {x | O n x = W₂ ∧ O (n - 1) x = W₁} > 0 →
          (points W₂).Nonempty ∧ W₂ ≤ W₁ ∧
            thickening (1 / (2 : ℝ) ^ (n + 1)) (closure (points W₂)) ⊆ points W₁ := fun htop n hn W₂ _ W₁ _ hpos => by
        have hex : ∃ x, O n x = W₂ ∧ O (n - 1) x = W₁ ∧ (b.wall (A x)).Nonempty := by
          by_contra hnot; push_neg at hnot
          have h0 : P {x | O n x = W₂ ∧ O (n - 1) x = W₁} = 0 :=
            measure_mono_null (fun x ⟨h1, h2⟩ hne => by exact Set.not_nonempty_iff_eq_empty.2 (hnot x h1 h2) hne)
              (ae_iff.1 hWall_ne)
          exact hpos.ne' h0
        obtain ⟨x, rfl, rfl, hne⟩ := hex
        have hW2_ne : (points (O n x)).Nonempty := hne.mono fun w hw => by
          have := inter_subset_rawGrid_win b.U (b.wall (A x)) n ⟨hw.1, hw⟩
          simpa only [O, hO_grid_eq] using this
        have hle : O n x ≤ O (n - 1) x := by
          simpa only [O, hO_grid_eq] using rawGrid_win_antitone b.U (b.wall (A x)) (Nat.sub_le n 1)
        refine ⟨hW2_ne, hle, ?_⟩
        -- Every point in `thickening (1 / 2^(n+1)) (closure (points (O n x)))` has `l∞`-dist `< 1/2^n` from `rawGrid (b.wall (A x)) n`!
        have hsub_raw : thickening (1 / (2 : ℝ) ^ (n + 1)) (closure (points (O n x))) ⊆
            points b.U ∩ {z : ℂ | ∃ i j : ℤ, z ∈ {v : ℂ | v.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧
              v.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)} ∧
              ((∃ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧ u.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)},
                ∃ u ∈ b.wall (A x), max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ (n - 1)) ∨
              (¬ Bornology.IsBounded (b.wall (A x)) ∧ ∀ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ (n - 1) ∈ Icc (i : ℝ) (i + 1) ∧
                u.im * (2 : ℝ) ^ (n - 1) ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ (n - 1) ≤ max |v.re| |v.im|))} := by
          intro z' hz'
          refine ⟨by rw [htop]; trivial, ?_⟩
          obtain ⟨z, hzcl, hdist⟩ := mem_thickening_iff.1 hz'
          have hzraw : z ∈ {z : ℂ | ∃ i j : ℤ, z ∈ {v : ℂ | v.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧
              v.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)} ∧
              ((∃ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧ u.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)},
                ∃ u ∈ b.wall (A x), max |v.re - u.re| |v.im - u.im| ≤ 2 / (2 : ℝ) ^ n) ∨
              (¬ Bornology.IsBounded (b.wall (A x)) ∧ ∀ v ∈ {u : ℂ | u.re * (2 : ℝ) ^ n ∈ Icc (i : ℝ) (i + 1) ∧
                u.im * (2 : ℝ) ^ n ∈ Icc (j : ℝ) (j + 1)}, (2 : ℝ) ^ n ≤ max |v.re| |v.im|))} :=
            closure_minimal (fun w hw => by simp only [O, hO_grid_eq, win, points] at hw; exact (interior_subset hw).2)
              (isClosed_rawGrid (b.wall (A x)) n) hzcl
          refine rawGrid_thickening_subset (b.wall (A x)) hn hzraw ?_
          have h1 : |z'.re - z.re| ≤ dist z' z := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm (z' - z)
          have h2 : |z'.im - z.im| ≤ dist z' z := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm (z' - z)
          have hpow : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ n := by
            rw [pow_succ]; gcongr; linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          exact max_le (h1.trans (hdist.le.trans hpow)) (h2.trans (hdist.le.trans hpow))
        simpa only [O, hO_grid_eq, win, points] using interior_maximal hsub_raw isOpen_thickening
      -- 6. Locality `LocalOn b P h' Z A W` for every `W ∈ S_grid` with `W ≤ b.U` and `(points W).Nonempty`!
      have hLoc : ∀ W ∈ S_grid, W ≤ b.U → (points W).Nonempty → LocalOn b P h' Z A W := by
        intro W _ hWU hWne
        let L_W : Fld b.U → Fld W := fun T => b.gauge.localize W T
        have hLW_m : Measurable L_W := by
          by_cases htop : b.U = ⊤
          · obtain ⟨r, hr, hgr⟩ := hplane htop
            dsimp only [L_W]; rw [hgr]
            exact (N25_2Pin.measurable_pin_turns hWne hr).comp (N25_2.measurable_restrictField hWU)
          · have hbg := hfits.1.resolve_right fun h => htop h.1
            dsimp only [L_W]; rw [hbg.2.2.2]
            exact N25_2.measurable_restrictField hWU
        let Q_W := condDistrib h' (L_W ∘ h') P
        have hGQ_W : Given P (L_W ∘ h') h' Q_W :=
          given_condDistrib (hLW_m.comp hh'm).aemeasurable hh'm.aemeasurable
        -- Uniform integer shift `K_W` (`0` in proper domains, `-⌊(restrictField W T) (unitTest W) / p.r⌋` in plane)!
        let K_W : Fld b.U → ℤ := fun T =>
          if b.U = ⊤ then -⌊(restrictField W T) (N25_2Pin.unitTest W) / p.r⌋ else 0
        have hKW_m : Measurable K_W := by
          by_cases htop : b.U = ⊤
          · simp only [K_W, htop, ↓reduceIte]
            exact (((measurable_distOn_apply (N25_2Pin.unitTest W)).comp (N25_2.measurable_restrictField hWU)).div_const p.r).floor.neg
          · simp only [K_W, htop, ↓reduceIte]; exact measurable_const
        -- For each `i : Fin n`, `z i ∈ points W`, `Exhausts (aroundComp W (z i)) (exhauster (aroundComp W (z i)))`!
        have hExhW : ∀ i : Fin n, z i ∈ points W → Exhausts (aroundComp W (z i)) (exhauster (aroundComp W (z i))) := fun i hzi =>
          Classical.epsilon_spec (N22_1.exists_exhausts (zero_mem_aroundComp hzi) (isConnected_aroundComp hzi))
        -- Measurable local-exit map `Φ_loc : Fin n → Fld b.U → Ray → (ℕ → PlaneRay)`!
        let mIdx (i : Fin n) (k : ℕ) : ℕ :=
          sInf {j : ℕ | insideCompactly (exhauster (aroundComp W (z i)) k) (exhauster (around b.U (z i)) j)}
        let Φ_loc (i : Fin n) (T : Fld b.U) (r : Ray) : ℕ → PlaneRay := fun k =>
          if z i ∈ points W then
            (planeContinuous ((planeContinuous (r (mIdx i k))).addIndex (K_W T))).exitRay (exhauster (aroundComp W (z i)) k)
          else default
        have hΦ_loc_m (i : Fin n) : Measurable (Function.uncurry (Φ_loc i)) := by
          refine measurable_pi_iff.2 fun k => ?_
          by_cases hzi : z i ∈ points W
          · simp only [Function.uncurry, Φ_loc, hzi, ↓reduceIte]
            have hadd_m : Measurable (fun q : Fld b.U × Ray =>
                (planeContinuous (q.2 (mIdx i k))).addIndex (K_W q.1)) :=
              measurable_ray_addIndex_cont
                (measurable_planeContinuous.comp ((measurable_pi_apply (mIdx i k)).comp measurable_snd))
                (fun _ => planeContinuous_cont _) (hKW_m.comp measurable_fst)
            exact (measurable_exitRay_version (exhauster (aroundComp W (z i)) k)).comp hadd_m
          · simp only [Function.uncurry, Φ_loc, hzi, ↓reduceIte]; exact measurable_const
        -- Show `Φ_loc i (h' x) (γ x i) k = E_W x i k` a.s. (where `E_W` is the exact `Ray.stop` array)!
        let E_W : Ω → Fin n → ℕ → PlaneRay := fun x i k =>
          if z i ∈ points W then
            Ray.stop (around b.U (z i)) (exhauster (aroundComp W (z i)) k) (Ray.addIndex (γ x i) (K_W (h' x)))
          else default
        have hΦ_ae_E : ∀ i : Fin n, (fun x => Φ_loc i (h' x) (γ x i)) =ᵐ[P] fun x => E_W x i := fun i => by
          filter_upwards [hcont] with x hcx
          funext k
          by_cases hzi : z i ∈ points W
          · simp only [Φ_loc, E_W, hzi, ↓reduceIte, Ray.stop, Ray.addIndex, mIdx]
            have hc1 : γ x i (mIdx i k) ∈ N20_0.planeCont := (hcx i (mIdx i k)).1
            have hc2 : (γ x i (mIdx i k)).addIndex (K_W (h' x)) ∈ N20_0.planeCont := N22_1.liftRay_cont hc1 _
            rw [planeContinuous_eq_of_cont hc1, planeContinuous_eq_of_cont hc2]
          · simp [Φ_loc, E_W, hzi]
        -- Single-label CI for each `i : Fin n`!
        have hSingle : ∀ i : Fin n,
            CondIndepGivenKernel P (fun x => Φ_loc i (h' x) (γ x i)) h' L_W Q_W := fun i => by
          by_cases hzi : z i ∈ points W
          · have hExhWi := hExhW i hzi
            have hExhUi := hExh i
            -- First prove CI for a SINGLE compact exit `k : ℕ`!
            have hSingle_k : ∀ k : ℕ,
                CondIndepGivenKernel P (fun x => E_W x i k) h' L_W Q_W := fun k => by
              let Wk := exhauster (aroundComp W (z i)) k
              have hWk_O : insideCompactly Wk (around W (z i)) :=
                ⟨(hExhWi.1 k).1.2.2.1, (hExhWi.1 k).1.2.2.2.trans (aroundComp_le W (z i))⟩
              have hWk_exit : exitWindow Wk (around b.U (z i)) :=
                ⟨(hExhWi.1 k).1.1, (hExhWi.1 k).1.2.1, (hExhWi.1 k).1.2.2.1,
                  (hExhWi.1 k).1.2.2.2.trans ((aroundComp_le W (z i)).trans (by
                    unfold around; by_cases htop : b.U = ⊤
                    · simp [htop]
                    · have hWtop : W ≠ ⊤ := fun h => htop (le_antisymm le_top (h ▸ hWU))
                      rw [if_neg htop, if_neg hWtop]; exact interior_mono fun w hw => hWU hw))⟩
              by_cases htop : b.U = ⊤
              · have hgr : b.gauge = .turns p.r := hfits.2.2 htop
                have hCI := (condIndep_single_plane htop hgr hp hh (hSam i) hzi hWk_O (by simpa [around, htop] using hWk_exit)).2
                intro f g hf hg
                have hE_eq : (fun x => E_W x i k) = fun x =>
                    Ray.stop ⊤ Wk (Ray.addIndex (γ x i) (-⌊(restrictField W (h' x)) (N25_2Pin.unitTest W) / p.r⌋)) := by
                  funext x; simp [E_W, hzi, Wk, K_W, around, htop]
                rw [hE_eq]; exact hCI f g hf hg
              · have hbg := hfits.1.resolve_right fun h => htop h.1
                have hprop := properData_around hfits.1 hfits.2.1 htop (hSam i).1 (θ i * p.σ)
                have h22i := h22 p (around b.U (z i)) _ hp hprop
                have hMax : Maximal p (around b.U (z i)) _ (exhauster (around b.U (z i)))
                    (maximal p (around b.U (z i)) _) := by
                  obtain ⟨J, hJ, _⟩ := h22i.2.2.1 (exhauster (around b.U (z i))) hExhUi
                  exact Classical.epsilon_spec ⟨J, hJ⟩
                have hPres : ∀ W', exitWindow W' (around b.U (z i)) →
                    ExitPrescription p _ W' (exitJoint p _ W' (around b.U (z i))) ∧
                    ∀ O', exitWindow O' (around b.U (z i)) → insideCompactly W' O' →
                      HasLawOn (exitJoint p _ O' (around b.U (z i))) (exitRestrict W')
                        (exitJoint p _ W' (around b.U (z i))) := fun W' hW' => by
                  obtain ⟨⟨J', hJ', _⟩, _, hRes⟩ := h22i.1 W' hW'
                  exact ⟨Classical.epsilon_spec ⟨J', hJ'⟩, fun O' hO' hWO' => (hRes O' hO' hWO').1⟩
                have hCI := (condIndep_single_proper hfits.1 hfits.2.1 htop hh (hSam i) hWU hzi hWk_O hWk_exit hMax hExhUi hPres).2
                intro f g hf hg
                have hE_eq : (fun x => E_W x i k) = fun x => Ray.stop (around b.U (z i)) Wk (γ x i) := by
                  funext x
                  have hadd0 : Ray.addIndex (γ x i) 0 = γ x i := funext fun m => by
                    unfold Ray.addIndex PlaneRay.addIndex; cases γ x i m; simp
                  simp [E_W, hzi, Wk, K_W, htop, hadd0]
                have hL_eq : L_W = fun T => restrictField W T := by
                  funext T; simp [L_W, Gauge.localize, hbg.2.2.2, Gauge.pin]
                rw [hE_eq]
                simpa [hL_eq, Q_W] using hCI f g hf hg
            -- Lift from single exit `k` to every finite prefix `Fin m` using `(E_W x i (m - 1)).exitRay (W_i j) = E_W x i j` a.s.!
            have hPref : ∀ m : ℕ, CondIndepGivenKernel P (fun x (j : Fin m) => Φ_loc i (h' x) (γ x i) j.1) h' L_W Q_W := fun m => by
              cases m with
              | zero =>
                intro f g hf hg
                have hconst : ∀ x, f (fun j : Fin 0 => Φ_loc i (h' x) (γ x i) j.1) = f Fin.elim0 := fun x =>
                  congrArg f (funext fun j => Fin.elim0 j)
                simp_rw [hconst, lintegral_const_mul _ (hg.comp hh'm),
                  lintegral_const_mul _ ((Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp (hLW_m.comp hh'm))]
                congr 1
                simpa using setLIntegral_given_kernel hGQ_W MeasurableSet.univ hg
              | succ m' =>
                let proj : PlaneRay → Fin (m' + 1) → PlaneRay := fun r j =>
                  (planeContinuous r).exitRay (exhauster (aroundComp W (z i)) j.1)
                have hproj_m : Measurable proj := measurable_pi_iff.2 fun j =>
                  measurable_exitRay_version (exhauster (aroundComp W (z i)) j.1)
                have hpref_ae : (fun x (j : Fin (m' + 1)) => Φ_loc i (h' x) (γ x i) j.1) =ᵐ[P]
                    fun x => proj (E_W x i m') := by
                  filter_upwards [hΦ_ae_E i, hcont, hcons] with x hΦx hcx hconsx
                  funext j
                  rw [congrFun hΦx j.1]
                  -- Show `(E_W x i m').exitRay (W_i j) = E_W x i j`!
                  have hle_j : j.1 ≤ m' := Nat.lt_succ_iff.1 j.2
                  -- Both `E_W x i m'` and `E_W x i j` are `exitRay`s of `γ' x i m_big` where `insideCompactly (W_i m') (V_i m_big)`!
                  let W_j := exhauster (aroundComp W (z i)) j.1
                  let W_m := exhauster (aroundComp W (z i)) m'
                  have hcov : closure (points W_m) ⊆ ⋃ r : ℕ, points (exhauster (around b.U (z i)) r) := by
                    rw [hExhUi.2]
                    exact (hExhWi.1 m').1.2.2.2.trans ((aroundComp_le W (z i)).trans (by
                      unfold around; by_cases htop : b.U = ⊤
                      · simp [htop]
                      · have hWtop : W ≠ ⊤ := fun h => htop (le_antisymm le_top (h ▸ hWU))
                        rw [if_neg htop, if_neg hWtop]; exact interior_mono fun w hw => hWU hw))
                  have hdir : Directed (· ⊆ ·) (fun r : ℕ => points (exhauster (around b.U (z i)) r)) :=
                    monotone_nat_of_le_succ (fun r => subset_closure.trans (hExhUi.1 r).2.2) |>.directed_le
                  obtain ⟨r_m, hr_m⟩ := (hExhWi.1 m').1.2.2.1.elim_directed_cover _ (fun r => (exhauster (around b.U (z i)) r).isOpen) hcov hdir
                  set r₁ := sInf {r : ℕ | insideCompactly W_m (exhauster (around b.U (z i)) r)}
                  have hr₁ : insideCompactly W_m (exhauster (around b.U (z i)) r₁) := Nat.sInf_mem ⟨r_m, (hExhWi.1 m').1.2.2.1, hr_m⟩
                  have hWjm : W_j ≤ W_m := monotone_nat_of_le_succ (fun r => subset_closure.trans (hExhWi.1 r).2.2) hle_j
                  have hr₁_j : insideCompactly W_j (exhauster (around b.U (z i)) r₁) :=
                    ⟨(hExhWi.1 j.1).1.2.2.1, (closure_mono hWjm).trans hr₁.2⟩
                  set r₀ := sInf {r : ℕ | insideCompactly W_j (exhauster (around b.U (z i)) r)}
                  have hr₀_le : r₀ ≤ r₁ := Nat.sInf_le hr₁_j
                  have hr₀ : insideCompactly W_j (exhauster (around b.U (z i)) r₀) := Nat.sInf_mem ⟨r₁, hr₁_j⟩
                  let γ' := Ray.addIndex (γ x i) (K_W (h' x))
                  have hcont' : ∀ r, γ' r ∈ N20_0.planeCont ∧ Tendsto (γ' r).η atBot (𝓝 0) := fun r =>
                    ⟨N22_1.liftRay_cont (hcx i r).1 _, (hcx i r).2⟩
                  have hadd_exit : ∀ (e : PlaneRay) (W : Window) (k : ℤ),
                      (e.addIndex k).exitRay W = (e.exitRay W).addIndex k := fun e _ _ => by cases e; rfl
                  have hcons' : Ray.consistent (exhauster (around b.U (z i))) γ' := fun r => by
                    obtain ⟨h1, h2⟩ := hconsx i r
                    refine ⟨⟨h1.1, h1.2.1, by change ((γ x i r).addIndex (K_W (h' x))).exitRay _ = _; rw [hadd_exit, h1.2.2]⟩,
                      by change ((γ x i (r + 1)).addIndex (K_W (h' x))).exitRay _ = _; rw [hadd_exit, h2]⟩
                  have hnest : γ' r₀ = (γ' r₁).exitRay (exhauster (around b.U (z i)) r₀) := by
                    induction hr₀_le with
                    | refl => exact (hcons' r₀).1.2.2.symm
                    | @step b' hab' ih =>
                      rw [ih, (hcons' b').2.symm]
                      exact (N22_1.exitRay_nested (hExhUi.1 r₀).1.1 (hExhUi.1 b').1.1
                        (monotone_nat_of_le_succ (fun r => subset_closure.trans (hExhUi.1 r).2.2) hab')
                        subset_rfl (hcons' (b' + 1)).1 (hcont' (b' + 1)).1.1.2 (hcont' (b' + 1)).2).symm
                  have hEm_eq : E_W x i m' = (γ' r₁).exitRay W_m := by simp [E_W, hzi, Ray.stop, W_m, r₁, γ']
                  have hEj_eq : E_W x i j.1 = (γ' r₁).exitRay W_j := by
                    simp only [E_W, hzi, ↓reduceIte, Ray.stop, W_j, r₀, γ']
                    rw [hnest]
                    exact N22_1.exitRay_nested (hExhWi.1 j.1).1.1 (hExhUi.1 r₀).1.1 (subset_closure.trans hr₀.2)
                      subset_rfl (hcons' r₁).1 (hcont' r₁).1.1.2 (hcont' r₁).2
                  have hc_Em : E_W x i m' ∈ N20_0.planeCont := by
                    rw [hEm_eq]
                    exact ⟨⟨(hcont' r₁).1.1.1.comp (continuous_const.min continuous_id),
                      (hcont' r₁).1.1.2.comp (continuous_const.min continuous_id)⟩,
                      (hcont' r₁).1.2.comp (continuous_const.min continuous_id)⟩
                  have hhit_m : ∃ t, (γ' r₁).η t ∉ points W_m :=
                    ⟨(γ' r₁).exitTime (exhauster (around b.U (z i)) r₁), fun h => (hcons' r₁).1.1 (hr₁.2 (subset_closure h))⟩
                  obtain ⟨_, hst_m⟩ := N22_1.exitRay_stopped_of_hit (hExhWi.1 m').1.1 (hcont' r₁).1.1.2 (hcont' r₁).2 hhit_m
                  dsimp only [proj]
                  rw [planeContinuous_eq_of_cont hc_Em, hEm_eq, hEj_eq]
                  exact (N22_1.exitRay_nested (hExhWi.1 j.1).1.1 (hExhWi.1 m').1.1 hWjm subset_rfl
                    hst_m (hcont' r₁).1.1.2 (hcont' r₁).2).symm
                intro f g hf hg
                have h1 : (fun x => f (fun j : Fin (m' + 1) => Φ_loc i (h' x) (γ x i) j.1) * g (h' x)) =ᵐ[P]
                    fun x => (f ∘ proj) (E_W x i m') * g (h' x) :=
                  hpref_ae.mono fun x hx => by simp [hx]
                have h2 : (fun x => f (fun j : Fin (m' + 1) => Φ_loc i (h' x) (γ x i) j.1) * ∫⁻ T, g T ∂Q_W (L_W (h' x))) =ᵐ[P]
                    fun x => (f ∘ proj) (E_W x i m') * ∫⁻ T, g T ∂Q_W (L_W (h' x)) :=
                  hpref_ae.mono fun x hx => by simp [hx]
                rw [lintegral_congr_ae h1, lintegral_congr_ae h2]
                exact hSingle_k m' (f ∘ proj) g (hf.comp hproj_m) hg
            exact condIndep_seq_of_prefixes
              ((hΦ_loc_m i).comp_aemeasurable (hh'm.aemeasurable.prodMk ((measurable_pi_apply i).comp_aemeasurable hγ_m)))
              hh'm hLW_m hGQ_W hPref
          · -- `z i ∉ points W`: `Φ_loc i` is identically `fun _ => default`!
            intro f g hf hg
            have hconst : ∀ x, f (Φ_loc i (h' x) (γ x i)) = f (fun _ => default) := fun x => by
              congr 1; funext k; simp [Φ_loc, hzi]
            simp_rw [hconst, lintegral_const_mul _ (hg.comp hh'm),
              lintegral_const_mul _ ((Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp (hLW_m.comp hh'm))]
            congr 1
            simpa using setLIntegral_given_kernel hGQ_W MeasurableSet.univ hg
        -- Combine across all labels `i : Fin n` via `condIndep_family_of_independentOver`!
        have hInd_h' : IndependentOver P h' γ := by
          obtain ⟨K_h, hKh_g, hKh_i⟩ := hInd
          exact ⟨K_h, RMk.given_congr hKh_g hh.1.ae_eq_mk EventuallyEq.rfl,
            (Measure.map_congr hh.1.ae_eq_mk) ▸ hKh_i⟩
        have hCI_fam := condIndep_family_of_independentOver hh'm hLW_m hγ_m hInd_h' Φ_loc hΦ_loc_m hSingle
        have hCI_E : CondIndepGivenKernel P E_W h' L_W Q_W := by
          have hE_ae : (fun x i => Φ_loc i (h' x) (γ x i)) =ᵐ[P] E_W := by
            filter_upwards [ae_all_iff.2 hΦ_ae_E] with x hx; exact funext hx
          intro f g hf hg
          rw [← lintegral_congr_ae (hE_ae.mono fun x hx => by rw [hx]),
            ← lintegral_congr_ae (hE_ae.mono fun x hx => by rw [hx])]
          exact hCI_fam f g hf hg
        -- Replay `Z_all` from `E_W` via `exists_measurable_replay_from_local_exits`, then descend to `Z` via `recovers_disclosure_of_all`!
        obtain ⟨replay, hreplay_m, hreplay_ae⟩ :=
          exists_measurable_replay_from_local_exits hWU ha hcont hcons hExh hExhW
            (fun x => K_W (h' x)) (fun htop x => by simp [K_W, htop])
        have hLoc_all : LocalOn b P h' (fun x => Schedule.record b.U z (γ x) (s x) .all) A W :=
          localOn_of_replay hGQ_W hCI_E replay hreplay_m hreplay_ae
        exact localOn_of_recovers hLoc_all
          (recovers_disclosure_of_all (aemeasurable_schedule_record hγ_m ha.1 hcont_only .all)
            ha hcont_only (hcons.mono fun x hx i => (hx i 0).1) d)
      -- 7. Invoke `germMean_of_locality`!
      exact germMean_of_locality hfits.1 hplane hh hZ_m hRecA hAU hAdmA hWall_ne hcov_meas
        hS_count hO_mem hO_Z hO_le_U hO_anti hwall_sub_O hV_exhaust hcutoff hthick hLoc
    · -- `TrivialAt P₀`: vacuous since `P₀ = 0`!
      rw [hP0_zero]; intro B _; left; rfl

end IGBlueprint.Lib.N25_1
