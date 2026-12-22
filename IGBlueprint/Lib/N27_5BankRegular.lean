import IGBlueprint.Lib.N27_5BankDefs
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N27_1_ExpTurn

/-! 27.5 banks: what one sample knows about its line (`line_regular`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- The properties of one sampled ray which the line uses. -/
structure RayReg (U : Window) (γ : Ray) : Prop where
  cont : ∀ n, γ n ∈ N20_0.planeCont ∧ Tendsto (γ n).η atBot (𝓝 0)
  cons : Ray.consistent (exhauster U) γ
  stage : ∀ n, N27_1.logStage (exhauster U n) (γ n)

theorem ae_rayReg {b : Background} {p : Seed} {P : Measure Ω} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hq : p.q < 4) (hfits : b.fits p)
    (hS : RaySample b p P z θ h γ) :
    Exhausts (around b.U z) (exhauster (around b.U z)) ∧
      ∀ᵐ x ∂P, RayReg (around b.U z) (γ x) := by
  by_cases htop : b.U = ⊤
  · have har : around b.U z = ⊤ := by simp [around, htop]
    have hExhTop : Exhausts ⊤ (exhauster ⊤) :=
      Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) isConnected_univ (Set.mem_univ 0))
    rw [har]
    refine ⟨hExhTop, ?_⟩
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
    have heCan : ∀ᵐ x ∂P, (e x).canonical := ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hEnt)
    have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
      (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)
    have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ Continuous (e x).tipLog :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    filter_upwards [heCan, he, hseq] with x hx hxl ⟨j, _, hγx⟩
    change γ x = _ at hγx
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
    refine ⟨fun m => ?_, fun m => ?_, fun m => ⟨e x, j, hxl.1, hxl.2, rfl⟩⟩
    · refine ⟨⟨⟨hcont_j.1.1.comp (continuous_const.min continuous_id),
        hcont_j.1.2.comp (continuous_const.min continuous_id)⟩,
        hcont_j.2.comp (continuous_const.min continuous_id)⟩, ?_⟩
      exact hlim_j.comp (N25_1.tendsto_min_atBot _)
    · obtain ⟨hTm, hst⟩ :=
        N22_1.exitRay_stopped_of_hit (hExhTop.1 m).1.1 hcont_j.1.2 hlim_j (hhit m)
      obtain ⟨hTm1, hst1⟩ :=
        N22_1.exitRay_stopped_of_hit (hExhTop.1 (m + 1)).1.1 hcont_j.1.2 hlim_j (hhit (m + 1))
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
  · simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨hzU, _, hLaw⟩ := hS
    set V := around b.U z with hV
    set mV := fun w => b.m (w + z) + θ * p.σ with hmV
    have hprop : properData V mV :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ * p.σ)
    have h22 := N25_1.n22_1_hyp p V mV hp hprop
    have hExh : Exhausts V (exhauster V) := Classical.epsilon_spec h22.2.1
    refine ⟨hExh, ?_⟩
    have hMax : Maximal p V mV (exhauster V) (maximal p V mV) := by
      obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
      exact Classical.epsilon_spec ⟨J, hJ⟩
    have hPres : ∀ m : ℕ,
        ExitPrescription p mV (exhauster V m) (exitJoint p mV (exhauster V m) V) := fun m => by
      obtain ⟨⟨J', hJ', _⟩, _, _⟩ := h22.1 (exhauster V m) (hExh.1 m).1
      exact Classical.epsilon_spec ⟨J', hJ'⟩
    have hcont_m : ∀ m : ℕ, ∀ᵐ y ∂(maximal p V mV),
        y.1 m ∈ N20_0.planeCont ∧ Tendsto (y.1 m).η atBot (𝓝 0) := fun m => by
      have hJ := hPres m
      have h1 : ∀ᵐ q ∂(exitJoint p mV (exhauster V m) V),
          q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
        filter_upwards [N22_1.exit_continuous hJ, hJ.2.1] with q hqc hq
        exact ⟨hqc, hq.2.1.1.1⟩
      exact ae_of_ae_map (p := fun q => q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0))
        (hMax.2.2 m).1 ((hMax.2.2 m).2.symm ▸ h1)
    have hlev : ∀ n, ∀ᵐ y ∂maximal p V mV, N27_1.logStage (exhauster V n) (y.1 n) := fun n => by
      have h := N27_1.ProperStage hp hq hprop (hExh.1 n).1
      exact ae_of_ae_map (p := fun q => N27_1.logStage (exhauster V n) q.1) (hMax.2.2 n).1
        ((hMax.2.2 n).2.symm ▸ h)
    have hboth : ∀ᵐ y ∂(maximal p V mV), RayReg V y.1 := by
      filter_upwards [ae_all_iff.2 hcont_m, hMax.2.1, ae_all_iff.2 hlev] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact ae_of_ae_map (p := fun y => RayReg V y.1) hLaw.1 (hLaw.2.symm ▸ hboth)

/-- A point of the sphere component of the pole lies in an unbounded plane component. -/
theorem unbounded_of_mem_unboundedComp {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : pt z ∈ unboundedComp K) : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z) := by
  intro hbd
  set C := connectedComponentIn Kᶜ z with hC
  have hzK : z ∈ Kᶜ := fun h => (connectedComponentIn_subset _ _ hz) ⟨z, h, rfl⟩
  have hopen : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
  have hcc : IsCompact (closure C) := hbd.isCompact_closure
  have hzC : z ∈ C := mem_connectedComponentIn hzK
  have hrel : ∀ w ∈ closure C, w ∉ K → w ∈ C := by
    intro w hw hwK
    have hpre : IsPreconnected (insert w C) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hw subset_closure)
    exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ hzC)
      (insert_subset hwK (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have hemb : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hA : IsOpen (pt '' C) := hemb.isOpenMap _ hopen
  have hB : IsOpen (pt '' closure C)ᶜ :=
    (hcc.image hemb.continuous).isClosed.isOpen_compl
  have hS : IsPreconnected (unboundedComp K) := isPreconnected_connectedComponentIn
  have hsub : unboundedComp K ⊆ pt '' C ∪ (pt '' closure C)ᶜ := by
    intro y hy
    by_cases h : y ∈ pt '' closure C
    · obtain ⟨w, hw, rfl⟩ := h
      exact Or.inl ⟨w, hrel w hw fun hwK => (connectedComponentIn_subset _ _ hy) ⟨w, hwK, rfl⟩, rfl⟩
    · exact Or.inr h
  have hpole : pole ∈ unboundedComp K := by
    refine mem_connectedComponentIn ?_
    rintro ⟨w, _, h⟩
    exact OnePoint.coe_ne_infty w h
  obtain ⟨y, _, ⟨w, hw, rfl⟩, hyB⟩ := hS _ _ hA hB hsub ⟨pt z, hz, z, hzC, rfl⟩
    ⟨pole, hpole, fun ⟨w, _, h⟩ => OnePoint.coe_ne_infty w h⟩
  exact hyB ⟨w, subset_closure hw, rfl⟩

/-- Next to the tip of a stage there are points of the outer side. -/
theorem near_tip_outer {a : PlaneRay} (ha : N29_1.LogProps a) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball (a.η u) r, z ∉ a.trace u ∧
      ¬ Bornology.IsBounded (connectedComponentIn (a.trace u)ᶜ z) := by
  have htip := ha.tip u
  have hext := htip.1.1
  set f := a.inv u
  have hbij : BijOn f disc (unboundedComp (a.trace u)) := hext.1.2.2.1
  have hcl : cpt (a.w u) ∈ closure disc := by
    have h1 : cis (a.w u) ∈ closure D := by
      rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
      simp [cis, Complex.norm_exp]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hmem : pt (a.η u) ∈ closure (unboundedComp (a.trace u)) := by
    rw [← htip.2, ← hbij.image_eq]
    exact ((hext.2 _ hcl).mono subset_closure).mem_closure_image hcl
  have hemb : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.1 hmem (pt '' Metric.ball (a.η u) r)
    (hemb.isOpenMap _ Metric.isOpen_ball) ⟨_, Metric.mem_ball_self hr, rfl⟩
  exact ⟨z, hz, fun h => (connectedComponentIn_subset _ _ hy) ⟨z, h, rfl⟩,
    unbounded_of_mem_unboundedComp
      (N25_1.isCompact_trace_of_cont ha.cont ha.zero u) hy⟩

theorem line_regular {k : ℝ} (hk : flowing k)
    (P : Measure Ω) (O : Window) (d : View Ω) [IsProbabilityMeasure P]
    (hd : d.valid P k O) : ∀ᵐ x ∂P, LineReg d x := by
  obtain ⟨hp, hpq, hfits, _, hS, _⟩ := hd
  have hq : d.p.q < 4 := by rw [hpq]; exact hk.2
  obtain ⟨hExh, hae⟩ := ae_rayReg hp hq hfits hS
  filter_upwards [hae] with x hx
  set U := around d.b.U d.l.z with hU
  set γ := d.γ x with hγ
  set z := d.l.z with hz
  have ho := N27_1.StageOrder hExh hx.cons hx.cont
  have hreg := N27_1.ClockLog ho hExh hx.stage
  obtain ⟨hIo, hIne, hId, hvc, hvinj, hvlo, hvexp⟩ := hreg
  set I := {t | Ray.live U γ t} with hI
  set v := Ray.logPath U γ with hv
  have hpos : ∀ m : ℤ, (d.line x m).pos = fun t => Complex.exp (v t) + z := fun m => by
    funext t
    change Complex.exp (deck m (v t)) + z = _
    rw [N29_1.exp_deck]
  have hIeq : ∀ m : ℤ, (d.line x m).I = I := fun _ => rfl
  have hU' : ∀ w ∈ points U, w + z ∈ points d.b.U := by
    intro w hw
    by_cases htop : d.b.U = ⊤
    · rw [htop]; trivial
    · have h1 : points U = {w | w + z ∈ points d.b.U} := by
        rw [hU, around, if_neg htop]
        exact (d.b.U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
      rw [h1] at hw
      exact hw
  have hread : ∀ (n : ℕ) (t : ℝ), t ≤ Ray.endTime U γ n →
      Complex.exp (v t) = (γ n).η t := by
    intro n t ht
    have htI : t ∈ I := ⟨n, ht⟩
    rw [hvexp t htI, (N27_1.ReadLogStage ho ht).2]
    change (γ n).η (min t t) = _
    rw [min_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos 0, hIeq]
    exact (Complex.continuous_exp.comp_continuousOn hvc).add continuousOn_const
  · exact hId
  · rw [hpos 0, hIeq]
    rintro t ⟨n, hn⟩
    have hlt : t < Ray.endTime U γ (n + 1) := hn.trans_lt (ho n).1
    have hmem : (γ (n + 1)).η t ∈ points (exhauster U (n + 1)) := (hx.cons (n + 1)).1.2.1 t hlt
    refine hU' _ ?_
    rw [hread (n + 1) t hlt.le]
    exact (hExh.1 (n + 1)).1.2.2.2 (subset_closure hmem)
  · rw [hpos 0]
    have h1 : Tendsto (fun t => (γ 0).η t + z) atBot (𝓝 (0 + z)) :=
      (hx.cont 0).2.add_const z
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime U γ 0)] with t ht
    rw [hread 0 t ht]
  · intro m
    set vm := deck m ∘ v with hvm
    have hmc : ContinuousOn vm I := by
      change ContinuousOn (fun t => v t + fullTurn * m * Complex.I) I
      exact hvc.add continuousOn_const
    have hminj : InjOn vm I := fun s hs t ht h =>
      hvinj hs ht (add_right_cancel (show v s + fullTurn * m * Complex.I =
        v t + fullTurn * m * Complex.I from h))
    have hmlo : Tendsto (Complex.re ∘ vm) atBot atBot := by
      have h1 : Complex.re ∘ vm = Complex.re ∘ v := by
        funext t
        exact N29_1.re_deck m (v t)
      rw [h1]
      exact hvlo
    have hL := (N27_1.LiveSecants.logSecants_spec_of hIo hIne hId hmc hminj hmlo).1
    have hexp : ∀ t, Complex.exp (vm t) = Complex.exp (v t) := fun t => N29_1.exp_deck m (v t)
    have harg : ∀ s t, (d.line x m).arg s t =
        logSecants I vm s t + expTurn (vm s) (vm t) := fun _ _ => rfl
    refine ⟨?_, ?_⟩
    · intro s hs t ht hst hne
      rw [hpos m] at hne ⊢
      have he : Complex.exp (vm s) ≠ Complex.exp (vm t) := fun h => by
        rw [hexp, hexp] at h
        exact hne (by simp only [h])
      have hne' : vm s ≠ vm t := fun h => he (by rw [h])
      have hquot : N27_1.Q025.expQuot (vm t - vm s) ≠ 0 := fun h0 => by
        have h1 := N27_1.Q025.expQuot_mul (vm t - vm s)
        rw [h0, mul_zero, eq_comm, sub_eq_zero, Complex.exp_sub,
          div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1
        exact he h1.symm
      have h1 := N27_1.Q025.argOf_mul (hL.2 (s, t) ⟨hs, ht, hst⟩)
        (N27_1.Q025.argOf_exp_sub hne' hquot)
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne'))] at h1
      rw [harg]
      have h2 : Complex.exp (v t) + z - (Complex.exp (v s) + z) =
          Complex.exp (vm t) - Complex.exp (vm s) := by
        rw [hexp, hexp]; ring
      rw [h2]
      exact h1
    · intro w hw
      have hca : ContinuousAt vm w := hmc.continuousAt (hIo.mem_nhds hw)
      have hev : ∀ᶠ t in 𝓝 w, t ∈ I ∧ dist (vm t) (vm w) < 1 / 2 :=
        (show ∀ᶠ t in 𝓝 w, t ∈ I from hIo.mem_nhds hw).and
          (Metric.tendsto_nhds.1 hca _ (by norm_num))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨ε, hε, ?_⟩
      set J := I ∩ Metric.ball w ε with hJ
      have hq' : ∀ s ∈ J, ∀ t ∈ J, s < t →
          0 < ((Complex.exp (vm t - vm s) - 1) / (vm t - vm s)).re := by
        intro s hs t ht hst
        have hne : vm t - vm s ≠ 0 := sub_ne_zero.2 fun h =>
          hst.ne' (hminj ht.1 hs.1 h)
        have hsm : ‖vm t - vm s‖ < 1 := by
          rw [← dist_eq_norm]
          have h1 := (hball (Metric.mem_ball.1 ht.2)).2
          have h2 := (hball (Metric.mem_ball.1 hs.2)).2
          have h3 := dist_triangle (vm t) (vm w) (vm s)
          rw [dist_comm (vm w) (vm s)] at h3
          linarith
        set δ := vm t - vm s
        have h1 := Complex.norm_exp_sub_one_sub_id_le hsm.le
        have h2 : ‖(Complex.exp δ - 1) / δ - 1‖ ≤ ‖δ‖ := by
          rw [show (Complex.exp δ - 1) / δ - 1 = (Complex.exp δ - 1 - δ) / δ by
            rw [sub_div (Complex.exp δ - 1), div_self hne], norm_div,
            div_le_iff₀ (norm_pos_iff.2 hne), ← sq]
          exact h1
        have h3 := (Complex.abs_re_le_norm ((Complex.exp δ - 1) / δ - 1)).trans h2
        rw [Complex.sub_re, Complex.one_re] at h3
        have h4 := (abs_le.1 h3).1
        linarith
      have hsec := N27_1.LiveSecants.project_secants (b := Passage.logLine U γ d.p d.θ m) (J := J)
        inter_subset_left hL (hmc.mono inter_subset_left) (hminj.mono inter_subset_left) hq' z
      refine hsec.1.mono ?_
      rintro ⟨s, t⟩ ⟨⟨hs, ht, hst⟩, hb⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hb
      exact ⟨⟨hs, Metric.mem_ball.2 hb.1⟩, ⟨ht, Metric.mem_ball.2 hb.2⟩, hst⟩
  · intro q hqI r hr
    have hqI' : (q : ℝ) ∈ I := hqI
    obtain ⟨n, hn⟩ := hqI'
    obtain ⟨a, j, ha, _, hγn⟩ := hx.stage n
    set T := (a.addIndex j).exitTime (exhauster U n) with hT
    set u := min T (q : ℝ) with hu
    have hval : ∀ s ≤ (q : ℝ), Complex.exp (v s) = a.η (min T s) := by
      intro s hs
      rw [hread n s (hs.trans hn), hγn]
      rfl
    have hposq : (d.line x 0).pos q = a.η u + z := by
      rw [hpos 0]
      change Complex.exp (v q) + z = _
      rw [hval q le_rfl]
    have hK : IsCompact (a.trace u) := N25_1.isCompact_trace_of_cont ha.cont ha.zero u
    have hhist : history d x q ⊆ (fun w => w + z) '' a.trace u := by
      refine closure_minimal ?_ (hK.image (continuous_id.add continuous_const)).isClosed
      rintro _ ⟨s, ⟨_, hsq⟩, rfl⟩
      refine ⟨a.η (min T s), Or.inr ⟨min T s, ?_, rfl⟩, ?_⟩
      · exact min_le_min le_rfl (show s ≤ (q : ℝ) from hsq)
      · rw [hpos 0]
        change _ = Complex.exp (v s) + z
        rw [hval s (show s ≤ (q : ℝ) from hsq)]
    obtain ⟨w, hw, hwK, hwu⟩ := near_tip_outer ha u hr
    refine ⟨w + z, ?_, ?_, ?_⟩
    · rw [hposq, Metric.mem_ball, dist_add_right]
      exact Metric.mem_ball.1 hw
    · intro h
      obtain ⟨y, hy, hyz⟩ := hhist h
      exact hwK (add_right_cancel hyz ▸ hy)
    · intro hbd
      apply hwu
      have h1 : (fun y => y + z) '' connectedComponentIn (a.trace u)ᶜ w ⊆
          connectedComponentIn (history d x q)ᶜ (w + z) := by
        refine IsPreconnected.subset_connectedComponentIn
          (isPreconnected_connectedComponentIn.image _
            (continuous_id.add continuous_const).continuousOn)
          ⟨w, mem_connectedComponentIn hwK, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩ h
        obtain ⟨y', hy', hyz⟩ := hhist h
        exact (connectedComponentIn_subset _ _ hy) (add_right_cancel hyz ▸ hy')
      have h2 := (hbd.subset h1)
      refine (h2.sub (Bornology.isBounded_singleton (x := z))).subset ?_
      intro y hy
      exact ⟨y + z, ⟨y, hy, rfl⟩, z, rfl, add_sub_cancel_right y z⟩

end IGBlueprint.Lib.N27_5
