import IGBlueprint.Lib.N78_1FinUqc

/-! Join of node 78.1, taken over from `proposals/open-pieces/78.1/CutUnique.lean` of the other group, l. 3423 to 3944, text and names unchanged, over the common
words `N78_1FinWrd`. -/

section
/-! The force of a cut is fixed by `stubMark`: `ForceUnique` of the root of `CutUnique`, from two facts. The stub of a
marked cut never runs over an earlier part of itself (capacity grows strictly along a generated ray), and the boundary
values of the ring map are constant on no arc of the inner edge. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-! ### The stub does not retrace -/

def NoRetrace (t : Curve) : Prop := ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ t.run '' Icc c d ⊆ t.run '' Icc 0 c

def stubFn (e : PlaneRay) (T : ℝ) : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))

theorem ray_cont {e : PlaneRay} (he : e.generated) : Continuous e.η := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (he (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))

theorem stubFn_cont {e : PlaneRay} (he : e.generated) (T : ℝ) : ContinuousOn (stubFn e T) unitInterval := by
  set G : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (T + Real.log t) with hG
  have hFG : stubFn e T = pt ∘ G := by
    funext t
    simp only [stubFn, hG, Function.comp]
    split <;> rfl
  rw [hFG]
  refine (show Continuous pt from OnePoint.continuous_coe).comp_continuousOn ?_
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have h : ContinuousWithinAt G (Ioi 0) 0 := by
      have hlog : Tendsto (fun u : ℝ => T + Real.log u) (𝓝[>] 0) atBot :=
        Filter.tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero
      have hlim := ((he 0).1).comp hlog
      have h0 : G 0 = 0 := by simp [hG]
      unfold ContinuousWithinAt
      rw [h0]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show e.η (T + Real.log u) = G u
      simp [hG, not_le.2 (mem_Ioi.1 hu)]
    exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono fun u hu => hu.1
  · have hloc : G =ᶠ[𝓝 t] fun u => e.η (T + Real.log u) := by
      filter_upwards [isOpen_Ioi.mem_nhds h0] with u hu
      simp [hG, not_le.2 (mem_Ioi.1 hu)]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hloc.symm)
    exact (ray_cont he).continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h0.ne'))

theorem stub_clock {e : PlaneRay} (he : e.generated) (T : ℝ) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      ∀ s ∈ unitInterval, (e.prefixTo T).run (φ s) = stubFn e T s := by
  obtain ⟨φ, h1, h2, h3, _, _, h4, h5⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists (stubFn_cont he T)
  exact ⟨φ, h1, h2, h3, h4, h5⟩

theorem noRetrace_prefix {e : PlaneRay} (he : e.generated) (T : ℝ) : NoRetrace (e.prefixTo T) := by
  intro c d hc hcd hd hsub
  obtain ⟨φ, hmono, hcont, hmaps, hsurj, hrun⟩ := stub_clock he T
  have hcI : c ∈ unitInterval := ⟨hc, hcd.le.trans hd⟩
  have hdI : d ∈ unitInterval := ⟨hc.trans hcd.le, hd⟩
  -- the last time of the ray at which the stub is at the clock `c`
  set S : Set ℝ := unitInterval ∩ φ ⁻¹' {c} with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := by
    obtain ⟨s, hs, h⟩ := hsurj c hcI
    exact ⟨s, hs, h⟩
  have hSb : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  set a := sSup S with ha
  have haS : a ∈ S := hSc.csSup_mem hSne hSb
  obtain ⟨b, hbI, hbd⟩ := hsurj d hdI
  have hab : a < b := by
    by_contra h
    have := hmono hbI haS.1 (not_lt.1 h)
    rw [hbd, haS.2] at this
    linarith
  have hb0 : 0 < b := haS.1.1.trans_lt hab
  -- every time between `a` and `b` has a time of at most `a` at the same point
  have key : ∀ s ∈ Ioc a b, ∃ r ∈ Icc 0 a, stubFn e T r = stubFn e T s := by
    intro s hs
    have hsI : s ∈ unitInterval := ⟨haS.1.1.trans hs.1.le, hs.2.trans hbI.2⟩
    have h1 : c ≤ φ s := by
      have := hmono haS.1 hsI hs.1.le
      rwa [haS.2] at this
    have h2 : φ s ≤ d := by
      have := hmono hsI hbI hs.2
      rwa [hbd] at this
    obtain ⟨u, hu, hue⟩ := hsub ⟨φ s, ⟨h1, h2⟩, rfl⟩
    have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans hcI.2⟩
    obtain ⟨r, hrI, hru⟩ := hsurj u huI
    have hra : r ≤ a := by
      by_contra h
      have h' := hmono haS.1 hrI (not_le.1 h).le
      rw [haS.2, hru] at h'
      have : r ∈ S := ⟨hrI, by show φ r = c; rw [hru]; exact le_antisymm hu.2 h'⟩
      exact h (le_csSup hSb this)
    refine ⟨r, ⟨hrI.1, hra⟩, ?_⟩
    rw [← hrun r hrI, ← hrun s hsI, hru, hue]
  have hval : ∀ r : ℝ, 0 < r → stubFn e T r = pt (e.η (T + Real.log r)) := fun r hr => by
    simp [stubFn, not_le.2 hr]
  -- a nondegenerate interval of the ray inside its earlier trace
  set a' := if 0 < a then a else b / 2 with ha'
  have ha'0 : 0 < a' := by
    rw [ha']; split
    · assumption
    · linarith
  have ha'b : a' < b := by
    rw [ha']; split
    · exact hab
    · linarith
  have haa' : a ≤ a' := by
    rw [ha']; split
    · exact le_rfl
    · have := haS.1.1; linarith
  refine IGBlueprint.Lib.N29_1.not_retrace he (a := T + Real.log a') (b := T + Real.log b)
    (by have := Real.log_lt_log ha'0 ha'b; linarith) ?_
  rintro z ⟨τ, hτ, rfl⟩
  set s := Real.exp (τ - T) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hτs : T + Real.log s = τ := by rw [hs, Real.log_exp]; ring
  have hsa : a' ≤ s := by
    rw [hs, ← Real.exp_log ha'0]
    exact Real.exp_le_exp.2 (by linarith [hτ.1])
  have hsb : s ≤ b := by
    rw [hs, ← Real.exp_log hb0]
    exact Real.exp_le_exp.2 (by linarith [hτ.2])
  rcases eq_or_lt_of_le (haa'.trans hsa) with h | h
  · have h1 : a' = a := le_antisymm (hsa.trans h.symm.le) haa'
    have h2 : τ = T + Real.log a' := by rw [← hτs, ← h, h1]
    rw [h2]
    exact mem_insert_of_mem _ ⟨_, self_mem_Iic, rfl⟩
  · obtain ⟨r, hr, hre⟩ := key s ⟨h, hsb⟩
    rw [hval s hs0, hτs] at hre
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0] at hre
      have : (pt 0 : Sph) = pt (e.η τ) := by simpa [stubFn] using hre
      rw [← OnePoint.coe_injective this]
      exact mem_insert _ _
    · rw [hval r h0] at hre
      rw [← OnePoint.coe_injective hre]
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have h3 : r ≤ a' := hr.2.trans haa'
      have := Real.log_le_log h0 h3
      show T + Real.log r ≤ T + Real.log a'
      linarith

theorem stub_finite {e : PlaneRay} (he : e.generated) (T : ℝ) {u : ℝ} (hu : u ∈ unitInterval) :
    (e.prefixTo T).run u ≠ pole := by
  obtain ⟨φ, _, _, _, hsurj, hrun⟩ := stub_clock he T
  obtain ⟨s, hs, rfl⟩ := hsurj u hu
  rw [hrun s hs]
  unfold stubFn
  split <;> exact OnePoint.coe_ne_infty _

/-! ### No arc of the inner edge goes to one point -/

theorem value_inj {a b : Sph} (ha : a ≠ pole) (hb : b ≠ pole) (h : value a = value b) : a = b := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hb
  exact congrArg _ h

theorem value_contAt {a : Sph} (ha : a ≠ pole) : ContinuousAt value a := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
  exact tendsto_id

theorem prod_zero_factor {A : Set ℂ} (hA : IsPreconnected A) (hne : A.Nonempty) (f : ℕ → ℂ → ℂ)
    (s : Finset ℕ) (hf : ∀ k ∈ s, AnalyticOnNhd ℂ (f k) A) (h0 : ∀ z ∈ A, ∏ k ∈ s, f k z = 0) :
    ∃ k ∈ s, ∀ z ∈ A, f k z = 0 := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨z, hz⟩ := hne
    simpa using h0 z hz
  | insert k s hk ih =>
    have h1 : AnalyticOnNhd ℂ (f k) A := hf k (Finset.mem_insert_self _ _)
    have h2 : AnalyticOnNhd ℂ (fun z => ∏ j ∈ s, f j z) A := fun z hz =>
      Finset.analyticAt_fun_prod s fun j hj => hf j (Finset.mem_insert_of_mem hj) z hz
    have h3 : ∀ z ∈ A, f k z * (∏ j ∈ s, f j z) = 0 := fun z hz => by
      have h := h0 z hz
      rwa [Finset.prod_insert hk] at h
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero h1 h2 h3 hA with h | h
    · exact ⟨k, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j, hj, h'⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

theorem noArc {I : AnnularCut} (hn : Numbers I) {y1 y2 : ℝ} (h12 : y1 < y2) :
    ¬ ∀ y ∈ Icc y1 y2, I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((y1 : ℂ) * Complex.I) := by
  intro hconst
  obtain ⟨⟨hgood, _, _, hm, hext, _, _, ⟨e, he, hstub, _⟩, _⟩, _, hsm⟩ := hn
  obtain ⟨m₁, m₂, ⟨_, _, _, f1⟩, ⟨_, _, _, f2⟩, _⟩ := hsm
  set m := I.modulus with hmdef
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-(m / 2)) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hrr : r < r' := Real.exp_lt_exp.2 (by linarith)
  have hr1 : r' < 1 := by
    rw [hr', ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set g : ℂ → ℂ := localCoord I.map with hg
  set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r'} with hAdef
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAring : A ⊆ AnnularCut.ring m := fun z hz => ⟨hz.1, hz.2.trans hr1⟩
  have hclA : closure A ⊆ {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hpole : pole ∉ I.region := by
    intro h
    have h1 : pole ∈ I.outer.region := h.1
    have h2 := connectedComponentIn_subset _ _ h1
    exact h2 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩)
  have hfin : ∀ z ∈ AnnularCut.ring m, I.map (pt z) ≠ pole := fun z hz h =>
    hpole (h ▸ hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  -- the inner edge
  have hedge : ∀ z : ℂ, ‖z‖ = r → ∀ y0 : ℝ, ∃ y ∈ Ico y0 (y0 + fullTurn),
      z = Complex.exp ((y : ℂ) * Complex.I - (m : ℂ)) := by
    intro z hz y0
    refine ⟨toIcoMod hT y0 z.arg, toIcoMod_mem_Ico hT y0 _, ?_⟩
    have h1 : z = Complex.exp ((z.arg : ℂ) * Complex.I - (m : ℂ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, hr]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : ((toIcoMod hT y0 z.arg : ℝ) : ℂ) * Complex.I - (m : ℂ) =
        ((z.arg : ℂ) * Complex.I - (m : ℂ)) + (-(toIcoDiv hT y0 z.arg) : ℤ) * (2 * (π : ℂ) * Complex.I) := by
      rw [← self_sub_toIcoDiv_zsmul hT y0 z.arg]
      simp only [zsmul_eq_mul, fullTurn]
      push_cast
      ring
    conv_lhs => rw [h1]
    rw [h2]
    exact (Complex.exp_periodic.int_mul _ _).symm
  have hinner : ∀ y : ℝ, I.map (pt (Complex.exp ((y : ℂ) * Complex.I - (m : ℂ)))) ≠ pole := by
    intro y
    set y' := toIcoMod hT I.driver y with hy'
    have hy'm := toIcoMod_mem_Ico hT I.driver y
    have hsame : I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((y' : ℂ) * Complex.I) := by
      have h : y = y' + (toIcoDiv hT I.driver y : ℤ) * fullTurn := by
        rw [hy', ← self_sub_toIcoDiv_zsmul hT I.driver y, zsmul_eq_mul]
        ring
      conv_lhs => rw [h]
      rw [turn_height, logPoint_turn]
    show I.logPoint ((y : ℂ) * Complex.I) ≠ pole
    rw [hsame]
    have hrun : ∀ u ∈ unitInterval, I.stub.run u ≠ pole := fun u hu => by
      rw [hstub]
      exact stub_finite he _ hu
    rcases le_or_gt y' I.force with h | h
    · obtain ⟨hu, h'⟩ := f1 y' ⟨hy'm.1, h⟩
      rw [h']
      exact hrun _ hu
    · obtain ⟨hu, h'⟩ := f2 y' ⟨h.le, hy'm.2.le⟩
      rw [h']
      exact hrun _ hu
  have hne_pole : ∀ z ∈ closure A, I.map (pt z) ≠ pole := by
    intro z hz
    rcases eq_or_lt_of_le (hclA hz).1 with h | h
    · obtain ⟨y, _, hy⟩ := hedge z h.symm 0
      rw [hy]
      exact hinner y
    · exact hfin z ⟨h, (hclA hz).2.trans_lt hr1⟩
  have hgc : ContinuousOn g (closure A) := by
    intro z hz
    have hmem : MapsTo pt (closure A) (closure (pt '' AnnularCut.ring m)) := fun w hw =>
      closure_mono (image_mono hAring)
        (image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe) ⟨w, hw, rfl⟩)
    have h1 : ContinuousWithinAt (I.map ∘ pt) (closure A) z :=
      (hext.2 _ (hmem hz)).comp (show Continuous pt from OnePoint.continuous_coe).continuousWithinAt hmem
    exact ContinuousAt.comp_continuousWithinAt (f := I.map ∘ pt) (value_contAt (hne_pole z hz)) h1
  have hgd : DifferentiableOn ℂ g A := fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hAring hz, rfl⟩ (hfin z (hAring hz))).differentiableWithinAt
  -- rotations of the arc cover the inner edge
  set δ := y2 - y1 with hδ
  have hδ0 : 0 < δ := by linarith
  set ω : ℂ := Complex.exp (-((δ : ℂ) * Complex.I)) with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, show -((δ : ℂ) * Complex.I) = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hrot : ∀ (k : ℕ) (z : ℂ), ‖z * ω ^ k‖ = ‖z‖ := fun k z => by
    rw [norm_mul, norm_pow, hωn, one_pow, mul_one]
  have hrotA : ∀ k : ℕ, MapsTo (fun z => z * ω ^ k) A A := fun k z hz => by
    show r < ‖z * ω ^ k‖ ∧ ‖z * ω ^ k‖ < r'
    rwa [hrot]
  set a := g (Complex.exp ((y1 : ℂ) * Complex.I - (m : ℂ))) with haa
  set f : ℕ → ℂ → ℂ := fun k z => g (z * ω ^ k) - a with hfdef
  set n := ⌈fullTurn / δ⌉₊ + 1 with hn'
  set G : ℂ → ℂ := fun z => ∏ k ∈ Finset.range n, f k z with hGdef
  have hfc : ∀ k, ContinuousOn (f k) (closure A) := fun k =>
    (hgc.comp (continuous_mul_const (ω ^ k)).continuousOn
      ((hrotA k).closure (continuous_mul_const (ω ^ k)))).sub continuousOn_const
  have hfd : ∀ k, DifferentiableOn ℂ (f k) A := fun k =>
    (hgd.comp ((differentiable_id.mul_const (ω ^ k)).differentiableOn) (hrotA k)).sub_const a
  have hGc : ContinuousOn G (closure A) := continuousOn_finsetProd _ fun k _ => hfc k
  have hGd : DifferentiableOn ℂ G A := DifferentiableOn.fun_finsetProd fun k _ => hfd k
  have hG0 : ∀ z ∈ closure A, ‖z‖ = r → G z = 0 := by
    intro z _ hz
    obtain ⟨y, hy, hze⟩ := hedge z hz y1
    set k := ⌊(y - y1) / δ⌋₊ with hk
    have hq : 0 ≤ (y - y1) / δ := div_nonneg (by linarith [hy.1]) hδ0.le
    have hk1 : (k : ℝ) * δ ≤ y - y1 := (le_div_iff₀ hδ0).1 (Nat.floor_le hq)
    have hk2 : y - y1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).1 (Nat.lt_floor_add_one _)
    have hkn : k ∈ Finset.range n := by
      rw [Finset.mem_range, hn']
      refine Nat.lt_succ_of_le ((Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_))
      exact div_le_div_of_nonneg_right (by linarith [hy.2]) hδ0.le
    refine Finset.prod_eq_zero hkn ?_
    have hmem : y - k * δ ∈ Icc y1 y2 := ⟨by linarith, by linarith⟩
    have hz' : z * ω ^ k = Complex.exp (((y - k * δ : ℝ) : ℂ) * Complex.I - (m : ℂ)) := by
      rw [hze, hω, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    show g (z * ω ^ k) - a = 0
    have h := congrArg value (hconst _ hmem)
    rw [sub_eq_zero, hz']
    exact h
  have hGA : ∀ z ∈ A, G z = 0 := by
    intro z hz
    have hAb : Bornology.IsBounded A :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := r')).subset fun w hw => by
        rw [mem_ball_zero_iff]; exact hw.2
    obtain ⟨M, hM⟩ := (hAb.isCompact_closure).exists_bound_of_continuousOn hGc
    have hz0 : 0 < ‖z‖ := hr0.trans hz.1
    have hbound : ∀ N : ℕ, ‖G z‖ * (r' / ‖z‖) ^ N ≤ M := by
      intro N
      have hw0 : ∀ w ∈ closure A, w ≠ 0 := fun w hw => norm_pos_iff.1 (hr0.trans_le (hclA hw).1)
      have hd : DiffContOnCl ℂ (fun w => G w * ((r' : ℂ) / w) ^ N) A := by
        refine ⟨hGd.mul (DifferentiableOn.pow (fun w hw => ?_) N),
          hGc.mul (ContinuousOn.pow (continuousOn_const.div continuousOn_id hw0) N)⟩
        exact ((differentiableAt_const _).div differentiableAt_id
          (hw0 w (subset_closure hw))).differentiableWithinAt
      have h := Complex.norm_le_of_forall_mem_frontier_norm_le hAb hd (C := M) (fun w hw => ?_)
        (subset_closure hz)
      · have hr'0 : 0 < r' := hr0.trans hrr
        rwa [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le] at h
      · rw [hAopen.frontier_eq] at hw
        have h1 := hclA hw.1
        rcases eq_or_lt_of_le h1.1 with h2 | h2
        · rw [hG0 w hw.1 h2.symm, zero_mul, norm_zero]
          exact (norm_nonneg _).trans (hM w hw.1)
        · have h3 : ‖w‖ = r' := le_antisymm h1.2 (not_lt.1 fun h => hw.2 ⟨h2, h⟩)
          have hr'0 : 0 < r' := hr0.trans hrr
          rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le, h3,
            div_self hr'0.ne', one_pow, mul_one]
          exact hM w hw.1
    by_contra hG
    have hpos : 0 < ‖G z‖ := norm_pos_iff.2 hG
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ‖G z‖) ((one_lt_div hz0).2 hz.2)
    have h := hbound N
    rw [div_lt_iff₀ hpos] at hN
    linarith
  -- one factor vanishes, so the map is constant on the ring
  set ρ := (r + r') / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρA : ∀ z : ℂ, ‖z‖ = ρ → z ∈ A := fun z hz => by
    refine ⟨?_, ?_⟩ <;> rw [hz, hρ] <;> linarith
  have hAne : A.Nonempty := ⟨(ρ : ℂ), hρA _ (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le])⟩
  have hApc : IsPreconnected A := by
    have h : A = Complex.exp '' (Complex.reLm ⁻¹' Ioo (-m) (-(m / 2))) := by
      apply Subset.antisymm
      · intro z hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        show (Complex.log z).re ∈ Ioo (-m) (-(m / 2))
        rw [Complex.log_re]
        have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
        refine ⟨?_, ?_⟩
        · rw [Real.lt_log_iff_exp_lt hp]; exact hz.1
        · rw [Real.log_lt_iff_lt_exp hp]; exact hz.2
      · rintro z ⟨w, hw, rfl⟩
        show r < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < r'
        rw [Complex.norm_exp]
        exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_exp.2 hw.2⟩
    rw [h]
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected).image _
      Complex.continuous_exp.continuousOn
  obtain ⟨k, _, hk⟩ := prod_zero_factor hApc hAne f (Finset.range n)
    (fun k _ => (hfd k).analyticOnNhd hAopen) hGA
  have hga : ∀ w ∈ A, g w = a := by
    intro w hw
    have hω0 : ω ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hz : w / ω ^ k ∈ A := by
      have h : ‖w / ω ^ k‖ = ‖w‖ := by rw [norm_div, norm_pow, hωn, one_pow, div_one]
      show r < ‖w / ω ^ k‖ ∧ ‖w / ω ^ k‖ < r'
      rwa [h]
    have h := sub_eq_zero.1 (hk _ hz)
    rwa [div_mul_cancel₀ _ hω0] at h
  have h1 : ((ρ : ℂ)) ∈ A := hρA _ (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  have h2 : (-(ρ : ℂ)) ∈ A := hρA _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  have heq : I.map (pt (ρ : ℂ)) = I.map (pt (-(ρ : ℂ))) :=
    value_inj (hfin _ (hAring h1)) (hfin _ (hAring h2)) ((hga _ h1).trans (hga _ h2).symm)
  have h3 := hext.1.2.2.1.injOn ⟨_, hAring h1, rfl⟩ ⟨_, hAring h2, rfl⟩ heq
  have h4 : (ρ : ℂ) = -(ρ : ℂ) := OnePoint.coe_injective h3
  have h5 := congrArg Complex.re h4
  rw [Complex.neg_re, Complex.ofReal_re] at h5
  linarith

/-! ### The test on the force -/

theorem logPoint_congr {I I' : AnnularCut} (ho : I'.outer = I.outer) (hs : I'.stub = I.stub)
    (hm : I'.modulus = I.modulus) : I'.logPoint = I.logPoint := by
  cases I
  cases I'
  simp only at ho hs hm
  subst ho
  subst hs
  subst hm
  rfl

theorem force_not_lt {I I' : AnnularCut} (n : Numbers I) (n' : Numbers I') (ho : I'.outer = I.outer)
    (hs : I'.stub = I.stub) (hm : I'.modulus = I.modulus) (hd : I'.driver = I.driver)
    (hlt : I.force < I'.force) : False := by
  have hlp := logPoint_congr ho hs hm
  have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := n.2.1
  have hsep' : I'.force - I'.driver ∈ Ioo 0 fullTurn := n'.2.1
  have hret : NoRetrace I.stub := by
    obtain ⟨_, _, _, _, _, _, _, ⟨e, he, hstub, _⟩, _⟩ := n.1
    rw [hstub]
    exact noRetrace_prefix he _
  obtain ⟨_, m₂, _, ⟨c2, a2, _, f2⟩, _⟩ := n.2.2
  obtain ⟨m₁, _, ⟨c1, a1, _, f1⟩, _, _⟩ := n'.2.2
  rw [hd] at c1 a1 f1 hsep'
  have s2 : Icc I.force I'.force ⊆ Icc I.force (I.driver + fullTurn) :=
    Icc_subset_Icc le_rfl (by linarith [hsep'.2])
  have s1 : Icc I.force I'.force ⊆ Icc I.driver I'.force := Icc_subset_Icc (by linarith [hsep.1]) le_rfl
  have r2 : ∀ y ∈ Icc I.force I'.force, I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₂ y) :=
    fun y hy => (f2 y (s2 hy)).2
  have r1 : ∀ y ∈ Icc I.force I'.force, I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₁ y) := by
    intro y hy
    have h := (f1 y (s1 hy)).2
    rwa [hlp, hs] at h
  by_cases hall : ∀ y ∈ Icc I.force I'.force, m₂ y = m₁ y
  · have hmem : I.force ∈ Icc I.force I'.force := left_mem_Icc.2 hlt.le
    refine noArc n hlt fun y hy => ?_
    have h1 : m₂ y = m₂ I.force := by
      refine le_antisymm ?_ (a2 (s2 hmem) (s2 hy) hy.1)
      rw [hall y hy, hall _ hmem]
      exact a1 (s1 hmem) (s1 hy) hy.1
    rw [r2 y hy, r2 _ hmem, h1]
  push Not at hall
  obtain ⟨y0, hy0, hne⟩ := hall
  set d := |m₂ y0 - m₁ y0| / 3 with hdd
  have hd0 : 0 < d := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨ε1, hε1, h1⟩ := Metric.continuousWithinAt_iff.1 ((c2.mono s2) y0 hy0) d hd0
  obtain ⟨ε2, hε2, h2⟩ := Metric.continuousWithinAt_iff.1 ((c1.mono s1) y0 hy0) d hd0
  set ε := min ε1 ε2 with hε
  have hε0 : 0 < ε := lt_min hε1 hε2
  set u := max I.force (y0 - ε / 2) with hu
  set v := min I'.force (y0 + ε / 2) with hv
  have huv : u < v := by
    rw [hu, hv, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hlt, by linarith [hy0.1]⟩, ⟨by linarith [hy0.2], by linarith⟩⟩
  have hJ : Icc u v ⊆ Icc I.force I'.force := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hclose : ∀ y ∈ Icc u v, |m₂ y - m₂ y0| < d ∧ |m₁ y - m₁ y0| < d := by
    intro y hy
    have h3 : dist y y0 < ε := by
      have l1 : y0 - ε / 2 ≤ y := (le_max_right _ _).trans hy.1
      have l2 : y ≤ y0 + ε / 2 := hy.2.trans (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have e1 := h1 (hJ hy) (h3.trans_le (min_le_left _ _))
    have e2 := h2 (hJ hy) (h3.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at e1 e2
    exact ⟨e1, e2⟩
  have hnc : ¬ ∀ y ∈ Icc u v, I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((u : ℂ) * Complex.I) :=
    noArc n huv
  push Not at hnc
  obtain ⟨w, hw, hwne⟩ := hnc
  have huI : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have huw : u ≤ w := hw.1
  have hsub : Icc u w ⊆ Icc u v := Icc_subset_Icc le_rfl hw.2
  have hm2ne : m₂ u ≠ m₂ w := fun h => hwne (by rw [r2 w (hJ hw), r2 u (hJ huI), h])
  have hm1ne : m₁ u ≠ m₁ w := fun h => hwne (by rw [r1 w (hJ hw), r1 u (hJ huI), h])
  have h3d : |m₂ y0 - m₁ y0| = 3 * d := by rw [hdd]; ring
  rcases lt_or_gt_of_ne hne with hcase | hcase
  · -- `m₂ y0 < m₁ y0`: the first bank runs over the second
    rw [abs_of_neg (by linarith)] at h3d
    have hle : m₁ w ≤ m₁ u := a1 (s1 (hJ huI)) (s1 (hJ hw)) huw
    refine hret (m₁ w) (m₁ u) (f1 w (s1 (hJ hw))).1.1 (lt_of_le_of_ne hle hm1ne.symm)
      (f1 u (s1 (hJ huI))).1.2 ?_
    rintro p ⟨t, ht, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc' huw ((c1.mono s1).mono (hsub.trans hJ)) ht
    have hzJ := hsub hz
    refine ⟨m₂ z, ⟨(f2 z (s2 (hJ hzJ))).1.1, ?_⟩, ?_⟩
    · have e1 := (abs_lt.1 (hclose z hzJ).1).2
      have e2 := (abs_lt.1 (hclose w hw).2).1
      linarith
    · rw [← r2 z (hJ hzJ), ← r1 z (hJ hzJ)]
  · rw [abs_of_pos (by linarith)] at h3d
    have hle : m₂ u ≤ m₂ w := a2 (s2 (hJ huI)) (s2 (hJ hw)) huw
    refine hret (m₂ u) (m₂ w) (f2 u (s2 (hJ huI))).1.1 (lt_of_le_of_ne hle hm2ne)
      (f2 w (s2 (hJ hw))).1.2 ?_
    rintro p ⟨t, ht, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc huw ((c2.mono s2).mono (hsub.trans hJ)) ht
    have hzJ := hsub hz
    refine ⟨m₁ z, ⟨(f1 z (s1 (hJ hzJ))).1.1, ?_⟩, ?_⟩
    · have e1 := (abs_lt.1 (hclose z hzJ).2).2
      have e2 := (abs_lt.1 (hclose u huI).1).1
      linarith
    · rw [← r1 z (hJ hzJ), ← r2 z (hJ hzJ)]

theorem forceUnique : ForceUnique := by
  intro I I' n n' d hm hd
  rcases lt_trichotomy I'.force I.force with h | h | h
  · exact (force_not_lt n' n d.1.symm d.2.1.symm hm.symm hd.symm h).elim
  · exact h
  · exact (force_not_lt n n' d.1 d.2.1 hm hd h).elim


end IGBlueprint.E3
end
