import IGBlueprint.Lib.N80_1ZRed
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N10_6Antichain

/-! Taken over from the other group (`80.1/Sep80Ord.lean`, commit 2e96c945), texts and names unchanged. -/


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

/-! # 80.1: the grown cuts of one field are nested, when the lines of that field are -/

namespace IGBlueprint.QSep80
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80
local notation "𝕀" => unitInterval

/-- Joining is monotone in the second path. -/
theorem join_prefix_mono {a X Y : Curve} (h : a.finish = Y.start) (hXY : X.Prefix Y) :
    (a.join X).Prefix (a.join Y) := by
  obtain ⟨v, hv, rfl⟩ := hXY
  have hc := IGBlueprint.Lib.N1_1J.continuous_joinF h
  set F := IGBlueprint.Lib.N1_1J.joinF a Y with hF
  set θ : ℝ := (1 + v) / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith [hv.1]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [hv.2]
  refine (IGBlueprint.Lib.N11_1FinFin.prefix_iff (F := F) hc.continuousOn).2 ⟨θ, ⟨hθ0.le, hθ1⟩, ?_⟩
  set φ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then x else 1 / 2 + v * (x - 1 / 2) with hφ
  have hφc : Continuous φ := by
    refine Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const fun x hx => ?_
    rw [hx]
    ring
  have hφm : Monotone φ := by
    intro x y hxy
    simp only [hφ]
    split_ifs with h1 h2 h2
    · exact hxy
    · have := mul_nonneg hv.1 (sub_nonneg.2 (le_of_lt (not_le.1 h2)))
      linarith
    · exact absurd (hxy.trans h2) h1
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_right hxy (1 / 2)) hv.1
      linarith
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = θ := by
    simp only [hφ]
    rw [if_neg (by norm_num), hθ]
    ring
  have h1 : ∀ u ∈ 𝕀, IGBlueprint.Lib.N1_1J.joinF a (Y.part 0 v) u = ((fun x => F (θ * x)) ∘ fun x => φ x / θ) u := by
    intro u hu
    simp only [Function.comp_apply]
    rw [mul_div_cancel₀ _ hθ0.ne']
    by_cases hu2 : u ≤ 1 / 2
    · have e : φ u = u := if_pos hu2
      rw [e, hF]
      simp only [IGBlueprint.Lib.N1_1J.joinF, if_pos hu2]
    · have e : φ u = 1 / 2 + v * (u - 1 / 2) := if_neg hu2
      have hu' : (2 * u - 1) ∈ 𝕀 := ⟨by linarith [not_le.1 hu2], by linarith [hu.2]⟩
      have hl : IGBlueprint.Lib.N1_1J.joinF a (Y.part 0 v) u = Y.run (v * (2 * u - 1)) := by
        simp only [IGBlueprint.Lib.N1_1J.joinF, if_neg hu2]
        exact IGBlueprint.Lib.N14_1.run_prefix hv hu'
      rw [hl, e, hF]
      rcases hv.1.lt_or_eq with hv0 | hv0
      · have : ¬ 1 / 2 + v * (u - 1 / 2) ≤ 1 / 2 := by
          have := mul_pos hv0 (sub_pos.2 (not_le.1 hu2))
          linarith
        simp only [IGBlueprint.Lib.N1_1J.joinF, if_neg this]
        congr 1
        ring
      · rw [← hv0]
        simp only [zero_mul, add_zero, IGBlueprint.Lib.N1_1J.joinF, le_refl, if_true]
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
        exact h.symm
  rw [IGBlueprint.Lib.N1_1J.join_eq]
  unfold IGBlueprint.Lib.N11_1FinFin.upTo
  rw [IGBlueprint.Lib.N5_2.ofFun_congr h1]
  refine IGBlueprint.Lib.N5_2.ofFun_comp ?_ (fun u hu => ?_) (hφc.div_const θ).continuousOn
    (fun x _ y _ hxy => div_le_div_of_nonneg_right (hφm hxy) hθ0.le) (by simp [hφ0]) (by rw [hφ1, div_self hθ0.ne'])
  · exact (hc.comp (continuous_const.mul continuous_id)).continuousOn
  · have h0 := hφm hu.1
    have h1' := hφm hu.2
    rw [hφ0] at h0
    rw [hφ1] at h1'
    exact ⟨div_nonneg h0 hθ0.le, (div_le_one hθ0).2 h1'⟩

theorem ring_le {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : IGBlueprint.Lib.RingGrowth.RingMap A a f)
    (hg : IGBlueprint.Lib.RingGrowth.RingMap B b g) (hAB : A ⊆ B) (hBsub : B ⊆ Metric.ball 0 1) : b ≤ a := by
  set U := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-a)) 1 with hU
  set V := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : Metric.ball (0 : ℂ) 1 \ B ⊆ Metric.ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ Metric.ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (IGBlueprint.Lib.RingGrowth.differentiableOn_inv (IGBlueprint.Lib.RingGrowth.isOpen_ann _ _) hf.diff
      hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  have hle := (IGBlueprint.Lib.RingGrowth.goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a))
    hdiff hmaps hout).1
  have := Real.exp_le_exp.1 hle
  linarith

/-- Two cuts of one outer picture with the same stub have the same capacity time and modulus. -/
theorem same_stub (M : OuterObservation) (J J' : AnnularCut) (hJ : J.marked) (hJ' : J'.marked) (hJo : J.outer = M)
    (hJ'o : J'.outer = M) (hs : J.stub = J'.stub) : J.time = J'.time ∧ J.modulus = J'.modulus := by
  obtain ⟨e, hg, hJs⟩ := IGBlueprint.QClock.cut_ray J hJ
  obtain ⟨e', hg', hJ's⟩ := IGBlueprint.QClock.cut_ray J' hJ'
  have hV : IGBlueprint.QClock.V e J.time = IGBlueprint.QClock.V e' J'.time := by
    have h : e.trace J.time = e'.trace J'.time := by
      have h := congrArg Curve.trace (hJs.symm.trans (hs.trans hJ's))
      rw [IGBlueprint.QClock.prefix_trace hg, IGBlueprint.QClock.prefix_trace hg'] at h
      exact (image_injective.2 (fun _ _ h => OnePoint.coe_injective h)) h
    unfold IGBlueprint.QClock.V
    rw [h]
  have ht := IGBlueprint.QClock.time_of_V hg hg' hV
  refine ⟨ht, ?_⟩
  obtain ⟨K, F, hF, -, hK1, hKm, -⟩ := IGBlueprint.QClock.cut_data M J hJ hJo hg hJs
  obtain ⟨K', F', hF', -, hK'1, hK'm, -⟩ := IGBlueprint.QClock.cut_data M J' hJ' hJ'o hg (hs.symm.trans hJs)
  have e1 : K = K' := by
    ext x
    exact ⟨fun hx => (hK'm x (hK1 hx)).2 ((hKm x (hK1 hx)).1 hx),
      fun hx => (hKm x (hK'1 hx)).2 ((hK'm x (hK'1 hx)).1 hx)⟩
  subst e1
  exact le_antisymm (ring_le hF' hF Subset.rfl hK1) (ring_le hF hF' Subset.rfl hK1)

/-- The logarithmic picture of a cut is continuous on a line of the cut. -/
theorem continuousOn_logValue (I : AnnularCut) (hI : I.marked) (C : Curve) (hC : C.trace ⊆ I.strip ∪ I.base) :
    ContinuousOn (fun x => I.logPoint (value x)) C.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmap : ContinuousOn I.map (closure (pt '' AnnularCut.ring I.modulus)) := hI.2.2.2.2.1.2
  have hz : ∀ x ∈ C.trace, ∃ z : ℂ, pt z = x ∧ 0 ≤ z.re ∧ z.re < I.modulus := by
    intro x hx
    rcases hC hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, rfl, (show z.re ∈ Ioo 0 I.modulus from hz).1.le, (show z.re ∈ Ioo 0 I.modulus from hz).2⟩
    · have h0 : z.re = 0 := hz
      exact ⟨z, rfl, h0.ge, h0 ▸ hm⟩
  have hv : ContinuousOn value C.trace := by
    intro x hx
    obtain ⟨z, rfl, -⟩ := hz x hx
    exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
  have hpt : Continuous pt := OnePoint.continuous_coe
  unfold AnnularCut.logPoint
  refine hmap.comp (hpt.comp_continuousOn ((Complex.continuous_exp.comp (continuous_id.sub continuous_const)).comp_continuousOn hv))
    fun x hx => ?_
  obtain ⟨z, rfl, h0, h1⟩ := hz x hx
  show pt (Complex.exp (z - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus)
  have ht : Tendsto (fun ε : ℝ => pt (Complex.exp (z - (I.modulus : ℂ) + (ε : ℂ)))) (𝓝[>] 0)
      (𝓝 (pt (Complex.exp (z - (I.modulus : ℂ))))) := by
    have h : Continuous (fun ε : ℝ => pt (Complex.exp (z - (I.modulus : ℂ) + (ε : ℂ)))) := by
      exact hpt.comp (Complex.continuous_exp.comp (continuous_const.add Complex.continuous_ofReal))
    have := h.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with ε hε
  refine mem_image_of_mem pt ⟨?_, ?_⟩
  · rw [Complex.norm_exp]
    apply Real.exp_lt_exp.2
    simp
    linarith [hε.1]
  · rw [Complex.norm_exp]
    refine Real.exp_lt_one_iff.2 ?_
    simp
    linarith [hε.2]

/-- The grown stubs of two initial parts of one line are comparable. -/
theorem stub_prefix (p : PairParameters) (I : AnnularCut) (hI : I.marked) (h : Fld I.window) (C X Y : Curve)
    (hC : I.lineBefore p h false C) (hX : X.Prefix C) (hY : Y.Prefix C) :
    (I.stub.join (X.map (I.logPoint ∘ value))).Prefix (I.stub.join (Y.map (I.logPoint ∘ value))) ∨
      (I.stub.join (Y.map (I.logPoint ∘ value))).Prefix (I.stub.join (X.map (I.logPoint ∘ value))) := by
  have hf : ContinuousOn (I.logPoint ∘ value) C.trace := continuousOn_logValue I hI C hC.2.2.2.1
  have key : ∀ X Y : Curve, Y.Prefix C → X.Prefix Y →
      (I.stub.join (X.map (I.logPoint ∘ value))).Prefix (I.stub.join (Y.map (I.logPoint ∘ value))) := by
    intro X Y hY hXY
    obtain ⟨w, hw, hYC⟩ := hY
    obtain ⟨v, hv, hXv⟩ := hXY
    have hrun : ∀ u ∈ 𝕀, Y.run u = C.run (w * u) := fun u hu => by
      rw [← hYC]; exact IGBlueprint.Lib.N14_1.run_prefix hw hu
    have hsub : Y.trace ⊆ C.trace := by
      rintro x ⟨u, hu, rfl⟩
      rw [hrun u hu]
      exact ⟨w * u, unitInterval.mul_mem hw hu, rfl⟩
    have hcont : ContinuousOn Y.run 𝕀 := (IGBlueprint.Lib.N17_2Window.continuous_run Y).continuousOn
    have hK : IsCompact Y.trace := isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run Y)
    set G : ℝ → Sph := (I.logPoint ∘ value) ∘ Y.run with hG
    have hGc : ContinuousOn G 𝕀 := (hf.mono hsub).comp hcont fun u hu => mem_image_of_mem _ hu
    have hXG : (X.map (I.logPoint ∘ value)).Prefix (Y.map (I.logPoint ∘ value)) := by
      refine (IGBlueprint.Lib.N11_1FinFin.prefix_iff (F := G) hGc).2 ⟨v, hv, ?_⟩
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
      show (I.logPoint ∘ value) (X.run u) = G (v * u)
      rw [← hXv, IGBlueprint.Lib.N14_1.run_prefix hv hu]
      rfl
    have hstart : (Y.map (I.logPoint ∘ value)).start = I.stub.finish := by
      rw [IGBlueprint.Lib.N27_4.start_map_eq hK Subset.rfl (hf.mono hsub)]
      have h0 : Y.start = C.start := by
        show Y.run 0 = C.run 0
        rw [hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero]
      rw [h0, hC.2.1]
      exact hI.2.2.2.2.2.1
    exact join_prefix_mono hstart.symm hXG
  rcases IGBlueprint.Lib.N10_6.prefix_comparable hX hY with h' | h'
  · exact Or.inl (key X Y hY h')
  · exact Or.inr (key Y X hX h')

/-- `Ordered` from the nesting of the lines of one field. -/
theorem ordered_of_nested (p : PairParameters) (M : OuterObservation) (I : AnnularCut) (hI : I.marked)
    (hM : I.outer = M)
    (nest : ∀ᵐ h ∂I.gaussian p, ∀ A B, I.lineBefore p h false A → I.lineBefore p h false B →
      A.Prefix B ∨ B.Prefix A) : Ordered p I := by
  intro s _ s' _
  filter_upwards [nest] with h hn J J' hJg hJ'g
  obtain ⟨A, hA, ho, hm, hmod, -, -, T, hT, hstub, -⟩ := hJg
  obtain ⟨B, hB, ho', hm', hmod', -, -, T', hT', hstub', -⟩ := hJ'g
  have hTI : T ∈ 𝕀 := Ioo_subset_Icc_self hT
  have hTI' : T' ∈ 𝕀 := Ioo_subset_Icc_self hT'
  have hcomp : J.stub.Prefix J'.stub ∨ J'.stub.Prefix J.stub := by
    rw [hstub, hstub']
    rcases hn A B hA hB with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · refine stub_prefix p I hI h B _ _ hB ⟨t * T, unitInterval.mul_mem ht hTI, ?_⟩ ⟨T', hTI', rfl⟩
      rw [← e, IGBlueprint.Lib.N1_1.part_part B ht hTI]
    · refine stub_prefix p I hI h A _ _ hA ⟨T, hTI, rfl⟩ ⟨t * T', unitInterval.mul_mem ht hTI', ?_⟩
      rw [← e, IGBlueprint.Lib.N1_1.part_part A ht hTI']
  have hJo : J.outer = M := ho.trans hM
  have hJ'o : J'.outer = M := ho'.trans hM
  have same : J.stub = J'.stub → J.time = J'.time ∧ s = s' := fun e => by
    have h := same_stub M J J' hm hm' hJo hJ'o e
    exact ⟨h.1, by rw [← hmod, ← hmod']; exact h.2⟩
  have strict : J.stub ≠ J'.stub →
      (J.stub.StrictPrefix J'.stub ∧ s' < s) ∨ (J'.stub.StrictPrefix J.stub ∧ s < s') := by
    intro hne
    rcases hcomp with hc | hc
    · have h := IGBlueprint.QClock.mono M J J' hm hm' hJo hJ'o ⟨hc, hne⟩
      rw [hmod, hmod'] at h
      exact Or.inl ⟨⟨hc, hne⟩, h⟩
    · have h := IGBlueprint.QClock.mono M J' J hm' hm hJ'o hJo ⟨hc, hne.symm⟩
      rw [hmod, hmod'] at h
      exact Or.inr ⟨⟨hc, hne.symm⟩, h⟩
  refine ⟨fun hlt => ?_, fun he => ?_⟩
  · have hne : J.stub ≠ J'.stub := fun e => hlt.ne' (same e).2
    rcases strict hne with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 hlt.le)
  · by_cases e : J.stub = J'.stub
    · exact (same e).1
    · rcases strict e with h | h
      · exact absurd h.2 (by rw [he]; exact lt_irrefl _)
      · exact absurd h.2 (by rw [he]; exact lt_irrefl _)

end IGBlueprint.QSep80
