import IGBlueprint.Lib.N77_2FinCrv
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N42_2FinSeg
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N8_2ArcFuture
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Stop
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N4_3Rep

/-! The stub of the grown cut: a stub that is an initial part of the first path, continued along a further
initial part of the same path and again the initial part of a generated ray, is the initial part of the ray of
the path at the capacity of that ray. -/

set_option autoImplicit false

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1StubPrefix

open IGBlueprint

theorem time_of_trace {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {s s' : ℝ}
    (h : (e.prefixTo s).trace = (e'.prefixTo s').trace) : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← N26_1.prefixTo_finiteTrace_eq (hg s), ← N26_1.prefixTo_finiteTrace_eq (hg' s')]
    unfold Curve.finiteTrace
    rw [h]
  exact N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

theorem pole_notMem_prefix {e : PlaneRay} (hg : e.generated) (s : ℝ) : pole ∉ (e.prefixTo s).trace := by
  rw [N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg s), N15_3G1Cut.trace_ofRaw]
  rintro ⟨u, hu⟩
  exact OnePoint.coe_ne_infty _ hu

theorem trace_part_image (F : Curve) (a b : ℝ) :
    (F.part a b).trace = (fun s => F.run (a + (b - a) * s)) '' unitInterval :=
  N5_2.trace_ofFun ((N17_2Window.continuous_run F).comp (by fun_prop)).continuousOn

/-- A part of a part that starts at the same time is a part that starts at the same time. -/
theorem part_prefix_part (F : Curve) (c d : ℝ) {u : ℝ} (hu : u ∈ unitInterval) :
    ∃ d' ∈ uIcc c d, (F.part c d).part 0 u = F.part c d' := by
  set G : ℝ → Sph := fun s => F.run (c + (d - c) * s) with hG
  have hGc : Continuous G := (N17_2Window.continuous_run F).comp (by fun_prop)
  have hpart : F.part c d = Curve.ofFun G := rfl
  have hG0 : G 0 = F.run c := by simp [hG]
  by_cases hconst : ∀ s ∈ unitInterval, G s = G 0
  · refine ⟨c, left_mem_uIcc, ?_⟩
    have h1 : F.part c d = Curve.ofFun fun _ => G 0 := by
      rw [hpart]; exact N1_2.ofFun_congr fun s hs => hconst s hs
    have h2 : F.part c c = Curve.ofFun fun _ => G 0 := by
      refine N1_2.ofFun_congr fun s _ => ?_
      rw [hG0, sub_self, zero_mul, add_zero]
    rw [h1, h2]
    refine N1_2.ofFun_congr fun s hs => ?_
    have hm : 0 + (u - 0) * s ∈ unitInterval := by
      rw [zero_add, sub_zero]; exact unitInterval.mul_mem hu hs
    exact N5_2Fin.run_const (q := G 0) (F := fun _ => G 0) (fun _ => rfl) _ hm
  · push Not at hconst
    obtain ⟨s0, hs0, hne⟩ := hconst
    set p : RawCurve := ⟨fun t : unitInterval => G t, hGc.comp continuous_subtype_val⟩ with hp
    have hraw : Curve.ofFun G = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p (a := ⟨s0, hs0⟩) (b := 0) hne
    obtain ⟨β, hβ, hβu⟩ : u ∈ StrongMarkov.phr p '' Icc (0 : ℝ) 1 := by
      refine intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr p).continuousOn ?_
      rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
      exact hu
    have key := StrongMarkov.part_ofRaw hL (α := 0) (β := β) (by simp) hβ hβ.1
    rw [StrongMarkov.phr_zero hL, hβu] at key
    refine ⟨c + (d - c) * β, ?_, ?_⟩
    · rw [mem_uIcc]
      rcases le_total c d with h | h
      · left; constructor <;> nlinarith [hβ.1, hβ.2]
      · right; constructor <;> nlinarith [hβ.1, hβ.2]
    · rw [hpart, hraw, key]
      refine N1_2.ofFun_congr fun s hs => ?_
      have hm : β * s ∈ unitInterval := unitInterval.mul_mem hβ hs
      have e1 : (0 : ℝ) + (β - 0) * s = β * s := by ring
      rw [e1, projIcc_of_mem zero_le_one hm]
      show G (β * s) = F.run (c + (c + (d - c) * β - c) * s)
      simp only [hG]
      congr 1
      ring

theorem part_part_initial (c : Curve) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (c.part 0 σ).part a b = c.part (σ * a) (σ * b) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : a + (b - a) * s ∈ unitInterval := by
    constructor
    · nlinarith [mul_nonneg hs.1 hb.1, mul_nonneg (sub_nonneg.2 hs.2) ha.1]
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 hs.1, mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hs.2)]
  have h2 := congrArg Curve.finish (N1_1.part_part c hσ h1)
  rw [N1_1J.part_finish, N1_1J.part_finish] at h2
  rw [h2]
  congr 1; ring

/-- A path whose ray has strictly increasing capacity times that tend to the end goes to infinity. -/
theorem cobounded_of_clock {e : PlaneRay} {F : Curve} (hg : e.generated)
    (hmono : StrictMono (e.capTime F)) (htop : Tendsto (e.capTime F) atTop (𝓝 1)) :
    Tendsto e.η atTop (Bornology.cobounded ℂ) := by
  have hη : Continuous e.η := continuous_iff_continuousAt.2 fun x =>
    (hg (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
  have hbot : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hnn : ∀ s, 0 ≤ e.capTime F s := fun s => Real.sInf_nonneg fun t ht => ht.1.1
  have hfin : ∀ s, (e.prefixTo s).finish = pt (e.η s) := by
    intro s
    have h1 : Tendsto (fun t => e.η (s + Real.log t)) (𝓝[>] 0) (𝓝 0) :=
      hbot.comp (tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero)
    have hc : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) unitInterval := by
      intro t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        have : Tendsto (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) (𝓝[≥] 0) (𝓝 (pt 0)) := by
          rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
          refine ⟨?_, ?_⟩
          · rw [tendsto_pure_left]
            intro U hU
            simpa using mem_of_mem_nhds hU
          · refine (OnePoint.continuous_coe.continuousAt.tendsto.comp h1).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            simp only [not_le.2 (mem_Ioi.1 hx), if_false, Function.comp_apply]
            rfl
        refine ContinuousWithinAt.mono ?_ (fun x hx => mem_Ici.2 hx.1)
        unfold ContinuousWithinAt
        simpa using this
      · refine ContinuousAt.continuousWithinAt ?_
        have h2 : ContinuousAt (fun x => pt (e.η (s + Real.log x))) t :=
          OnePoint.continuous_coe.continuousAt.comp
            (hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h0.ne')))
        refine h2.congr ?_
        filter_upwards [Ioi_mem_nhds h0] with x hx
        rw [if_neg (not_le.2 (mem_Ioi.1 hx))]
    have h3 := N5_2.trace_ofFun hc
    set p : RawCurve := ⟨fun t : unitInterval => if (t : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log t)),
      hc.comp_continuous continuous_subtype_val fun t => t.2⟩ with hp
    have hraw : e.prefixTo s = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have hq : p (1 : unitInterval) = pt (e.η s) := by
      show (if ((1 : unitInterval) : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log ((1 : unitInterval) : ℝ)))) = _
      simp [not_le.2 (zero_lt_one : (0 : ℝ) < 1)]
    rw [hraw, ← hq]
    exact N4_3Rep.finish_ofRaw p
  have hrun : ∀ s, F.run (e.capTime F s) = pt (e.η s) := by
    intro s
    have hpos : 0 < e.capTime F s := (hnn (s - 1)).trans_lt (hmono (by linarith))
    set T := {t ∈ unitInterval | F.part 0 t = e.prefixTo s} with hT
    have hne : T.Nonempty := by
      by_contra h
      have : e.capTime F s = 0 := by
        unfold PlaneRay.capTime
        rw [← hT, not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]
      exact hpos.ne' this
    have hsub : T ⊆ {t | F.run t = pt (e.η s)} := by
      intro t ht
      show F.run t = _
      rw [← N1_1J.part_finish F 0 t, ht.2, hfin]
    have hcl : IsClosed {t | F.run t = pt (e.η s)} :=
      isClosed_eq (N17_2Window.continuous_run F) continuous_const
    exact hcl.closure_subset_iff.2 hsub (csInf_mem_closure hne ⟨0, fun t ht => ht.1.1⟩)
  have hlim : Tendsto (fun s => pt (e.η s)) atTop (𝓝 (F.run 1)) :=
    (((N17_2Window.continuous_run F).tendsto 1).comp htop).congr hrun
  have hpole : F.run 1 = pole := by
    by_contra hne
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz' : Tendsto e.η atTop (𝓝 z) := by
      rw [OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
      rw [← hz] at hlim
      exact hlim
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hz'.norm.eventually_lt_const (lt_add_one ‖z‖))
    obtain ⟨b, hb⟩ := eventually_atBot.1 (hbot.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 by simp))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := b) (b := a)).exists_bound_of_continuousOn hη.continuousOn
    set R := max (max M (‖z‖ + 1)) 1 with hR
    have hbound : ∀ s, ‖e.η s‖ ≤ R := by
      intro s
      rcases le_total a s with h | h
      · exact (ha s h).le.trans ((le_max_right _ _).trans (le_max_left _ _))
      rcases le_total s b with h' | h'
      · exact (hb s h').le.trans (le_max_right _ _)
      · exact (hM s ⟨h', h⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hR0 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    have hK : e.trace (Real.log R + 1) ⊆ closedBall (0 : ℂ) R := by
      refine insert_subset (by simpa using hR0.le) ?_
      rintro _ ⟨t, -, rfl⟩
      simpa using hbound t
    have := N22_1.capacity_le_log_radius hR0 hK
      ((hg (Real.log R + 1)).2.2.2 _ le_rfl).2.1.1
    linarith
  rw [hpole] at hlim
  rw [Metric.cobounded_eq_cocompact]
  intro U hU
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 hU
  have hnb : (((↑) : ℂ → Sph) '' K)ᶜ ∈ 𝓝 pole :=
    (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds (by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty _ hw)
  show ∀ᶠ s in atTop, e.η s ∈ U
  filter_upwards [hlim.eventually_mem hnb] with s hs
  exact hKU fun h => hs ⟨_, h, rfl⟩

/-- **The stub of the grown cut.** -/
theorem stub_prefix {F A : Curve} {e e' : PlaneRay} {g : Sph → Sph} {t0 t1 d T : ℝ}
    (hpath : e.path = F) (hg : e.generated) (hmono : StrictMono (e.capTime F))
    (htop : Tendsto (e.capTime F) atTop (𝓝 1))
    (hsingle : F.times (pt (e.η t0)) = {e.capTime F t0})
    (hg' : e'.generated) (hgc : ContinuousOn g A.trace)
    (hcut : A.map g = F.part (F.firstTime {(e.prefixTo t0).finish}) d) (hd : d ∈ Icc (0 : ℝ) 1)
    (hT : T ∈ Icc (0 : ℝ) 1) (ht : t0 < t1)
    (heq : (e.prefixTo t0).join ((A.part 0 T).map g) = e'.prefixTo t1) :
    e'.prefixTo t1 = e.prefixTo t1 := by
  have hcob := cobounded_of_clock hg hmono htop
  subst hpath
  obtain ⟨κ, h⟩ := N77_2Fin.exists_kap hg hcob
  have hκ : ∀ s, e.capTime e.path s = κ s := fun s => h.capTime_eq s
  set c := κ t0 with hc
  have hcI := h.mem t0
  have hstub : e.prefixTo t0 = e.path.part 0 c := (h.part_eq t0).symm
  have hfin : (e.prefixTo t0).finish = pt (e.η t0) := by
    rw [hstub, N1_1J.part_finish, hc, h.run]
  have hfirst : e.path.firstTime {(e.prefixTo t0).finish} = c := by
    have hs : {t ∈ unitInterval | e.path.run t ∈ ({(e.prefixTo t0).finish} : Set Sph)} = {c} := by
      rw [hc, ← hκ t0, ← hsingle, hfin]
      rfl
    unfold Curve.firstTime
    rw [hs, csInf_pair]
    exact min_eq_right hcI.2.le
  rw [hfirst] at hcut
  obtain ⟨u, hu, hue⟩ : ((A.part 0 T).map g).Prefix (A.map g) := N42_2.map_prefix hgc ⟨T, hT, rfl⟩
  obtain ⟨d', hd', hpp⟩ := part_prefix_part e.path c d hu
  rw [hcut, hpp] at hue
  rw [← hue, hstub] at heq
  have hd'I : d' ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨hcI.1.le, hcI.2.le⟩ hd hd'
  have hab : (e.path.part 0 c).finish = (e.path.part c d').start := by
    rw [N1_1J.part_finish, N1_1J.part_start]
  have hext : ¬ (e.path.part c d').trace ⊆ (e.path.part 0 c).trace := by
    intro hsub
    refine ht.ne (time_of_trace hg hg' ?_)
    rw [← heq, N7_3Fin.trace_join hab, union_eq_self_of_subset_right hsub, hstub]
  have h0c : ∀ x ∈ Icc (0 : ℝ) c, e.path.run x ∈ (e.path.part 0 c).trace := by
    intro x hx
    rw [trace_part_image]
    refine ⟨x / c, ⟨div_nonneg hx.1 hcI.1.le, (div_le_one hcI.1).2 hx.2⟩, ?_⟩
    show e.path.run (0 + (c - 0) * (x / c)) = _
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hcI.1.ne']
  have hcd : c < d' := by
    by_contra hle
    refine hext ?_
    rw [trace_part_image e.path c d']
    rintro _ ⟨s, hs, rfl⟩
    refine h0c _ ⟨?_, ?_⟩
    · nlinarith [hs.1, hs.2, hd'I.1, hcI.1, not_lt.1 hle]
    · nlinarith [hs.1, hs.2, not_lt.1 hle]
  have hnc : ∃ y ∈ unitInterval, (e.path.part c d').run y ≠ (e.path.part c d').start := by
    by_contra! hall
    refine hext ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hall y hy, N1_1J.part_start]
    exact h0c c ⟨hcI.1.le, le_rfl⟩
  have hd0 : 0 < d' := hcI.1.trans hcd
  set C := e.path.part 0 d' with hC
  set τ := c / d' with hτ
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hcI.1 hd0, (div_lt_one hd0).2 hcd⟩
  have hmul : d' * τ = c := mul_div_cancel₀ _ hd0.ne'
  have p1 : C.part 0 τ = e.path.part 0 c := by
    rw [hC, N1_1.part_part e.path hd'I ⟨hτI.1.le, hτI.2.le⟩, hmul]
  have p2 : C.part τ 1 = e.path.part c d' := by
    rw [hC, part_part_initial e.path hd'I ⟨hτI.1.le, hτI.2.le⟩ (by simp), hmul, mul_one]
  have hL : 0 < N1_1.Lc C := by
    rw [hC, N1_1.Lc_part _ hd'I]
    exact mul_pos hd0 h.Lc_pos
  have hjoin := N8_2Arc.join_part_of_ne C hτI hL (by rw [p2]; exact hnc)
  rw [p1, p2] at hjoin
  rw [hjoin] at heq
  have hd1 : d' < 1 := by
    refine lt_of_le_of_ne hd'I.2 fun h1 => ?_
    refine pole_notMem_prefix hg' t1 ?_
    rw [← heq, hC, h1, N1_1.part_zero_one]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.run1⟩
  obtain ⟨s, hs⟩ := h.onto d' ⟨hd0, hd1⟩
  have hse : C = e.prefixTo s := by rw [hC, ← hs, h.part_eq]
  rw [hse] at heq
  have : s = t1 := time_of_trace hg hg' (by rw [heq])
  rw [← heq, this]

end IGBlueprint.Lib.N79_1StubPrefix
