import IGBlueprint.Lib.N28_4FinProp

/-!
# Node 29.12: following a maximal path

`follow`: a path `y` without limit follows a second path `x` on the whole of `[s,B]`, if it does so
right after `s` and if no common incoming arc splits. (Version of `N28_4Fin.mat_of_co` for paths
which are not transient.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {x y : ℝ → ℂ} {s t u U B : ℝ} {σ τ : ℝ → ℝ}

theorem fol_eqOn (hy : ∀ b ≥ σ s, LocArc y b) (h : Fol x y s u σ) (h' : Fol x y s u τ)
    (h0 : σ s = τ s) : EqOn σ τ (Icc s u) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc s u) := by
    have := (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Pi.sub_apply, sub_eq_zero]
    tauto
  refine fun r hr => (hcl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) hr
  rintro r ⟨hr, hsr⟩
  have hr' : r ∈ Icc s u := ⟨hsr.1, hsr.2.le⟩
  obtain ⟨N, hN, hi⟩ := inj_nhds (hy (σ r) (h.maps hr').1)
  have hle : 𝓝[>] r ≤ 𝓝[Icc s u] r := by
    have : Ioc r u ∈ 𝓝[>] r := Ioc_mem_nhdsGT hsr.2
    rw [← nhdsWithin_Ioc_eq_nhdsGT hsr.2]
    exact nhdsWithin_mono _ fun q hq => ⟨hsr.1.trans hq.1.le, hq.2⟩
  have e1 := ((h.cont r hr').mono_left hle).eventually_mem hN
  have hr2 : σ r = τ r := hr
  have e2 := ((h'.cont r hr').mono_left hle).eventually_mem (show N ∈ 𝓝 (τ r) from hr2 ▸ hN)
  filter_upwards [e1, e2, Ioc_mem_nhdsGT hsr.2] with q q1 q2 q3
  have hq : q ∈ Icc s u := ⟨hsr.1.trans q3.1.le, q3.2⟩
  exact hi q1 q2 ((h.pos q hq).trans (h'.pos q hq).symm)

/-- The limit of matched arcs. -/
theorem fol_lim (hx : ContinuousOn x (Icc s U)) (hy : Continuous y)
    (nl : ¬Tendsto y atTop (𝓝 (x U))) (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol x y s q σ) : ∃ T, Fol x y s U (Function.update σ U T) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hxU : Tendsto x (𝓝[<] U) (𝓝 (x U)) := by
    have h1 := hx U ⟨hsU.le, le_rfl⟩
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ico_eq_nhdsLT hsU]
    exact nhdsWithin_mono _ Ico_subset_Icc_self
  have hbd : BddAbove (σ '' Ico s U) := by
    by_contra hcon
    refine nl (tendsto_def.2 fun N hN => ?_)
    have h1 : ∀ᶠ q in 𝓝[<] U, x q ∈ N := hxU hN
    obtain ⟨l, hl, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    set q₀ := (max s l + U) / 2
    have hm : max s l < U := max_lt hsU hl
    have hq₀ : q₀ ∈ Ico s U := ⟨by have := le_max_left s l; simp only [q₀]; linarith, by
      simp only [q₀]; linarith⟩
    have hq₁ : l < q₀ := by have := le_max_right s l; simp only [q₀]; linarith
    filter_upwards [eventually_ge_atTop (σ q₀)] with r hr
    obtain ⟨_, ⟨q₁, hq₁', rfl⟩, hr1⟩ := not_bddAbove_iff.1 hcon r
    have hle : q₀ ≤ q₁ := by
      by_contra hlt
      exact absurd (hmono hq₁' hq₀ (not_le.1 hlt)) (not_lt.2 (hr.trans hr1.le))
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hle
      ((h q₁ hq₁').cont.mono (Icc_subset_Icc hq₀.1 le_rfl)) ⟨hr, hr1.le⟩
    show y (σ q) ∈ N
    rw [hpos q ⟨hq₀.1.trans hq.1, hq.2.trans_lt hq₁'.2⟩]
    exact h2 ⟨hq₁.trans_le hq.1, hq.2.trans_lt hq₁'.2⟩
  set T := sSup (σ '' Ico s U)
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    have hne : (σ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨r, hqr, hrU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hrU⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hrU⟩, rfl⟩)
  have hyT : y T = x U := by
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := (hy.tendsto T).comp hT
    refine tendsto_nhds_unique h1 (hxU.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q ∈ Ico s U, Function.update σ U T q = σ q := fun q hq =>
    Function.update_of_ne hq.2.ne _ _
  refine ⟨T, ?_, ?_, ?_⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt σ (Icc s U) q := by
        obtain ⟨r, hqr, hrU⟩ := exists_between hlt'
        refine ((h r ⟨hq.1.trans hqr.le, hrU⟩).cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)]
          with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update σ q T) (Iio q) q := by
        rw [continuousWithinAt_update_same]
        exact hT.mono_left (nhdsWithin_mono _ sdiff_subset)
      have h2 : ContinuousWithinAt (Function.update σ q T) (Iic q) q :=
        continuousWithinAt_Iio_iff_Iic.1 h1
      exact h2.mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hmono hpU ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hpos q ⟨hq.1, hlt'⟩
    · rw [Function.update_self]; exact hyT

/-- **A path without limit follows `x`.** -/
theorem follow (hx : ContinuousOn x (Icc s B)) (hy : Continuous y) (hya : ∀ b ≥ t, LocArc y b)
    (nl : ∀ r ∈ Icc s B, ¬Tendsto y atTop (𝓝 (x r)))
    (hr : ∀ a ∈ Ioo s B, ∀ b > t, x a = y b → Co (neg x) (neg y) (-a) (-b) → Co x y a b)
    (h : Co x y s t) : ∃ σ, σ s = t ∧ Fol x y s B σ := by
  classical
  by_contra hcon
  push Not at hcon
  have hB := hcon
  obtain ⟨u₀, hu₀, σ₀, hσ₀, hf₀⟩ := h
  let S := {u | s < u ∧ ∃ σ, σ s = t ∧ Fol x y s u σ}
  have hSB : ∀ u ∈ S, u < B := by
    rintro u ⟨hsu, σ, h0, hf⟩
    by_contra hlt
    exact hB σ h0 (hf.mono' le_rfl (not_lt.1 hlt))
  have hS0 : u₀ ∈ S := ⟨hu₀, σ₀, hσ₀, hf₀⟩
  have hbd : BddAbove S := ⟨B, fun u hu => (hSB u hu).le⟩
  set U := sSup S
  have hUB : U ≤ B := csSup_le ⟨_, hS0⟩ fun u hu => (hSB u hu).le
  have hUs : s < U := lt_of_lt_of_le hu₀ (le_csSup hbd hS0)
  have hex : ∀ q ∈ Ico s U, ∃ u ∈ S, q < u := fun q hq => exists_lt_of_lt_csSup ⟨_, hS0⟩ hq.2
  have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = t ∧ Fol x y s q σ := fun q => by
    by_cases hq : q ∈ Ico s U
    · obtain ⟨u, ⟨-, σ, h0, hf⟩, hqu⟩ := hex q hq
      exact ⟨σ, fun _ => ⟨h0, hf.mono' le_rfl hqu.le⟩⟩
    · exact ⟨id, fun h => absurd h hq⟩
  choose G hG using hsig
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
    have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
    exact fol_eqOn (fun b hb => hya b ((hG p hp').1 ▸ hb)) (hG p hp').2
      ((hG q hq).2.mono' le_rfl hp.2) ((hG p hp').1.trans (hG q hq).1.symm) ⟨hp.1, le_rfl⟩
  have hRF : ∀ q ∈ Ico s U, Fol x y s q R := fun q hq =>
    ⟨(hG q hq).2.cont.congr (hR q hq), (hG q hq).2.mono.congr (hR q hq).symm, fun r hr => by
      rw [hR q hq hr]; exact (hG q hq).2.pos r hr⟩
  obtain ⟨T, hT⟩ := fol_lim (hx.mono (Icc_subset_Icc le_rfl hUB)) hy (nl U ⟨hUs.le, hUB⟩) hUs hRF
  set ρ := Function.update R U T with hρ
  have hρU : ρ U = T := Function.update_self _ _ _
  have hρs : ρ s = t := by
    rw [hρ, Function.update_of_ne hUs.ne]
    exact (hG s ⟨le_rfl, hUs⟩).1
  rcases hUB.lt_or_eq with hlt | heq
  · have hpos : x U = y T := by rw [← hρU]; exact (hT.pos U ⟨hUs.le, le_rfl⟩).symm
    have htT : t < T := by
      rw [← hρs, ← hρU]; exact hT.mono ⟨le_rfl, hUs.le⟩ ⟨hUs.le, le_rfl⟩ hUs
    have hin : Co (neg x) (neg y) (-U) (-T) :=
      ⟨-s, by simpa using hUs, _, by simp [hρU], fol_neg hT⟩
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := hr U ⟨hUs, hlt⟩ T htT hpos hin
    have hg := Fol.glue hT hfτ hUs.le (le_of_lt hu₁) (hρU.trans hτ.symm)
    have : u₁ ∈ S := ⟨hUs.trans hu₁, _, by rw [ite_eq_left hUs.le]; exact hρs, hg⟩
    exact absurd (le_csSup hbd this) (not_le.2 hu₁)
  · exact hB ρ hρs (heq ▸ hT)

/-! ### Logarithms -/

/-- A matched outgoing arc lifts to the logarithms. -/
theorem Co.log (hx : ContinuousAt x s) (hy : ContinuousAt y t) (h0 : x s = y t)
    (h : Co (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) s t) : Co x y s t := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨N, hN, hi⟩ : ∃ N ∈ 𝓝 (x s), InjOn Complex.exp N := by
    have h1 := (Complex.hasStrictDerivAt_exp (x s)).hasStrictFDerivAt_equiv (Complex.exp_ne_zero _)
    exact ⟨_, h1.toOpenPartialHomeomorph.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source,
      h1.toOpenPartialHomeomorph.injOn⟩
  have hsI : s ∈ Icc s u := ⟨le_rfl, le_of_lt hu⟩
  have e1 : ∀ᶠ r in 𝓝[Icc s u] s, x r ∈ N := (hx.mono_left nhdsWithin_le_nhds) hN
  have e2 : ∀ᶠ r in 𝓝[Icc s u] s, y (σ r) ∈ N :=
    ((hy.tendsto.comp (hσ.cont s hsI)) (show N ∈ 𝓝 (y (σ s)) from h0 ▸ hN))
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
  have hsu : s < u := hu
  refine ⟨min u (s + η / 2), lt_min hsu (by linarith), σ, rfl,
    hσ.cont.mono (Icc_subset_Icc le_rfl (min_le_left _ _)),
    hσ.mono.mono (Icc_subset_Icc le_rfl (min_le_left _ _)), fun r hr => ?_⟩
  have hr' : r ∈ Icc s u := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hd : r ∈ Metric.ball s η ∩ Icc s u := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2.trans (min_le_right _ _)], hr'⟩
  have h3 : x r ∈ N ∧ y (σ r) ∈ N := h2 hd
  exact hi h3.2 h3.1 (hσ.pos r hr')

theorem Co.exp (h : Co x y s t) : Co (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) s t := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  exact ⟨u, hu, σ, h0, hσ.cont, hσ.mono, fun r hr => congrArg Complex.exp (hσ.pos r hr)⟩

theorem locArc_log (hx : ∀ᶠ r in 𝓝 s, ContinuousAt x r)
    (h : LocArc (fun r => Complex.exp (x r)) s) : LocArc x s := by
  obtain ⟨d, hd, -, hi⟩ := h
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff.1 hx
  have hsub : Icc (s - min d (e/2)) (s + min d (e/2)) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (e/2)]) (by linarith [min_le_left d (e/2)])
  refine ⟨min d (e/2), lt_min hd (by linarith), fun r hr => (h1 ?_).continuousWithinAt,
    fun a ha b hb hab => hi (hsub ha) (hsub hb) (congrArg Complex.exp hab)⟩
  rw [Real.dist_eq, abs_lt]
  have := min_le_right d (e/2)
  constructor <;> linarith [hr.1, hr.2]

end IGBlueprint.Lib.N29_12Fin
