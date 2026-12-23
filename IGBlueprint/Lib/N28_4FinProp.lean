import IGBlueprint.Lib.N28_4FinTail
import IGBlueprint.Lib.N28_2FinLocal

/-!
# Node 28.4: a common arc extends to a common terminal part

`mat_of_co`: if two transient paths share an outgoing arc at `(s,t)`, and no common incoming arc
splits, then they agree forever after `(s,t)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {x y : ℝ → ℂ} {z w : ℂ} {s t u u' U : ℝ} {σ τ : ℝ → ℝ}

theorem inj_nhds {α : ℝ → ℂ} {b : ℝ} (h : LocArc α b) : ∃ N ∈ 𝓝 b, InjOn α N := by
  obtain ⟨d, hd, -, hi⟩ := h
  exact ⟨_, Icc_mem_nhds (by linarith) (by linarith), hi⟩

theorem Fol.eqOn (hy : ∀ b, LocArc y b) (h : Fol x y s u σ) (h' : Fol x y s u τ) (h0 : σ s = τ s)
    (_hsu : s ≤ u) : EqOn σ τ (Icc s u) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc s u) := by
    have := (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Pi.sub_apply, sub_eq_zero]
    tauto
  refine fun r hr => (hcl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) hr
  rintro r ⟨hr, hsr⟩
  obtain ⟨N, hN, hi⟩ := inj_nhds (hy (σ r))
  have hr' : r ∈ Icc s u := ⟨hsr.1, hsr.2.le⟩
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

/-- Glue two consecutive matched arcs. -/
theorem Fol.glue (h : Fol x y s U σ) (h' : Fol x y U u τ) (hs : s ≤ U) (hu : U ≤ u)
    (h0 : σ U = τ U) : Fol x y s u (fun r => if r ≤ U then σ r else τ r) := by
  set f : ℝ → ℝ := fun r => if r ≤ U then σ r else τ r
  have f1 : EqOn f σ (Icc s U) := fun r hr => ite_eq_left hr.2
  have f2 : EqOn f τ (Icc U u) := fun r hr => by
    rcases hr.1.lt_or_eq with h | h
    · exact ite_eq_right (not_le.2 h)
    · show (if r ≤ U then σ r else τ r) = _
      rw [ite_eq_left h.ge, ← h, h0]
  have hun : Icc s U ∪ Icc U u = Icc s u := Icc_union_Icc_eq_Icc hs hu
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [← hun]
    exact (h.cont.congr f1).union_of_isClosed (h'.cont.congr f2) isClosed_Icc isClosed_Icc
  · rw [← hun]
    exact (h.mono.congr f1.symm).union (h'.mono.congr f2.symm) ⟨⟨hs, le_rfl⟩, fun _ hx => hx.2⟩
      ⟨⟨le_rfl, hu⟩, fun _ hx => hx.1⟩
  · rcases le_or_gt r U with h1 | h1
    · rw [f1 ⟨hr.1, h1⟩]; exact h.pos r ⟨hr.1, h1⟩
    · rw [f2 ⟨h1.le, hr.2⟩]; exact h'.pos r ⟨h1.le, hr.2⟩

theorem fol_neg (h : Fol x y s u σ) : Fol (neg x) (neg y) (-u) (-s) fun r => -σ (-r) := by
  refine fol_of_neg (α := neg x) (β := neg y) (σ := σ) ?_
  have e : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
  rw [e, e, neg_neg, neg_neg]
  exact h

/-- The limit of matched arcs. -/
theorem fol_limit (hx : Ridge x z) (hy : Ridge y w) (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol x y s q σ) : ∃ T, Fol x y s U (Function.update σ U T) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
  have hbd : BddAbove (σ '' Ico s U) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := U)).exists_bound_of_continuousOn
      hx.cont.continuousOn
    have hev := (tendsto_norm_cobounded_atTop.comp hy.top).eventually_gt_atTop C
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨M, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    by_contra hlt
    have h1 := hM (σ q) (not_le.1 hlt).le
    have h2 := hC q ⟨hq.1, hq.2.le⟩
    rw [Function.comp_apply, hpos q hq] at h1
    linarith
  set T := sSup (σ '' Ico s U)
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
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
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := (hy.cont.tendsto T).comp hT
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) := (hx.cont.tendsto U).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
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

theorem mat_of_co (hx : Ridge x z) (hy : Ridge y w)
    (hr : ∀ a b, x a = y b → Co (neg x) (neg y) (-a) (-b) → Co x y a b) (h : Co x y s t) :
    Mat x y s t := by
  classical
  -- matched arcs of every length
  have key : ∀ U, s ≤ U → ∃ σ, σ s = t ∧ Fol x y s U σ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hsB, hB⟩ := hcon
    obtain ⟨u₀, hu₀, σ₀, hσ₀, hf₀⟩ := h
    let S := {u | s < u ∧ ∃ σ, σ s = t ∧ Fol x y s u σ}
    have hSB : ∀ u ∈ S, u ≤ B := by
      rintro u ⟨hsu, σ, h0, hf⟩
      by_contra hlt
      exact hB σ h0 (hf.mono' le_rfl (not_le.1 hlt).le)
    have hS0 : u₀ ∈ S := ⟨hu₀, σ₀, hσ₀, hf₀⟩
    set U := sSup S
    have hUs : s < U := lt_of_lt_of_le hu₀ (le_csSup ⟨B, hSB⟩ hS0)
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
      exact Fol.eqOn hy.arc (hG p hp').2 ((hG q hq).2.mono' le_rfl hp.2)
        ((hG p hp').1.trans (hG q hq).1.symm) hp.1 ⟨hp.1, le_rfl⟩
    have hRF : ∀ q ∈ Ico s U, Fol x y s q R := fun q hq =>
      ⟨(hG q hq).2.cont.congr (hR q hq), (hG q hq).2.mono.congr (hR q hq).symm, fun r hr => by
        rw [hR q hq hr]; exact (hG q hq).2.pos r hr⟩
    obtain ⟨T, hT⟩ := fol_limit hx hy hUs hRF
    set ρ := Function.update R U T with hρ
    have hρU : ρ U = T := Function.update_self _ _ _
    have hρs : ρ s = t := by
      rw [hρ, Function.update_of_ne hUs.ne]
      exact (hG s ⟨le_rfl, hUs⟩).1
    have hpos : x U = y T := by rw [← hρU]; exact (hT.pos U ⟨hUs.le, le_rfl⟩).symm
    have hin : Co (neg x) (neg y) (-U) (-T) :=
      ⟨-s, by simpa using hUs, _, by simp [hρU], fol_neg hT⟩
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := hr U T hpos hin
    have hg := Fol.glue hT hfτ hUs.le (le_of_lt hu₁) (hρU.trans hτ.symm)
    have : u₁ ∈ S := ⟨hUs.trans hu₁, _, by rw [ite_eq_left hUs.le]; exact hρs, hg⟩
    exact absurd (le_csSup ⟨B, hSB⟩ this) (not_le.2 hu₁)
  choose! G hG₀ hG using key
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q, s ≤ q → EqOn R (G q) (Icc s q) := fun q hq p hp =>
    Fol.eqOn hy.arc (hG p hp.1) ((hG q hq).mono' le_rfl hp.2)
      ((hG₀ p hp.1).trans (hG₀ q hq).symm) hp.1 ⟨hp.1, le_rfl⟩
  have hRF : ∀ q, s ≤ q → Fol x y s q R := fun q hq =>
    ⟨(hG q hq).cont.congr (hR q hq), (hG q hq).mono.congr (hR q hq).symm, fun r hr => by
      rw [hR q hq hr]; exact (hG q hq).pos r hr⟩
  have hRs : R s = t := hG₀ s le_rfl
  have hmono : StrictMonoOn R (Ici s) := fun p hp q hq hpq =>
    (hRF q hq).mono ⟨hp, hpq.le⟩ ⟨hq, le_rfl⟩ hpq
  have hpos : ∀ q, s ≤ q → y (R q) = x q := fun q hq => (hRF q hq).pos q ⟨hq, le_rfl⟩
  have hunb : ∀ b, ∃ q, s ≤ q ∧ b ≤ R q := by
    intro b
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := t) (b := b)).exists_bound_of_continuousOn
      hy.cont.continuousOn
    have hev := (tendsto_norm_cobounded_atTop.comp hx.top).eventually_gt_atTop C
    obtain ⟨q, hq, hsq⟩ := (hev.and (eventually_ge_atTop s)).exists
    have h1 := hC (R q) ⟨hRs ▸ hmono.monotoneOn self_mem_Ici hsq hsq, (hcon q hsq).le⟩
    rw [hpos q hsq] at h1
    exact absurd hq (not_lt.2 h1)
  let f : Ici s → Ici t := fun q => ⟨R q, hRs ▸ hmono.monotoneOn self_mem_Ici q.2 q.2⟩
  have hf : StrictMono f := fun p q hpq => hmono p.2 q.2 hpq
  have hfs : Function.Surjective f := by
    intro b
    obtain ⟨q, hsq, hbq⟩ := hunb b
    have h1 := intermediate_value_Icc hsq (hRF q hsq).cont
    obtain ⟨r, hr, hrb⟩ := h1 ⟨by rw [hRs]; exact b.2, hbq⟩
    exact ⟨⟨r, hr.1⟩, Subtype.ext hrb⟩
  refine ⟨hf.orderIsoOfSurjective f hfs, fun r => ?_⟩
  rw [StrictMono.coe_orderIsoOfSurjective]
  exact hpos r r.2

end IGBlueprint.Lib.N28_4Fin
