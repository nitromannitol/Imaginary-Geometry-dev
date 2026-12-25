import IGBlueprint.Lib.PrintedP4SharedRun

/-! If the rule of Theorem 1.7 holds at the common points of two passages which are joined to a given
one along the two, then neither leaves the other after that point. This is the form at one point; the form for
all common points, `NoLeavingOfRule`, is in `PrintedP4SharedProof`. The argument is deterministic. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.PrintedIV.Shared

/-- The common point at the times `x`, `u` is reached from the one at the times `s`, `t` by two
continuous changes of time along which the positions agree. -/
def LinkedContact (a b : Passage) (s t x u : ℝ) : Prop :=
  ∃ (p q : ℝ) (f g : ℝ → ℝ), p ≤ q ∧ ContinuousOn f (Icc p q) ∧ ContinuousOn g (Icc p q) ∧
    f p = s ∧ g p = t ∧ f q = x ∧ g q = u ∧ MapsTo f (Icc p q) a.I ∧ MapsTo g (Icc p q) b.I ∧
    ∀ r ∈ Icc p q, a.pos (f r) = b.pos (g r)

/-- The statement of `NoLeaving` at one common point, from the rule at the points linked to it. -/
theorem noLeavingAt (k : ℝ) (G : Set ℂ) (a b : Passage) (hG : IsOpen G) (haI : a.I.OrdConnected)
    (hbI : b.I.OrdConnected) (ha : Arcs a) (hb : Arcs b) (s : ℝ) (hs : s ∈ a.I) (t : ℝ)
    (ht : t ∈ b.I)
    (h : ∀ x ∈ a.I, ∀ u ∈ b.I, a.pos x = b.pos u → a.pos x ∈ G → LinkedContact a b s t x u →
      (a.sameIn b x u → a.matchedIn b k x u ∧ a.matchedOut b k x u) ∧
      (¬ a.sameIn b x u → a.rule b k x u))
    (hst : a.pos s = b.pos t) (hrun : RunsOn a b s t) (S : ℝ) (hS : S ∈ a.I) (hsS : s < S)
    (hGS : ∀ q ∈ Icc s S, a.pos q ∈ G) (T : ℝ) (hT : T ∈ b.I) (htT : t < T) :
    (∃ T' ∈ b.I, t < T' ∧ a.piece s S = b.piece t T') ∨
      (∃ S' ∈ Ioc s S, a.piece s S' = b.piece t T) := by
  have hsa : Icc s S ⊆ a.I := haI.out hs hS
  have hsb : Icc t T ⊆ b.I := hbI.out ht hT
  have hac := arcs_continuousOn ha
  have hbc := arcs_continuousOn hb
  -- the arcs at the common point, and the times of `b` which lie on the arc of `a`
  obtain ⟨d, hd, hdI, hdc, hdinj, -⟩ := ha s hs
  obtain ⟨e, he, heI, -, heinj, -⟩ := hb t ht
  set K : Set ℝ := Icc (s - d) (s + d) with hK
  have hsK : s ∈ K := ⟨by linarith, by linarith⟩
  have hGt : ∀ᶠ u in 𝓝 t, b.pos u ∈ G :=
    (hbc.continuousAt (arcs_mem_nhds hb ht)).preimage_mem_nhds
      (hG.mem_nhds (hst ▸ hGS s (left_mem_Icc.2 hsS.le)))
  have hev : ∀ᶠ u in 𝓝[>] t,
      b.pos u ∈ a.pos '' K ∧ b.pos u ∈ G ∧ u < t + e ∧ u < T := by
    refine ((hrun d hd).mono fun u hu => ?_).and ((hGt.filter_mono nhdsWithin_le_nhds).and
      ((ev_lt (by linarith)).and
        (ev_lt htT)))
    obtain ⟨x, hx, hxe⟩ := hu
    exact ⟨x, hx.2, hxe⟩
  obtain ⟨w, htw, hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have htw : t < w := htw
  have hwe : w < t + e := (hw (right_mem_Ioc.2 htw)).2.2.1
  have hwT : w < T := (hw (right_mem_Ioc.2 htw)).2.2.2
  set J : Set ℝ := Icc t w with hJ
  have hJe : J ⊆ Icc (t - e) (t + e) := Icc_subset_Icc (by linarith) hwe.le
  have hJb : J ⊆ b.I := hJe.trans heI
  have hJK : ∀ u ∈ J, ∃ x ∈ K, a.pos x = b.pos u := by
    intro u hu
    rcases hu.1.lt_or_eq with h' | h'
    · exact (hw ⟨h', hu.2⟩).1
    · exact ⟨s, hsK, h' ▸ hst⟩
  -- the change of clock from `b` to `a`
  set ψ : ℝ → ℝ := fun u => Function.invFunOn a.pos K (b.pos u) with hψ
  have hψK : ∀ u ∈ J, ψ u ∈ K := fun u hu => Function.invFunOn_mem (hJK u hu)
  have hψa : ∀ u ∈ J, a.pos (ψ u) = b.pos u := fun u hu => Function.invFunOn_eq (hJK u hu)
  have htJ : t ∈ J := left_mem_Icc.2 htw.le
  have hwJ : w ∈ J := right_mem_Icc.2 htw.le
  have hψt : ψ t = s := hdinj (hψK t htJ) hsK ((hψa t htJ).trans hst.symm)
  have hψc : ContinuousOn ψ J := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
    have hf : Topology.IsClosedEmbedding (K.restrict a.pos) :=
      (continuousOn_iff_continuous_restrict.1 hdc).isClosedEmbedding (injOn_iff_injective.1 hdinj)
    have hg : Continuous (fun u : J => (⟨ψ u, hψK u u.2⟩ : K)) := by
      refine hf.isEmbedding.continuous_iff.2 ?_
      have : (K.restrict a.pos ∘ fun u : J => (⟨ψ u, hψK u u.2⟩ : K)) = J.restrict b.pos :=
        funext fun u => hψa u u.2
      rw [this]
      exact continuousOn_iff_continuous_restrict.1 (hbc.mono hJb)
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hg)
  have hψinj : InjOn ψ J := by
    intro u hu u' hu' huu
    refine heinj (hJe hu) (hJe hu') ?_
    rw [← hψa u hu, ← hψa u' hu', huu]
  rcases hψc.strictMonoOn_of_injOn_Icc' htw.le hψinj with hmono | hanti
  swap
  · -- backwards: impossible by the rule at a point of the common stretch
    exfalso
    set u : ℝ := (t + w) / 2 with hu
    have htu : t < u := by linarith
    have huw : u < w := by linarith
    have huJ : u ∈ J := ⟨htu.le, huw.le⟩
    set x : ℝ := ψ u with hx
    have hxs : x < s := hψt ▸ hanti htJ huJ htu
    have hxd : s - d < x := lt_of_le_of_lt (hψK w hwJ).1 (hanti huJ hwJ huw)
    have hxK : x ∈ K := hψK u huJ
    have hxa : x ∈ a.I := hdI hxK
    have hax : a.pos x = b.pos u := hψa u huJ
    have huG : a.pos x ∈ G := hax ▸ (hw ⟨htu, huw.le⟩).2.1
    have hlink : LinkedContact a b s t x u := by
      have h1 : Icc t u ⊆ J := Icc_subset_Icc_right huw.le
      exact ⟨t, u, ψ, id, htu.le, hψc.mono h1, continuousOn_id, hψt, rfl, rfl, rfl,
        fun r hr => hdI (hψK r (h1 hr)), fun r hr => hJb (h1 hr), fun r hr => hψa r (h1 hr)⟩
    obtain ⟨h1, h2⟩ := h x hxa u (hJb huJ) hax huG hlink
    by_cases hin : a.sameIn b x u
    · obtain ⟨w1, hw1, v1, hv1, hxw, huv, hag⟩ := (h1 hin).2
      have hM := match_of_piece' ha hb hxw huv (haI.out hxa hw1) (hbI.out (hJb huJ) hv1) hag.1
      obtain ⟨-, χ, χm, χc, χx, -, χe⟩ := hM
      have hev1 : ∀ᶠ z in 𝓝[>] x, χ z < w ∧ z < w1 ∧ z < s := by
        have hcw : ContinuousWithinAt χ (Ioi x) x :=
          (χc x (left_mem_Icc.2 hxw.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hxw)
        refine (hcw.eventually (Iio_mem_nhds (by rw [χx]; exact huw))).and
          ((ev_lt hxw).and
            (ev_lt hxs))
      obtain ⟨z, ⟨hzw, hzw1, hzs⟩, hxz⟩ := (hev1.and self_mem_nhdsWithin).exists
      have hxz : x < z := hxz
      have hzI : z ∈ Icc x w1 := ⟨hxz.le, hzw1.le⟩
      have hχz : u < χ z := χx ▸ χm (left_mem_Icc.2 hxw.le) hzI hxz
      have hχJ : χ z ∈ J := ⟨htu.le.trans hχz.le, hzw.le⟩
      have hzK : z ∈ K := ⟨by linarith, by linarith⟩
      have hzψ : ψ (χ z) = z :=
        hdinj (hψK _ hχJ) hzK ((hψa _ hχJ).trans (χe hzI))
      have := hanti huJ hχJ hχz
      rw [hzψ] at this
      exact lt_asymm this hxz
    · obtain ⟨e', d', -, f, hstr, hfrom, -⟩ := (h2 hin).1
      obtain ⟨-, -, N, hN, -, him⟩ := hstr
      have hJu : J ∈ 𝓝 u := Icc_mem_nhds htu huw
      have hNu : ∀ᶠ u' in 𝓝 u, ψ u' ∈ N := (hψc.continuousAt hJu).preimage_mem_nhds hN
      have hzero : ∀ᶠ u' in 𝓝[<] u, ¬ 0 < f.height e' b u' := by
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [hNu, hJu] with u' h' h''
        have := him _ h'
        rw [hψa u' h''] at this
        simp [Flattening.height, this]
      exact hfrom.2 hzero
  · -- forwards: the common stretch starts, and it can end only when one passage ends
    have hψw : s < ψ w := hψt ▸ hmono htJ hwJ htw
    have hψwd : ψ w ≤ s + d := (hψK w hwJ).2
    have hsub : Icc s (ψ w) ⊆ K := Icc_subset_Icc (by linarith) hψwd
    have hMba : Match b a t s w (ψ w) := ⟨htw, ψ, hmono, hψc, hψt, rfl, fun u hu => hψa u hu⟩
    obtain ⟨hsw, hp⟩ := piece_of_match' (hbc.mono hJb) (hdc.mono hsub) hMba
    have hM0 : Match a b s t (ψ w) w :=
      match_of_piece' ha hb hsw htw (hsub.trans hdI) hJb hp.symm
    obtain ⟨m, V, hsm, hmS, hVT, hMm, hmax⟩ :=
      exists_maximal_match ha hb haI hbI hs ht hS hT hsS hψw hwT hM0
    obtain ⟨-, φ, hφm, hφc, hφs, hφm', hφe⟩ := id hMm
    have htV' : t < V := hφs ▸ hφm' ▸ hφm (left_mem_Icc.2 hsm.le) (right_mem_Icc.2 hsm.le) hsm
    have htV : t ≤ V := htV'.le
    have hVb : V ∈ b.I := hsb ⟨htV, hVT⟩
    have hma : m ∈ a.I := hsa ⟨hsm.le, hmS⟩
    have hposm : b.pos V = a.pos m := hφm' ▸ hφe (right_mem_Icc.2 hsm.le)
    have haM : Icc s m ⊆ a.I := haI.out hs hma
    have hbM : Icc t V ⊆ b.I := hbI.out ht hVb
    rcases hmS.lt_or_eq with hmS' | hmS'
    swap
    · left
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono haM) (hbc.mono hbM) hMm
      exact ⟨V, hVb, htV', hmS' ▸ hp'⟩
    rcases hVT.lt_or_eq with hVT' | hVT'
    swap
    · right
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono haM) (hbc.mono hbM) hMm
      exact ⟨m, ⟨hsm, hmS⟩, hVT' ▸ hp'⟩
    -- both passages go on past the end of the stretch, so the stretch goes on
    exfalso
    have hin : a.sameIn b m V := by
      have hx1 : (s + m) / 2 ∈ Icc s m := ⟨by linarith, by linarith⟩
      have hxm : (s + m) / 2 < m := by linarith
      have hsub : Icc ((s + m) / 2) m ⊆ Icc s m := Icc_subset_Icc_left hx1.1
      set y : ℝ := φ ((s + m) / 2) with hy
      have hyV : y < V := hφm' ▸ hφm hx1 (right_mem_Icc.2 hsm.le) hxm
      have hyt : t ≤ y := hφs ▸ hφm.monotoneOn (left_mem_Icc.2 hsm.le) hx1 hx1.1
      have hMy : Match a b ((s + m) / 2) y m V :=
        ⟨hxm, φ, hφm.mono hsub, hφc.mono hsub, rfl, hφm', hφe.mono hsub⟩
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono (hsub.trans haM))
        (hbc.mono (Icc_subset_Icc_left hyt |>.trans hbM)) hMy
      exact ⟨_, haM hx1, y, hbM ⟨hyt, hyV.le⟩, hxm, hyV, hp'⟩
    have hmV : a.pos m = b.pos V := hposm.symm
    have hmG : a.pos m ∈ G := hGS m ⟨hsm.le, hmS⟩
    have hlink : LinkedContact a b s t m V := by
      refine ⟨s, m, id, φ, hsm.le, continuousOn_id, hφc, rfl, hφs, rfl, hφm',
        fun r hr => haM hr, fun r hr => hbM ⟨?_, ?_⟩, fun r hr => (hφe hr).symm⟩
      · exact hφs ▸ hφm.monotoneOn (left_mem_Icc.2 hsm.le) hr hr.1
      · exact hφm' ▸ hφm.monotoneOn hr (right_mem_Icc.2 hsm.le) hr.2
    obtain ⟨h1, -⟩ := h m hma V hVb hmV hmG hlink
    obtain ⟨w1, hw1, v1, hv1, hmw, hVv, hag⟩ := (h1 hin).2
    have hM2 := match_of_piece' ha hb hmw hVv (haI.out hma hw1) (hbI.out hVb hv1) hag.1
    obtain ⟨-, χ, χm, χc, χm0, -, χe⟩ := hM2
    -- choose a later time at which both are still in range
    have hev1 : ∀ᶠ z in 𝓝[>] m, χ z < T ∧ z < w1 ∧ z < S := by
      have hcw : ContinuousWithinAt χ (Ioi m) m :=
        (χc m (left_mem_Icc.2 hmw.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hmw)
      refine (hcw.eventually (Iio_mem_nhds (by rw [χm0]; exact hVT'))).and
        ((ev_lt hmw).and
          (ev_lt hmS'))
    obtain ⟨z, ⟨hzT, hzw1, hzS⟩, hmz⟩ := (hev1.and self_mem_nhdsWithin).exists
    have hmz : m < z := hmz
    set θ : ℝ → ℝ := fun x => if x ≤ m then φ x else χ x with hθ
    have hθl : EqOn θ φ (Icc s m) := fun x hx => if_pos hx.2
    have hθr : EqOn θ χ (Icc m z) := fun x hx => by
      by_cases h' : x ≤ m
      · have hxm : x = m := le_antisymm h' hx.1
        show (if x ≤ m then φ x else χ x) = χ x
        rw [if_pos h', hxm, hφm', χm0]
      · exact if_neg h'
    have hun : Icc s m ∪ Icc m z = Icc s z := Icc_union_Icc_eq_Icc hsm.le hmz.le
    have hχsub : Icc m z ⊆ Icc m w1 := Icc_subset_Icc_right hzw1.le
    have hM3 : Match a b s t z (χ z) := by
      refine ⟨hsm.trans hmz, θ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hun]
        exact StrictMonoOn.union (hφm.congr hθl.symm) ((χm.mono hχsub).congr hθr.symm)
          (isGreatest_Icc hsm.le) (isLeast_Icc hmz.le)
      · rw [← hun]
        exact (hφc.congr hθl).union_of_isClosed ((χc.mono hχsub).congr hθr) isClosed_Icc
          isClosed_Icc
      · rw [hθl (left_mem_Icc.2 hsm.le), hφs]
      · rw [hθr (right_mem_Icc.2 hmz.le)]
      · intro x hx
        rw [← hun] at hx
        rcases hx with hx | hx
        · show b.pos (θ x) = a.pos x
          rw [hθl hx]
          exact hφe hx
        · show b.pos (θ x) = a.pos x
          rw [hθr hx]
          exact χe (hχsub hx)
    exact absurd (hmax z (χ z) hzS.le hzT.le hM3) (not_le.2 hmz)

end IGBlueprint.PrintedIV
