import IGBlueprint.Lib.N27_5CrossDefs
import IGBlueprint.Lib.N27_5_OrdinaryFromNear
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N30_2Trace

/-! Once two clear arms share a piece after their first contact, they share it up
to any later meeting.  Deterministic: the only input about the rays is that a
matched arrival at a fresh contact continues. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint.Passage

variable {u v : Passage} {k : ℝ} {g : ℝ → ℝ} {t w : ℝ}

/-- The secant angles agree near one matched pair of times. -/
def SecEq (k : ℝ) (u v : Passage) (g : ℝ → ℝ) (t w y : ℝ) : Prop :=
  ∀ᶠ p : ℝ × ℝ in 𝓝 (y, y), p.1 ∈ Icc t w → p.2 ∈ Icc t w → p.1 < p.2 →
    u.offset + chi k * u.arg (g p.1) (g p.2) = v.offset + chi k * v.arg p.1 p.2

/-- A continuous function on a preconnected set whose values are whole turns is
constant. -/
theorem turns_const {α : Type} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {F : α → ℝ} (hF : ContinuousOn F S) (hint : ∀ x ∈ S, ∃ n : ℤ, F x = n * fullTurn)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) : F a = F b := by
  have h0 : 0 < fullTurn := by unfold fullTurn; exact Real.two_pi_pos
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ F a < F b := by
    intro a ha b hb hab
    obtain ⟨n, hn⟩ := hint a ha
    obtain ⟨m, hm⟩ := hint b hb
    rw [hn, hm] at hab
    have hnm : (n : ℤ) < m := by exact_mod_cast lt_of_mul_lt_mul_right hab h0.le
    have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have h2 := mul_le_mul_of_nonneg_right h1 h0.le
    have hmid : F a + fullTurn / 2 ∈ Icc (F a) (F b) :=
      ⟨by linarith, by rw [hn, hm]; linarith⟩
    obtain ⟨c, hc, hFc⟩ := hS.intermediate_value ha hb hF hmid
    obtain ⟨j, hj⟩ := hint c hc
    rw [hj, hn] at hFc
    have h3 : ((2 * j : ℤ) : ℝ) * fullTurn = ((2 * n + 1 : ℤ) : ℝ) * fullTurn := by
      push_cast; linarith
    have h4 : 2 * j = 2 * n + 1 := by exact_mod_cast mul_right_cancel₀ h0.ne' h3
    omega
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- The angle agreement spreads along a whole matched arc of local arcs. -/
theorem secEq_all (htw : t < w) (hg : ContinuousOn g (Icc t w))
    (hm : StrictMonoOn g (Icc t w)) (hpos : ∀ y ∈ Icc t w, u.pos (g y) = v.pos y)
    (hu : ∀ y ∈ Icc t w, u.localArc (g y)) (hv : ∀ y ∈ Icc t w, v.localArc y)
    (h0 : SecEq k u v g t w t) : ∀ y ∈ Icc t w, SecEq k u v g t w y := by
  have loc : ∀ y0 ∈ Icc t w, ∀ᶠ y1 in 𝓝[Icc t w] y0,
      (SecEq k u v g t w y0 ↔ SecEq k u v g t w y1) := by
    intro y0 hy0
    obtain ⟨d, hd, -, -, -, hlu⟩ := hu y0 hy0
    obtain ⟨e, he, -, -, hvi, hlv⟩ := hv y0 hy0
    have hgy : ∀ᶠ y in 𝓝[Icc t w] y0, g y ∈ Ioo (g y0 - d) (g y0 + d) :=
      (hg y0 hy0) (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ1, hδ1, h1⟩ := Metric.mem_nhdsWithin_iff.1 hgy
    set δ : ℝ := min δ1 e with hδ
    have hδ0 : 0 < δ := lt_min hδ1 he
    set J : Set ℝ := Icc t w ∩ Ioo (y0 - δ) (y0 + δ) with hJ
    set Δ : Set (ℝ × ℝ) := {p | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} with hΔ
    have hJc : Convex ℝ J := (convex_Icc _ _).inter (convex_Ioo _ _)
    have hΔc : Convex ℝ Δ := by
      have h2 : Δ = (J ×ˢ J) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
        ext p
        simp only [hΔ, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg]
        tauto
      rw [h2]
      exact (hJc.prod hJc).inter (convex_halfSpace_lt
        ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
    have hgJ : ∀ y ∈ J, g y ∈ Icc (g y0 - d) (g y0 + d) := by
      intro y hy
      refine Ioo_subset_Icc_self (h1 ⟨?_, hy.1⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left δ1 e
      exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hvJ : ∀ y ∈ J, y ∈ Icc (y0 - e) (y0 + e) := fun y hy => by
      have := min_le_right δ1 e
      exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    set F : ℝ × ℝ → ℝ := fun p => u.arg (g p.1) (g p.2) - v.arg p.1 p.2 with hF
    have hFc : ContinuousOn F Δ := by
      have h2 : ContinuousOn (fun p : ℝ × ℝ => (g p.1, g p.2)) Δ :=
        (hg.comp continuousOn_fst fun p hp => hp.1.1).prodMk
          (hg.comp continuousOn_snd fun p hp => hp.2.1.1)
      refine (hlu.1.comp h2 fun p hp => ?_).sub (hlv.1.mono fun p hp => ?_)
      · exact ⟨hgJ _ hp.1, hgJ _ hp.2.1, hm hp.1.1 hp.2.1.1 hp.2.2⟩
      · exact ⟨hvJ _ hp.1, hvJ _ hp.2.1, hp.2.2⟩
    have hFi : ∀ p ∈ Δ, ∃ n : ℤ, F p = n * fullTurn := by
      intro p hp
      have h2 := hlu.2 (g p.1, g p.2)
        ⟨hgJ _ hp.1, hgJ _ hp.2.1, hm hp.1.1 hp.2.1.1 hp.2.2⟩
      have h3 := hlv.2 p ⟨hvJ _ hp.1, hvJ _ hp.2.1, hp.2.2⟩
      rw [hpos _ hp.1.1, hpos _ hp.2.1.1] at h2
      obtain ⟨n, hn⟩ := argOf_sub h2 h3
      exact ⟨n, by simp only [hF]; linarith⟩
    -- one pair of times near the diagonal decides the whole triangle
    have get : ∀ y1 ∈ J, SecEq k u v g t w y1 →
        ∀ p ∈ Δ, u.offset + chi k * u.arg (g p.1) (g p.2) = v.offset + chi k * v.arg p.1 p.2 := by
      intro y1 hy1 h p hp
      have hcl : ((y1, y1) : ℝ × ℝ) ∈ closure Δ := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hy1' := hy1
        obtain ⟨hy1I, hy1o⟩ := hy1'
        rcases lt_or_ge y1 w with hlt | hge
        · set η : ℝ := min (ε / 2) (min ((w - y1) / 2) ((y0 + δ - y1) / 2)) with hη
          have hη0 : 0 < η :=
            lt_min (by linarith) (lt_min (by linarith) (by linarith [hy1o.2]))
          have a1 : η ≤ ε / 2 := min_le_left _ _
          have a2 : η ≤ (w - y1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          have a3 : η ≤ (y0 + δ - y1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          refine ⟨(y1, y1 + η), ⟨hy1, ⟨⟨by linarith [hy1I.1], by linarith⟩,
            ⟨by linarith [hy1o.1], by linarith [hy1o.2]⟩⟩,
            show y1 < y1 + η by linarith⟩, ?_⟩
          rw [Prod.dist_eq]
          refine max_lt (by simpa using hε) ?_
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        · have hyw : y1 = w := le_antisymm hy1I.2 hge
          set η : ℝ := min (ε / 2) (min ((y1 - t) / 2) ((y1 - (y0 - δ)) / 2)) with hη
          have hη0 : 0 < η :=
            lt_min (by linarith) (lt_min (by linarith) (by linarith [hy1o.1]))
          have a1 : η ≤ ε / 2 := min_le_left _ _
          have a2 : η ≤ (y1 - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          have a3 : η ≤ (y1 - (y0 - δ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          refine ⟨(y1 - η, y1), ⟨⟨⟨by linarith, by linarith [hy1I.2]⟩,
            ⟨by linarith [hy1o.1], by linarith [hy1o.2]⟩⟩, hy1,
            show y1 - η < y1 by linarith⟩, ?_⟩
          rw [Prod.dist_eq]
          refine max_lt ?_ (by simpa using hε)
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
      have hne : (𝓝[Δ] ((y1, y1) : ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      obtain ⟨q, hq, hqΔ⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (a := ((y1, y1) : ℝ × ℝ)) (s := Δ))).exists
      have h2 := hq hqΔ.1.1 hqΔ.2.1.1 hqΔ.2.2
      have h3 : F p = F q := turns_const hΔc.isPreconnected hFc hFi hp hqΔ
      have h4 : chi k * F p = chi k * F q := by rw [h3]
      simp only [hF] at h4
      linarith
    have put : ∀ y2 ∈ J,
        (∀ p ∈ Δ, u.offset + chi k * u.arg (g p.1) (g p.2)
          = v.offset + chi k * v.arg p.1 p.2) → SecEq k u v g t w y2 := by
      intro y2 hy2 h
      have h2 : Ioo (y0 - δ) (y0 + δ) ×ˢ Ioo (y0 - δ) (y0 + δ) ∈ 𝓝 ((y2, y2) : ℝ × ℝ) :=
        prod_mem_nhds (isOpen_Ioo.mem_nhds hy2.2) (isOpen_Ioo.mem_nhds hy2.2)
      filter_upwards [h2] with p hp h3 h4 h5
      exact h p ⟨⟨h3, hp.1⟩, ⟨h4, hp.2⟩, h5⟩
    have hy0J : y0 ∈ J := ⟨hy0, ⟨by linarith, by linarith⟩⟩
    have h2 : ∀ᶠ y1 in 𝓝[Icc t w] y0, y1 ∈ J := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Ioo_mem_nhds (show y0 - δ < y0 by linarith) (show y0 < y0 + δ by linarith))]
        with y1 h3 h4 using ⟨h3, h4⟩
    filter_upwards [h2] with y1 hy1
    exact ⟨fun h => put y1 hy1 (get y0 hy0J h), fun h => put y0 hy0J (get y1 hy1 h)⟩
  intro y hy
  have h := isPreconnected_Icc.induction₂
    (fun a b => SecEq k u v g t w a ↔ SecEq k u v g t w b) loc
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm)
    (left_mem_Icc.2 htw.le) hy
  exact h.1 h0

/-- The merging rule of card `ordinaryPair`. -/
theorem merged (k : ℝ) : Merged k := by
  intro V u v l r m n T s₀ t₀ S W huI huc hvI hvc hcl hmp hs0 hTr ht0 hfirst hout hS ht0W
    hWn huv huT
  obtain ⟨⟨hfu, -, -⟩, ⟨hfv, -, -⟩, -, -⟩ := hcl
  obtain ⟨-, hsT, -, -, h0pos, -⟩ := hfirst
  have uinj : InjOn u.pos (Icc l r) := arm_inj hfu
  have vinj : InjOn v.pos (Icc m n) := arm_inj hfv
  obtain ⟨-, hIu, hfru⟩ := hfu
  obtain ⟨-, hIv, hfrv⟩ := hfv
  have hsT' : Icc s₀ T ⊆ Icc l r := Icc_subset_Icc hs0.1.le hTr.le
  have htW : Icc t₀ W ⊆ Icc m n := Icc_subset_Icc ht0.1.le hWn.le
  have hs0I : s₀ ∈ u.I := hIu (hsT' (left_mem_Icc.2 hsT.le))
  have ht0I : t₀ ∈ v.I := hIv (htW (left_mem_Icc.2 ht0W.le))
  have huc' : ContinuousOn u.pos (Icc s₀ T) := huc.mono (hsT'.trans hIu)
  have hvc' : ContinuousOn v.pos (Icc t₀ W) := hvc.mono (htW.trans hIv)
  set K : Set ℂ := u.pos '' Icc s₀ T with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn huc').isClosed
  have h0K : v.pos t₀ ∈ K := ⟨s₀, left_mem_Icc.2 hsT.le, h0pos⟩
  set g : ℝ → ℝ := fun y => invFunOn u.pos (Icc s₀ T) (v.pos y) with hg
  have hgK : ∀ y, v.pos y ∈ K → g y ∈ Icc s₀ T ∧ u.pos (g y) = v.pos y :=
    fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hg0 : g t₀ = s₀ := by
    have h := hgK t₀ h0K
    exact uinj (hsT' h.1) (hsT' (left_mem_Icc.2 hsT.le)) (h.2.trans h0pos.symm)
  -- the clock along a shared arc
  have clock : ∀ b ∈ Ioc t₀ W, (∀ y ∈ Icc t₀ b, v.pos y ∈ K) →
      ContinuousOn g (Icc t₀ b) ∧ StrictMonoOn g (Icc t₀ b) := by
    intro b hb hbK
    have hbW : Icc t₀ b ⊆ Icc t₀ W := Icc_subset_Icc le_rfl hb.2
    have hc : ContinuousOn g (Icc t₀ b) := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      have h1 : IsClosed (u.pos '' (C ∩ Icc s₀ T)) :=
        ((isCompact_Icc.inter_left hC).image_of_continuousOn
          (huc'.mono inter_subset_right)).isClosed
      refine ⟨Icc t₀ b ∩ v.pos ⁻¹' (u.pos '' (C ∩ Icc s₀ T)),
        (hvc'.mono hbW).preimage_isClosed_of_isClosed isClosed_Icc h1, ?_⟩
      ext y
      constructor
      · rintro ⟨hy1, hy2⟩
        have h := hgK y (hbK y hy2)
        exact ⟨⟨hy2, g y, ⟨hy1, h.1⟩, h.2⟩, hy2⟩
      · rintro ⟨⟨hy1, z, hz, he⟩, -⟩
        refine ⟨?_, hy1⟩
        have h := hgK y (hbK y hy1)
        have h2 : g y = z := uinj (hsT' h.1) (hsT' hz.2) (h.2.trans he.symm)
        show g y ∈ C
        rw [h2]; exact hz.1
    have hi : InjOn g (Icc t₀ b) := by
      intro y hy z hz h
      refine vinj (htW (hbW hy)) (htW (hbW hz)) ?_
      rw [← (hgK y (hbK y hy)).2, ← (hgK z (hbK z hz)).2, h]
    refine ⟨hc, hc.strictMonoOn_of_injOn_Icc hb.1.le ?_ hi⟩
    rw [hg0]
    exact (hgK b (hbK b (right_mem_Icc.2 hb.1.le))).1.1
  have hul : ∀ b ∈ Icc t₀ W, v.pos b ∈ K → u.fresh (g b) ∧ v.fresh b := fun b hb hbK =>
    ⟨hfru _ (hsT' (hgK b hbK).1), hfrv _ (htW hb)⟩
  -- a shared arc is a matching
  have agrees : ∀ b ∈ Ioc t₀ W, (∀ y ∈ Icc t₀ b, v.pos y ∈ K) →
      u.agreesOn v k s₀ (g b) t₀ b := by
    intro b hb hbK
    obtain ⟨hc, hm⟩ := clock b hb hbK
    have hbW : Icc t₀ b ⊆ Icc t₀ W := Icc_subset_Icc le_rfl hb.2
    have hbb : b ∈ Icc t₀ b := right_mem_Icc.2 hb.1.le
    have htb : t₀ ∈ Icc t₀ b := left_mem_Icc.2 hb.1.le
    have hsa : s₀ < g b := by
      have h := hm htb hbb hb.1
      rwa [hg0] at h
    have haT : g b ≤ T := (hgK b (hbK b hbb)).1.2
    have hab : Icc s₀ (g b) ⊆ Icc l r := (Icc_subset_Icc le_rfl haT).trans hsT'
    have hloc : ∀ y ∈ Icc t₀ b, u.localArc (g y) ∧ v.localArc y := fun y hy =>
      ⟨(hul y (hbW hy) (hbK y hy)).1.1, (hul y (hbW hy) (hbK y hy)).2.1⟩
    have h0 : SecEq k u v g t₀ b t₀ := by
      obtain ⟨a', -, b', -, hsa', htb', hag⟩ := hout
      have h1 := hag.2 s₀ (left_mem_Icc.2 hsa'.le) t₀ (left_mem_Icc.2 htb'.le) h0pos
      set Φ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p => ((g p.1, p.1), (g p.2, p.2)) with hΦ
      have hsub : Icc t₀ b ×ˢ Icc t₀ b ⊆ Prod.fst ⁻¹' Icc t₀ b ∩ Prod.snd ⁻¹' Icc t₀ b :=
        fun p hp => ⟨hp.1, hp.2⟩
      have hΦc : ContinuousOn Φ (Icc t₀ b ×ˢ Icc t₀ b) := by
        have c1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Icc t₀ b ×ˢ Icc t₀ b) :=
          hc.comp continuousOn_fst fun p hp => hp.1
        have c2 : ContinuousOn (fun p : ℝ × ℝ => g p.2) (Icc t₀ b ×ˢ Icc t₀ b) :=
          hc.comp continuousOn_snd fun p hp => hp.2
        exact (c1.prodMk continuousOn_fst).prodMk (c2.prodMk continuousOn_snd)
      have hT : Tendsto Φ (𝓝[Icc t₀ b ×ˢ Icc t₀ b] (t₀, t₀)) (𝓝 ((s₀, t₀), (s₀, t₀))) := by
        have h := (hΦc (t₀, t₀) ⟨htb, htb⟩).tendsto
        simpa only [hΦ, hg0] using h
      have h2 := hT.eventually h1
      have hga : ∀ᶠ y in 𝓝[Icc t₀ b] t₀, g y < a' := by
        have h := (hc t₀ htb).tendsto
        rw [hg0] at h
        exact h.eventually (Iio_mem_nhds hsa')
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc t₀ b ×ˢ Icc t₀ b] (t₀, t₀),
          (g p.1 < a' ∧ g p.2 < a') ∧ (p.1 < b' ∧ p.2 < b') := by
        rw [nhdsWithin_prod_eq]
        have h4 : ∀ᶠ y in 𝓝[Icc t₀ b] t₀, g y < a' ∧ y < b' :=
          hga.and (nhdsWithin_le_nhds (Iio_mem_nhds htb'))
        filter_upwards [h4.prod_mk h4] with p hp
        exact ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
      have h5 := eventually_nhdsWithin_iff.1 (h2.and h3)
      filter_upwards [h5] with p hp hp1 hp2 hlt
      obtain ⟨h6, ⟨h7, h8⟩, h9, h10⟩ := hp ⟨hp1, hp2⟩
      have e1 := hgK p.1 (hbK _ hp1)
      have e2 := hgK p.2 (hbK _ hp2)
      exact h6 ⟨e1.1.1, h7.le⟩ ⟨hp1.1, h9.le⟩ ⟨e2.1.1, h8.le⟩ ⟨hp2.1, h10.le⟩
        (hm hp1 hp2 hlt) hlt e1.2 e2.2
    have hall := secEq_all hb.1 hc hm (fun y hy => (hgK y (hbK y hy)).2)
      (fun y hy => (hloc y hy).1) (fun y hy => (hloc y hy).2) h0
    refine ⟨?_, fun x hx y hy hxy => ?_⟩
    · set F : ℝ → Sph := fun x => pt (u.pos (s₀ + (g b - s₀) * x)) with hF
      have hmapI : ∀ x ∈ unitInterval, s₀ + (g b - s₀) * x ∈ Icc s₀ (g b) := fun x hx =>
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      have hFc : ContinuousOn F unitInterval :=
        OnePoint.continuous_coe.comp_continuousOn
          ((huc'.mono (Icc_subset_Icc le_rfl haT)).comp (by fun_prop) hmapI)
      set h : ℝ → ℝ := fun x => (g (t₀ + (b - t₀) * x) - s₀) / (g b - s₀) with hh
      have hmapb : MapsTo (fun x => t₀ + (b - t₀) * x) unitInterval (Icc t₀ b) := fun x hx =>
        ⟨by nlinarith [hx.1, hb.1], by nlinarith [hx.2, hb.1]⟩
      have hhc : ContinuousOn h unitInterval :=
        ((hc.comp (by fun_prop) hmapb).sub continuousOn_const).div_const _
      have hhm : MonotoneOn h unitInterval := by
        intro x hx y hy hxy
        have h1 : g (t₀ + (b - t₀) * x) ≤ g (t₀ + (b - t₀) * y) :=
          hm.monotoneOn (hmapb hx) (hmapb hy)
            (by nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hb.1.le)])
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h00 : h 0 = 0 := by simp [hh, hg0]
      have h11 : h 1 = 1 := by
        have e : t₀ + (b - t₀) * 1 = b := by ring
        simp only [hh, e]
        exact div_self (sub_pos.2 hsa).ne'
      have hhmap : ∀ x ∈ unitInterval, h x ∈ unitInterval := fun x hx =>
        ⟨h00 ▸ hhm ⟨le_rfl, zero_le_one⟩ hx hx.1, h11 ▸ hhm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
      have e1 : v.piece t₀ b = Curve.ofFun (F ∘ h) := by
        refine IGBlueprint.Lib.N5_2.ofFun_congr fun x hx => ?_
        have h2 : s₀ + (g b - s₀) * h x = g (t₀ + (b - t₀) * x) := by
          simp only [hh]
          rw [mul_div_cancel₀ _ (sub_pos.2 hsa).ne']
          ring
        show pt (v.pos (t₀ + (b - t₀) * x)) = pt (u.pos (s₀ + (g b - s₀) * h x))
        rw [h2, (hgK _ (hbK _ (hmapb hx))).2]
      rw [e1, IGBlueprint.Lib.N5_2.ofFun_comp hFc hhmap hhc hhm h00 h11]
      rfl
    · have hyb : y ∈ Icc t₀ b := hy
      have hxy' : x = g y := by
        have e := hgK y (hbK y hyb)
        exact uinj (hab hx) (hsT' e.1) (hxy.trans e.2.symm)
      have h1 := hall y hyb
      have hπ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2))
          (𝓝 ((x, y), (x, y))) (𝓝 (y, y)) := by
        have hc' : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2) := by fun_prop
        exact hc'.tendsto _
      filter_upwards [hπ.eventually h1] with z hz
      intro p q hp1 hp2 hq1 hq2 _ hlt e1 e2
      have f1 : z.1.1 = g z.1.2 := by
        have e := hgK z.1.2 (hbK _ hp2)
        exact uinj (hab hp1) (hsT' e.1) (e1.trans e.2.symm)
      have f2 : z.2.1 = g z.2.2 := by
        have e := hgK z.2.2 (hbK _ hq2)
        exact uinj (hab hq1) (hsT' e.1) (e2.trans e.2.symm)
      show u.offset + chi k * u.arg z.1.1 z.2.1 = v.offset + chi k * v.arg z.1.2 z.2.2
      rw [f1, f2]
      exact hz hp2 hq2 hlt
  -- the last time up to which the arc is shared
  set B : Set ℝ := {b | b ∈ Icc t₀ W ∧ ∀ y ∈ Icc t₀ b, v.pos y ∈ K} with hB
  have h0B : t₀ ∈ B := ⟨left_mem_Icc.2 ht0W.le, fun y hy => by
    rw [le_antisymm hy.2 hy.1]; exact h0K⟩
  have hBb : BddAbove B := ⟨W, fun b hb => hb.1.2⟩
  set c : ℝ := sSup B with hc
  have htc : t₀ ≤ c := le_csSup hBb h0B
  have hcW : c ≤ W := csSup_le ⟨_, h0B⟩ fun b hb => hb.1.2
  have hlt : ∀ y ∈ Ico t₀ c, v.pos y ∈ K := by
    intro y hy
    obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup ⟨_, h0B⟩ hy.2
    exact hb.2 y ⟨hy.1, hyb.le⟩
  have hcK : ∀ y ∈ Icc t₀ c, v.pos y ∈ K := by
    intro y hy
    rcases hy.2.lt_or_eq with h | h
    · exact hlt y ⟨hy.1, h⟩
    rcases htc.lt_or_eq with htc' | htc'
    · have h1 : IsClosed (Icc t₀ c ∩ v.pos ⁻¹' K) :=
        (hvc'.mono (Icc_subset_Icc le_rfl hcW)).preimage_isClosed_of_isClosed isClosed_Icc hKc
      have h2 : closure (Ico t₀ c) ⊆ Icc t₀ c ∩ v.pos ⁻¹' K :=
        closure_minimal (fun z hz => ⟨Ico_subset_Icc_self hz, hlt z hz⟩) h1
      rw [closure_Ico htc'.ne] at h2
      exact (h2 hy).2
    · have : y = t₀ := le_antisymm (by rw [h, ← htc']) hy.1
      rw [this]; exact h0K
  have hfull : c = W := by
    by_contra hne
    have hcW' : c < W := lt_of_le_of_ne hcW hne
    have hccI : c ∈ Icc t₀ c := right_mem_Icc.2 htc
    set σ : ℝ := g c with hσ
    have hσK := hgK c (hcK c hccI)
    have hσT : σ < T := by
      refine lt_of_le_of_ne hσK.1.2 fun h => huT ⟨c, ⟨ht0.1.le.trans htc, hcW⟩, ?_⟩
      rw [← hσK.2, ← hσ, h]
    have hσlr : σ ∈ Icc l r := hsT' hσK.1
    have hcmn : c ∈ Icc m n := htW ⟨htc, hcW⟩
    have hmo : u.matchedOut v k σ c := by
      rcases htc.lt_or_eq with htc' | htc'
      · have hcI : c ∈ Ioc t₀ W := ⟨htc', hcW⟩
        have hsσ : s₀ < σ := by
          have h := (clock c hcI hcK).2 (left_mem_Icc.2 htc) hccI htc'
          rwa [hg0] at h
        exact hmp σ c ⟨hfru _ hσlr, hfrv _ hcmn, hσK.2⟩
          ⟨s₀, hs0I, t₀, ht0I, hsσ, htc', agrees c hcI hcK⟩
      · have h1 : σ = s₀ := by rw [hσ, ← htc', hg0]
        rw [h1, ← htc']; exact hout
    obtain ⟨a', ha'I, b', hb'I, hσa, hcb, hag⟩ := hmo
    set F : ℝ → Sph := fun x => pt (u.pos (σ + (a' - σ) * x)) with hF
    set G : ℝ → Sph := fun x => pt (v.pos (c + (b' - c) * x)) with hG
    have hFc : ContinuousOn F unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (huc.comp (by fun_prop) fun x hx => ?_)
      exact huI.out (hIu hσlr) ha'I ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have hGc : ContinuousOn G unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (hvc.comp (by fun_prop) fun x hx => ?_)
      exact hvI.out (hIv hcmn) hb'I ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    set e : ℝ := min 1 (min ((T - σ) / (a' - σ)) ((n - c) / (b' - c))) with he
    have ha0 : 0 < a' - σ := sub_pos.2 hσa
    have hb0 : 0 < b' - c := sub_pos.2 hcb
    have he0 : 0 < e := lt_min one_pos (lt_min (div_pos (sub_pos.2 hσT) ha0)
      (div_pos (by linarith) hb0))
    have heT : (a' - σ) * e ≤ T - σ := by
      have h : e ≤ (T - σ) / (a' - σ) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ ha0] at h; linarith
    have hen : (b' - c) * e ≤ n - c := by
      have h : e ≤ (n - c) / (b' - c) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hb0] at h; linarith
    have hF1 : ∀ x ∈ Icc 0 e, σ + (a' - σ) * x ∈ Icc σ T := fun x hx =>
      ⟨by nlinarith [hx.1], by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha0.le]⟩
    have hG1 : ∀ x ∈ Icc 0 e, c + (b' - c) * x ∈ Icc c n := fun x hx =>
      ⟨by nlinarith [hx.1], by nlinarith [mul_le_mul_of_nonneg_left hx.2 hb0.le]⟩
    have hFi : InjOn F (Icc 0 e) := by
      intro x hx y hy h
      have h1 := uinj ⟨hσlr.1.trans (hF1 x hx).1, (hF1 x hx).2.trans hTr.le⟩
        ⟨hσlr.1.trans (hF1 y hy).1, (hF1 y hy).2.trans hTr.le⟩ (OnePoint.coe_injective h)
      exact mul_left_cancel₀ ha0.ne' (by linarith)
    have hGi : InjOn G (Icc 0 e) := by
      intro x hx y hy h
      have h1 := vinj ⟨hcmn.1.trans (hG1 x hx).1, (hG1 x hx).2⟩
        ⟨hcmn.1.trans (hG1 y hy).1, (hG1 y hy).2⟩ (OnePoint.coe_injective h)
      exact mul_left_cancel₀ hb0.ne' (by linarith)
    obtain ⟨τ, hτ, ρ, hρ, heq⟩ := exists_initial_match hFc hGc hag.1 he0 (min_le_left _ _)
      hFi hGi
    have hτ1 : τ ≤ 1 := hτ.2.trans (min_le_left _ _)
    have hρ1 : ρ ≤ 1 := hρ.2.trans (min_le_left _ _)
    have hsc : ∀ {H : ℝ → Sph}, ContinuousOn H unitInterval → ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
        ContinuousOn (fun x => H (q * x)) unitInterval := by
      intro H hH q hq hq1
      exact hH.comp (by fun_prop) fun x hx => ⟨mul_nonneg hq hx.1, mul_le_one₀ hq1 hx.1 hx.2⟩
    have himg : (fun x => F (τ * x)) '' unitInterval = (fun x => G (ρ * x)) '' unitInterval := by
      rw [← IGBlueprint.Lib.N30_2Trace.trace_ofFun (hsc hFc τ hτ.1.le hτ1),
        ← IGBlueprint.Lib.N30_2Trace.trace_ofFun (hsc hGc ρ hρ.1.le hρ1), heq]
    set b'' : ℝ := c + (b' - c) * ρ with hb''
    have hcb'' : c < b'' := by
      have := mul_pos hb0 hρ.1
      linarith
    have hnew : ∀ y ∈ Icc c b'', v.pos y ∈ K := by
      intro y hy
      have hbρ : 0 < (b' - c) * ρ := mul_pos hb0 hρ.1
      set x : ℝ := (y - c) / ((b' - c) * ρ) with hx
      have hxI : x ∈ unitInterval :=
        ⟨div_nonneg (by linarith [hy.1]) hbρ.le,
          (div_le_one hbρ).2 (by linarith [hy.2])⟩
      have hGx : G (ρ * x) = pt (v.pos y) := by
        have h : c + (b' - c) * (ρ * x) = y := by
          rw [← mul_assoc, hx, mul_div_cancel₀ _ hbρ.ne']; ring
        simp only [hG, h]
      have hmem : pt (v.pos y) ∈ (fun x => F (τ * x)) '' unitInterval := by
        rw [himg]; exact ⟨x, hxI, hGx⟩
      obtain ⟨z, hz, hFz⟩ := hmem
      have h1 := hF1 (τ * z) ⟨mul_nonneg hτ.1.le hz.1,
        (mul_le_of_le_one_right hτ.1.le hz.2).trans hτ.2⟩
      exact ⟨_, ⟨hσK.1.1.trans h1.1, h1.2⟩, OnePoint.coe_injective hFz⟩
    have hmem : min b'' W ∈ B := by
      refine ⟨⟨htc.trans (le_min hcb''.le hcW), min_le_right _ _⟩, fun y hy => ?_⟩
      rcases le_total y c with h | h
      · exact hcK y ⟨hy.1, h⟩
      · exact hnew y ⟨h, hy.2.trans (min_le_left _ _)⟩
    exact absurd (le_csSup hBb hmem) (not_le.2 (lt_min hcb'' hcW'))
  have hWI : W ∈ Ioc t₀ W := right_mem_Ioc.2 ht0W
  have hWK : ∀ y ∈ Icc t₀ W, v.pos y ∈ K := by rw [hfull] at hcK; exact hcK
  have hWW : W ∈ Icc t₀ W := right_mem_Icc.2 ht0W.le
  have heW := hgK W (hWK W hWW)
  have hSW : g W = S :=
    uinj (hsT' heW.1) (Ioo_subset_Icc_self hS) (heW.2.trans huv.symm)
  have hsS : s₀ < S := by
    have h := (clock W hWI hWK).2 (left_mem_Icc.2 ht0W.le) hWW ht0W
    rwa [hg0, hSW] at h
  have h := (agrees W hWI hWK).1
  rw [hSW] at h
  exact ⟨s₀, hs0I, t₀, ht0I, hsS, ht0W, h⟩

end IGBlueprint.Lib.N27_5
