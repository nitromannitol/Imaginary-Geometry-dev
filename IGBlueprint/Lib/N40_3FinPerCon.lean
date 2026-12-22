import IGBlueprint.Lib.N40_3FinPerAhd

/-!
# Node 40.3: the step at one contact, for a passage which is only read near the contact

`contact_near`: `N28_2P8.contact_step` with weaker assumptions. The passage is read from the field after its returns only
near the contact time (`SelfNear`), and no later contacts are assumed (`ahead_det`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P8a
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

/-- The passage is read from the field after its returns near the time `s`. -/
def SelfNear (𝒩 : Set Nest) (k : ℝ) {O : Window} (h : Fld O) (a : Passage) (s : ℝ) : Prop :=
  ∃ ε > 0, ∀ τ ∈ Ioc (s - ε) s, Returns a τ → ∀ D ∈ regions, Bornology.IsBounded D → closure D ⊆ points O → ∀ N ∈ 𝒩,
    ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (a.earlier τ) (ratC i) N e a.pos τ χ → Lift H χ α →
      ∃ τ' ∈ a.I, LandRead k N e χ α h a.pos τ τ'

/-- **The step at one contact.** -/
theorem contact_near {k : ℝ} (hk : flowing k) {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩) {O V : Window}
    (hOV : O ≤ V) {h : Fld O} {g : Fld V} (hg : restrictField O g = h) {a c₀ c : Passage} (pa : IsPath a)
    (p₀ : IsPath c₀) (pc : IsPath c) {u t S s y : ℝ} (hs : SelfNear 𝒩 k h a s)
    (hsep : ∀ y τ, y < τ → a.pos y = a.pos τ → Sep a y τ) (hp : PairLand 𝒩 k g c₀ c)
    (hC : Contact a u t S s y) (hO : a.pos s ∈ points O) {y₀ y₁ : ℝ} {σ : ℝ → ℝ}
    (hy : y ∈ Ioo y₀ y₁) (hF : Follows a c₀ y₀ y₁ σ) {z₀ z₁ : ℂ} (s₀ : Seeded c₀ z₀) (s₁ : Seeded c z₁)
    (n₀ : z₀ ≠ a.pos s) (n₁ : z₁ ≠ a.pos s) {v : ℝ} (hv : c.fresh v) (he : a.pos s = c.pos v)
    (hi : a.matchedIn c k s v) : a.matchedOut c k s v := by

  obtain ⟨hP, hsS, hyu, hay, hfirst⟩ := hC
  obtain ⟨ε₀, hε₀, hs⟩ := hs
  have hM : MatchedOfRides k := fun pa pc _ hN _ hχ _ _ _ _ _ _ _ _ h1 h2 hω hτ hs hI hi hc hv hvI hci he hm =>
    N28_2P8.matched_of_rides pa pc hN hχ h1 h2 hω hτ hs hI hi hc hv hvI hci he hm
  have hut := hP.loop.lt
  have htI : t ∈ a.I := hP.loop.sub ⟨hut.le, le_rfl⟩
  have hSI : Icc t S ⊆ a.I := pa.ord.out htI hP.mem
  have hsI : s ∈ a.I := hSI (Ico_subset_Icc_self hsS)
  have hvI : v ∈ c.I := N28_2Fin.localArc_mem hv.1
  -- the clock of the helper
  obtain ⟨r₀, hr₀, ω, hωs, hT⟩ := (N28_2Fin.matchedIn_iff pa pc hsI hvI).1 hi
  obtain ⟨r₁, hr₁, hrI⟩ : ∃ r₁ ∈ Ico r₀ s, Icc r₁ s ⊆ a.I := by
    obtain ⟨d, hd, hI, -⟩ := pa.arc s hsI
    refine ⟨max r₀ (s - d), ⟨le_max_left _ _, max_lt hr₀ (by linarith)⟩, fun r hr => hI ⟨?_, by linarith [hr.2]⟩⟩
    exact (le_max_right _ _).trans hr.1
  have hsub₁ : Icc r₁ s ⊆ Icc r₀ s := Icc_subset_Icc hr₁.1 le_rfl
  -- the frame
  obtain ⟨D₀, hD₀, hDb, hDV, q₀, q₁, w₀, w₁, hFrm, y₀', hy₀', y₁', hy₁', r₀', hr₀', e0, e1, e2, hvw, hyr, htr, hnot,
    s', hs', y', hy', hyu', hsy, hno, hcase, hcase'⟩ := N28_2P8.exists_frame pa p₀ pc ⟨hP, hsS, hyu, hay, hfirst⟩ (hOV hO) hy hF s₀ s₁
      n₀ n₁ hr₁.2 hrI (hT.cont.mono hsub₁) (hT.mono.mono hsub₁) (fun r hr => hT.pos r (hsub₁ hr)) hωs hv
  have hsy₁ : Icc y₀' y₁' ⊆ Icc y₀ y₁ := Icc_subset_Icc hy₀'.1.le hy₁'.2.le
  have hsr : Icc r₀' s ⊆ Icc r₀ s := Icc_subset_Icc (hr₁.1.trans hr₀'.1.le) le_rfl
  have hy₀I : y₀' ∈ a.I := hF.sub (hsy₁ ⟨le_rfl, (hy₀'.2.trans hy₁'.1).le⟩)
  have C : Cuts a c₀ c σ ω y₀' y₁' r₀' s := ⟨hy₀'.2.trans hy₁'.1, hyr, hr₀'.2, hF.cont.mono hsy₁, hF.mono.mono hsy₁,
    fun r hr => hF.pos r (hsy₁ hr), hT.cont.mono hsr, hT.mono.mono hsr, fun r hr => hT.pos r (hsr hr),
    pa.ord.out hy₀I hsI⟩
  have mr0 : r₀' ∈ Icc r₀' s := ⟨le_rfl, hr₀'.2.le⟩
  have mrs : s ∈ Icc r₀' s := ⟨hr₀'.2.le, le_rfl⟩
  have ms' : s' ∈ Icc r₀' s := Ioc_subset_Icc_self hs'
  have my0 : y₀' ∈ Icc y₀' y₁' := ⟨le_rfl, C.lt.le⟩
  have my1 : y₁' ∈ Icc y₀' y₁' := ⟨C.lt.le, le_rfl⟩
  have my' : y' ∈ Icc y₀' y₁' := Ioo_subset_Icc_self hy'
  have hvq : (w₀ : ℝ) < v := by rw [← e2, ← hωs]; exact C.ωm mr0 mrs hr₀'.2
  have hbank : c₀.pos '' Icc (q₀ : ℝ) q₁ = a.pos '' Icc y₀' y₁' := by
    rw [← e0, ← e1]; exact (image_clock C.σc C.σm C.σp le_rfl C.lt.le le_rfl).2.1
  -- the landing of the pair
  obtain ⟨B, hBo, hBs, cl1, cl2⟩ := hp D₀ hD₀ hDb hDV q₀ q₁ w₀ w₁ hFrm v ⟨hvq, hvw⟩ hnot (σ y')
    ⟨e0 ▸ C.σm my0 my' hy'.1, e1 ▸ C.σm my' my1 hy'.2⟩ (ω s')
    ⟨e2 ▸ C.ωm mr0 ms' hs'.1, hωs ▸ C.ωm.monotoneOn ms' mrs hs'.2⟩
    ((C.σp y' my').trans (hsy.symm.trans (C.ωp s' ms').symm)) (fun x hx => by
      rw [hbank]
      have h1 : c.pos x ∈ a.pos '' Ioo r₀' s' := by
        rw [← (image_clock C.ωc C.ωm C.ωp le_rfl hs'.1.le hs'.2).2.2, e2]; exact mem_image_of_mem _ hx
      obtain ⟨r, hr, h2⟩ := h1
      rw [← h2]; exact hno r hr)
  have hBx : ∀ r ∈ Icc r₀' s, w₀ ≤ ω r → a.pos r ∈ a.pos '' Icc y₀' y₁' → a.pos r ∈ B := fun r hr h1 h2 => by
    refine hBs ⟨hbank ▸ h2, ω r, ⟨h1, ?_⟩, C.ωp r hr⟩
    rw [← hωs]; exact C.ωm.monotoneOn hr mrs hr.2
  have hBs' : a.pos s' ∈ B := hBx s' ms' (e2 ▸ (C.ωm mr0 ms' hs'.1).le) (hsy ▸ mem_image_of_mem _ my')
  have hBs1 : a.pos s ∈ B := hBx s mrs (e2 ▸ (C.ωm mr0 mrs hr₀'.2).le)
    (hay ▸ mem_image_of_mem _ ⟨hy₀'.2.le, hy₁'.1.le⟩)
  -- a neighbourhood with closure in the window of the field
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (O.isOpen.mem_nhds hO)
  have hBn : B ∩ ball (a.pos s) ρ ∈ 𝓝 (a.pos s) := inter_mem (hBo.mem_nhds hBs1) (ball_mem_nhds _ hρ)
  have hcl : ∀ {D : Set ℂ}, D ⊆ B ∩ ball (a.pos s) ρ → closure D ⊆ points O := fun hD =>
    (closure_minimal ((hD.trans inter_subset_right).trans ball_subset_closedBall) isClosed_closedBall).trans hρO
  have hw₀I : (w₀ : ℝ) ∈ c.I := by
    obtain ⟨z, hz, -⟩ := hFrm.reach'
    obtain ⟨_, r, hr, -⟩ := closure_nonempty_iff.1 ⟨z, hz⟩
    exact pc.ord.out hr.1 hvI ⟨hr.2, hvq.le⟩
  have hνI : ∀ {ν τ₂ : ℝ}, (w₀ : ℝ) ≤ ν → τ₂ ≤ w₁ → Icc ν τ₂ ⊆ c.I := fun h1 h2 r hr =>
    pc.ord.out hw₀I hFrm.mem' ⟨h1.trans hr.1, hr.2.trans h2⟩
  have hiS : ∀ {τ : ℝ}, t ≤ τ → InjOn a.pos (Icc τ ((s + S) / 2)) := fun h1 =>
    hP.inj.mono (Icc_subset_Icc h1 (by linarith [hsS.2]))
  have hsS2 : s < (s + S) / 2 := by linarith [hsS.2]
  have harcI : ∀ {z δ : ℝ}, y₀' < z - δ → z + δ ≤ y₁' → Icc (z - δ) (z + δ) ⊆ a.I := fun h1 h2 r hr =>
    C.mem ⟨h1.le.trans hr.1, by linarith [hr.2, C.gap, C.lt']⟩
  by_cases hgap : s = t ∨ ∃ r < s, ∀ w ∈ Ioo r s, a.pos w ∉ a.pos '' Icc u t
  · -- Case 2: the landing is the contact itself
    obtain rfl : s' = s := hgap.elim hcase' hcase
    obtain rfl : y' = y := hP.loop.inj hyu' hyu (hsy.symm.trans hay)
    obtain ⟨m, hm, hm', hmg⟩ : ∃ m < s', r₀' ≤ m ∧ (s' = t ∨ (t ≤ m ∧ ∀ w ∈ Ioo m s', a.pos w ∉ a.pos '' Icc u t)) := by
      rcases hgap with h1 | ⟨m, hm, h1⟩
      · exact ⟨r₀', hr₀'.2, le_rfl, Or.inl h1⟩
      · rcases hsS.1.eq_or_lt with h2 | h2
        · exact ⟨r₀', hr₀'.2, le_rfl, Or.inl h2.symm⟩
        · exact ⟨max m r₀', max_lt hm hr₀'.2, le_max_right _ _, Or.inr ⟨(htr h2).le.trans (le_max_right _ _),
            fun w hw => h1 w ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩⟩⟩
    obtain ⟨δ, hδ, d1, d2, d3, -⟩ := exists_delta hy₀'.2 hy₁'.1 hm one_pos
    obtain ⟨D, hD, hDB, hDbd, N, hNm, i, E, τ, η, χ, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hN a u t S s' y' pa hP hsS
      hyu hay hfirst _ hBn δ hδ (by linarith [C.gap]) (harcI d1 d2)
    obtain rfl : τ = s' := by
      rcases f3.lt_or_eq with h1 | h1
      · exfalso
        rcases hmg with h2 | ⟨h2, h3⟩
        · exact absurd f1 (not_le.2 (h2 ▸ h1))
        · obtain ⟨-, q, hq, -, h4, -⟩ := f5
          exact h3 τ ⟨by linarith, h1⟩ (on_loop pa hP ⟨f1, f3.trans hsS.2.le⟩ hq h4)
      · exact h1
    have hNv := h𝒩 N hNm
    obtain ⟨α, hα⟩ := exists_lift f7.holo f7.bij.injOn
    have hDO : D ⊆ points O := subset_closure.trans (hcl hDB)
    obtain ⟨τ₁, -, hread⟩ := hs τ ⟨by linarith, f3⟩ f5 D hD hDbd (hcl hDB) N hNm i E χ α f7 hα
    have hA := ahead_det pa hP hsS hyu hay.symm (fun h1 => ⟨by
      obtain ⟨m', h2, h3⟩ := hgap.resolve_left h1.ne'
      exact ⟨max m' t, ⟨le_max_right _ _, max_lt h2 h1⟩, fun v hv => h3 v ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩⟩,
      hsep y' τ (hyu.2.trans h1) hay.symm⟩) hNv f7
    have hA' := C.ahead hδ d1 d2 (lt_of_le_of_lt hm' d3) hA f8 f9
    unfold wallOf at hA'
    rw [e0, e1, e2] at hA'
    have hbk : Banked k N E χ α g := by
      obtain ⟨w, d, hw, hb⟩ := hread.banked
      rw [← hg, chart_field hOV hNv f7.holo f7.bij.injOn (fun z hz =>
        hDO (connectedComponentIn_subset _ _ (f7.bij.mapsTo hz)).1) hα] at hb
      exact ⟨w, d, hw, hb⟩
    obtain ⟨τ₂, hτ₂, hread'⟩ := cl1 D hD (hDB.trans inter_subset_left) N hNm i E χ α hA' hα hbk
    refine step_end hk hM hOV hg pa pc hNv hDO f7 hα hread hread' (hνI ?_ hτ₂.2.le) le_rfl hsS2 (hiS f1) f4 f10
      hωs.le hvI ?_ he hi
    · rw [hωs]; exact hvq.le
    · rw [hωs, Icc_self]; exact injOn_singleton _ _
  · -- Case 1: contacts accumulate at `s`
    push Not at hgap
    obtain ⟨hne, hacc⟩ := hgap
    have hts : t < s := lt_of_le_of_ne hsS.1 (Ne.symm hne)
    have htr' := htr hts
    obtain ⟨ε, hε, hnear⟩ := near_time pa hP ⟨hts, hsS.2⟩ hyu hay hy₀'.2
    have hloopt : ∀ {τ : ℝ}, Returns a τ → t ≤ τ → τ ≤ S → a.pos τ ∈ a.pos '' Icc u t := fun h1 h2 h3 => by
      obtain ⟨-, q, hq, -, h4, -⟩ := h1
      exact on_loop pa hP ⟨h2, h3⟩ hq h4
    have hs's : s' < s := by
      obtain ⟨w, hw, y'', hy'', h1⟩ := hacc (max (s - ε) r₀') (max_lt (by linarith) hr₀'.2)
      have hw1 := (le_max_left _ _).trans_lt hw.1
      have hw2 := (le_max_right _ _).trans_lt hw.1
      obtain ⟨h2, h3⟩ := hnear w ⟨hw1, hw.2⟩ (htr'.trans hw2) y'' hy'' h1.symm
      by_contra hcon
      exact hno w ⟨hw2, hw.2.trans_le (not_lt.1 hcon)⟩ ⟨y'', ⟨h2.le, (h3.trans hy₁'.1).le⟩, h1⟩
    have hts' : t < s' := htr'.trans hs'.1
    -- the landing at the first contact
    have hprem : ∃ D' ∈ regions, D' ⊆ B ∧ ∃ N' ∈ 𝒩, ∃ (i' : ℚ × ℚ) (e' : Side) (χ' : ℂ → ℂ),
        Lands D' (c₀.pos '' Ioc (q₀ : ℝ) q₁ ∪ c.pos '' Ioc (w₀ : ℝ) (ω s')) (ratC i') N' e' c.pos (ω s') χ' := by
      obtain ⟨ε', hε', hnear'⟩ := near_time pa hP ⟨hts', hs'.2.trans_lt hsS.2⟩ hyu' hsy hy'.1
      obtain ⟨δ, hδ, d1, d2, d3, d4⟩ := exists_delta hy'.1 hy'.2 hs'.1 hε'
      obtain ⟨D, hD, hDB, -, N, hNm, i, E, τ, η, χ, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hN a u t S s' y' pa hP
        ⟨hts'.le, hs'.2.trans_lt hsS.2⟩ hyu' hsy (fun h1 => absurd h1 hts'.ne') B (hBo.mem_nhds hBs') δ hδ
        (by linarith [C.gap]) (harcI d1 d2)
      obtain rfl : τ = s' := by
        rcases f3.lt_or_eq with h1 | h1
        · exfalso
          obtain ⟨y'', hy'', h2⟩ := hloopt f5 f1 ((f3.trans hs'.2).trans hsS.2.le)
          obtain ⟨h3, h4⟩ := hnear' τ ⟨by linarith, h1⟩ (by linarith) y'' hy'' h2.symm
          exact hno τ ⟨by linarith, h1⟩ ⟨y'', ⟨h3.le, (h4.trans hy'.2).le⟩, h2⟩
        · exact h1
      have hL := C.lands ⟨hs'.1, hs's⟩ d1 d2 d3 f7 f8 f9
      unfold wallOf at hL
      rw [e0, e1, e2] at hL
      exact ⟨D, hD, hDB, N, hNm, i, E, χ, hL⟩
    -- the landing near the contact
    obtain ⟨δ, hδ, d1, d2, d3, d4'⟩ := exists_delta hy₀'.2 hy₁'.1 hs's (lt_min hε hε₀)
    have d4 := d4'.trans (min_le_left _ _)
    have d5 := d4'.trans (min_le_right _ _)
    obtain ⟨D, hD, hDB, hDbd, N, hNm, i, E, τ, η, χ, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hN a u t S s y pa hP hsS
      hyu hay hfirst _ hBn δ hδ (by linarith [C.gap, hs'.1]) (harcI d1 d2)
    have htτ : t < τ := by linarith
    obtain ⟨m, hm, hmg⟩ := f6 htτ
    have hτs : τ < s := by
      refine lt_of_le_of_ne f3 fun h1 => ?_
      obtain ⟨w, hw, h2⟩ := hacc m (h1 ▸ hm.2)
      exact hmg w ⟨hw.1, h1 ▸ hw.2⟩ h2
    have hτr : τ ∈ Ioo r₀' s := ⟨by linarith [hs'.1], hτs⟩
    have hτr' := Ioo_subset_Icc_self hτr
    have hNv := h𝒩 N hNm
    obtain ⟨α, hα⟩ := exists_lift f7.holo f7.bij.injOn
    have hDO : D ⊆ points O := subset_closure.trans (hcl hDB)
    obtain ⟨τ₁, -, hread⟩ := hs τ ⟨by linarith, f3⟩ f5 D hD hDbd (hcl hDB) N hNm i E χ α f7 hα
    have hL := C.lands hτr d1 d2 (hs'.1.trans d3) f7 f8 f9
    unfold wallOf at hL
    rw [e0, e1, e2] at hL
    have hωτv : ω τ < v := hωs ▸ C.ωm hτr' mrs hτs
    have hw₀τ : (w₀ : ℝ) < ω τ := e2 ▸ C.ωm mr0 hτr' hτr.1
    obtain ⟨τ₂, hτ₂, hread'⟩ := cl2 hprem D hD (hDB.trans inter_subset_left) N hNm i E (ω τ)
      ⟨(C.ωm ms' hτr' (by linarith)).le, hωτv.le⟩ (by
        rw [hbank, C.ωp τ hτr']
        obtain ⟨y'', hy'', h2⟩ := hloopt f5 f1 (f3.trans hsS.2.le)
        obtain ⟨h3, h4⟩ := hnear τ ⟨by linarith, hτs⟩ htτ y'' hy'' h2.symm
        exact ⟨y'', ⟨h3.le, (h4.trans hy₁'.1).le⟩, h2⟩) (by
        have hm1 : max m r₀' < τ := max_lt hm.2 hτr.1
        have hmI : max m r₀' ∈ Icc r₀' s := ⟨le_max_right _ _, hm1.le.trans f3⟩
        refine ⟨ω (max m r₀'), ⟨e2 ▸ C.ωm.monotoneOn mr0 hmI hmI.1, C.ωm hmI hτr' hm1⟩, fun x hx => ?_⟩
        have h1 : c.pos x ∈ a.pos '' Ioo (max m r₀') τ := by
          rw [← (image_clock C.ωc C.ωm C.ωp hmI.1 hm1.le f3).2.2]; exact mem_image_of_mem _ hx
        obtain ⟨w, hw, h2⟩ := h1
        rw [hbank, ← h2]
        rintro ⟨x', hx', h3⟩
        have hw1 := (le_max_left _ _).trans_lt hw.1
        have hw2 := (le_max_right _ _).trans_lt hw.1
        have hxw : x' < w := by linarith [hx'.2, C.gap]
        refine hmg w ⟨hw1, hw.2⟩ (on_loop pa hP ⟨by linarith, by linarith [hw.2, hsS.2]⟩ hxw ?_)
        rw [← h3]
        exact subset_closure ⟨x', ⟨C.mem ⟨hx'.1, by linarith [hw.2]⟩, mem_Iic.2 le_rfl⟩, rfl⟩) χ α hL hα
    exact step_end hk hM hOV hg pa pc hNv hDO f7 hα hread hread' (hνI hw₀τ.le hτ₂.2.le) f3 hsS2 (hiS f1) f4 f10
      hωτv.le hvI (hFrm.inj'.mono (Icc_subset_Icc hw₀τ.le hvw.le)) he hi

end IGBlueprint.Lib.N40_3Fin
