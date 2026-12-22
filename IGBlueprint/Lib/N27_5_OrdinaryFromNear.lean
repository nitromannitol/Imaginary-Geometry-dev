import IGBlueprint.Lib.N27_5CrossDefs
import IGBlueprint.Lib.N27_5_OrdinaryReduce
import IGBlueprint.Lib.N27_5_HelperRule
import IGBlueprint.Lib.N27_5Transfer
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_3_Match

/-! 27.5, ordinary pairs: the statement follows from the choice of two
helper rays near each meeting with different arrival sides. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

variable {k s t x : ℝ} {a u : Passage}

/-- Two readings of a germ are readings of each other at all inner times. -/
theorem germ_read {r : ℝ} (hk : flowing k) (g : Germ k a u s r) (hx : g.J ∈ 𝓝 x) :
    SameRead k a u x (g.φ x) := by
  obtain ⟨j, hj, harg⟩ := g.arg
  refine ⟨g.aI, g.ac, g.uI, g.uc, g.J, hx, g.JI, g.φ, rfl,
    fun y hy => g.KI (g.mφ hy), g.sφ, g.cφ, g.pos, fun p hp q hq hpq => ?_⟩
  rw [hj, harg p hp q hq hpq]
  unfold period fullTurn
  ring

/-- A chart reading passes to any passage that reads the same germ. -/
theorem carries_read {C : GateChart} {A : Passage} {i w : ℝ} (hc : C.carries k u i A w)
    (hr : SameRead k a u x i) : C.carries k a x A w := by
  obtain ⟨hga, I, hI, hIu, τ, hτ, hτm, hτs, hτc, hpos, harg⟩ := hc
  obtain ⟨-, -, -, -, J, hJ, hJa, φ, hφ, hφm, hφs, hφc, hφp, hφa⟩ := hr
  have hmem : J ∩ φ ⁻¹' I ∈ 𝓝 x := by
    refine inter_mem hJ ((hφc.continuousAt hJ).preimage_mem_nhds ?_)
    rwa [hφ]
  refine ⟨hga, J ∩ φ ⁻¹' I, hmem, inter_subset_left.trans hJa, τ ∘ φ, ?_,
    fun y hy => hτm hy.2, ?_, ?_, fun y hy => ?_, fun p hp q hq hpq => ?_⟩
  · rw [Function.comp_apply, hφ, hτ]
  · exact fun p hp q hq hpq => hτs hp.2 hq.2 (hφs hp.1 hq.1 hpq)
  · exact hτc.comp (hφc.mono inter_subset_left) fun y hy => hy.2
  · have h := hpos (φ y) hy.2
    rw [hφp y hy.1] at h
    exact h
  · rw [hφa p hp.1 q hq.1 hpq]
    exact harg _ hp.2 _ hq.2 (hφs hp.1 hq.1 hpq)

/-- The carried time lies over the read point. -/
theorem carries_point {C : GateChart} {A : Passage} {w : ℝ} (hc : C.carries k a x A w) :
    A.pos w ∈ points C.cap ∧ C.map (A.pos w) = a.pos x := by
  obtain ⟨-, I, hI, -, τ, hτ, -, -, -, hpos, -⟩ := hc
  have h := hpos x (mem_of_mem_nhds hI)
  rwa [hτ] at h

/-- Positions at two carried times agree when the read points agree. -/
theorem carries_meet {C : GateChart} {O : Window} (hC : C.good O) {b A B : Passage}
    {y w z : ℝ} (ha : C.carries k a x A w) (hb : C.carries k b y B z)
    (hp : a.pos x = b.pos y) : A.pos w = B.pos z := by
  obtain ⟨-, -, -, h4, -⟩ := hC
  obtain ⟨m1, e1⟩ := carries_point ha
  obtain ⟨m2, e2⟩ := carries_point hb
  exact h4 m1 m2 (by rw [e1, e2, hp])

theorem localArc_near (h : a.localArc s) : ∀ᶠ y in 𝓝 s, a.localArc y := by
  obtain ⟨d, hd, hI, hc, hi, hac, haa⟩ := h
  filter_upwards [Ioo_mem_nhds (show s - d/2 < s by linarith) (show s < s + d/2 by linarith)]
    with y hy
  have hsub : Icc (y - d/2) (y + d/2) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  have hsec : secantDomain (Icc (y - d/2) (y + d/2)) ⊆ secantDomain (Icc (s - d) (s + d)) :=
    fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  exact ⟨d/2, by linarith, hsub.trans hI, hc.mono hsub, hi.mono hsub, hac.mono hsec,
    fun p hp => haa p (hsec hp)⟩

/-- A clear arm is simple. -/
theorem arm_inj {l r : ℝ} (h : a.freshInterval l r) : InjOn a.pos (Icc l r) := by
  obtain ⟨-, hI, hf⟩ := h
  have key : ∀ p ∈ Icc l r, ∀ q ∈ Icc l r, p < q → a.pos p ≠ a.pos q := by
    intro p hp q hq hpq he
    refine (hf q hq).2.2 (Ioi p) (Ioi_mem_nhds hpq) (subset_closure ⟨p, ?_, he⟩)
    exact ⟨⟨hI hp, hpq.le⟩, lt_irrefl p⟩
  intro p hp q hq he
  rcases lt_trichotomy p q with h | h | h
  · exact absurd he (key p hp q hq h)
  · exact h
  · exact absurd he.symm (key q hq p hp h)

theorem gap_bounds (hk : flowing k) {d : ℝ}
    (h : d / lam k - 2 ∈ Ioo (crit k) (avoid k)) :
    d ∈ Ioo (-π*chi k) (2*lam k - π*chi k) := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.1.le
  have hl : 0 < lam k := by
    unfold lam InteractingSLE.sleLambda
    exact div_pos Real.pi_pos hs
  have h1 : lam k * (k/2 - 2) = -π*chi k := by
    unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
    field_simp
    rw [hsq]
    ring
  have h2 : lam k * (k/2) = 2*lam k - π*chi k := by
    have : lam k * (k/2) = lam k * (k/2 - 2) + 2 * lam k := by ring
    rw [this, h1]
    ring
  unfold crit avoid at h
  have h3 : k/2 - 2 < d / lam k := by linarith [h.1]
  have h4 : d / lam k < k/2 := by linarith [h.2]
  rw [lt_div_iff₀ hl] at h3
  rw [div_lt_iff₀ hl] at h4
  exact ⟨by rw [← h1]; linarith, by rw [← h2]; linarith⟩

/-- A simple line from the real axis in the closed half plane gives a boundary
passage which is a local arc at every time strictly between zero and one. -/
theorem passage_localArc {k θ x : ℝ} {c : Curve} (hs : c.Simple) (h0 : c.start = realPt x)
    (htr : c.trace ⊆ closure half) (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    ∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).localArc u := by
  have hv : (value (c.run 0)).im = 0 := by
    rw [show c.run 0 = realPt x from h0]
    exact Complex.ofReal_im x
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im := fun t ht =>
    N27_3.im_value_nonneg (htr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩) (hfin t ⟨ht.1.le, ht.2⟩)
  exact (N27_4.boundaryPassage_spec (k := k) (θ := θ) hfin (hs.mono Ico_subset_Icc_self)
    hv him).2.2

/-- The data of one field sample used on a helper pair: bounded gap, the
outcomes, and continuity and local arcs of the two boundary passages. -/
def HelperEvent (k : ℝ) (g : GatePair) : Set HField :=
  {h | N27_3.BoundedGap k g h ∧ N27_3.Outcomes k g h ∧
    ContinuousOn (g.first k h).pos (Ioo 0 1) ∧ ContinuousOn (g.second k h).pos (Ioo 0 1) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, (g.first k h).localArc u) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, (g.second k h).localArc u}

/-- Both boundary passages of a valid gate pair are almost surely continuous. -/
theorem typical_helperEvent {k : ℝ} (hk : flowing k)
    (hg : Typical k (fun g => {h | N27_3.BoundedGap k g h ∧ N27_3.Outcomes k g h})) :
    Typical k (HelperEvent k) := by
  intro g hgv
  filter_upwards [hg g hgv, N27_4.ae_steps_line_simple hk hgv.1 hgv.2.2.1,
    N27_4.ae_steps_line_simple hk hgv.1 hgv.2.2.2] with h h0 h1 h2
  exact ⟨h0.1, h0.2,
    (N27_4.continuousOn_boundaryPassage_pos h1.2.2.2).mono Ioo_subset_Ico_self,
    (N27_4.continuousOn_boundaryPassage_pos h2.2.2.2).mono Ioo_subset_Ico_self,
    passage_localArc h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
    passage_localArc h2.1 h2.2.1 h2.2.2.1 h2.2.2.2⟩

/-- One trial: it gives the conclusion, or it shows a crossing of the two
rays inside the prescribed sets, while near `(s,t)` they do not cross. -/
theorem trial {T : GatePair → Set HField} (hk : flowing k) (hone : RuleOfOne k)
    (hchart : ChartFacts k) (hmerge : Merged k) {D V : Window} (hV : V ≤ D)
    (H : Fld D) {a b u v : Passage} {s t : ℝ} {N M : Set ℝ}
    (hfr : a.freshAt b s t) (hD : a.pos s ∈ points D) (hns : ¬ a.sameIn b s t)
    (hrule : ∀ l r m n T' s' t', N27_3.ClearPair V u v l r m n → s' ∈ Ioo l T' → T' < r →
      t' ∈ Ioo m n → u.firstAt v T' s' t' → u.pos s' ∈ points D → LocalRule k T H u v s' t')
    (hpers : ∀ s t, u.freshAt v s t → u.matchedIn v k s t → u.matchedOut v k s t)
    (hnear : ∀ l r m n T' s' t', N27_3.ClearPair V u v l r m n → s' ∈ Ioo l T' → T' < r →
      t' ∈ Ioo m n → u.firstAt v T' s' t' → ∀ d' ∈ Ioo l s',
      NearPacket k (fun g => T g ∩ HelperEvent k g) (restrictField V H) u v l r m n T' s' t' d')
    (htr : TrialPair k V a b u v s t N M)
    (hNloc : ∀ x ∈ N, a.localArc x) (hMloc : ∀ y ∈ M, b.localArc y) :
    (RealizedPair k T H a b s t ∧ a.rule b k s t) ∨
    ((∃ x ∈ N, ∃ y ∈ M, ∃ e, a.crossesAt b x y e) ∧
      ∃ N' ∈ 𝓝 s, ∃ M' ∈ 𝓝 t, (∀ x ∈ N', a.localArc x) ∧ (∀ y ∈ M', b.localArc y) ∧
        ∀ x ∈ N', ∀ y ∈ M', ∀ e, ¬ a.crossesAt b x y e) := by
  obtain ⟨l, r, m, n, T', S, W, s₀, t₀, hcl, ⟨hS, hau, hNa⟩, ⟨hW, hbv, hMb⟩,
    hST, hTr, htW, hs₀, ht₀, hfirst, hex⟩ := htr
  have huS : u.pos S = a.pos s := by
    obtain ⟨-, -, -, -, J, hJ, -, φ, hφ, -, -, -, hp, -⟩ := hau
    rw [← hφ]
    exact hp s (mem_of_mem_nhds hJ)
  have hvW : v.pos W = b.pos t := by
    obtain ⟨-, -, -, -, J, hJ, -, φ, hφ, -, -, -, hp, -⟩ := hbv
    rw [← hφ]
    exact hp t (mem_of_mem_nhds hJ)
  have hmeet : u.pos S = v.pos W := by rw [huS, hvW, hfr.2.2]
  have hui := arm_inj hcl.1.1
  have hvi := arm_inj hcl.2.1.1
  have hs₀r : s₀ ∈ Icc l r := ⟨hs₀.1.le, (hs₀.2.trans hTr).le⟩
  have hSr : S ∈ Icc l r := Ioo_subset_Icc_self hS
  have hfirst' := freshAt_of_firstAt hfirst
  have hab : a.pairedAt b s t := ⟨hfr.1.1, hfr.2.1.1, hfr.2.2⟩
  rcases htW.eq_or_lt with htW' | htW'
  · have hsS : s₀ = S := by
      refine hui hs₀r hSr ?_
      rw [hmeet, ← htW', hfirst'.2.2]
    subst hsS htW'
    have hloc := hrule l r m n T' s₀ t₀ hcl hs₀ hTr ht₀ hfirst (huS ▸ hD)
    have hcopy : Copy k T H a b s t :=
      ⟨D, u, v, s₀, t₀, le_rfl, hfirst', hau, hbv, by rw [N21_2.restrictField_self]; exact hloc⟩
    exact Or.inl ((transfer hk hab hcopy).2.1 hns)
  have hSs : S ≠ s₀ := by
    intro e
    have : v.pos t₀ = v.pos W := by rw [← hfirst'.2.2, ← e, hmeet]
    exact htW'.ne (hvi (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hW) this)
  obtain ⟨d', hd'l, hd'⟩ := exists_between (lt_min hs₀.1 hS.1)
  have hd's : d' < s₀ := hd'.trans_le (min_le_left _ _)
  have hd'S : d' < S := hd'.trans_le (min_le_right _ _)
  obtain ⟨g, H', C, e, f, j, u₁, v₁, hg, ⟨hTg, hgap, hout, hcf, hcs, hlf, hls⟩, hC, hcoo, hu₁, hv₁, hfu, hfv,
    hor⟩ := hnear l r m n T' s₀ t₀ hcl hs₀ hTr ht₀ hfirst d' ⟨hd'l, hd's⟩
  have hs₀u : s₀ ∈ Ioo u₁ r := ⟨hu₁.2.trans hd's, hs₀.2.trans hTr⟩
  have hSu : S ∈ Ioo u₁ r := ⟨hu₁.2.trans hd'S, hS.2⟩
  have ht₀v : t₀ ∈ Ioo v₁ n := ⟨hv₁.2, ht₀.2⟩
  have hWv : W ∈ Ioo v₁ n := ⟨hv₁.2.trans htW', hW.2⟩
  obtain ⟨hC', heq⟩ := enlarge_read hV hC k H
  have hcar : ∀ {x y p q : ℝ}, p ∈ Ioo u₁ r → q ∈ Ioo v₁ n → SameRead k a u x p →
      SameRead k b v y q → C.carries k a x (g.first k H') (f p) ∧
        C.carries k b y (g.second k H') (j q) :=
    fun hp hq h1 h2 => ⟨carries_read (hfu.2.2 _ hp) h1, carries_read (hfv.2.2 _ hq) h2⟩
  have hreal : RealizedPair k T H a b s t := by
    obtain ⟨h1, h2⟩ := hcar hSu hWv hau hbv
    exact ⟨g, H', C, hg, hTg, hC', heq.symm.trans hcoo, ⟨_, h1⟩, ⟨_, h2⟩⟩
  have hsign := hout e (f T') (f s₀) (j t₀) hor
  have hbound := gap_bounds hk (hgap e (f T') (f s₀) (j t₀) hor)
  rcases lt_trichotomy (e.sign * g.height k) 0 with hΔ | hΔ | hΔ
  · obtain ⟨hcross, huniq⟩ := hsign.1 hΔ
    obtain ⟨x, hx, hxr⟩ := hNa s₀ ⟨hs₀.1, hs₀.2.trans hTr⟩
    obtain ⟨y, hy, hyr⟩ := hMb t₀ ht₀
    have hxy : a.pairedAt b x y → a.crossesAt b x y e := fun hp => by
      obtain ⟨h1, h2⟩ := hcar hs₀u ht₀v hxr hyr
      exact ((hchart C D hC' a b _ _ x y _ _ hau.1 hau.2.1 hbv.1 hbv.2.1 h1 h2 hp).1 e).1 hcross
    have hposxy : a.pos x = b.pos y := by
      obtain ⟨-, -, -, -, J, hJ, -, φ, hφ, -, -, -, hp, -⟩ := hxr
      obtain ⟨-, -, -, -, K, hK, -, ψ, hψ, -, -, -, hq, -⟩ := hyr
      have h1 := hp x (mem_of_mem_nhds hJ)
      have h2 := hq y (mem_of_mem_nhds hK)
      rw [hφ] at h1
      rw [hψ] at h2
      rw [← h1, ← h2, hfirst'.2.2]
    obtain ⟨gs⟩ := Germ.nonempty hk hau hfr.1.1 (hcl.1.1.2.2 S hSr).1
    obtain ⟨gt⟩ := Germ.nonempty hk hbv hfr.2.1.1 (hcl.2.1.1.2.2 W (Ioo_subset_Icc_self hW)).1
    set N' : Set ℝ := {x | a.localArc x ∧ gs.J ∈ 𝓝 x ∧ gs.φ x ∈ Ioo u₁ r \ {s₀}} with hN'
    set M' : Set ℝ := {y | b.localArc y ∧ gt.J ∈ 𝓝 y ∧ gt.φ y ∈ Ioo v₁ n} with hM'
    have hN'm : N' ∈ 𝓝 s := by
      refine (localArc_near hfr.1.1).and ((eventually_mem_nhds_iff.2 gs.hJ).and ?_)
      refine (gs.continuousAt_φ gs.hJ).preimage_mem_nhds ?_
      rw [gs.φs]
      exact inter_mem (Ioo_mem_nhds hSu.1 hSu.2) (isOpen_compl_singleton.mem_nhds hSs)
    have hM'm : M' ∈ 𝓝 t := by
      refine (localArc_near hfr.2.1.1).and ((eventually_mem_nhds_iff.2 gt.hJ).and ?_)
      refine (gt.continuousAt_φ gt.hJ).preimage_mem_nhds ?_
      rw [gt.φs]
      exact Ioo_mem_nhds hWv.1 hWv.2
    have hno : ∀ x ∈ N', ∀ y ∈ M', ∀ e', ¬ a.crossesAt b x y e' := by
      intro x hx y hy e' hc
      obtain ⟨h1, h2⟩ := hcar hx.2.2.1 hy.2.2 (germ_read hk gs hx.2.1) (germ_read hk gt hy.2.1)
      have hpair : (g.first k H').pairedAt (g.second k H') (f (gs.φ x)) (j (gt.φ y)) :=
        ⟨hlf _ ⟨h1.1.1, h1.1.2.1⟩, hls _ ⟨h2.1.1, h2.1.2.1⟩, carries_meet hC' h1 h2 hc.1.2.2⟩
      have hA := ((hchart C D hC' a b _ _ x y _ _ hau.1 hau.2.1 hbv.1 hbv.2.1 h1 h2 hc.1).1
        e').2 hpair hc
      have hmem : (f (gs.φ x), j (gt.φ y)) ∈ (g.first k H').gateContacts (g.second k H') :=
        ⟨h1.1, h2.1, hA.1.2.2⟩
      have hne : (f (gs.φ x), j (gt.φ y)) ≠ (f s₀, j t₀) := by
        intro e1
        exact hx.2.2.2 (hfu.1.injOn hx.2.2.1 hs₀u (Prod.mk.inj e1).1)
      exact huniq _ hmem hne ⟨e', hA⟩
    refine Or.inr ⟨⟨x, hx, y, hy, e, ?_⟩, N', hN'm, M', hM'm, fun x h => h.1, fun y h => h.1, hno⟩
    exact hxy ⟨hNloc x hx, hMloc y hy, hposxy⟩
  · have hm := hsign.2.1 hΔ
    have h1 := hfu.2.2 s₀ hs₀u
    have h2 := hfv.2.2 t₀ ht₀v
    have hp : u.pairedAt v s₀ t₀ := ⟨hfirst'.1.1, hfirst'.2.1.1, hfirst'.2.2⟩
    have hmo := (hchart C D hC' u v _ _ s₀ t₀ _ _ hau.2.2.1 hau.2.2.2.1 hbv.2.2.1 hbv.2.2.2.1
      h1 h2 hp).2.2.2.2 ordConnected_Ioo hcf ordConnected_Ioo hcs hm
    have hsame := hmerge V u v l r m n T' s₀ t₀ S W hau.2.2.1 hau.2.2.2.1 hbv.2.2.1 hbv.2.2.2.1
      hcl hpers hs₀ hTr ht₀ hfirst hmo hS htW' hW.2 hmeet hex
    obtain ⟨gs⟩ := Germ.nonempty hk hau hfr.1.1 (hcl.1.1.2.2 S hSr).1
    obtain ⟨gt⟩ := Germ.nonempty hk hbv hfr.2.1.1 (hcl.2.1.1.2.2 W (Ioo_subset_Icc_self hW)).1
    exact absurd (Germ.sameIn gs.symm gt.symm hsame) hns
  · have h1 := (hcar hSu hWv hau hbv).1
    have h2 := (hcar hSu hWv hau hbv).2
    have hfacts := hchart C D hC' a b _ _ s t _ _ hau.1 hau.2.1 hbv.1 hbv.2.1 h1 h2 hab
    have hmem : (f S, j W) ∈ (g.first k H').gateContacts (g.second k H') :=
      ⟨h1.1, h2.1, carries_meet hC' h1 h2 hfr.2.2⟩
    have hΔ' : 0 < e.sign * (g.height k) := hΔ
    have horder := hsign.2.2 hΔ' _ hmem
    refine Or.inl ⟨hreal, hone a b s t (g.height k) e hau.1 hau.2.1 hbv.1 hbv.2.1
      (hfacts.2.2.1 _ _ horder.2.1) hbound (fun h => absurd h (not_lt.2 hΔ.le))
      (fun h => absurd h hΔ.ne') fun _ => ⟨hfacts.2.1 _ horder.1, hfacts.2.2.2.1 horder.2.2.1⟩⟩

theorem ordinary_of_nearSelection {k : ℝ} (hk : flowing k) (hB : Banks k)
    (hfi : N27_3.First k) (hco : N27_3.ContinueAt k) (hjn : JointNear k)
    (hone : RuleOfOne k) (hchart : ChartFacts k) (hmerge : Merged k)
    {T : GatePair → Set HField} (hT : Typical k T)
    (hg : Typical k (fun g => {h | N27_3.BoundedGap k g h ∧ N27_3.Outcomes k g h}))
    (hsel : NearSelection k) : Ordinary k T := by
  have hj : N27_3.Joint k := by
    intro Ω _ d P z θ h γ ho E hE V hV hc hn
    filter_upwards [hjn d P z θ h γ ho E hE V hV hc hn] with x hx
    intro a l r m n T s t hcl hs hTr ht hfirst
    have h1 : l < (l+s)/2 := by linarith [hs.1]
    have h2 : (l+s)/2 < s := by linarith [hs.1]
    obtain ⟨g, H', C, e, f, j, u, v, hgv, hE', hC, hcoo, hu, hv, hfa, hfb, hor⟩ :=
      hx l r m n T s t hcl hs hTr ht hfirst ((l+s)/2) ⟨h1, h2⟩
    exact ⟨g, H', C, e, f, j, u, v, hgv, hE', hC, hcoo, ⟨hu.1, hu.2.trans h2⟩, hv, hfa, hfb, hor⟩
  suffices hcross : CrossSides k T by
    intro X inst μ U D h z θ γ hU hD hDU hf hd
    exact ordinary_of_cross (T := T) hk hB hfi hco hcross μ U D h z θ γ hU hD hDU hf hd
  intro X inst μ U D h z θ γ hU hD hDU hf hd
  have hDU' : points D ⊆ points U := subset_closure.trans hDU.2
  have hDU'' : D ≤ U := fun w hw => hDU' hw
  obtain ⟨Vs, hV, hs'⟩ := hsel μ U D h z θ γ hU hD hDU hf hd
  have hE : Typical k (fun g => T g ∩ HelperEvent k g) := by
    intro g hgv
    filter_upwards [hT g hgv, typical_helperEvent hk hg g hgv] with y h1 h2
    exact ⟨h1, h2⟩
  have h3 := helper_rule hk hB hfi hco hj hT μ U D h z θ γ hU hDU' hf Vs hV
  have h4 : ∀ᵐ x ∂μ, ∀ p q : ℕ,
      let u := Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0)
      let v := Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1)
      (∀ s t, u.freshAt v s t → u.matchedIn v k s t → u.matchedOut v k s t) ∧
      ∀ i l r m n T' s t, N27_3.ClearPair (Vs i) u v l r m n → s ∈ Ioo l T' → T' < r →
        t ∈ Ioo m n → u.firstAt v T' s t → ∀ d' ∈ Ioo l s,
        NearPacket k (fun g => T g ∩ HelperEvent k g)
          (restrictField (Vs i) (h x)) u v l r m n T' s t d' := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    have hfinj : Function.Injective (fun i : Fin 2 => (i, ![p,q] i)) :=
      fun _ _ e => (Prod.mk.inj e).1
    have hF := family_select hf (fun i : Fin 2 => (i, ![p,q] i)) hfinj
    have hpair := hco (Background.proper U (fun _ => 0)) μ _ _ h _ hF
    have hjoint := ae_all_iff.2 fun i : ℕ =>
      hjn (Background.proper U (fun _ => 0)) μ _ _ h _ hF _ hE (Vs i)
        ((hV i).1.trans hDU'') (hV i).2.1 (hV i).2.2
    filter_upwards [hpair, hjoint] with x hx hy
    exact ⟨hx, fun i => hy i⟩
  filter_upwards [h3, h4, hs'] with x hx hy hz
  intro a b s t hfr hpos hns
  have step : ∀ N ∈ 𝓝 s, ∀ M ∈ 𝓝 t,
      (RealizedPair k T (restrictField D (h x)) a b s t ∧ a.rule b k s t) ∨
      ((∃ y ∈ N, ∃ w ∈ M, ∃ e, a.crossesAt b y w e) ∧
        ∃ N' ∈ 𝓝 s, ∃ M' ∈ 𝓝 t, (∀ y ∈ N', a.localArc y) ∧ (∀ w ∈ M', b.localArc w) ∧
          ∀ y ∈ N', ∀ w ∈ M', ∀ e, ¬ a.crossesAt b y w e) := by
    intro N hN M hM
    obtain ⟨p, q, i, htr⟩ := hz s t hfr hpos hns (N ∩ {y | a.localArc y})
      (inter_mem hN (localArc_near hfr.1.1)) (M ∩ {y | b.localArc y})
      (inter_mem hM (localArc_near hfr.2.1.1))
    have htrans : restrictField (Vs i) (restrictField D (h x)) = restrictField (Vs i) (h x) :=
      N21_2.restrictField_trans (hV i).1 hDU'' (h x)
    have h5 := trial (T := T) hk hone hchart hmerge (hV i).1 (restrictField D (h x)) hfr hpos hns
      (hx p q i) (hy p q).1 (by rw [htrans]; exact (hy p q).2 i) htr
      (fun _ h => h.2) (fun _ h => h.2)
    exact h5.imp_right fun ⟨⟨y, hy, w, hw, hc⟩, hrest⟩ => ⟨⟨y, hy.1, w, hw.1, hc⟩, hrest⟩
  rcases step univ univ_mem univ univ_mem with h1 | ⟨-, N', hN', M', hM', -, -, hno⟩
  · exact h1
  rcases step N' hN' M' hM' with h2 | ⟨⟨y, hy', w, hw, e, hc⟩, -⟩
  · exact h2
  exact absurd hc (hno y hy' w hw e)

end IGBlueprint.Lib.N27_5
