import IGBlueprint.Lib.N79_1SndJExtends

/-! ## `LineContactStopped` and `StartHitStopped` (man-w8): root over one statement, `MeetKeeps` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin
open scoped NNReal ENNReal Real Classical

/-- **The contact statement, weak form.** A stopped line 2 of `I` and an edge line of `J` which have run along a common
arc up to a point of the inner edge go on together from it. -/
def MeetOn (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

/-- **The contact statement at the start.** The same for two curves which start at one point of the inner edge. -/
def MeetStart (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i →
      H.run 0 = (lineOf p J (restrictField J.window h) true (.inr i)).run 0 → H.run 0 ∈ J.base →
        ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
          H.run '' Icc 0 u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc 0 v

/-- Two curves with a common initial arc, running after it along arcs of `C` and `D`, go on together if `C` and `D` do
at that point. (The step inside `nested_of_pieces`, with its no-branching hypothesis only there.) -/
theorem go_on {A B C D : Curve} (hA : A.Simple) (hB : B.Simple) (hC : C.Simple) (hD : D.Simple) (h0 : A.run 0 = B.run 0)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : A.run s = B.run t)
    (he : A.run '' Icc 0 s = B.run '' Icc 0 t) {a b a' b' : ℝ} (ha : 0 ≤ a) (has : a < s) (hsb : s < b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hat : a' < t) (htb : t < b') (hb' : b' ≤ 1) (hpA : (A.part a b).subarc C)
    (hpB : (B.part a' b').subarc D)
    (hnb : ∀ p0 p q0 q : ℝ, 0 ≤ p0 → p0 < p → p < 1 → 0 ≤ q0 → q0 < q → q < 1 →
      C.run '' Icc p0 p = D.run '' Icc q0 q → C.run p0 = D.run q0 → C.run p = A.run s →
        ∃ u ∈ Ioc p 1, ∃ v ∈ Ioc q 1, C.run '' Icc p u = D.run '' Icc q v) :
    ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, A.run '' Icc s u = B.run '' Icc t v := by
  obtain ⟨p, q, hp, _, hq, _, g, _, hgb, hgc, hgm, hgmap, hgR, hgim⟩ :=
    piece_change hA hC ha (has.trans hsb) hb hpA
  obtain ⟨p', q', hp', _, hq', _, g', _, hgb', hgc', hgm', hgmap', hgR', hgim'⟩ :=
    piece_change hB hD ha' (hat.trans htb) hb' hpB
  -- the change of time between the common initial arcs
  obtain ⟨σ, _, hσt, _, hσm, hσmap, hσB, hσim⟩ :=
    arc_change hA hB le_rfl hs.1.le hs.2.le le_rfl ht.1.le ht.2.le he h0
  -- a time `x` before `s` with `x` in the piece of `A` and `σ x` in the piece of `B`
  obtain ⟨y0, hy0, hy0t⟩ := exists_between (max_lt hat ht.1)
  have hy0' : B.run y0 ∈ A.run '' Icc 0 s :=
    he.symm ▸ mem_image_of_mem _ ⟨(le_max_right a' 0).trans hy0.le, hy0t.le⟩
  obtain ⟨x1, hx1, ex1⟩ := hy0'
  have hσx1 : σ x1 = y0 :=
    hB ⟨(hσmap hx1).1, (hσmap hx1).2.trans ht.2.le⟩
      ⟨(le_max_right a' 0).trans hy0.le, hy0t.le.trans ht.2.le⟩ (by rw [hσB x1 hx1, ex1])
  have hx1s : x1 < s := by
    refine hx1.2.lt_of_ne fun h => ?_
    rw [h, hσt] at hσx1
    exact hy0t.ne' hσx1
  obtain ⟨x, hx, hxs⟩ := exists_between (max_lt hx1s has)
  have hx0 : 0 ≤ x := hx1.1.trans ((le_max_left _ _).trans hx.le)
  have hxa : a ≤ x := (le_max_right _ _).trans hx.le
  have hxI : x ∈ Icc (0 : ℝ) s := ⟨hx0, hxs.le⟩
  have hsI : s ∈ Icc (0 : ℝ) s := ⟨hs.1.le, le_rfl⟩
  have hσx : y0 < σ x := hσx1 ▸ hσm hx1 hxI ((le_max_left _ _).trans_lt hx)
  have hσxa : a' ≤ σ x := (le_max_left a' 0).trans (hy0.le.trans hσx.le)
  have hσxt : σ x < t := hσt ▸ hσm hxI hsI hxs
  have hσx0 : 0 ≤ σ x := (hσmap hxI).1
  -- the arcs from `x` to `s`
  have hcommon : A.run '' Icc x s = B.run '' Icc (σ x) t := by
    have h := arc_change hA hB hx0 hxs.le hs.2.le hσx0 hσxt.le ht.2.le
    have key : A.run '' Icc x s = B.run '' Icc (σ x) t := by
      apply Set.eq_of_subset_of_subset
      · rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ Icc (0 : ℝ) s := ⟨hx0.trans hy.1, hy.2⟩
        exact ⟨σ y, ⟨hσm.monotoneOn hxI hy' hy.1, (hσmap hy').2⟩, hσB y hy'⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : B.run z ∈ A.run '' Icc 0 s := he.symm ▸ mem_image_of_mem _ ⟨hσx0.trans hz.1, hz.2⟩
        obtain ⟨y, hy, ey⟩ := hz'
        have hσy : σ y = z :=
          hB ⟨(hσmap hy).1, (hσmap hy).2.trans ht.2.le⟩ ⟨hσx0.trans hz.1, hz.2.trans ht.2.le⟩
            (by rw [hσB y hy, ey])
        refine ⟨y, ⟨?_, hy.2⟩, ey⟩
        by_contra hyx
        have := hσm hy hxI (not_le.1 hyx)
        rw [hσy] at this
        exact absurd hz.1 (not_le.2 this)
    exact key
  have hxmem : x ∈ Icc a b := ⟨hxa, hxs.le.trans hsb.le⟩
  have hsmem : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hσxmem : σ x ∈ Icc a' b' := ⟨hσxa, hσxt.le.trans htb.le⟩
  have htmem : t ∈ Icc a' b' := ⟨hat.le, htb.le⟩
  have hg0 : 0 ≤ g x := hp.trans (hgmap hxmem).1
  have hg0' : 0 ≤ g' (σ x) := hp'.trans (hgmap' hσxmem).1
  have hgxs : g x < g s := hgm hxmem hsmem hxs
  have hgxt : g' (σ x) < g' t := hgm' hσxmem htmem hσxt
  have hbmem : b ∈ Icc a b := ⟨(has.trans hsb).le, le_rfl⟩
  have hbmem' : b' ∈ Icc a' b' := ⟨(hat.trans htb).le, le_rfl⟩
  have hgsq : g s < q := hgb ▸ hgm hsmem hbmem hsb
  have hgtq : g' t < q' := hgb' ▸ hgm' htmem hbmem' htb
  -- images of the arcs from `x` in the members of the family
  have harc : ∀ {C S : Curve} {c d : ℝ} {k : ℝ → ℝ}, StrictMonoOn k (Icc c d) → ContinuousOn k (Icc c d) →
      (∀ z ∈ Icc c d, S.run (k z) = C.run z) → ∀ z w : ℝ, z ∈ Icc c d → w ∈ Icc c d → z ≤ w →
      C.run '' Icc z w = S.run '' Icc (k z) (k w) := by
    intro C S c d k hkm hkc hkR z w hz hw hzw
    have hsub : Icc z w ⊆ Icc c d := Icc_subset_Icc hz.1 hw.2
    rw [← (hkc.mono hsub).image_Icc_of_monotoneOn hzw (hkm.monotoneOn.mono hsub), image_image]
    exact image_congr fun y hy => (hkR y (hsub hy)).symm
  have e1 : C.run '' Icc (g x) (g s) = D.run '' Icc (g' (σ x)) (g' t) := by
    rw [← harc hgm hgc hgR x s hxmem hsmem hxs.le, ← harc hgm' hgc' hgR' (σ x) t hσxmem htmem hσxt.le, hcommon]
  have e0 : C.run (g x) = D.run (g' (σ x)) := by
    rw [hgR x hxmem, hgR' (σ x) hσxmem, hσB x hxI]
  obtain ⟨u, hu, v, hv, huv⟩ := hnb _ _ _ _ hg0 hgxs (hgsq.trans_le hq) hg0' hgxt (hgtq.trans_le hq') e1 e0 (hgR s hsmem)
  have hend : C.run (g s) = D.run (g' t) := by rw [hgR s hsmem, hgR' t htmem, hst]
  -- shorten until both arcs lie in the pieces
  obtain ⟨τ, _, _, hτc, hτm, hτmap, _, hτim⟩ :=
    arc_change hC hD (hp.trans (hgmap hsmem).1) hu.1.le hu.2 (hp'.trans (hgmap' htmem).1) hv.1.le hv.2 huv hend
  set u1 := min u q with hu1
  have hu1s : g s < u1 := lt_min hu.1 hgsq
  have hu1I : u1 ∈ Icc (g s) u := ⟨hu1s.le, min_le_left _ _⟩
  have hsI' : g s ∈ Icc (g s) u := left_mem_Icc.2 hu.1.le
  have hτs : τ (g s) = g' t := by
    obtain ⟨τ', h1, _⟩ := arc_change hC hD (hp.trans (hgmap hsmem).1) hu.1.le hu.2
      (hp'.trans (hgmap' htmem).1) hv.1.le hv.2 huv hend
    have h2 := hτim (g s) hsI'
    rw [Icc_self, image_singleton] at h2
    have h3 : D.run (τ (g s)) ∈ ({C.run (g s)} : Set Sph) :=
      h2 ▸ mem_image_of_mem _ (right_mem_Icc.2 (hτmap hsI').1)
    rw [mem_singleton_iff, hend] at h3
    have h4 := hτmap hsI'
    exact hD ⟨(hp'.trans (hgmap' htmem).1).trans h4.1, h4.2.trans hv.2⟩
      ⟨hp'.trans (hgmap' htmem).1, hv.1.le.trans hv.2⟩ h3
  have hτu1 : g' t < τ u1 := hτs ▸ hτm hsI' hu1I hu1s
  set v1 := min (τ u1) q' with hv1
  have hv1t : g' t < v1 := lt_min hτu1 hgtq
  have hτimg : τ '' Icc (g s) u1 = Icc (g' t) (τ u1) := by
    rw [← hτs]
    exact (hτc.mono (Icc_subset_Icc_right hu1I.2)).image_Icc_of_monotoneOn hu1s.le
      (hτm.monotoneOn.mono (Icc_subset_Icc_right hu1I.2))
  have hv1mem : v1 ∈ τ '' Icc (g s) u1 := hτimg ▸ ⟨hv1t.le, min_le_left _ _⟩
  obtain ⟨u2, hu2, eu2⟩ := hv1mem
  have hu2I : u2 ∈ Icc (g s) u := ⟨hu2.1, hu2.2.trans hu1I.2⟩
  have hu2s : g s < u2 := by
    refine hu2.1.lt_of_ne fun h => ?_
    rw [← h, hτs] at eu2
    exact hv1t.ne eu2
  have hfin : C.run '' Icc (g s) u2 = D.run '' Icc (g' t) v1 := eu2 ▸ hτim u2 hu2I
  -- pull back to `A` and `B`
  have hgimg : g '' Icc s b = Icc (g s) q := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left has.le
    rw [← hgb]
    exact (hgc.mono hsub).image_Icc_of_monotoneOn hsb.le (hgm.monotoneOn.mono hsub)
  have hgimg' : g' '' Icc t b' = Icc (g' t) q' := by
    have hsub : Icc t b' ⊆ Icc a' b' := Icc_subset_Icc_left hat.le
    rw [← hgb']
    exact (hgc'.mono hsub).image_Icc_of_monotoneOn htb.le (hgm'.monotoneOn.mono hsub)
  have hu2q : u2 ∈ g '' Icc s b := hgimg ▸ ⟨hu2.1, hu2.2.trans (min_le_right _ _)⟩
  have hv1q : v1 ∈ g' '' Icc t b' := hgimg' ▸ ⟨hv1t.le, min_le_right _ _⟩
  obtain ⟨x2, hx2, ex2⟩ := hu2q
  obtain ⟨y2, hy2, ey2⟩ := hv1q
  have hx2s : s < x2 := hx2.1.lt_of_ne fun h => by rw [← h] at ex2; exact hu2s.ne ex2
  have hy2t : t < y2 := hy2.1.lt_of_ne fun h => by rw [← h] at ey2; exact hv1t.ne ey2
  refine ⟨x2, ⟨hx2s, hx2.2.trans hb⟩, y2, ⟨hy2t, hy2.2.trans hb'⟩, ?_⟩
  rw [harc hgm hgc hgR s x2 hsmem ⟨has.le.trans hx2.1, hx2.2⟩ hx2.1,
    harc hgm' hgc' hgR' t y2 htmem ⟨hat.le.trans hy2.1, hy2.2⟩ hy2.1, ex2, ey2, hfin]

/-- A stopped line 2 of `J` begins along an edge line from the force mark. -/
theorem startsOnEdge_of_lineBefore {p : PairParameters} {J : AnnularCut} {h : Fld J.window} {B : Curve}
    (hB : J.lineBefore p h true B) :
    ∃ (c ε : ℚ) (b : ℝ), EdgeOk p J true (c,ε,J.force) ∧ 0 < b ∧ b ≤ 1 ∧ (B.part 0 b).subarc (forceLine p J h c ε) := by
  have h0 : B.run 0 ∈ J.base := by
    have e : B.run 0 = J.start true := hB.2.1
    rw [e]
    exact start_mem_base J
  obtain ⟨c, ε, y, a, b, hε, d2, hy, hcase, hr, htb, hb, hsub⟩ := hB.2.2.2.2.2 0 ⟨le_rfl, one_pos⟩ h0
  rcases hcase with ⟨-, ha0, hyf⟩ | ⟨ha, hat, -⟩
  swap
  · exact absurd (ha.trans hat) (lt_irrefl _)
  simp only [if_true] at hyf
  subst ha0 hyf
  exact ⟨c, ε, b, ⟨hε, d2, hy, Or.inl rfl, hr⟩, htb, hb.le, hsub⟩

/-- A curve in the strip and on the inner edge stays a definite distance from the outer circle. -/
theorem level_above {J : AnnularCut} (hm : 0 < J.modulus) {H : Curve} (htr : H.trace ⊆ J.strip ∪ J.base) :
    ∃ n : ℕ, 1/((n:ℝ)+1) < J.modulus ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, H.run t = pt w → w.re < J.modulus - 1/((n:ℝ)+1) := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Ico 0 J.modulus} with hS
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, H.run t ∈ pt '' S := by
    intro t ht
    have h1 : H.run t ∈ H.trace := ⟨t, ht, rfl⟩
    rcases htr h1 with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, ⟨hz.1.le, hz.2⟩, e⟩
    · have hz' : z.re = 0 := hz
      exact ⟨z, ⟨hz'.ge, hz' ▸ hm⟩, e⟩
  have hc : ContinuousOn (fun t => (value (H.run t)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((cont_value S).comp (IGBlueprint.Lib.N17_2Window.continuous_run H).continuousOn fun t ht => mem t ht)
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc
  have val : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, H.run t = pt w → (value (H.run t)).re = w.re := by
    intro t _ w e
    rw [e]
    rfl
  obtain ⟨z0, hz0, e0⟩ := mem t0 ht0
  have v0 : (value (H.run t0)).re = z0.re := val t0 ht0 z0 e0.symm
  have h00 : (0 : ℝ) ≤ (value (H.run t0)).re := v0 ▸ hz0.1
  have h01 : (value (H.run t0)).re < J.modulus := v0 ▸ hz0.2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < J.modulus - (value (H.run t0)).re by linarith)
  refine ⟨n, by linarith, fun t ht w e => ?_⟩
  have h1 : (value (H.run t)).re ≤ (value (H.run t0)).re := hmax ht
  rw [val t ht w e] at h1
  linarith

/-- **The rest of line 2 of `I` is a prefix of a stopped line 2 of `J`.** This is `TailExtends` for stopped lines. -/
theorem tailPrefixStopped_of (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h1 : TailRayedStopped p) (h3 : RaysNoBranch p) (h4 : EdgesNest p) (h5 : TailBeginsStopped p) (hK : MeetOn p) :
    AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
      ∀ H, IsStoppedTail I J Φc A H → ∃ B, J.lineBefore p (restrictField J.window h) true B ∧ H.Prefix B := by
  intro I good s hs K hKg
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hKg.2.2.2.1
  filter_upwards [prob, h1 I good s hs K hKg, h3 I good s hs K hKg, h5 I good s hs K hKg, hK I good s hs K hKg]
    with J hprob e1 e3 e5 eK
  intro hm hs' hlaw hsep
  haveI := hprob
  have lJ := hL J hm hsep
  have hm0 : 0 < J.modulus := hs' ▸ hs.1
  have other : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ B, J.lineBefore p (restrictField J.window h) true B ∧
        ∃ w, B.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1) := by
    have b1 := h4 J hm hsep
    have b2 : ∀ᵐ h ∂J.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ B, J.lineBefore p h true B ∧
        ∃ w, B.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1) := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : 1/((n:ℝ)+1) < J.modulus
      · filter_upwards [lJ.2.1 true n hn] with h u _
        obtain ⟨B, hB, hw, -⟩ := u
        exact ⟨B, hB, hw⟩
      · exact ae_of_all _ fun h h' => absurd h' hn
    rw [← hlaw.2] at b1 b2
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2] with h u v
    exact ⟨u.1, v⟩
  filter_upwards [other, e1 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, e5 hm hs' hlaw hsep, eK hm hs' hlaw hsep]
    with h oth r1 r3 r5 rK
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH
  set h' := restrictField J.window h with hh'
  have hHs : H.Simple := hH.2.1
  have htr : H.trace ⊆ J.strip ∪ J.base := hH.2.2.2.2
  obtain ⟨n, hn, below⟩ := level_above hm0 htr
  obtain ⟨B, hB, w, hw, hwre⟩ := oth.2 n hn
  refine ⟨B, hB, ?_⟩
  have start : H.run 0 = B.run 0 := hH.2.2.1.trans hB.2.1.symm
  have beg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, H.run '' Icc 0 u = B.run '' Icc 0 v := by
    obtain ⟨u, hu, v, hv, huv⟩ := r5 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH B hB
    exact ⟨v, hv, u, hu, huv.symm⟩
  have nest : H.Prefix B ∨ B.Prefix H := by
    refine prefix_or_prefix hHs hB.1 start beg fun x hx t ht hxt he => ?_
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hmem : H.run x ∈ H.trace := ⟨x, hx1, rfl⟩
    rcases htr hmem with hst | hbase
    · -- in the strip: two disc rays
      obtain ⟨c, z, δ, η, ε, a, b, ok, ha, hax, hxb, hb1, hsub⟩ := r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH x hx hst
      obtain ⟨c', z', δ', η', ε', a', b', hcr, hzr, k1, k2, k3, hzV, hU, ha', hat, htb, hb1', hsub'⟩ :=
        hB.2.2.2.2.1 t ht (hxt ▸ hst)
      have ok' : DiscOk J (Starts Φ) (c',z',δ',η',ε') := ⟨hcr, Or.inl hzr, k1, k2, k3, hzV, hU⟩
      have sa : (H.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hHs ha (hax.trans hxb) hb1
      have sb : (B.part a' b').Simple := IGBlueprint.Lib.N4_5B.simple_part hB.1 ha'.le (hat.trans htb) hb1'.le
      have self : ∀ C : Curve, C.subarc C := fun C => ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
      have nb : NoBranch (H.part a b) (B.part a' b') := by
        obtain ⟨u, hu, v, hv, he1⟩ := hsub
        obtain ⟨u', hu', v', hv', he2⟩ := hsub'
        have he2' : (lineOf p J h' true (.inl (c',z',δ',η',ε'))).part u' v' = B.part a' b' := he2
        have := r3 A1 T hA1 hg Φ hΦ l0 l1 _ _ ok ok' u v u' v' hu.1 hv.1 hv.2 hu'.1 hv'.1 hv'.2
          (by rw [he1]; exact sa) (by rw [he2']; exact sb)
        rwa [he1, he2'] at this
      exact go_on hHs hB.1 sa sb start hx ht hxt he ha hax hxb hb1 ha'.le hat htb hb1'.le (self _) (self _)
        fun p0 q0' r0 r k1 k2 k3 k4 k5 k6 k7 k8 _ => nb p0 q0' r0 r k1 k2 k3 k4 k5 k6 k7 k8
    · -- on the inner edge: the rest and the edge line along which `B` runs there
      have hBbase : B.run t ∈ J.base := hxt ▸ hbase
      obtain ⟨c, ε, y, a', b', hε, d2, hy, hcase, hr, htb, hb1', hsub'⟩ :=
        hB.2.2.2.2.2 t ⟨ht.1.le, ht.2⟩ hBbase
      rcases hcase with ⟨ht0, -, -⟩ | ⟨ha', hat, hrat⟩
      · exact absurd ht0 ht.1.ne'
      have ok : EdgeOk p J true (c,ε,y) := ⟨hε, d2, hy, Or.inr hrat, hr⟩
      have sE := oth.1 _ ok
      refine go_on (C := H) hHs hB.1 hHs sE start hx ht hxt he (a := 0) (b := 1) le_rfl hx.1 hx.2 le_rfl ha'.le hat htb
        hb1'.le ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hsub'
        fun p0 r q0 q hp0 hpr hr1 hq0 hqq hq1 himg hst0 hat_x => ?_
      have hfin : H.run r = (lineOf p J h' true (.inr (c,ε,y))).run q :=
        finish_eq hHs sE hp0 hpr.le hr1.le hq0 hqq.le hq1.le himg hst0
      exact rK A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _ ok p0 r q0 q hp0 hpr hr1 hq0 hqq hq1 himg hst0 hfin
        (by rw [hat_x]; exact hbase)
  rcases nest with g | ⟨τ, hτ, e⟩
  · exact g
  · exfalso
    have h1 : H.run τ = pt w := by
      have h2 := congrArg Curve.finish e
      rw [IGBlueprint.Lib.N1_1J.part_finish] at h2
      rw [h2, hw]
    have h3 := below τ hτ w h1
    rw [hwre] at h3
    exact lt_irrefl _ h3

/-- **`TailAtInner` for stopped lines**, contacts of both kinds. -/
theorem tailAtInnerStopped_of_meet (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (h4 : EdgesNest p) (h5 : TailBeginsStopped p) (hK : MeetOn p) : TailAtInnerStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailPrefixStopped_of p hL h1 h3 h4 h5 hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hbase
  obtain ⟨B, hB, τ, hτ, e⟩ := r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h0 => ?_
    have h2 : H.run 0 = H.run 1 := by
      rw [← e, IGBlueprint.Lib.N27_1.CurveSplit.run_part0 B hτ ⟨le_rfl, zero_le_one⟩,
        IGBlueprint.Lib.N27_1.CurveSplit.run_part0 B hτ ⟨zero_le_one, le_rfl⟩, ← h0, zero_mul, zero_mul]
    exact zero_ne_one (hH.2.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2)
  have run : H.run t = B.run (τ*t) := by
    rw [← e, IGBlueprint.Lib.N27_1.CurveSplit.run_part0 B hτ ⟨ht.1.le, ht.2.le⟩]
  have htt : τ*t < 1 := lt_of_le_of_lt (mul_le_of_le_one_left ht.1.le hτ.2) ht.2
  have hBbase : B.run (τ*t) ∈ J.base := run ▸ hbase
  obtain ⟨c, ε, y, a', b', hε, d2, hy, hcase, hr, htb, hb1', hsub'⟩ :=
    hB.2.2.2.2.2 (τ*t) ⟨(mul_pos hτ0 ht.1).le, htt⟩ hBbase
  rcases hcase with ⟨ht0, -, -⟩ | ⟨ha', hat, hrat⟩
  · exact absurd ht0 (mul_pos hτ0 ht.1).ne'
  refine ⟨c, ε, y, a'/τ, min (b'/τ) 1, ⟨hε, d2, hy, Or.inr hrat, hr⟩, div_nonneg ha'.le hτ0.le, ?_, ?_,
    min_le_right _ _, ?_⟩
  · rw [div_lt_iff₀ hτ0, mul_comm]; exact hat
  · refine lt_min ?_ ht.2
    rw [lt_div_iff₀ hτ0, mul_comm]; exact htb
  · have h1 : a'/τ ≤ t := by rw [div_le_iff₀ hτ0, mul_comm]; exact hat.le
    have h2 : t ≤ min (b'/τ) 1 := le_min (by rw [le_div_iff₀ hτ0, mul_comm]; exact htb.le) ht.2.le
    have aI : a'/τ ∈ unitInterval := ⟨div_nonneg ha'.le hτ0.le, h1.trans ht.2.le⟩
    have bI : min (b'/τ) 1 ∈ unitInterval := ⟨ht.1.le.trans h2, min_le_right _ _⟩
    have h3 : τ * min (b'/τ) 1 ≤ b' := by
      have := mul_le_mul_of_nonneg_left (min_le_left (b'/τ) 1) hτ0.le
      rwa [mul_div_cancel₀ _ hτ0.ne'] at this
    have h4 : a' ≤ τ * min (b'/τ) 1 := hat.le.trans (mul_le_mul_of_nonneg_left h2 hτ0.le)
    rw [← e, IGBlueprint.Root79Back.part_part B hτ aI bI, mul_div_cancel₀ _ hτ0.ne']
    exact IGBlueprint.Lib.N63_1Fin.subarc_trans (part_subarc_part B h4 h3 (hat.trans htb)) hsub'

/-- **The rest begins along an edge line from the force mark**, with or without a collision. -/
theorem startsOnEdge_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hK : MeetStart p) :
    AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
      ∀ H, IsStoppedTail I J Φc A H → StartsOnEdge p J (restrictField J.window h) H := by
  intro I good s hs K hKg
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hKg.2.2.2.1
  filter_upwards [prob, hK I good s hs K hKg] with J hprob eK
  intro hm hs' hlaw hsep
  haveI := hprob
  have lJ := hL J hm hsep
  have hm0 : 0 < J.modulus := hs' ▸ hs.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm0
  have other : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      (∀ c ε c' ε' : ℚ, EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
        (forceLine p J (restrictField J.window h) c ε).run 0 = J.start true ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 u =
              (forceLine p J (restrictField J.window h) c' ε').run '' Icc 0 v) ∧
      ∃ B, J.lineBefore p (restrictField J.window h) true B := by
    have b1 := edgesNest_of p hp J hm hsep
    have b2 := edgeStart_of p hp J hm hsep
    have b3 := lJ.2.1 true n hn
    rw [← hlaw.2] at b1 b2 b3
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2, ae_of_ae_map hlaw.1 b3] with h u v w
    obtain ⟨B, hB, -⟩ := w
    exact ⟨u.1, v, B, hB⟩
  filter_upwards [other, eK hm hs' hlaw hsep] with h oth rK
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH
  set h' := restrictField J.window h with hh'
  obtain ⟨B, hB⟩ := oth.2.2
  obtain ⟨c, ε, -, ok, -⟩ := startsOnEdge_of_lineBefore hB
  have sE := oth.1 _ ok
  have e0 : (forceLine p J h' c ε).run 0 = J.start true := (oth.2.1 c ε c ε ok ok).1
  have start : H.run 0 = (forceLine p J h' c ε).run 0 := hH.2.2.1.trans e0.symm
  have hbase : H.run 0 ∈ J.base := by
    have e : H.run 0 = J.start true := hH.2.2.1
    rw [e]
    exact start_mem_base J
  obtain ⟨u, hu, v, hv, huv⟩ := rK A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _ ok start hbase
  have eq := part_eq_part hH.2.1 sE hu hv huv start
  exact ⟨c, ε, u, ok, hu.1, hu.2, 0, unitInterval.zero_mem, v, ⟨hv.1.le, hv.2⟩, eq.symm⟩

theorem startFreeStopped_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hK : MeetStart p) : StartFreeStopped p := by
  intro I good s hs K hKg
  filter_upwards [startsOnEdge_of_meet p hp hL hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH

/-- **`StartHitStopped`** from `MeetKeeps`. -/
theorem startHitStopped_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hK : MeetStart p) : StartHitStopped p := by
  intro I good s hs K hKg
  filter_upwards [startsOnEdge_of_meet p hp hL hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH

theorem tailBeginsStopped_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hK : MeetStart p) : TailBeginsStopped p :=
  tailBeginsStopped_of p (edgesNest_of p hp) (edgeStart_of p hp) (startFreeStopped_of_meet p hp hL hK)
    (startHitStopped_of_meet p hp hL hK)

/-- **`LineContactStopped`** from `MeetKeeps` and the transport of disc rays. -/
theorem lineContactStopped_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (hK : MeetOn p) (hS : MeetStart p) : LineContactStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailAtInnerStopped_of_meet p hL h1 h3 (edgesNest_of p hp) (tailBeginsStopped_of_meet p hp hL hS) hK
    I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx

theorem oldContactStopped_of_meet (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (hK : MeetOn p) (hS : MeetStart p) : OldContactStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailAtInnerStopped_of_meet p hL h1 h3 (edgesNest_of p hp) (tailBeginsStopped_of_meet p hp hL hS) hK
    I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx

/-! ## The two forms are weaker than `MeetKeeps` as first written -/

/-- the first form: any common point of the inner edge -/
def MeetKeeps (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s q : ℝ, 0 ≤ s → s < 1 → 0 ≤ q → q < 1 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

theorem meetOn_of_keeps {p : PairParameters} (hK : MeetKeeps p) : MeetOn p := by
  intro I good s hs K hKg
  filter_upwards [hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok s0 t q0 q h0 h1 h2 h3 h4 h5 _ _ e1 e2
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok t q (h0.trans h1.le) h2 (h3.trans h4.le) h5 e1 e2

theorem meetStart_of_keeps {p : PairParameters} (hK : MeetKeeps p) : MeetStart p := by
  intro I good s hs K hKg
  filter_upwards [hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok e1 e2
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok 0 0 le_rfl one_pos le_rfl one_pos e1 e2

end IGBlueprint.Root79Line2

