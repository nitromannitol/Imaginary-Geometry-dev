import IGBlueprint.Lib.N79_1ConMeetWeak

/-! ## The contact statement with the line of `J` along which the rest arrives -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin
open scoped NNReal ENNReal Real Classical

/-- `MeetOn` with what its only user knows at the contact: a stopped line `K` of `J` has run with `H` up to the point
and runs along the edge line near it. -/
def MeetOn2 (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
      ∀ K, J.lineBefore p (restrictField J.window h) true K → ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 →
      H.run '' Icc 0 s = K.run '' Icc 0 t → H.run s = K.run t →
      (K.part a b).subarc (lineOf p J (restrictField J.window h) true (.inr i)) →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

theorem tailPrefixStopped_of_two (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h1 : TailRayedStopped p) (h3 : RaysNoBranch p) (h4 : EdgesNest p) (h5 : TailBeginsStopped p) (hK : MeetOn2 p) :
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
  filter_upwards [other, e1 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, e5 hm hs' hlaw hsep, eK hm hs' hlaw hsep] with h oth r1 r3 r5 rK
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
      have hrx : r = x := hHs ⟨hp0.trans hpr.le, hr1.le⟩ hx1 hat_x
      exact rK A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH _ ok p0 r q0 q hp0 hpr hr1 hq0 hqq hq1 himg hst0 hfin
        (by rw [hat_x]; exact hbase) B hB a' t b' ha' hat htb hb1' (hrx ▸ he) (hrx ▸ hxt) hsub'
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

theorem tailAtInnerStopped_of_meet_two (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (h4 : EdgesNest p) (h5 : TailBeginsStopped p) (hK : MeetOn2 p) : TailAtInnerStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailPrefixStopped_of_two p hL h1 h3 h4 h5 hK I good s hs K hKg] with J e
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

theorem lineContactStopped_of_meet_two (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (hK : MeetOn2 p) (hS : MeetStart p) : LineContactStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailAtInnerStopped_of_meet_two p hL h1 h3 (edgesNest_of p hp) (tailBeginsStopped_of_meet p hp hL hS) hK
    I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx

theorem oldContactStopped_of_meet_two (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : TailRayedStopped p) (h3 : RaysNoBranch p)
    (hK : MeetOn2 p) (hS : MeetStart p) : OldContactStopped p := by
  intro I good s hs K hKg
  filter_upwards [tailAtInnerStopped_of_meet_two p hL h1 h3 (edgesNest_of p hp) (tailBeginsStopped_of_meet p hp hL hS) hK
    I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx

theorem meetOn2_of_meetOn {p : PairParameters} (hK : MeetOn p) : MeetOn2 p := by
  intro I good s hs K hKg
  filter_upwards [hK I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok s0 t q0 q h0 h1 h2 h3 h4 h5 e1 e2 e3 e4 _ _ _ _ _ _ _ _ _ _ _ _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok s0 t q0 q h0 h1 h2 h3 h4 h5 e1 e2 e3 e4

end IGBlueprint.Root79Line2
