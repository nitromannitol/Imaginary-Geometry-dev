import IGBlueprint.Lib.N81_2FinGmkB

/-!
# Node 79.1: the grown cut exists

Taken over unchanged from the other group (`roots/79.1/Line1.lean`, part `Grow`, from `piece_driver` on; the parts before it are `N81_2FinGmkA` and `N81_2FinGmkB`).
(One change: `piece_region` has no hypothesis `hD` there.)
`grown_exists`: along lines which come up to every level there is a grown cut of every modulus below that of `I`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

/-- PIECE driver. The height `d` of the new inner edge at which the ray's own driver reads the tip is read by `Φ` at the
end of the line. (The ray goes on from that corner, and what it does next is the rest of the line.) -/
theorem piece_driver (I : AnnularCut) (A : Curve) (T s t' t'' : ℝ) (g Φ : ℂ → ℂ) (e : PlaneRay) (hI : I.marked)
    (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hg : ClosedRing (hullAt I A T) s g)
    (hΦ : Lifted I g s Φ) (he : e.generated) (ht' : I.time < t') (h' : stubAfter I (A.part 0 T) = e.prefixTo t')
    (ht'' : t' < t'') (h'' : stubAfter I A = e.prefixTo t'') :
    ∃ d : ℝ, Φ (d * Complex.I) = value (A.part 0 T).finish ∧
      Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
        (𝓝 (cis (e.w t'))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hjoin : ∀ C : Curve, C.trace ⊆ A.trace → C.start = pt (I.driver * Complex.I) →
      I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
    intro C hC hst
    rw [Lib.N27_4.start_map_eq (Lib.N19_2.isCompact_trace A) hC hfc, hst]
    exact hI.2.2.2.2.2.1.symm
  set B := A.part 0 T with hB
  have hBt : B.trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hBA : B.trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2.le)
  have hBs : B.start = pt (I.driver * Complex.I) := by
    rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBf : value B.finish = α T := by rw [hB, Lib.N31_6.finish_part]
  have hZ : pt '' e.trace t' = I.stub.trace ∪ (fun u => I.map (pt (Complex.exp (α u - I.modulus)))) '' Icc 0 T := by
    rw [← Lib.N27_1.PrefixState.trace_prefixTo he t', ← h', stubAfter,
      Lib.N42_1JoinGeometry.trace_join (hjoin B hBA hBs), piece_trace_map B _ (hfc.mono hBA), hBt, image_image]
    rfl
  obtain ⟨j, hj, hjσ⟩ := piece_joined I A hfc (hjoin A Subset.rfl hAs)
  -- the old region
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hOc : IsPreconnected I.outer.regionᶜ := by
    set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
    have hreg : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
    have h0P : pt 0 ∈ Pᶜ := by
      obtain ⟨x, hx⟩ := hdisk.1.2.1.2.nonempty
      rw [hreg] at hx
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    have hPc : IsConnected P := by
      have h1 : pole ∈ I.outer.paths.1.trace := hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
      have h2 : pole ∈ I.outer.paths.2.trace := hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.2
      have h3 : ∀ c : Curve, IsConnected c.trace := fun c =>
        (isConnected_Icc zero_le_one).image _ (continuous_run c).continuousOn
      exact IsConnected.union ⟨pole, h1, h2⟩ (h3 _) (h3 _)
    have hPcl : IsClosed P :=
      (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
    rw [hreg]
    exact Lib.GrownTip.isPreconnected_compl_component hPc hPcl _ h0P
  have hS0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨e0, hg0, hst, -⟩ := hI.2.2.2.2.2.2.2.1
    rw [hst]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg0 _⟩
  have htip := Lib.GrownTip.exists_tip (m := I.modulus) (a := Real.exp (-s)) (T := T) (t' := t') (t'' := t'')
    (M := fun y => I.map (pt y)) (S := I.stub.trace) (O := I.outer.region) (α := α) (g := g) (e := e) (j := j)
    hm hr0 hr1 hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2 hdisk.1.2.1.1 (pole_notin_region I hI) hOc
    hS0 (hstubfill.trans hI.2.1)
    (fun y hy h => ((map_facts I hI).2.1 hy).2 (hstubfill h))
    (fun y hy => ((map_facts I hI).2.1 hy).1)
    (fun p hp hc => by
      have h1 : p ∈ I.region := ⟨hp, fun h => h hc⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      exact ⟨y, hy, e1⟩)
    (piece_edge I hI) (outer_out I hI) hαc hαre hαi hT (hull_at I A T hI hA hT).compact
    (hull_at I A T hI hA hT).sub hg.cont hg.diff hg.bij hg.edge he ht'' hZ (hj.trans h'')
    (fun u hu => hjσ ⟨u, hu⟩)
  obtain ⟨z0, hz0, hgz0, hlim⟩ := htip
  -- the height of the preimage of the tip
  set y : ℝ := Complex.arg z0 with hy
  have hyz : Complex.exp ((y : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0] at h1
    rw [sub_eq_add_neg, add_comm, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact h1
  have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have h2 := hΦ.eq _ hyS
  rw [hyz, hgz0] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  set τ : ℂ := (fullTurn : ℂ) * Complex.I with hτ
  have hτ2 : τ = 2 * (π : ℂ) * Complex.I := by rw [hτ, fullTurn]; push_cast; ring
  have hτre : ∀ (n : ℤ) (w : ℂ), (w + n * τ).re = w.re := fun n w => by
    rw [hτ2]; simp
  have hturn : ∀ (n : ℤ) (w : ℂ), w.re ∈ Icc 0 s → Φ (w + n * τ) = Φ w + n * τ := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h3 : w + ((n + 1 : ℤ) : ℂ) * τ = (w + ((n : ℤ) : ℂ) * τ) + τ := by push_cast; ring
      have h4 : (w + ((n : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((n : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      rw [h3, hτ, hΦ.turn _ h4, ← hτ, ih w hw]; push_cast; ring
    | pred n ih =>
      intro w hw
      have h4 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      have h3 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = w + ((-(n : ℤ) : ℤ) : ℂ) * τ := by push_cast; ring
      have h5 := hΦ.turn _ h4
      rw [← hτ, h3, ih w hw] at h5
      push_cast at h5 ⊢
      linear_combination -h5
  set d : ℝ := y - k * fullTurn with hd
  have hdy : (d : ℂ) * Complex.I + (k : ℂ) * τ = (y : ℂ) * Complex.I := by
    rw [hd, hτ]; push_cast; ring
  have hdre : ((d : ℂ) * Complex.I).re = 0 := by simp
  have htipd : Φ (d * Complex.I) = α T := by
    have h3 := hturn k (d * Complex.I) (by rw [hdre]; exact ⟨le_rfl, hs.le⟩)
    rw [hdy] at h3
    rw [← hτ2] at hk
    linear_combination hk - h3
  refine ⟨d, by rw [htipd, hBf], ?_⟩
  have hdz : Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    rw [← hyz, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    rw [← hτ2, ← hdy]; push_cast; ring
  have hmem : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann (Real.exp (-s)) 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have h3 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝[Ann (Real.exp (-s)) 1] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have h4 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 ((d : ℂ) * Complex.I))
        (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
    rw [hdz] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine (hlim.comp h3).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (InverseOn (e.inv t') disc (I.map (pt (g (Complex.exp (w - (s : ℂ)))))))
    = value (e.j t' (I.logPoint (Φ w)))
  have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
  show _ = value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))))
  rw [h5]
  rfl

/-- A shorter part of a ray's prefix that leaves the start is again a prefix of the ray. -/
lemma ray_cut' {e : PlaneRay} (hg : e.generated) (t x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hne : ¬ (e.prefixTo t).trace ⊆ {pt 0}) : ∃ s ≤ t, (e.prefixTo t).part 0 x = e.prefixTo s := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => Lib.N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hF0 : F 0 = pt 0 := hFnonpos 0 le_rfl
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx => if_neg (not_le.2 hx)
  have hL : 0 < Curve.clock p 1 := by
    refine (Lib.N4_3Rep.clock_nonneg p 1).lt_of_ne fun h => hne ?_
    have hconst : ∀ u : unitInterval, p u = pt 0 := by
      intro u
      have h1 : Curve.clock p 0 = Curve.clock p u :=
        le_antisymm (Lib.N4_3Rep.clock_mono p unitInterval.nonneg')
          (((Lib.N4_3Rep.clock_mono p unitInterval.le_one').trans h.ge).trans (Lib.N4_3Rep.clock_nonneg p 0))
      rw [← Lib.N4_3Rep.eq_of_clock_eq p unitInterval.nonneg' h1, hp]
      exact hF0
    rw [Lib.N27_1.PrefixState.trace_prefixTo hg t]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · rfl
    have h1 : Real.exp (s - t) ∈ unitInterval :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hs)⟩
    have h2 := hconst ⟨_, h1⟩
    rw [hp] at h2
    change F (Real.exp (s - t)) = pt 0 at h2
    rw [hFpos _ (Real.exp_pos _), Real.log_exp, add_sub_cancel] at h2
    exact h2
  obtain ⟨U, hU⟩ := Lib.N4_3Rep.Phi_surj p hL ⟨x, hx.1.le, hx.2⟩
  have hUx : (Lib.N4_3Rep.Phi p U : ℝ) = x := congrArg Subtype.val hU
  have hU0 : 0 < (U : ℝ) := by
    rcases U.2.1.lt_or_eq with h | h
    · exact h
    · have h0 : U = 0 := Subtype.ext h.symm
      rw [h0, Lib.N4_3Rep.Phi_zero p hL] at hUx
      exact absurd hUx (ne_of_lt hx.1)
  refine ⟨t + Real.log U, by linarith [Real.log_nonpos hU0.le U.2.2], ?_⟩
  rw [hc, ← hUx, Lib.N1_1J.part0_Phi hF hL U (hUx ▸ hx.1)]
  show Curve.ofFun (fun y => F (U * y)) =
    Curve.ofFun fun y => if y ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log y))
  congr 1
  funext y
  by_cases hy : y ≤ 0
  · rw [if_pos hy]
    exact hFnonpos _ (mul_nonpos_of_nonneg_of_nonpos hU0.le hy)
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [if_neg hy, hFpos ((U : ℝ) * y) (mul_pos hU0 hy'), Real.log_mul hU0.ne' hy'.ne', add_assoc]

/-- A point of the imaginary axis between the ends of a segment of the inner edge is on that segment. -/
lemma edge_mem {a b h : ℝ} (hh : h ∈ uIcc a b) :
    pt (h * Complex.I) ∈ ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
  rw [← segment_eq_uIcc, segment_eq_image'] at hh
  obtain ⟨t, ht, rfl⟩ := hh
  exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- PIECE arms. With the tip read at the ray's own corner `d`, the force mark has a height `F` of `[d, d + 2π]` such that
the two parts of the new inner edge are read into the two sides of the slit. -/
theorem piece_arms (I : AnnularCut) (A : Curve) (T s : ℝ) (g Φ : ℂ → ℂ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hg : ClosedRing (hullAt I A T) s g) (hΦ : Lifted I g s Φ) (e : PlaneRay) (t' d : ℝ) (he : e.generated)
    (h' : stubAfter I (A.part 0 T) = e.prefixTo t') (htip : Φ (d * Complex.I) = value (A.part 0 T).finish)
    (hread : Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝 (cis (e.w t')))) :
    ∃ F : ℝ, F - d ∈ Icc 0 fullTurn ∧ Arms I (A.part 0 T) Φ d F := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  set β : ℝ → ℂ := fun u => Complex.exp (α u - I.modulus) with hβ
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hsubT : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2.le
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((A.part 0 u).map G).start := by
    intro u hu
    have hst' : (A.part 0 u).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).finish = M (β u) := by
    intro u hu
    show (I.stub.join ((A.part 0 u).map G)).finish = M (β u)
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu), Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M (β u)
    rw [Lib.N31_6.finish_part]
    rfl
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).trace
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u := by
    intro u hu
    rw [stubAfter, Lib.N42_1JoinGeometry.trace_join (hjoin u hu), piece_trace_map _ _ (hfc.mono (hBA u hu)),
      hBt u hu, image_image]
    rfl
  -- the points of the line
  have hβn : ∀ u, ‖β u‖ = Real.exp ((α u).re - I.modulus) := fun u => by
    simp only [hβ, Complex.norm_exp]; simp
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M (β u) ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · have hring : β u ∈ Ann (q I) 1 := by
        refine ⟨?_, ?_⟩
        · rw [hβn, q]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hβn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
      exact hfinne _ hring h
    · have hn : ‖β u‖ = q I := by rw [hβn, q, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 ∈ Icc (0 : ℝ) T, ∀ u2 ∈ Icc (0 : ℝ) T, u1 < u2 →
      ∃ u ∈ Icc u1 u2, M (β u) ≠ M (β u1) := by
    intro u1 h1 u2 h2 h12
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1.1 (h2.2.trans hT.2.le)
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc hFi hFd
      (fun y hy h => hfinne y hy h) h12 (hαc.mono hsub) (hαi.mono hsub) (fun u hu => hαre u (hsub hu))
      (hMfin u1 (hsubT h1)) h
  -- the stub is not a point
  have hstub0 : ¬ I.stub.trace ⊆ {pt 0} := by
    intro h1
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => h1 (piece_edge I hI y hy)
    set γ : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hγ
    have hγre : ∀ u : ℝ, (γ u).re = 0 := fun u => by simp [hγ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := γ) (T := 0) (τ := 1) (c := pt 0) hm
      hFc hFi hFd (fun y hy h => hfinne y hy h) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hγ] using this)
      (fun u _ => by rw [hγre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hγ]))
  -- every cut of the line up to `T` is a prefix of the given ray
  have hC : (e.prefixTo t').trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← h']; exact htr T hTI
  have hC0 : ¬ (e.prefixTo t').trace ⊆ {pt 0} := fun h =>
    hstub0 (subset_union_left.trans (hC ▸ h))
  have hpre : ∀ D : Curve, D.Prefix (e.prefixTo t') → ¬ D.trace ⊆ {pt 0} → ∃ s, D = e.prefixTo s := by
    rintro D ⟨x, hx, hxD⟩ hD0
    have hx0 : 0 < x := by
      refine hx.1.lt_of_ne fun h => hD0 ?_
      rw [← hxD, ← h, Lib.N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      have h3 : (e.prefixTo t').run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo he t'
      rw [h3]
    obtain ⟨s, -, hsx⟩ := ray_cut' he t' x ⟨hx0, hx.2⟩ hC0
    exact ⟨s, hxD.symm.trans hsx⟩
  have hcut : ∀ u ∈ Icc (0 : ℝ) T, ∃ s, pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
      pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hsubT hu
    have of : ∀ D : Curve, ∀ s, D = e.prefixTo s → D.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u →
        D.finish = M (β u) → pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
          pt (e.η s) = M (β u) := by
      intro D s h1 h2 h3
      rw [h1] at h2 h3
      rw [Lib.N27_1.PrefixState.trace_prefixTo he s] at h2
      rw [Lib.N27_1.PrefixState.finish_prefixTo he s] at h3
      exact ⟨h2, h3⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · -- the stub itself
      subst h0
      have h00 : I.stub.finish = M (β 0) := by
        have hα0 : α 0 = I.driver * Complex.I := by
          have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
          show value (A.run 0) = _
          rw [h1]; rfl
        rw [← hI.2.2.2.2.2.1]
        show I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus))) = I.map (pt (Complex.exp (α 0 - I.modulus)))
        rw [hα0]
      have hstub : I.stub.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
        show M (β 0) ∈ I.stub.trace
        rw [← h00]; exact Lib.N8_2Arc.finish_mem_trace I.stub
      obtain ⟨s0, hs0⟩ := hpre I.stub (by rw [← h']; exact Lib.N10_9Fin.prefix_join (hjoin T hTI)) hstub0
      obtain ⟨h1, h2⟩ := of I.stub s0 hs0 hstub h00
      exact ⟨s0, h1, h2, fun h => absurd h (ne_of_lt hT.1)⟩
    · have hpref : (stubAfter I (A.part 0 u)).Prefix (e.prefixTo t') := by
        rw [← h']
        rcases hu.2.eq_or_lt with h | huv'
        · rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
        set R : Curve := A.part u T with hR
        have hRA : R.trace ⊆ A.trace := by
          rw [hR, Lib.N15_1.trace_part A h0.le hu.2 hT.2.le]; exact image_mono (Icc_subset_Icc h0.le hT.2.le)
        have hBR : (A.part 0 u).finish = R.start := by
          rw [hR, Lib.N31_6.finish_part, Lib.N31_6.start_part]
        have hsplit : A.part 0 T = (A.part 0 u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' hT.2.le).symm
        have hGBR : ((A.part 0 u).map G).finish = (R.map G).start := by
          rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu1) hfc,
            Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
        have hsj : stubAfter I (A.part 0 T) = (stubAfter I (A.part 0 u)).join (R.map G) := by
          show I.stub.join ((A.part 0 T).map G) = (I.stub.join ((A.part 0 u).map G)).join (R.map G)
          rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu1) hRA hfc hBR,
            ← Lib.N8_2Arc.join_assoc (hjoin u hu1) hGBR]
        rw [hsj]
        exact Lib.N10_9Fin.prefix_join (by
          show (I.stub.join ((A.part 0 u).map G)).finish = _
          rw [Lib.N1_1.join_finish _ _ (hjoin u hu1)]; exact hGBR)
      obtain ⟨su, hsu⟩ := hpre _ hpref fun h => hstub0 (subset_union_left.trans (htr u hu1 ▸ h))
      obtain ⟨h1, h2⟩ := of _ su hsu (htr u hu1) (hfin u hu1)
      refine ⟨su, h1, h2, fun h => ray_time he ?_⟩
      rw [← hsu, h]; exact h'
  have hcut' : ∀ u : ℝ, ∃ s, u ∈ Icc (0 : ℝ) T → pt '' e.trace s
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧ pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u
    by_cases h : u ∈ Icc (0 : ℝ) T
    · obtain ⟨su, hsu⟩ := hcut u h; exact ⟨su, fun _ => hsu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hcut'
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.1.le
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.1.le
  have hσT : σ T = t' := (hσ T hTT).2.2 rfl
  have hK0 : pt '' e.trace (σ 0) = I.stub.trace := by
    rw [(hσ 0 h0T).1, Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    have h2 : M (β 0) = I.stub.finish := by
      rw [← hI.2.2.2.2.2.1]
      show I.map (pt (Complex.exp (value (A.run 0) - I.modulus))) = I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus)))
      rw [h1]; rfl
    rw [h2]; exact Lib.N8_2Arc.finish_mem_trace I.stub
  have hKt : pt '' e.trace t' = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← hσT]; exact (hσ T hTT).1
  -- the ring map of the grown hull
  set K0T : Set ℂ := closedBall 0 (q I) ∪ lineProj I A '' Icc 0 T with hK0T
  have hHK := hull_at I A T hI hA hT
  have hK0H : K0T ∩ ball 0 1 ⊆ hullAt I A T := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann (Real.exp (-s)) 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hcAc : ∀ r : ℝ, closure (Ann r 1) ⊆ cAnn r := fun r =>
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn (Real.exp (-s))) (cAnn (q I)) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hg.cont.mono (hcAc _)) (Lib.GrownRing.subset_closure_ann hr0 hr1 hz)
    exact hcAc _ h1
  set J : AnnularCut := { I with stub := stubAfter I (A.part 0 T) } with hJ
  have hJr := (piece_region I J A T hI hA hT rfl rfl).2.2
  have hU1 : MapsTo (fun z => M (g z)) (Ann (Real.exp (-s)) 1) (unboundedComp (e.trace t')) := by
    intro z hz
    have h1 : M (g z) ∈ J.region := by
      rw [hJr]; exact ⟨pt (g z), ⟨g z, hg.bij.mapsTo hz, rfl⟩, rfl⟩
    have h2 : M (g z) ∈ connectedComponentIn J.stub.traceᶜ pole := not_not.1 h1.2
    have h3 : J.stub.trace = pt '' e.trace t' := by
      show (stubAfter I (A.part 0 T)).trace = _
      rw [h', Lib.N27_1.PrefixState.trace_prefixTo he t']
    rw [h3] at h2
    exact h2
  have hβc : ContinuousOn (lineProj I A) (Icc 0 T) :=
    Complex.continuous_exp.comp_continuousOn ((hαc.mono hsubT).sub continuousOn_const)
  have hin1 : ∀ z : ℂ, ‖z‖ = Real.exp (-s) → M (g z) ∉ unboundedComp (e.trace t') := by
    intro z hz hU
    have hzc : z ∈ cAnn (Real.exp (-s)) := ⟨hz.ge, hz.le.trans hr1.le⟩
    obtain ⟨h1, h2⟩ := Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHK.sub h1, h3⟩
      have hK0Tc : IsClosed K0T :=
        isClosed_closedBall.union (isCompact_Icc.image_of_continuousOn hβc).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (Lib.GrownTip.comp_sub_fill hW h1 hwV)
    have h4 : M (g z) ∈ pt '' e.trace t' := by
      rw [hKt]
      rcases h3 with h3 | ⟨u, hu, h3⟩
      · refine Or.inl (piece_edge I hI _ (le_antisymm (mem_closedBall_zero_iff.1 h3) (hgcl hzc).1))
      · exact Or.inr ⟨u, hu, congrArg M h3⟩
    exact connectedComponentIn_subset _ _ hU h4
  -- the lift on the inner edge
  have hΦr : ∀ y : ℝ, (Φ (y * Complex.I)).re ∈ Ico 0 I.modulus := by
    intro y
    have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
      show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 := hΦ.eq _ hyS
    have hz : ‖Complex.exp ((y : ℂ) * Complex.I - s)‖ = Real.exp (-s) := by
      rw [Complex.norm_exp]; simp
    have h2 := (Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz).1
    have h3 := hgcl (show Complex.exp ((y : ℂ) * Complex.I - s) ∈ cAnn (Real.exp (-s)) from
      ⟨hz.ge, hz.le.trans hr1.le⟩)
    have h4 := mem_ball_zero_iff.1 (hHK.sub h2)
    have h5 : ‖g (Complex.exp ((y : ℂ) * Complex.I - s))‖ = Real.exp ((Φ (y * Complex.I)).re - I.modulus) := by
      rw [← h1, Complex.norm_exp]; simp
    rw [h5, Real.exp_lt_one_iff] at h4
    have h6 := h3.1
    rw [h5, q, Real.exp_le_exp] at h6
    exact ⟨by linarith, by linarith⟩
  have hread' : Tendsto (fun w => value (InverseOn (e.inv t') disc (M (g (Complex.exp (w - s))))))
      (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I)) (𝓝 (cis (e.w t'))) := by
    refine hread.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
    show value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ)))))) = _
    rw [h5]
    rfl
  have htip' : Φ (d * Complex.I) = α T := by
    rw [htip, Lib.N31_6.finish_part]
  have hα0 : α 0 = I.driver * Complex.I := by
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    show value (A.run 0) = _
    rw [h1]; rfl
  have hf : I.force - I.driver ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hsep
  obtain ⟨F, hF, h1, h2⟩ := Lib.N79_Arms.arms e he (σ 0) t' I.modulus s T I.driver I.force d M g Φ α σ hm hs hT.1
    hFc hFi hFd hfinne
    (fun z hz => by
      show M z ∈ connectedComponentIn (pt '' e.trace (σ 0))ᶜ pole
      rw [hK0]; exact not_not.1 (hFm hz).2)
    (fun z hz => by rw [hK0]; exact piece_edge I hI z hz)
    hg.cont hg.diff hg.bij.injOn hgring hgcl hU1 hin1 hΦ.cont (fun w hw => hΦ.eq w hw) hΦr hread' htip'
    (hαc.mono hsubT) (fun u hu => hαre u (hsubT hu)) hα0 rfl hσT
    (fun u hu => by rw [hK0]; exact (hσ u hu).1)
    (fun u hu => (hσ u hu).2.1) hmoves hf
  -- the two arms
  refine ⟨F, hF, ?_⟩
  set B := A.part 0 T with hB
  have hBs : B.start = pt (I.driver * Complex.I) := by rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBpt : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    intro p hp
    rw [hBt T hTI] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨α u, hpt u (hsubT hu)⟩
  have hBmem : ∀ u ∈ Icc (0 : ℝ) T, pt (α u) ∈ B.trace := fun u hu => by
    rw [hBt T hTI, ← hpt u (hsubT hu)]
    exact mem_image_of_mem _ hu
  have hdc : Continuous (deck 1) := by
    unfold deck; fun_prop
  have hdB : ContinuousOn (atInfinity (deck 1)) B.trace := contOn_atInf hdc hBpt
  have hj1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
    rw [hBs]; exact (edge_line _ _).2
  have hj2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
      = (AnnularCut.liftShift B 1).start := by
    rw [(edge_line _ _).2, AnnularCut.liftShift, Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace B)
      Subset.rfl hdB, hBs]
    show pt _ = pt (deck 1 (I.driver * Complex.I))
    congr 1
    unfold deck; push_cast; ring
  have hp1 : (I.pieces B true).1
      = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join B := rfl
  have hp2 : (I.pieces B true).2
      = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
        (AnnularCut.liftShift B 1) := rfl
  have ht1 := Lib.N42_1JoinGeometry.trace_join hj1
  have ht2 := Lib.N42_1JoinGeometry.trace_join hj2
  constructor
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp1, ht1]
    rcases h1 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · rw [h]; exact Or.inr (hBmem u hu)
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc' hx))
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp2, ht2]
    rcases h2 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · refine Or.inr ?_
      rw [AnnularCut.liftShift, trace_map' _ _ hdB]
      refine ⟨pt (α u), hBmem u hu, ?_⟩
      show pt (deck 1 (α u)) = pt (Φ (y * Complex.I))
      congr 1
      rw [h]; unfold deck fullTurn; push_cast; ring
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc hx))

/-! ### The modulus takes every smaller value -/

lemma ringMap_id {m : ℝ} (hm : 0 < m) : RingMap (closedBall 0 (Real.exp (-m))) m id := by
  have he : ball (0 : ℂ) 1 \ closedBall 0 (Real.exp (-m)) = Ann (Real.exp (-m)) 1 := by
    ext z
    simp [Ann, and_comm]
  refine ⟨hm, differentiableOn_id, ?_, fun ε hε => ⟨1 - ε, by linarith, fun z _ h => h⟩,
    fun ρ hρ => ⟨ρ, hρ, fun z _ h => h⟩⟩
  rw [he]
  exact bijOn_id _

lemma fill_disc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Lib.RingGrowth.fill (ball (0 : ℂ) 1) (closedBall 0 r) = closedBall 0 r := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have he : ball (0 : ℂ) 1 \ closedBall 0 r = Ann r 1 := by
    ext z
    simp [Ann, and_comm]
  have hout : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ outer (ball 0 1) (closedBall 0 r) := by
    intro x hx
    refine ⟨hx, fun C hC hCs hcon => ?_⟩
    have hxA : x ∈ Ann r 1 := he ▸ hx
    have hfull : connectedComponentIn (ball (0 : ℂ) 1 \ closedBall 0 r) x = Ann r 1 := by
      rw [he]
      exact Subset.antisymm (connectedComponentIn_subset _ _)
        ((isPreconnected_ann hr0.le).subset_connectedComponentIn hxA Subset.rfl)
    rw [hfull] at hcon
    obtain ⟨ρ, -, hρ, hCρ⟩ := exists_radius hC hCs
    have hmax : max ρ r < 1 := max_lt hρ hr1
    set t : ℝ := (max ρ r + 1) / 2 with ht
    have hr_t : r < t := by rw [ht]; linarith [le_max_right ρ r]
    have ht1 : t < 1 := by rw [ht]; linarith
    have htC : (t : ℂ) ∈ C := by
      refine hcon ?_
      have : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; exact hr_t, by rw [this]; exact ht1⟩
    have := hCρ htC
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    rw [ht] at this
    linarith [le_max_left ρ r]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hsub hx, fun h => h.1.2 hx⟩
  by_contra hcx
  exact hx.2 (hout ⟨hx.1, hcx⟩)

lemma modulus_hits (I : AnnularCut) (hm : 0 < I.modulus) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) (P : Curve → Prop)
    (hlines : ∀ x < I.modulus, ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧ ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) :
    ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧ ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, RingMap (hullAt I A T) s f := by
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  -- a radius beyond which the modulus is below `s`
  set δ : ℝ := min (1 / 4) (Real.exp (-(2 * π ^ 2 / s) - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  set x : ℝ := I.modulus + Real.log (1 - δ / 2) with hx
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hx0 : x < I.modulus := by
    have : Real.log (1 - δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [hx]; linarith
  obtain ⟨A, hPA, hA, hD, t₀, ht₀, hxt⟩ := hlines x hx0
  refine ⟨A, hPA, hA, hD, ?_⟩
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  -- the time near the end
  have hend : ∃ t₁ ∈ Ioo (0 : ℝ) 1, 1 - δ < ‖lineProj I A t₁‖ := by
    have h1 : 1 - δ < ‖lineProj I A t₀‖ := by
      rw [hnorm]
      have : Real.log (1 - δ / 2) ≤ (value (A.run t₀)).re - I.modulus := by rw [hx] at hxt; linarith
      have := Real.exp_le_exp.2 this
      rw [Real.exp_log (by linarith)] at this
      linarith
    have hc : ContinuousOn (fun t => ‖lineProj I A t‖) (Icc 0 1) := hcont.norm
    have hmem : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht₀
    have hne : (𝓝[Ioo (0 : ℝ) 1] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have htd : Tendsto (fun t => ‖lineProj I A t‖) (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝 ‖lineProj I A t₀‖) :=
      (hc t₀ ht₀).mono Ioo_subset_Icc_self
    obtain ⟨t₁, h2, h3⟩ := ((htd.eventually_const_lt h1).and self_mem_nhdsWithin).exists
    exact ⟨t₁, h3, h2⟩
  obtain ⟨t₁, ht₁, hbig⟩ := hend
  -- the hulls
  set K0 : Set ℂ := closedBall 0 (q I) with hK0
  set K : ℝ → Set ℂ := fun t => hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 (lineProj I A) K (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) (hcont.mono Ico_subset_Icc_self)
    (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsubI : Icc (0 : ℝ) t₁ ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) t₁ → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) t₁
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hHull t (hsubI ht)).1
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ lineProj I A '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show Lib.RingGrowth.fill (ball 0 1) (K0 ∪ lineProj I A '' Icc 0 0) = K0
      rw [this]
      exact fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 ⟨le_rfl, ht₁.1.le⟩
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact ringMap_id hm
    have hH : Hull (K 0) := (hHull 0 ⟨le_rfl, zero_lt_one⟩).1
    exact le_antisymm (modulus_le hH h2 h1 Subset.rfl) (modulus_le hH h1 h2 Subset.rfl)
  have hm1 : m t₁ < s := by
    have hmem : lineProj I A t₁ ∈ K t₁ := (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).2
    have h1 : RingMap (K t₁) (m t₁) (f t₁) := hmf t₁ ⟨ht₁.1.le, le_rfl⟩
    have hlt1 : ‖lineProj I A t₁‖ < 1 := mem_ball_zero_iff.1 (hball t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
    have h2 := goalLength (K t₁) (m t₁) (f t₁) (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).1 h1 _ hmem (by linarith)
    have h3 : 2 * π ^ 2 / s < Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) := by
      have h4 : 2 * (1 - ‖lineProj I A t₁‖) < Real.exp (-(2 * π ^ 2 / s)) := by
        have h5 : δ ≤ Real.exp (-(2 * π ^ 2 / s) - 1) / 2 := min_le_right _ _
        have h6 : Real.exp (-(2 * π ^ 2 / s) - 1) < Real.exp (-(2 * π ^ 2 / s)) := Real.exp_lt_exp.2 (by linarith)
        linarith
      have h7 : 0 < 2 * (1 - ‖lineProj I A t₁‖) := by linarith
      have h8 := Real.log_lt_log h7 h4
      rw [Real.log_exp] at h8
      rw [one_div, Real.log_inv]
      linarith
    have h9 : 0 < 2 * π ^ 2 / s := div_pos (by positivity) hs.1
    by_contra hcon
    have h10 : s * (2 * π ^ 2 / s) < m t₁ * Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) :=
      mul_lt_mul' (not_lt.1 hcon) h3 h9.le h1.pos
    rw [mul_div_cancel₀ _ hs.1.ne'] at h10
    linarith
  have hmc : ContinuousOn m (Icc 0 t₁) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 t₁ ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
        have := goalLeft K 0 t h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI))
          (fun V hV hVc hVs hne hd => hpocket t ⟨h, ht.2.trans_lt ht₁.2⟩ V hV hVc hVs hne hd)
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 t₁ ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht.1
        have := goalRight K t t₁ h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI)) (hright t (hsubI ht)) m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Ioi t = ∅ := by
          rw [h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.2) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hself : ContinuousWithinAt m {t} t := continuousWithinAt_singleton
    refine ((hleft.union hr).union hself).mono fun u hu => ?_
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Or.inl ⟨hu, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hiv : s ∈ Ioo (m t₁) (m 0) := ⟨hm1, by rw [hm0]; exact hs.2⟩
  obtain ⟨T, hT, hTs⟩ := intermediate_value_Ioo' ht₁.1.le hmc hiv
  refine ⟨T, ⟨hT.1, hT.2.trans ht₁.2⟩, f T, ?_⟩
  have := hmf T ⟨hT.1.le, hT.2.le⟩
  rwa [hTs] at this

/-! ### The root -/

theorem grown_exists (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (P : Curve → Prop)
    (hlines : ∀ x < I.modulus, ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧
      ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) :
    ∀ s ∈ Ioo 0 I.modulus, ∃ A J, P A ∧ I.growthCut A s J := by
  intro s hs
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨A, hPA, hA, hD, T, hT, f, hf⟩ := modulus_hits I hm s hs P hlines
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs.1 hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs.1 hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs.1 hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs.1 hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs.1]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.1.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.1.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs.1, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨A, J, hPA, rfl, hJm, rfl, ht', hpre, T, hT, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]

end IGBlueprint.QGrown
