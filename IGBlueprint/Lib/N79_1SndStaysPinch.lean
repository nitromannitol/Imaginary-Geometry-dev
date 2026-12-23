import IGBlueprint.Lib.N79_1SndStaysJoin
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N15_5HitTransfer

/-!
# The force point does not move: nothing is cut off

If the lifts of the grown piece are disjoint and meet the base only where they start, every point of the strip between
the two lines is joined to the outer edge.  In the annulus this is Janiszewski's theorem for the inner disc and the one
arc which all the lifts become.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Stays

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

/-- When the point of the force mark does not move, the lifts of the grown piece are disjoint and meet the base only at
their starting points. -/
def LiftsApart : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    Φc (J.force * Complex.I) = I.force * Complex.I →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ n : ℤ,
          value ((A.part 0 T).run u') = value ((A.part 0 T).run u) + n * τ → n = 0) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re = 0 → u = 0

/-- One arc hanging from the inner disc cuts nothing off: a point of the strip which is on no lift of the arc is joined to
the outer edge. -/
theorem comb (m : ℝ) (α : ℝ → ℂ) (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1))
    (αre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 m) (α0 : (α 0).re = 0)
    (apart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, α u' = α u + n * τ → n = 0)
    (base : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re = 0 → u = 0)
    (z : ℂ) (zs : z.re ∈ Ioo 0 m) (zoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, z ≠ α u + n * τ) :
    ∃ C : Set ℂ, IsPreconnected C ∧ z ∈ C ∧ C ⊆ strip m ∧
      (∀ w ∈ C, ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, w ≠ α u + n * τ) ∧ ∀ M < m, ∃ w ∈ C, M < w.re := by
  -- it is enough to do one `M`, with sets which all contain `z`
  suffices H : ∀ M < m, ∃ C : Set ℂ, IsPreconnected C ∧ z ∈ C ∧ C ⊆ strip m ∧
      (∀ w ∈ C, ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, w ≠ α u + n * τ) ∧ ∃ w ∈ C, M < w.re by
    choose C Cc zC Cs Coff Cw using H
    refine ⟨⋃ M : Iio m, C M.1 M.2, ?_, ?_, ?_, ?_, fun M hM => ?_⟩
    · exact isPreconnected_iUnion ⟨z, mem_iInter.2 fun M => zC M.1 M.2⟩ fun M => Cc M.1 M.2
    · exact mem_iUnion.2 ⟨⟨z.re, zs.2⟩, zC _ _⟩
    · exact iUnion_subset fun M => Cs M.1 M.2
    · intro w hw
      obtain ⟨M, hM⟩ := mem_iUnion.1 hw
      exact Coff M.1 M.2 w hM
    · obtain ⟨w, hw, h⟩ := Cw M hM
      exact ⟨w, mem_iUnion.2 ⟨⟨M, hM⟩, hw⟩, h⟩
  intro M hM
  set g : ℝ → ℂ := fun u => Complex.exp (α u - m) with hg
  have gc : ContinuousOn g (Icc 0 1) := Complex.continuous_exp.comp_continuousOn (αc.sub continuousOn_const)
  have eq_iff : ∀ a b : ℂ, Complex.exp (a - m) = Complex.exp (b - m) → ∃ n : ℤ, a = b + n * τ := by
    intro a b e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    have : (τ : ℂ) = 2 * π * I := by simp [τ]
    rw [this]; linear_combination hn
  have gi : InjOn g (Icc 0 1) := by
    intro u hu u' hu' e
    obtain ⟨n, hn⟩ := eq_iff _ _ e.symm
    have n0 := apart u hu u' hu' n hn
    rw [n0] at hn
    exact αi hu hu' (by simpa using hn.symm)
  have ne : ∀ a : ℂ, ‖Complex.exp (a - m)‖ = Real.exp (a.re - m) := fun a => by
    rw [norm_exp]; simp
  set r0 : ℝ := Real.exp (-m) with hr0
  set K1 : Set ℂ := closedBall 0 r0 with hK1
  set K2 : Set ℂ := g '' Icc 0 1 with hK2
  have K1c : IsCompact K1 := isCompact_closedBall _ _
  have K2c : IsCompact K2 := isCompact_Icc.image_of_continuousOn gc
  -- the two compact sets meet in one point
  have meet : (K1 ∩ K2).Subsingleton := by
    have one : ∀ x ∈ K1 ∩ K2, x = g 0 := by
      rintro x ⟨h1, u, hu, rfl⟩
      rw [hK1, mem_closedBall_zero_iff] at h1
      have : (α u).re - m ≤ -m := Real.exp_le_exp.1 (by rw [← ne]; exact h1)
      have re0 : (α u).re = 0 := le_antisymm (by linarith) (αre u hu).1
      rw [base u hu re0]
    intro a ha b hb
    rw [one a ha, one b hb]
  -- an outer radius beyond the arc, the point and `M`
  obtain ⟨u1, hu1, max1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (Complex.continuous_re.comp_continuousOn αc)
  set M1 : ℝ := max (max M (α u1).re) (max z.re 0) with hM1
  have M1m : M1 < m := max_lt (max_lt hM (αre u1 hu1).2) (max_lt zs.2 (zs.1.trans zs.2))
  set ρ : ℝ := Real.exp ((M1 + m) / 2 - m) with hρ
  have s_lt : Real.exp (M1 - m) < ρ := Real.exp_lt_exp.2 (by linarith)
  have K2s : ∀ x ∈ K2, ‖x‖ ≤ Real.exp (M1 - m) := by
    rintro x ⟨u, hu, rfl⟩
    rw [ne]
    refine Real.exp_le_exp.2 (sub_le_sub_right ?_ _)
    exact (max1 hu).trans ((le_max_right _ _).trans (le_max_left _ _))
  have K1s : ∀ x ∈ K1, ‖x‖ ≤ Real.exp (M1 - m) := by
    intro x hx
    rw [hK1, mem_closedBall_zero_iff] at hx
    refine hx.trans (Real.exp_le_exp.2 ?_)
    have : (0 : ℝ) ≤ M1 := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  set x : ℂ := Complex.exp (z - m) with hx
  set y : ℂ := (ρ : ℂ) with hy
  have ρ0 : 0 < ρ := Real.exp_pos _
  have ny : ‖y‖ = ρ := by rw [hy, norm_real, Real.norm_of_nonneg ρ0.le]
  have xr : r0 < ‖x‖ := by
    rw [hx, ne]; exact Real.exp_lt_exp.2 (by linarith [zs.1])
  have xρ : ‖x‖ < ρ := by
    rw [hx, ne]
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (sub_le_sub_right ?_ _)) s_lt
    exact (le_max_left _ _).trans (le_max_right _ _)
  have x1 : x ∉ K1 := fun h => by
    rw [hK1, mem_closedBall_zero_iff] at h
    exact absurd h (not_le.2 xr)
  have x2 : x ∉ K2 := by
    rintro ⟨u, hu, e⟩
    obtain ⟨n, hn⟩ := eq_iff _ _ e.symm
    exact zoff u hu n hn
  have y12 : y ∉ K1 ∪ K2 := by
    intro h
    have : ‖y‖ ≤ Real.exp (M1 - m) := h.elim (K1s y) (K2s y)
    rw [ny] at this
    exact absurd this (not_le.2 s_lt)
  have pim : ∀ (K : Set ℂ) (w : ℂ), (pt w : Sph) ∈ pt '' K ↔ w ∈ K := fun K w =>
    OnePoint.coe_injective.mem_set_image
  -- neither of them separates the two points
  have mem_comp : ∀ K : Set ℂ, IsPreconnected ((pt '' K : Set Sph)ᶜ) → x ∉ K → y ∉ K →
      (pt y : Sph) ∈ connectedComponentIn (pt '' K)ᶜ (pt x) := by
    intro K c hxK hyK
    exact c.subset_connectedComponentIn (show (pt x : Sph) ∈ (pt '' K)ᶜ from fun h => hxK ((pim _ _).1 h))
      subset_rfl (fun h => hyK ((pim _ _).1 h))
  have sep1 : IsPreconnected ((pt '' K1 : Set Sph)ᶜ) :=
    IGBlueprint.Lib.N30_1FinKoebe.isPreconnected_compl_pt_image K1c
      (IGBlueprint.Lib.N15_5.isConnected_compl_closedBall_complex 0 (Real.exp_pos _).le)
  have sep2 : IsPreconnected ((pt '' K2 : Set Sph)ᶜ) := by
    set F : ℝ → Sph := fun u => pt (g u) with hF
    have Fc : ContinuousOn F unitInterval := OnePoint.continuous_coe.comp_continuousOn gc
    have Fi : InjOn F unitInterval := fun a ha b hb e => gi ha hb (OnePoint.coe_injective e)
    have s := IGBlueprint.Lib.N77_4Narrow.simple_ofFun Fc Fi
    have t : (Curve.ofFun F).trace = pt '' K2 := by
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun Fc, hK2, image_image]
    rw [← t]
    exact (IGBlueprint.Lib.N74_1Full.isConnected_compl_trace s).isPreconnected
  have joined := IGBlueprint.Lib.N47_2Fin.jan_sph K1c K2c meet.isPreconnected
    (x := pt x) (y := pt y) (fun h => ((pim _ _).1 h).elim x1 x2) (fun h => y12 ((pim _ _).1 h))
    (mem_comp K1 sep1 x1 fun h => y12 (Or.inl h)) (mem_comp K2 sep2 x2 fun h => y12 (Or.inr h))
  -- the component of `x` in the disc of radius `ρ` comes near the boundary
  set U : Set ℂ := (K1 ∪ K2)ᶜ ∩ ball 0 ρ with hU
  have Uo : IsOpen U := (K1c.union K2c).isClosed.isOpen_compl.inter isOpen_ball
  have xU : x ∈ U := ⟨fun h => h.elim x1 x2, mem_ball_zero_iff.2 xρ⟩
  set V : Set ℂ := connectedComponentIn U x with hV
  have Vo : IsOpen V := Uo.connectedComponentIn
  have xV : x ∈ V := mem_connectedComponentIn xU
  have VU : V ⊆ U := connectedComponentIn_subset _ _
  have far : ∃ w ∈ V, Real.exp (M1 - m) < ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have Vb : V ⊆ closedBall 0 (Real.exp (M1 - m)) := fun w hw => mem_closedBall_zero_iff.2 (hcon w hw)
    have cVb : closure V ⊆ closedBall 0 (Real.exp (M1 - m)) := closure_minimal Vb isClosed_closedBall
    have cVc : IsCompact (closure V) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure cVb
    have rel : ∀ w ∈ closure V, w ∉ K1 ∪ K2 → w ∈ V := by
      intro w hw hwK
      have wU : w ∈ U := ⟨hwK, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (cVb hw)).trans_lt s_lt)⟩
      obtain ⟨ε, ε0, bU⟩ := Metric.isOpen_iff.1 Uo w wU
      obtain ⟨v, vb, vV⟩ := mem_closure_iff.1 hw (ball w ε) isOpen_ball (mem_ball_self ε0)
      have p : IsPreconnected (V ∪ ball w ε) :=
        IsPreconnected.union v vV vb isPreconnected_connectedComponentIn (convex_ball _ _).isPreconnected
      exact p.subset_connectedComponentIn (Or.inl xV) (union_subset VU bU) (Or.inr (mem_ball_self ε0))
    set O := connectedComponentIn (pt '' (K1 ∪ K2) : Set Sph)ᶜ (pt x) with hO
    have sub : O ⊆ pt '' V := by
      have o1 : IsOpen (pt '' V : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Vo
      have c1 : IsClosed (pt '' closure V : Set Sph) := (cVc.image OnePoint.continuous_coe).isClosed
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union o1 c1.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono subset_closure)) (fun p hp => ?_)
        ⟨pt x, mem_connectedComponentIn (fun h => ((pim _ _).1 h).elim x1 x2), mem_image_of_mem _ xV⟩
      by_cases h : p ∈ (pt '' closure V : Set Sph)
      · obtain ⟨w, hw, rfl⟩ := h
        exact Or.inl (mem_image_of_mem _ (rel w hw fun hK =>
          connectedComponentIn_subset _ _ hp (mem_image_of_mem _ hK)))
      · exact Or.inr h
    have : y ∈ V := (pim _ _).1 (sub joined)
    have h := hcon y this
    rw [ny] at h
    exact absurd h (not_le.2 s_lt)
  obtain ⟨w1, w1V, w1far⟩ := far
  -- a path, and its lift to the strip
  have Vp : IsPathConnected V := Vo.isConnected_iff_isPathConnected.1 ⟨⟨x, xV⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, γV⟩ := Vp.joinedIn x xV w1 w1V
  have γ0 : ∀ t, γ t ≠ 0 := by
    intro t h
    apply (VU (γV t)).1
    left
    rw [hK1, h]
    exact mem_closedBall_self (Real.exp_pos _).le
  set γ' : C(unitInterval, {w : ℂ // w ≠ 0}) := ⟨fun t => ⟨γ t, γ0 t⟩, γ.continuous.subtype_mk _⟩ with hγ'
  have start : γ' 0 = (fun w : ℂ => (⟨_, w.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (z - m) := by
    apply Subtype.ext
    show γ 0 = Complex.exp (z - m)
    rw [γ.source]
  set Γ := Complex.isCoveringMap_exp.liftPath γ' (z - m) start with hΓ
  have lifts : ∀ t, Complex.exp (Γ t) = γ t := fun t =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ' (z - m) start) t)
  have Γ0 : Γ 0 = z - m := Complex.isCoveringMap_exp.liftPath_zero γ' (z - m) start
  set f : unitInterval → ℂ := fun t => Γ t + m with hf
  have fe : ∀ t, Complex.exp (f t - m) = γ t := fun t => by
    show Complex.exp (Γ t + m - m) = γ t
    rw [add_sub_cancel_right, lifts]
  have fre : ∀ t, ‖γ t‖ = Real.exp ((f t).re - m) := fun t => by rw [← fe t, ne]
  refine ⟨range f, isPreconnected_range (Γ.continuous.add continuous_const), ⟨0, ?_⟩, ?_, ?_, f 1, ⟨1, rfl⟩, ?_⟩
  · show Γ 0 + m = z
    rw [Γ0]; ring
  · rintro _ ⟨t, rfl⟩
    have inU := VU (γV t)
    have h1 : r0 < ‖γ t‖ := by
      by_contra h
      exact inU.1 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
    have h2 : ‖γ t‖ < ρ := mem_ball_zero_iff.1 inU.2
    rw [fre] at h1 h2
    have a := Real.exp_lt_exp.1 h1
    have b := Real.exp_lt_exp.1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨t, rfl⟩ u hu n e
    refine (VU (γV t)).1 (Or.inr ⟨u, hu, ?_⟩)
    show Complex.exp (α u - m) = γ t
    rw [← fe t, e]
    have : α u + n * τ - m = α u - m + n * (2 * π * I) := by
      have : (τ : ℂ) = 2 * π * I := by simp [τ]
      rw [this]; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have h : Real.exp (M1 - m) < Real.exp ((f 1).re - m) := by
      rw [← fre, γ.target]; exact w1far
    have a := Real.exp_lt_exp.1 h
    have : M ≤ M1 := (le_max_left _ _).trans (le_max_left _ _)
    linarith

theorem noPinchJoin_of (h : LiftsApart) : NoPinchJoin := by
  intro I J A B G T Φ Φc g hc h2 hB ho hfin hx z z1 z2 zs
  obtain ⟨apart, base⟩ := h I J A B G T Φ Φc g hc h2 hB ho hfin hx
  obtain ⟨αc, αi, -, α0, αre, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  have zoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, z ≠ value ((A.part 0 T).run u) + n * τ := by
    intro u hu n e
    set a := I.extendedLine B with ha
    have mono : Monotone (fun j : ℤ => (a.translate j).below) :=
      monotone_int_of_le_succ fun j => (ho.2.2 j).1.1.trans (ho.2.2 j).2.1.1
    have anti : Antitone (fun j : ℤ => (a.translate j).above) :=
      antitone_int_of_succ_le fun j => (ho.2.2 j).2.1.2.1.trans (ho.2.2 j).1.2.1
    have e0 : (a.translate 0).pos = a.pos := by
      funext t
      show deck 0 (a.pos t) = a.pos t
      simp [deck]
    have on : z ∈ range (a.translate n).pos := by
      have p1 : (A.part 0 T).Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
        (show (A.part 0 T).Prefix A from ⟨T, ⟨g.time.1.le, g.time.2.le⟩, rfl⟩) hB
      obtain ⟨S, hS, eS⟩ := p1
      have t1 : (A.part 0 T).trace = B.run '' Icc 0 S := by
        rw [← eS]
        exact IGBlueprint.Lib.N15_1.trace_part B le_rfl hS.1 hS.2
      have m : (A.part 0 T).run u ∈ B.run '' Icc 0 S := t1 ▸ mem_image_of_mem _ hu
      obtain ⟨t, ht, et⟩ := m
      refine ⟨t, ?_⟩
      show deck n (a.pos t) = z
      have au : a.pos t = value ((A.part 0 T).run u) := by
        show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t)
          else value B.finish + (t - 1 : ℝ)) = _
        rw [if_neg (not_lt.2 ht.1), if_pos (ht.2.trans hS.2), et]
      rw [au, e]
      simp [deck, fullTurn, τ]
      ring
    have off : ∀ j : ℤ, z ∈ (a.translate j).below ∨ z ∈ (a.translate j).above → z ∉ range (a.translate j).pos := by
      rintro j (h | h) <;> obtain ⟨y, hy⟩ := Filter.Eventually.exists h <;>
        exact connectedComponentIn_subset _ _ hy
    rcases le_or_gt n 0 with h | h
    · have z1' : z ∈ (a.translate 0).above := by
        show z ∈ upSet (a.translate 0).pos
        rw [e0]; exact z1
      exact off n (Or.inr (anti h z1')) on
    · exact off n (Or.inl (mono (show (1 : ℤ) ≤ n by omega) z2)) on
  exact comb I.modulus (fun u => value ((A.part 0 T).run u)) αc αi αre (by simp [α0]) apart base z zs zoff

theorem staysImage_apart (h1 : LiftsApart) (h2 : RightOfCutJoin) : StaysImage :=
  staysImage_join (noPinchJoin_of h1) h2

end IGBlueprint.Root79Stays

#check @IGBlueprint.Root79Stays.staysImage_apart
