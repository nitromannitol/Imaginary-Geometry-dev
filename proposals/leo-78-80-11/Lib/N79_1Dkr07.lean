import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr05
import IGBlueprint.Lib.N79_1Dkr06

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 6970 to 7404. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! The proof of `FullFromStopped`. Nothing above this line is changed. -/
section FullStoppedProof

noncomputable section

namespace IGBlueprint.FullStopped
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open scoped NNReal ENNReal Real Classical

/-! ### The reading of the strip of `J` in the strip of `I` -/
/-- `Ψ` reads the strip of `J` and its left edge in the strip of `I`, and the start of `J` at the point `A(T)`. -/
def Reading (I J : AnnularCut) (A : Curve) (T : ℝ) (Ψ : ℂ → ℂ) : Prop :=
  ContinuousOn Ψ {w : ℂ | w.re ∈ Ico 0 J.modulus} ∧
  (∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip) ∧
  (∀ w : ℂ, w.re ∈ Ico 0 J.modulus → (Ψ w).re ∈ Ico 0 I.modulus ∧ I.logPoint (Ψ w) = J.logPoint w) ∧
  pt (Ψ (J.driver*Complex.I)) = A.run T

theorem join_trace (a b : Curve) (h : a.finish = b.start) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  set F : ℝ → Sph := fun t => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) with hFd
  have ca := IGBlueprint.Lib.N17_2Window.continuous_run a
  have cb := IGBlueprint.Lib.N17_2Window.continuous_run b
  have hF : Continuous F := by
    refine Continuous.if_le (ca.comp (continuous_const.mul continuous_id))
      (cb.comp ((continuous_const.mul continuous_id).sub continuous_const)) continuous_id continuous_const
      fun x hx => ?_
    have e : x = 1/2 := hx
    show a.run (2*x) = b.run (2*x-1)
    rw [e]; norm_num; exact h
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (hF.continuousOn (s := Icc 0 1))
  show (Curve.ofFun F).trace ⊆ _
  rw [hφ.trace]
  rintro _ ⟨t, ht, rfl⟩
  simp only [hFd]
  split_ifs with c
  · exact Or.inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

theorem atInf_cont {f : ℂ → ℂ} (hf : Continuous f) : ContinuousOn (atInfinity f) (range pt) := by
  rintro _ ⟨w, rfl⟩
  have h : ContinuousAt (atInfinity f) (pt w) :=
    OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z => pt (f z)) w from
      (OnePoint.continuous_coe.comp hf).continuousAt)
  exact h.continuousWithinAt

theorem seg (I : AnnularCut) (x y : ℝ) :
    ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = pt ((y : ℂ)*Complex.I) ∧
    ((linePiece x y).map (atInfinity fun z => z*Complex.I)).trace ⊆ I.base := by
  set G : ℝ → Sph := fun t => realPt (x + t*(y-x)) with hG
  set Φ : Sph → Sph := atInfinity fun z => z*Complex.I with hΦ
  have cG : Continuous G :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => x + t*(y-x)))
  have cΦ : ContinuousOn Φ (G '' Icc 0 1) := by
    refine (atInf_cont (by fun_prop)).mono ?_
    rintro _ ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩
  have e : (linePiece x y).map Φ = Curve.ofFun (Φ ∘ G) :=
    IGBlueprint.Lib.N47_2Fin.map_ofFun cG.continuousOn cΦ
  have cΦG : ContinuousOn (Φ ∘ G) (Icc 0 1) := cΦ.comp cG.continuousOn (mapsTo_image _ _)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked cΦG
  have val : ∀ t : ℝ, Φ (G t) = pt (((x + t*(y-x) : ℝ) : ℂ)*Complex.I) := fun t => rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [hφ.finish]
    show Φ (G 1) = _
    rw [val]
    congr 3
    ring
  · rw [hφ.trace]
    rintro _ ⟨t, -, rfl⟩
    refine ⟨((x + t*(y-x) : ℝ) : ℂ)*Complex.I, ?_, (val t).symm⟩
    show (((x + t*(y-x) : ℝ) : ℂ)*Complex.I).re = 0
    simp

theorem reading (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (A : Curve) (hstart : A.start = I.start false)
    (htr : A.trace ⊆ I.strip ∪ I.base) (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) (Φ : ℂ → ℂ) (hR : Reads I (A.part 0 T) J Φ) :
    ∃ Ψ, Reading I J A T Ψ ∧ EqOn Ψ Φ J.openStrip := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  obtain ⟨hΦc, hΦ, -, hdrv, h1, h2⟩ := hR
  set A0 := A.part 0 T with hA0
  have A0start : A0.run 0 = pt ((I.driver : ℂ)*Complex.I) := by
    have : A0.start = A.run 0 := IGBlueprint.Lib.N47_3Fin.run_part_zero A 0 T
    exact this.trans hstart
  have A0finish : A0.finish = A.run T := IGBlueprint.Lib.N47_3Fin.run_part_one A 0 T
  have A0trace : A0.trace ⊆ I.strip ∪ I.base := by
    rw [hA0, IGBlueprint.Lib.N47_3Fin.trace_part A le_rfl hT.1.le hT.2.le]
    exact (image_mono (Icc_subset_Icc le_rfl hT.2.le)).trans htr
  have inS : ∀ z : ℂ, pt z ∈ I.strip ∪ I.base → z.re ∈ Ico 0 I.modulus := by
    rintro z (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · rw [← OnePoint.coe_injective e]; exact Ioo_subset_Ico_self hw
    · rw [← OnePoint.coe_injective e]
      have e0 : w.re = 0 := hw
      rw [e0]; exact ⟨le_rfl, hm⟩
  -- the two arms of the held pair stay in the strip and on its left edge
  have rng : I.strip ∪ I.base ⊆ range pt := by
    rintro _ (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) <;> exact ⟨w, rfl⟩
  set Sh : Sph → Sph := atInfinity (deck 1) with hSh
  have cSh : ContinuousOn Sh (range pt) := atInf_cont (by unfold IGBlueprint.deck; fun_prop)
  have cA0 : ContinuousOn (Sh ∘ A0.run) (Icc 0 1) :=
    cSh.comp (IGBlueprint.Lib.N17_2Window.continuous_run A0).continuousOn
      fun t ht => rng (A0trace ⟨t, ht, rfl⟩)
  obtain ⟨φ1, hφ1⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked cA0
  have shift_eq : liftShift A0 1 = Curve.ofFun (Sh ∘ A0.run) := rfl
  have shift_start : (liftShift A0 1).start = Sh (pt ((I.driver : ℂ)*Complex.I)) := by
    rw [shift_eq, hφ1.start]
    show Sh (A0.run 0) = _
    rw [A0start]
  have shift_trace : (liftShift A0 1).trace ⊆ I.strip ∪ I.base := by
    rw [shift_eq, hφ1.trace]
    rintro _ ⟨t, ht, rfl⟩
    have h := A0trace ⟨t, ht, rfl⟩
    show Sh (A0.run t) ∈ _
    have re_deck : ∀ w : ℂ, (IGBlueprint.deck 1 w).re = w.re := by
      intro w; unfold IGBlueprint.deck; simp
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · rw [← e]
      refine Or.inl ⟨IGBlueprint.deck 1 w, ?_, rfl⟩
      show (IGBlueprint.deck 1 w).re ∈ Ioo 0 I.modulus
      rw [re_deck]; exact hw
    · rw [← e]
      refine Or.inr ⟨IGBlueprint.deck 1 w, ?_, rfl⟩
      show (IGBlueprint.deck 1 w).re = 0
      rw [re_deck]; exact hw
  have piece1 : (I.pieces A0 true).1.trace ⊆ I.strip ∪ I.base := by
    rw [AnnularCut.pieces, if_pos rfl]
    refine (join_trace _ _ ?_).trans (union_subset ((seg I _ _).2.trans subset_union_right) A0trace)
    rw [(seg I _ _).1]
    exact A0start.symm
  have piece2 : (I.pieces A0 true).2.trace ⊆ I.strip ∪ I.base := by
    rw [AnnularCut.pieces, if_pos rfl]
    refine (join_trace _ _ ?_).trans (union_subset ((seg I _ _).2.trans subset_union_right) shift_trace)
    rw [(seg I _ _).1, shift_start]
    show _ = pt (IGBlueprint.deck 1 ((I.driver : ℂ)*Complex.I))
    congr 1
    unfold IGBlueprint.deck
    push_cast
    ring
  -- limits over one period of the left edge
  have lim1 : ∀ y ∈ Icc J.driver (J.driver + fullTurn), ∃ z : ℂ, z.re ∈ Ico 0 I.modulus ∧
      Tendsto Φ (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 z) := by
    intro y hy
    by_cases c : y ≤ J.force
    · obtain ⟨z, hz, t⟩ := h1 y ⟨hy.1, c⟩
      exact ⟨z, inS z (piece1 hz), t⟩
    · obtain ⟨z, hz, t⟩ := h2 y ⟨(not_le.1 c).le, hy.2⟩
      exact ⟨z, inS z (piece2 hz), t⟩
  set O : Set ℂ := J.openStrip with hO
  have hOre : O = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  have Opre : IsPreconnected O :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt J.modulus)).isPreconnected
  set τ := IGBlueprint.Lib.N79_1RingEdge.τ with hτ
  have τ0 : τ ≠ 0 := by
    rw [hτ]; unfold IGBlueprint.Lib.N79_1RingEdge.τ
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have τre : ∀ n : ℤ, ((n : ℂ)*τ).re = 0 := by
    intro n; rw [hτ]; unfold IGBlueprint.Lib.N79_1RingEdge.τ; simp
  have shiftO : ∀ (n : ℤ), ∀ w ∈ O, w + n*τ ∈ O := by
    intro n w hw
    show (w + n*τ).re ∈ Ioo 0 J.modulus
    rw [Complex.add_re, τre, add_zero]; exact hw
  have period : ∀ n : ℤ, ∃ k : ℤ, ∀ w ∈ O, Φ (w + n*τ) = Φ w + k*τ := by
    intro n
    have each : ∀ w ∈ O, ∃ k : ℤ, Φ (w + n*τ) = Φ w + k*τ := by
      intro w hw
      have a := hΦ w hw
      have b := hΦ _ (shiftO n w hw)
      refine (sI.inj (Φ w) a.1 (Φ (w + n*τ)) b.1).1 ?_
      rw [a.2, b.2, sJ.per]
    set gg : ℂ → ℝ := fun w => ((Φ (w + n*τ) - Φ w)/τ).re with hgg
    have val : ∀ w ∈ O, ∀ k : ℤ, Φ (w + n*τ) = Φ w + k*τ → gg w = k := by
      intro w _ k e
      simp only [hgg]
      rw [e, add_sub_cancel_left, mul_div_cancel_right₀ _ τ0, Complex.intCast_re]
    have cg : ContinuousOn gg O := by
      refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.sub ?_ hΦc) _)
      exact hΦc.comp (continuous_id.add continuous_const).continuousOn (fun w hw => shiftO n w hw)
    have w0 : ((J.modulus/2 : ℝ) : ℂ) ∈ O := by
      show ((J.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    obtain ⟨k, hk⟩ := each _ w0
    refine ⟨k, fun w hw => ?_⟩
    obtain ⟨k', hk'⟩ := each w hw
    have h := int_const Opre cg (fun v hv => by
      obtain ⟨j, hj⟩ := each v hv
      exact ⟨j, val v hv j hj⟩) _ hw _ w0
    rw [val w hw k' hk', val _ w0 k hk] at h
    rw [hk']
    have : k' = k := by exact_mod_cast h
    rw [this]
  -- limits on the whole left edge and inside
  set S : Set ℂ := {w : ℂ | w.re ∈ Ico 0 J.modulus} with hS
  have lim : ∀ x ∈ S, ∃ z : ℂ, z.re ∈ Ico 0 I.modulus ∧ Tendsto Φ (𝓝[O] x) (𝓝 z) := by
    intro x hx
    rcases hx.1.eq_or_lt with e0 | pos
    swap
    · have xO : x ∈ O := ⟨pos, hx.2⟩
      exact ⟨Φ x, Ioo_subset_Ico_self (hΦ x xO).1, hΦc x xO⟩
    have ft : (0 : ℝ) < fullTurn := by unfold IGBlueprint.fullTurn; positivity
    set n : ℤ := ⌊(x.im - J.driver)/fullTurn⌋ with hn
    set y : ℝ := x.im - fullTurn*n with hy
    have hy' : y ∈ Icc J.driver (J.driver + fullTurn) := by
      have a := Int.floor_le ((x.im - J.driver)/fullTurn)
      have b := Int.lt_floor_add_one ((x.im - J.driver)/fullTurn)
      rw [← hn, le_div_iff₀ ft] at a
      rw [← hn, div_lt_iff₀ ft] at b
      constructor <;> (rw [hy]; nlinarith)
    have ex : x = (y : ℂ)*Complex.I + n*τ := by
      rw [hτ, hy]
      unfold IGBlueprint.Lib.N79_1RingEdge.τ IGBlueprint.fullTurn
      apply Complex.ext <;> simp [← e0] <;> ring
    obtain ⟨z, hz, tz⟩ := lim1 y hy'
    obtain ⟨k, hk⟩ := period n
    refine ⟨z + k*τ, by rw [Complex.add_re, τre, add_zero]; exact hz, ?_⟩
    have back : Tendsto (fun w => w - n*τ) (𝓝[O] x) (𝓝[O] ((y : ℂ)*Complex.I)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun w => w - n*τ) (𝓝 x) (𝓝 (x - n*τ)) := (continuous_id.sub continuous_const).tendsto x
        have e : x - n*τ = (y : ℂ)*Complex.I := by rw [ex]; ring
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have := shiftO (-n) w hw
        rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
    have h := (tz.comp back).add_const ((k : ℂ)*τ)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - n*τ ∈ O := by
      have := shiftO (-n) w hw
      rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
    have := hk _ hw'
    rw [sub_add_cancel] at this
    exact this.symm
  have dense : S ⊆ closure O := by
    intro x hx
    rw [hOre, ← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
      closure_Ioo hmJ.ne]
    exact Ico_subset_Icc_self hx
  set Ψ := extendFrom O Φ with hΨ
  have cΨ : ContinuousOn Ψ S := continuousOn_extendFrom dense fun x hx => by
    obtain ⟨z, -, t⟩ := lim x hx
    exact ⟨z, t⟩
  have inner : ∀ w ∈ O, Ψ w = Φ w := fun w hw => extendFrom_eq (subset_closure hw) (hΦc w hw)
  have reΨ : ∀ x ∈ S, (Ψ x).re ∈ Ico 0 I.modulus := by
    intro x hx
    obtain ⟨z, hz, t⟩ := lim x hx
    have : Ψ x = z := extendFrom_eq (dense hx) t
    rw [this]; exact hz
  have OS : O ⊆ S := fun w hw => Ioo_subset_Ico_self hw
  have eqlog : EqOn (fun w => I.logPoint (Ψ w)) J.logPoint S := by
    refine Set.EqOn.of_subset_closure (s := O) (fun w hw => ?_) ?_ ?_ OS dense
    · show I.logPoint (Ψ w) = J.logPoint w
      rw [inner w hw]; exact (hΦ w hw).2
    · exact sI.cont.comp cΨ fun x hx => Ico_subset_Icc_self (reΨ x hx)
    · exact sJ.cont.mono fun w hw => Ico_subset_Icc_self hw
  refine ⟨Ψ, ⟨cΨ, fun w hw => ?_, fun w hw => ⟨reΨ w hw, eqlog hw⟩, ?_⟩, inner⟩
  · rw [inner w hw]; exact (hΦ w hw).1
  · have xS : (J.driver : ℂ)*Complex.I ∈ S := by
      show ((J.driver : ℂ)*Complex.I).re ∈ Ico 0 J.modulus
      simp [hmJ]
    have e : Ψ ((J.driver : ℂ)*Complex.I) = value A0.finish := extendFrom_eq (dense xS) hdrv
    rw [e, A0finish]
    have : A.run T ∈ range pt := rng (htr ⟨T, Ioo_subset_Icc_self hT, rfl⟩)
    obtain ⟨w, hw⟩ := this
    rw [← hw]
    rfl

/-- away from the outer edge of `J` the reading stays away from the outer edge of `I` -/
theorem read_low (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (Ψ : ℂ → ℂ)
    (hΨc : ContinuousOn Ψ {w : ℂ | w.re ∈ Ico 0 J.modulus}) (hΨm : ∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip)
    (hΨ : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → (Ψ w).re ∈ Ico 0 I.modulus ∧ I.logPoint (Ψ w) = J.logPoint w)
    (c : ℝ) (hc : c < J.modulus) :
    ∃ c' < I.modulus, ∀ w : ℂ, w.re ∈ Icc 0 c → (Ψ w).re ≤ c' := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  set S : Set ℂ := {w : ℂ | w.re ∈ Ico 0 J.modulus} with hS
  have OS : J.openStrip ⊆ S := fun w hw => Ioo_subset_Ico_self hw
  have dense : S ⊆ closure J.openStrip := by
    intro x hx
    have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [e, ← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
      closure_Ioo hmJ.ne]
    exact Ico_subset_Icc_self hx
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  have τre : ∀ n : ℤ, ((n : ℂ) * τ).re = 0 := by
    intro n; rw [hτ]; simp
  have shift : ∀ n : ℤ, ∀ w : ℂ, (w + n * τ).re = w.re := by
    intro n w; rw [Complex.add_re, τre, add_zero]
  have per : ∀ n : ℤ, EqOn (fun w => (Ψ (w + n * τ)).re) (fun w => (Ψ w).re) S := by
    intro n
    refine Set.EqOn.of_subset_closure (s := J.openStrip) (fun w hw => ?_) ?_ ?_ OS dense
    · have hw' : w + n * τ ∈ J.openStrip := by
        show (w + n * τ).re ∈ Ioo 0 J.modulus
        rw [shift]; exact hw
      have e : I.logPoint (Ψ w) = I.logPoint (Ψ (w + n * τ)) := by
        rw [(hΨ w (OS hw)).2, (hΨ _ (OS hw')).2]
        exact (sJ.per w n).symm
      obtain ⟨k, hk⟩ := same_point I hI (hΨm w hw) (hΨm _ hw') e
      show (Ψ (w + n * τ)).re = (Ψ w).re
      rw [hk, ← hτ, shift]
    · refine Complex.continuous_re.comp_continuousOn (hΨc.comp (continuous_id.add continuous_const).continuousOn ?_)
      intro w hw
      show (w + n * τ).re ∈ Ico 0 J.modulus
      rw [shift]; exact hw
    · exact Complex.continuous_re.comp_continuousOn hΨc
  set K : Set ℂ := Icc 0 c ×ℂ Icc 0 (2 * π) with hK
  have Kc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have KS : K ⊆ S := fun w hw => ⟨hw.1.1, hw.1.2.trans_lt hc⟩
  have fold : ∀ w : ℂ, w.re ∈ Icc 0 c → ∃ z ∈ K, (Ψ w).re = (Ψ z).re := by
    intro w hw
    have ft : (0 : ℝ) < 2 * π := by positivity
    set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
    set z : ℂ := w + (-n : ℤ) * τ with hz
    have zim : z.im = w.im - n * (2 * π) := by
      rw [hz, hτ]; simp; ring
    have zre : z.re = w.re := shift _ _
    have a := Int.floor_le (w.im / (2 * π))
    have b := Int.lt_floor_add_one (w.im / (2 * π))
    rw [← hn, le_div_iff₀ ft] at a
    rw [← hn, div_lt_iff₀ ft] at b
    refine ⟨z, ⟨by rw [mem_preimage, zre]; exact hw, ?_⟩, ?_⟩
    · show z.im ∈ Icc 0 (2 * π)
      rw [zim]; constructor <;> nlinarith
    · have := per (-n) (show w ∈ S from ⟨hw.1, hw.2.trans_lt hc⟩)
      exact this.symm
  rcases K.eq_empty_or_nonempty with e | ne
  · refine ⟨0, hm, fun w hw => ?_⟩
    obtain ⟨z, hz, -⟩ := fold w hw
    rw [e] at hz
    exact absurd hz (notMem_empty _)
  · obtain ⟨z, hz, max⟩ := Kc.exists_isMaxOn ne
      (Complex.continuous_re.comp_continuousOn (hΨc.mono KS))
    refine ⟨(Ψ z).re, (hΨ z (KS hz)).1.2, fun w hw => ?_⟩
    obtain ⟨v, hv, e⟩ := fold w hw
    rw [e]
    exact max hv

/-! ### Lines given by paths in the strip -/
theorem phys_ofFun (I : AnnularCut) (hI : I.marked) (F : ℝ → ℂ) (hF : ContinuousOn F (Icc 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (F s).re ∈ Icc 0 I.modulus) :
    phys I (Curve.ofFun fun s => pt (F s)) = Curve.ofFun fun s => I.logPoint (F s) := by
  have cF : ContinuousOn (fun s => pt (F s)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hF
  have cΦ : ContinuousOn (I.logPoint ∘ value) ((fun s => pt (F s)) '' Icc 0 1) := by
    refine (IGBlueprint.QGrow.strip_facts I hI).cont.comp (value_cont.mono ?_) ?_
    · rintro _ ⟨s, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [IGBlueprint.Lib.N79_2.value_pt]
      exact hm s hs
  exact IGBlueprint.Lib.N47_2Fin.map_ofFun cF cΦ

theorem firstTime_one {c : Curve} {S : Set Sph} (h : ∀ t ∈ unitInterval, c.run t ∈ S → t = 1) :
    c.firstTime S = 1 := by
  have low : ∀ t ∈ insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ S}, 1 ≤ t := by
    rintro t (rfl | ht)
    · exact le_rfl
    · exact (h t ht.1 ht.2).ge
  exact le_antisymm (csInf_le ⟨1, low⟩ (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ low)

theorem before_one {c : Curve} {S : Set Sph} (h : c.firstTime S = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    c.run t ∉ S := by
  intro hs
  have : c.firstTime S ≤ t := by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.le⟩, hs⟩)
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1
  rw [h] at this
  exact absurd this (not_le.2 ht.2)

/-- a graph of the field, drawn by an injective path of the closed strip which meets the outer edge only at its end,
once all initial parts of the path follow the field -/
theorem graph_of (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (h : Fld J.window) (F : ℝ → ℂ)
    (hF : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1))
    (hlt : ∀ s ∈ Ico (0 : ℝ) 1, (F s).re ∈ Ico 0 J.modulus) (h1 : (F 1).re = J.modulus)
    (h0 : F 0 = J.driver * Complex.I) (φ : ℝ → ℝ) (hφ : Clocked (fun s => pt (F s)) φ)
    (hs : StrictMonoOn φ (Icc 0 1))
    (parts : ∀ s₀ < (1 : ℝ), ∃ s ∈ Ioo s₀ 1, 0 < s ∧ J.follows p h false (Curve.ofFun fun r => pt (F (s * r)))) :
    J.graphAt p h false (Curve.ofFun fun s => pt (F s)) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set H : Curve := Curve.ofFun fun s => pt (F s) with hH
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zer : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have run : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, φ s = t ∧ H.run t = pt (F s) := by
    intro t ht
    obtain ⟨s, hs', e⟩ := hφ.surj ht
    exact ⟨s, hs', e, by rw [← e]; exact hφ.run s hs'⟩
  have φ0 : φ 0 = 0 := hφ.toClk.zero
  have φ1 : φ 1 = 1 := hφ.toClk.one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨s, hs1, es, rs⟩ := run x hx
    obtain ⟨s', hs2, es', rs'⟩ := run y hy
    rw [rs, rs'] at e
    rw [← es, ← es', hi hs1 hs2 (OnePoint.coe_injective e)]
  · show H.run 0 = pt ((J.driver : ℂ) * Complex.I)
    have r0 := hφ.run 0 zer
    rw [φ0, h0] at r0
    exact r0
  · refine ⟨F 1, h1, ?_⟩
    show pt (F 1) = H.run 1
    conv_rhs => rw [← φ1]
    exact (hφ.run 1 one).symm
  · refine firstTime_one fun t ht hmem => ?_
    obtain ⟨s, hs1, es, rs⟩ := run t ht
    rw [rs] at hmem
    obtain ⟨z, hz, ez⟩ := hmem
    have : s = 1 := by
      refine le_antisymm hs1.2 (not_lt.1 fun c => ?_)
      have := (hlt s ⟨hs1.1, c⟩).2
      rw [← OnePoint.coe_injective ez] at this
      exact this.ne hz
    rw [← es, this, φ1]
  · rw [hH, hφ.trace]
    rintro _ ⟨s, hs1, rfl⟩
    rcases lt_or_eq_of_le hs1.2 with c | c
    · have r := hlt s ⟨hs1.1, c⟩
      rcases r.1.eq_or_lt with e | e
      · exact Or.inl (Or.inr ⟨F s, e.symm, rfl⟩)
      · exact Or.inl (Or.inl ⟨F s, ⟨e, r.2⟩, rfl⟩)
    · exact Or.inr ⟨F 1, h1, by rw [c]⟩
  · refine follows_of_parts p J h false H fun u₀ hu₀ => ?_
    obtain ⟨s₀, hs₀, big⟩ : ∃ s₀ ∈ Ico (0 : ℝ) 1, u₀ < φ s₀ := by
      have c : ContinuousWithinAt φ (Icc 0 1) 1 := hφ.toClk.cont 1 one
      have ev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, u₀ < φ t := c.eventually (lt_mem_nhds (by rw [φ1]; exact hu₀))
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 ev
      set s₀ := max 0 (1 - ε / 2) with hs₀
      have a : s₀ < 1 := max_lt one_pos (by linarith)
      have b : 1 - ε / 2 ≤ s₀ := le_max_right _ _
      refine ⟨s₀, ⟨le_max_left _ _, a⟩, hb ⟨?_, le_max_left _ _, a.le⟩⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨s, hs', spos, hf⟩ := parts s₀ hs₀.2
    have sm : s ∈ Icc (0 : ℝ) 1 := ⟨spos.le, hs'.2.le⟩
    have s0m : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1, hs₀.2.le⟩
    refine ⟨φ s, ⟨big.trans (hs s0m sm hs'.1), φ1 ▸ hs sm one hs'.2⟩, ?_⟩
    have e : H.part 0 (φ s) = Curve.ofFun fun r => pt (F (s * r)) := by
      have := part_at hφ (le_refl (0 : ℝ)) spos.le hs'.2.le
      rw [φ0] at this
      rw [hH, this]
      simp only [sub_zero, zero_add]
    rw [e]; exact hf

end IGBlueprint.FullStopped

end

end FullStoppedProof

end

end

end

end RemainderPart

end Part_FullFromStopped

end
