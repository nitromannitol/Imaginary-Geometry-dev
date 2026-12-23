import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Steps79
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr04

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 6019 to 6542. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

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

noncomputable section FullPart
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ## `RemainderFull` for line 1 from `Remainder` (x2) -/
namespace IGBlueprint.RefRoot
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport
  IGBlueprint.QLines IGBlueprint.CutRoute
open scoped NNReal ENNReal Real Classical

/-- what `linesGiven` says about line 1 at one field -/
def LinesAt (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop :=
  (∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ A, I.lineBefore p h false A ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
    A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1) ∧
  (∀ A G, I.lineBefore p h false A → I.graphAt p h false G → A.Prefix G) ∧
  (∀ A B, I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A) ∧
  (∀ A B, I.graphAt p h false A → I.graphAt p h false B → A = B)

/-- **FullFromStopped** (x2, open; NO probability). `h` a field whose stopped lines of `I` continue as lines of the grown
cut `J` for a short time (the conclusion of `Remainder`), and whose line 1 behaves in both cuts as `linesGiven` says. Then the
whole line of `I` up to the outer edge is the whole line of `J`, in both directions. -/
def FullFromStopped (p : PairParameters) : Prop :=
  ∀ (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (h : Fld I.window), I.marked → I.separated → J.marked →
    J.separated → J.outer = I.outer → LinesAt p I h → LinesAt p J (restrictField J.window h) →
    (∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ T₁ ∈ Ioo T 1,
      ∃ T₂ ∈ Ico T₁ 1, ∃ B : Curve, J.lineBefore p (restrictField J.window h) false B ∧
        phys J B = phys I (A.part T T₂) ∧ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅) →
    I.lineBefore p h false A → GrownAt I A T J → Reads I (A.part 0 T) J Φ →
      (∀ G, I.graphAt p h false G →
        ∃ H, J.graphAt p (restrictField J.window h) false H ∧ Continues I J Φ G H) ∧
      (∀ H, J.graphAt p (restrictField J.window h) false H →
        ∃ G, I.graphAt p h false G ∧ Continues I J Φ G H)

theorem linesAt_ae {p : PairParameters} {I : AnnularCut} (hl : I.linesGiven p) :
    ∀ᵐ h ∂I.gaussian p, LinesAt p I h := by
  have h0 : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ A, I.lineBefore p h false A ∧
      (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
      A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · exact (hl.2.1 false n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hn
  filter_upwards [h0, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1] with h h1 h2 h3 h4
  exact ⟨h1, fun A G => h2 false A G, fun A B => h3 false A B, fun A B => h4 false A B⟩

/-- **the root for line 1** -/
theorem remainderFull_one (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hr : Remainder p) (hf : FullFromStopped p) : RemainderFull p false := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  filter_upwards [hr I good s hs K hK, fiber_given hK, ae_given hK grows.2.1, ae_given hK (linesAt_ae lI)]
    with J hrem hfib hgr hfI
  intro hJm hJs hlaw hsp
  have fJ : ∀ᵐ h ∂K J, LinesAt p J (restrictField J.window h) := by
    have h1 := linesAt_ae (hL J hJm hsp)
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  filter_upwards [hrem hJm hJs hlaw hsp, hfib, hgr, hfI, fJ] with h r1 r2 r3 r4 r5
  intro A T hA hG Φ hΦ
  have houter : J.outer = I.outer := by
    rw [r2] at r3
    obtain ⟨B, -, hc⟩ := r3
    exact hc.1
  exact hf I J A T Φ h good.1 good.2.1 hJm hsp houter r4 r5 r1 hA hG hΦ

/-- with the first root: `RemainderFull` for line 1 from the pieces of the reference coupling -/
theorem remainderFull_one_of_pieces (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hf : FullFromStopped p) (hg : GrowSome p)
    (hks : KernelShift p) (hstop : CutStop p) (hj : CutJ p) (hcr : CutRef p) (hro : RefOrdered p) (hrl : RefLineS p)
    (hrf : RefFollowsS p) (hce : CollarEq p) (hrc : RefChartS p) : RemainderFull p false :=
  remainderFull_one p hL
    (remainder_ref p hp hg (fun I hI hsep => by
      filter_upwards [(hL I hI hsep).2.2.2.1] with h h1
      exact fun A A' => h1 false A A') hks hstop hj hcr hro hrl hrf hce hrc) hf

end IGBlueprint.RefRoot

end FullPart

/-! The proof of `FullFromStopped`. Nothing above this line is changed. -/
section FullStoppedProof

noncomputable section

namespace IGBlueprint.FullStopped
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open scoped NNReal ENNReal Real Classical

/-! ### The disk lift of a marked cut at the outer edge -/
theorem int_const {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsPreconnected O) {g : X → ℝ} (hg : ContinuousOn g O)
    (hi : ∀ w ∈ O, ∃ k : ℤ, g w = k) : ∀ a ∈ O, ∀ b ∈ O, g a = g b := by
  have key : ∀ a ∈ O, ∀ b ∈ O, ¬ g a < g b := by
    intro a ha b hb hab
    obtain ⟨ka, ea⟩ := hi a ha
    obtain ⟨kb, eb⟩ := hi b hb
    have h1 : ka < kb := by
      have : (ka : ℝ) < kb := by rw [← ea, ← eb]; exact hab
      exact_mod_cast this
    have h2 : (ka : ℝ) + 1 ≤ kb := by exact_mod_cast h1
    obtain ⟨c, hc, ec⟩ := hO.intermediate_value ha hb hg (show (ka : ℝ) + 1/2 ∈ Icc (g a) (g b) from
      ⟨by rw [ea]; linarith, by rw [eb]; linarith⟩)
    obtain ⟨k, ek⟩ := hi c hc
    have : (2*k : ℤ) = 2*ka + 1 := by
      have : (2 : ℝ)*k = 2*ka + 1 := by rw [← ek, ec]; ring
      exact_mod_cast this
    omega
  intro a ha b hb
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

theorem edge_base (I : AnnularCut) (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧ I.edgeAngle 0 = 0 ∧
      ∀ y : ℝ, Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (Complex.exp ((I.edgeAngle y : ℂ) * Complex.I))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := IGBlueprint.Lib.N79_2.pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((IGBlueprint.Lib.N79_2.stripDisk_edge hm hI.2.2.2.2.1 hc
    (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (IGBlueprint.Lib.N79_2.pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem edge_neBot (I : AnnularCut) (hm : 0 < I.modulus) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot :=
  IGBlueprint.Lib.N79_2.neBot_edge hm y

/-- the limit of the disk lift at a point of the outer edge -/
theorem edge_lim (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 ((I.edgeAngle y : ℂ) * Complex.I)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨⟨hd, hexp, -⟩, -⟩ := IGBlueprint.QLines.cut_lift hI
  set x : ℂ := (I.modulus : ℂ) + y * Complex.I with hx
  set e : ℝ := I.edgeAngle y with he
  have hlog := (edge_base I hI).2.2.2 y
  rw [← hx, ← he] at hlog
  have hq : Tendsto (fun w => Complex.exp (I.diskLift w - (e : ℂ) * Complex.I)) (𝓝[I.openStrip] x) (𝓝 1) := by
    have h1 := hlog.div_const (Complex.exp ((e : ℂ) * Complex.I))
    rw [div_self (Complex.exp_ne_zero _)] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Complex.exp_sub, hexp w hw]
  have hsm : ∀ᶠ w in 𝓝[I.openStrip] x,
      ‖Complex.exp (I.diskLift w - (e : ℂ) * Complex.I) - 1‖ < 1 / 2 := by
    have := hq.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with w hw
    rwa [dist_eq_norm] at hw
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hsm
  set U : Set ℂ := ball x δ ∩ I.openStrip with hU
  have Ucv : Convex ℝ U := (convex_ball x δ).inter (IGBlueprint.Lib.N79_1RingEdge.convex_strip I.modulus)
  set M : ℂ → ℂ := fun w => Complex.log (Complex.exp (I.diskLift w - (e : ℂ) * Complex.I)) with hM
  have cL : ContinuousOn I.diskLift U := hd.continuousOn.mono inter_subset_right
  have cM : ContinuousOn M U := by
    refine ContinuousOn.clog (Complex.continuous_exp.comp_continuousOn (cL.sub continuousOn_const))
      fun w hw => ?_
    have h : ‖Complex.exp (I.diskLift w - (e : ℂ) * Complex.I) - 1‖ < 1 / 2 := hsub hw
    refine Or.inl ?_
    have h2 := (Complex.abs_re_le_norm (Complex.exp (I.diskLift w - (e : ℂ) * Complex.I) - 1)).trans_lt h
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith [h2.1]
  have τ0 : (2 * π : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  set g : ℂ → ℝ := fun w => ((I.diskLift w - (e : ℂ) * Complex.I - M w) / ((2 * π : ℂ) * Complex.I)).re with hg
  have int : ∀ w ∈ U, ∃ k : ℤ, I.diskLift w - (e : ℂ) * Complex.I - M w = k * ((2 * π : ℂ) * Complex.I) := by
    intro w _
    have : Complex.exp (M w) = Complex.exp (I.diskLift w - (e : ℂ) * Complex.I) :=
      Complex.exp_log (Complex.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    refine ⟨-n, ?_⟩
    rw [hn]; push_cast; ring
  have val : ∀ w ∈ U, ∀ k : ℤ, I.diskLift w - (e : ℂ) * Complex.I - M w = k * ((2 * π : ℂ) * Complex.I) →
      g w = k := by
    intro w _ k hk
    simp only [hg]
    rw [hk, mul_div_cancel_right₀ _ τ0, Complex.intCast_re]
  have cg : ContinuousOn g U :=
    Complex.continuous_re.comp_continuousOn (((cL.sub continuousOn_const).sub cM).div_const _)
  have neb : (𝓝[I.openStrip] x).NeBot := edge_neBot I hm y
  have hUmem : U ∈ 𝓝[I.openStrip] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin
  obtain ⟨w0, hw0⟩ := Filter.nonempty_of_mem hUmem
  obtain ⟨k, hk⟩ := int w0 hw0
  have allk : ∀ w ∈ U, I.diskLift w = (e : ℂ) * Complex.I + k * ((2 * π : ℂ) * Complex.I) + M w := by
    intro w hw
    obtain ⟨j, hj⟩ := int w hw
    have h := IGBlueprint.FullStopped.int_const Ucv.isPreconnected cg
      (fun v hv => by obtain ⟨i, hi⟩ := int v hv; exact ⟨i, val v hv i hi⟩) w hw w0 hw0
    rw [val w hw j hj, val w0 hw0 k hk] at h
    have : j = k := by exact_mod_cast h
    rw [this] at hj
    linear_combination hj
  have tM : Tendsto M (𝓝[I.openStrip] x) (𝓝 0) := by
    have := hq.clog Complex.one_mem_slitPlane
    rwa [Complex.log_one] at this
  have tL : Tendsto I.diskLift (𝓝[I.openStrip] x)
      (𝓝 ((e : ℂ) * Complex.I + k * ((2 * π : ℂ) * Complex.I))) := by
    have := tM.const_add ((e : ℂ) * Complex.I + k * ((2 * π : ℂ) * Complex.I))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hUmem] with w hw
    exact (allk w hw).symm
  have hee : e = e + k * (2 * π) := by
    have h : e = (limUnder (𝓝[I.openStrip] x) I.diskLift).im := rfl
    rw [tL.limUnder_eq] at h
    simpa using h
  have k0 : (k : ℝ) = 0 := by
    have h : (k : ℝ) * (2 * π) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (by positivity)
  have k0' : (k : ℂ) = 0 := by
    have : k = 0 := by exact_mod_cast k0
    rw [this, Int.cast_zero]
  rwa [k0', zero_mul, add_zero] at tL

theorem lift_shift (I : AnnularCut) (hI : I.marked) (n : ℤ) (w : ℂ) (hw : w ∈ I.openStrip) :
    w + n * ((2 * π : ℂ) * Complex.I) ∈ I.openStrip ∧
      I.diskLift (w + n * ((2 * π : ℂ) * Complex.I)) = I.diskLift w + n * ((2 * π : ℂ) * Complex.I) := by
  have one : ∀ v ∈ I.openStrip, I.diskLift (v + (2 * π : ℂ) * Complex.I) =
      I.diskLift v + (2 * π : ℂ) * Complex.I := by
    intro v hv
    have := (IGBlueprint.QLines.cut_lift hI).2.1 v hv
    push_cast at this
    exact this
  have mem : ∀ (m : ℤ), ∀ v ∈ I.openStrip, v + m * ((2 * π : ℂ) * Complex.I) ∈ I.openStrip := by
    intro m v hv
    have e : (v + m * ((2 * π : ℂ) * Complex.I)).re = v.re := by simp
    show _ ∈ Ioo 0 I.modulus
    rw [e]; exact hv
  refine ⟨mem n w hw, ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have e : w + ((m + 1 : ℤ) : ℂ) * ((2 * π : ℂ) * Complex.I) =
        (w + ((m : ℤ) : ℂ) * ((2 * π : ℂ) * Complex.I)) + (2 * π : ℂ) * Complex.I := by push_cast; ring
    rw [e, one _ (mem _ _ hw), ih]; push_cast; ring
  | pred m ih =>
    have e : (w + ((-(m : ℤ) - 1 : ℤ) : ℂ) * ((2 * π : ℂ) * Complex.I)) + (2 * π : ℂ) * Complex.I =
        w + ((-(m : ℤ) : ℤ) : ℂ) * ((2 * π : ℂ) * Complex.I) := by push_cast; ring
    have h := one _ (mem (-(m : ℤ) - 1) _ hw)
    rw [e, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem edge_shift (I : AnnularCut) (hI : I.marked) (n : ℤ) (y : ℝ) :
    I.edgeAngle (y + n * (2 * π)) = I.edgeAngle y + n * (2 * π) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  set x : ℂ := (I.modulus : ℂ) + y * Complex.I with hx
  have ex : ((I.modulus : ℂ) + ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = x + n * τ := by
    rw [hx, hτ]; push_cast; ring
  have neb : (𝓝[I.openStrip] x).NeBot := edge_neBot I hm y
  have mv : Tendsto (fun w => w + n * τ) (𝓝[I.openStrip] x) (𝓝[I.openStrip] (x + n * τ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_id.add continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (lift_shift I hI n w hw).1
  have h1 := (edge_lim I hI (y + n * (2 * π)))
  rw [ex] at h1
  have h2 := h1.comp mv
  have h3 : Tendsto (I.diskLift ∘ fun w => w + n * τ) (𝓝[I.openStrip] x)
      (𝓝 ((I.edgeAngle y : ℂ) * Complex.I + n * τ)) := by
    refine ((edge_lim I hI y).add_const ((n : ℂ) * τ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (lift_shift I hI n w hw).2.symm
  have := congrArg Complex.im (tendsto_nhds_unique h2 h3)
  simpa [hτ] using this

theorem edge_surj (I : AnnularCut) (hI : I.marked) (θ : ℝ) : ∃ y, I.edgeAngle y = θ := by
  obtain ⟨hc, -, h0, -⟩ := edge_base I hI
  have tp : (0 : ℝ) < 2 * π := by positivity
  set n : ℤ := ⌊θ / (2 * π)⌋ with hn
  have h1 : (n : ℝ) * (2 * π) ≤ θ := by
    have := Int.floor_le (θ / (2 * π))
    rwa [← hn, le_div_iff₀ tp] at this
  have h2 : θ ≤ ((n + 1 : ℤ) : ℝ) * (2 * π) := by
    have := (Int.lt_floor_add_one (θ / (2 * π))).le
    rw [← hn, div_le_iff₀ tp] at this
    push_cast; linarith
  have v : ∀ m : ℤ, I.edgeAngle (m * (2 * π)) = m * (2 * π) := by
    intro m
    have := edge_shift I hI m 0
    rwa [zero_add, h0, zero_add] at this
  have hab : (n : ℝ) * (2 * π) ≤ ((n + 1 : ℤ) : ℝ) * (2 * π) := h1.trans h2
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hab hc.continuousOn (show θ ∈ Icc (I.edgeAngle (n * (2 * π)))
    (I.edgeAngle (((n + 1 : ℤ) : ℝ) * (2 * π))) by rw [v, v]; exact ⟨h1, h2⟩)
  exact ⟨y, hy⟩

/-- the strip coordinate of a cut is read by the disk coordinate of the ring map -/
theorem diskLog_ring (I : AnnularCut) (hI : I.marked) : ∃ (K : Set ℂ) (F : ℂ → ℂ),
    IGBlueprint.Lib.RingGrowth.RingMap K I.modulus F ∧
      ∀ w ∈ I.openStrip, I.diskLog w = F (Complex.exp (w - I.modulus)) := by
  obtain ⟨F, hF, -, hv⟩ := IGBlueprint.QGrow.cut_ringMap_val I hI
  obtain ⟨-, -, -, hDv, -, -⟩ := IGBlueprint.QGrow.chart_facts I hI
  have hb : BijOn I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1.1.2.2.1
  refine ⟨_, F, hF, fun w hw => ?_⟩
  set z := Complex.exp (w - I.modulus) with hz
  have hζ : z ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-I.modulus)) 1 := by
    show Real.exp (-I.modulus) < ‖z‖ ∧ ‖z‖ < 1
    rw [hz, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩
  have hball : F z ∈ ball (0 : ℂ) 1 := (hF.bij.mapsTo hζ).1
  have hmem : pt (F z) ∈ disc := ⟨_, hball, rfl⟩
  have e1 : value (I.logPoint w) = localCoord I.outer.diskChart (F z) := (hv z hζ).symm
  have e2 : pt (value (I.logPoint w)) = I.outer.diskChart (pt (F z)) := by rw [e1, hDv _ hball]
  have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = pt (value (I.logPoint w)) := ⟨_, hmem, e2.symm⟩
  have hsp := Classical.epsilon_spec hex
  have h : InverseOn I.outer.diskChart disc (pt (value (I.logPoint w))) = pt (F z) :=
    hb.injOn hsp.1 hmem (hsp.2.trans e2)
  show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = F z
  rw [h, IGBlueprint.Lib.N79_2.value_pt]

/-- a sequence of the strip whose disk lift goes to a point of the outer edge goes to that point -/
theorem edge_proper (I : AnnularCut) (hI : I.marked) {α : Type} (l : Filter α) (w : α → ℂ) (y : ℝ)
    (hw : ∀ᶠ a in l, w a ∈ I.openStrip)
    (h : Tendsto (fun a => I.diskLift (w a)) l (𝓝 ((I.edgeAngle y : ℂ) * Complex.I))) :
    Tendsto w l (𝓝 ((I.modulus : ℂ) + y * Complex.I)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨⟨hd, hexp, -⟩, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨K, F, hF, hFw⟩ := diskLog_ring I hI
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  have re_to : ∀ m1 < I.modulus, ∀ᶠ a in l, m1 < (w a).re := by
    intro m1 h1
    have hρ : Real.exp (m1 - I.modulus) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨r, hr, hback⟩ := hF.back _ hρ
    have t1 : Tendsto (fun a => Real.exp (I.diskLift (w a)).re) l (𝓝 1) := by
      have h0 := (Complex.continuous_re.tendsto _).comp h
      have e0 : ((I.edgeAngle y : ℂ) * Complex.I).re = 0 := by simp
      rw [e0] at h0
      have := (Real.continuous_exp.tendsto 0).comp h0
      rwa [Real.exp_zero] at this
    filter_upwards [hw, t1.eventually (lt_mem_nhds hr)] with a ha hr1
    by_contra c
    have hζ : Complex.exp (w a - I.modulus) ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-I.modulus)) 1 := by
      show Real.exp (-I.modulus) < ‖Complex.exp (w a - I.modulus)‖ ∧ ‖Complex.exp (w a - I.modulus)‖ < 1
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      exact ⟨Real.exp_lt_exp.2 (by linarith [ha.1]), Real.exp_lt_one_iff.2 (by linarith [ha.2])⟩
    have hn : r < ‖F (Complex.exp (w a - I.modulus))‖ := by
      rw [← hFw _ ha, ← hexp _ ha, Complex.norm_exp]; exact hr1
    have := hback _ hζ hn
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re] at this
    exact c (by have := Real.exp_lt_exp.1 this; linarith)
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  set n : α → ℤ := fun a => ⌊(w a).im / (2 * π)⌋ with hn
  set w' : α → ℂ := fun a => w a - n a * τ with hw'
  have tp : (0 : ℝ) < 2 * π := by positivity
  have w're : ∀ a, (w' a).re = (w a).re := fun a => by simp [hw', hτ]
  have w'im : ∀ a, (w' a).im ∈ Icc 0 (2 * π) := by
    intro a
    have a1 := Int.floor_le ((w a).im / (2 * π))
    have a2 := (Int.lt_floor_add_one ((w a).im / (2 * π))).le
    rw [le_div_iff₀ tp] at a1
    rw [div_le_iff₀ tp] at a2
    have e : (w' a).im = (w a).im - n a * (2 * π) := by simp [hw', hτ]
    rw [e]
    simp only [hn]
    constructor <;> linarith
  set C : Set ℂ := Icc 0 I.modulus ×ℂ Icc 0 (2 * π) with hC
  have Cc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have inC : ∀ᶠ a in (u : Filter α), w' a ∈ C := by
    filter_upwards [hu hw] with a ha
    refine ⟨?_, w'im a⟩
    show (w' a).re ∈ Icc 0 I.modulus
    rw [w're]; exact Ioo_subset_Icc_self ha
  obtain ⟨z, hzC, hz⟩ := Cc.ultrafilter_le_nhds (u.map w') (le_principal_iff.2 inC)
  have tz : Tendsto w' u (𝓝 z) := hz
  have zre : z.re = I.modulus := by
    have t := (Complex.continuous_re.tendsto z).comp tz
    refine le_antisymm hzC.1.2 (le_of_forall_lt fun m1 h1 => ?_)
    set m2 := (m1 + I.modulus) / 2 with hm2
    have : m2 ≤ z.re := by
      refine ge_of_tendsto t ?_
      filter_upwards [hu (re_to m2 (by linarith))] with a ha
      show m2 ≤ (w' a).re
      rw [w're]; exact ha.le
    linarith
  have ez : z = (I.modulus : ℂ) + z.im * Complex.I := by
    apply Complex.ext <;> simp [zre]
  have w'O : ∀ᶠ a in (u : Filter α), w' a ∈ I.openStrip := by
    filter_upwards [hu hw] with a ha
    show (w' a).re ∈ Ioo 0 I.modulus
    rw [w're]; exact ha
  have tz' : Tendsto w' u (𝓝[I.openStrip] ((I.modulus : ℂ) + z.im * Complex.I)) := by
    rw [← ez]; exact tendsto_nhdsWithin_iff.2 ⟨tz, w'O⟩
  have tL' := (edge_lim I hI z.im).comp tz'
  have tn : Tendsto (fun a => (n a : ℂ) * τ) u
      (𝓝 ((I.edgeAngle y : ℂ) * Complex.I - (I.edgeAngle z.im : ℂ) * Complex.I)) := by
    refine ((h.mono_left hu).sub tL').congr' ?_
    filter_upwards [w'O] with a ha
    have := (lift_shift I hI (n a) (w' a) ha).2
    rw [← hτ] at this
    have e : w' a + n a * τ = w a := by simp [hw']
    rw [e] at this
    show I.diskLift (w a) - I.diskLift (w' a) = n a * τ
    rw [this]; ring
  have tnr : Tendsto (fun a => (n a : ℝ)) u (𝓝 ((I.edgeAngle y - I.edgeAngle z.im) / (2 * π))) := by
    have h1 := ((Complex.continuous_im.tendsto _).comp tn).div_const (2 * π)
    have e : ((I.edgeAngle y : ℂ) * Complex.I - (I.edgeAngle z.im : ℂ) * Complex.I).im =
        I.edgeAngle y - I.edgeAngle z.im := by simp
    rw [e] at h1
    refine h1.congr fun a => ?_
    have : ((n a : ℂ) * τ).im = n a * (2 * π) := by simp [hτ]
    show ((n a : ℂ) * τ).im / (2 * π) = n a
    rw [this, mul_div_cancel_right₀ _ tp.ne']
  set L := (I.edgeAngle y - I.edgeAngle z.im) / (2 * π) with hL
  set n0 : ℤ := round L with hn0
  have nev : ∀ᶠ a in (u : Filter α), n a = n0 := by
    have h1 := tnr.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨a0, ha0⟩ := Filter.Eventually.exists h1
    have same : ∀ᶠ a in (u : Filter α), n a = n a0 := by
      filter_upwards [h1] with a ha
      rw [Real.dist_eq] at ha ha0
      have : |((n a - n a0 : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(n a : ℝ) - n a0| ≤ |(n a : ℝ) - L| + |L - n a0| := abs_sub_le _ _ _
          _ < 1 := by rw [abs_sub_comm L]; linarith
      have : |n a - n a0| < 1 := by exact_mod_cast this
      have := Int.abs_lt_one_iff.1 this
      omega
    have La : L = n a0 := by
      refine tendsto_nhds_unique tnr (tendsto_const_nhds.congr' ?_)
      filter_upwards [same] with a ha
      rw [ha]
    have : n0 = n a0 := by rw [hn0, La, round_intCast]
    rw [this]; exact same
  have Ln : L = n0 := by
    refine tendsto_nhds_unique tnr (tendsto_const_nhds.congr' ?_)
    filter_upwards [nev] with a ha
    rw [ha]
  have ey : y = z.im + n0 * (2 * π) := by
    refine (edge_base I hI).2.1.injective ?_
    rw [edge_shift I hI]
    have := (div_eq_iff tp.ne').1 (hL.symm.trans Ln)
    linarith
  have tw : Tendsto w u (𝓝 (z + n0 * τ)) := by
    refine (tz.add_const ((n0 : ℂ) * τ)).congr' ?_
    filter_upwards [nev] with a ha
    simp [hw', ha]
  have : z + n0 * τ = (I.modulus : ℂ) + y * Complex.I := by
    rw [ey]
    conv_lhs => rw [ez]
    rw [hτ]; push_cast; ring
  rwa [this] at tw

/-! ### Reading one cut in the other -/
/-- the two disk lifts agree through the reading -/
theorem lift_reads (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (Φ : ℂ → ℂ)
    (hΦc : ContinuousOn Φ J.openStrip)
    (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hΦm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) :
    ∀ w ∈ J.openStrip, J.diskLift w = I.diskLift (Φ w) := by
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨⟨hdI, hexpI, h0I⟩, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨⟨hdJ, hexpJ, h0J⟩, -⟩ := IGBlueprint.QLines.cut_lift hJ
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  have τ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  have int : ∀ w ∈ J.openStrip, ∃ k : ℤ, J.diskLift w - I.diskLift (Φ w) = k * τ := by
    intro w hw
    have h1 : Complex.exp (J.diskLift w) = Complex.exp (I.diskLift (Φ w)) := by
      rw [hexpJ w hw, hexpI _ (hΦ w hw).1]
      show J.diskLog w = I.diskLog (Φ w)
      unfold AnnularCut.diskLog
      rw [ho, (hΦ w hw).2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [hn, hτ]; ring⟩
  set g : ℂ → ℝ := fun w => ((J.diskLift w - I.diskLift (Φ w)) / τ).re with hg
  have val : ∀ w, ∀ k : ℤ, J.diskLift w - I.diskLift (Φ w) = k * τ → g w = k := by
    intro w k hk
    simp only [hg]
    rw [hk, mul_div_cancel_right₀ _ τ0, Complex.intCast_re]
  have cg : ContinuousOn g J.openStrip :=
    Complex.continuous_re.comp_continuousOn
      ((hdJ.continuousOn.sub (hdI.continuousOn.comp hΦc fun w hw => (hΦ w hw).1)).div_const _)
  intro w hw
  obtain ⟨k, hk⟩ := int w hw
  have allk : ∀ v ∈ J.openStrip, J.diskLift v - I.diskLift (Φ v) = k * τ := by
    intro v hv
    obtain ⟨j, hj⟩ := int v hv
    have h := int_const (IGBlueprint.Lib.N79_1RingEdge.convex_strip J.modulus).isPreconnected cg
      (fun x hx => by obtain ⟨i, hi⟩ := int x hx; exact ⟨i, val x i hi⟩) v hv w hw
    rw [val v j hj, val w k hk] at h
    have : j = k := by exact_mod_cast h
    rw [hj, this]
  have neb : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    have := edge_neBot J hmJ 0
    simpa using this
  have mv : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦm, by
      filter_upwards [self_mem_nhdsWithin] with v hv using (hΦ v hv).1⟩
  have t1 := h0J.sub (h0I.comp mv)
  rw [sub_zero] at t1
  have t2 : Tendsto (fun v => J.diskLift v - I.diskLift (Φ v)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (k * τ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (allk v hv).symm
  have k0 := tendsto_nhds_unique t2 t1
  have := allk w hw
  rw [k0, sub_eq_zero] at this
  exact this

/-- the reading has a limit at every point of the outer edge, on the outer edge -/
theorem read_edge (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (Φ : ℂ → ℂ)
    (hΦc : ContinuousOn Φ J.openStrip)
    (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hΦm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) (y : ℝ) :
    ∃ η : ℝ, I.edgeAngle η = J.edgeAngle y ∧
      Tendsto Φ (𝓝[J.openStrip] ((J.modulus : ℂ) + y * Complex.I)) (𝓝 ((I.modulus : ℂ) + η * Complex.I)) := by
  obtain ⟨η, hη⟩ := edge_surj I hI (J.edgeAngle y)
  refine ⟨η, hη, edge_proper I hI _ Φ η ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv using (hΦ v hv).1
  · rw [hη]
    refine (edge_lim J hJ y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact lift_reads I J hI hJ ho Φ hΦc hΦ hΦm v hv

end IGBlueprint.FullStopped

end

end FullStoppedProof

end

end

end

end RemainderPart

end Part_FullFromStopped

end
