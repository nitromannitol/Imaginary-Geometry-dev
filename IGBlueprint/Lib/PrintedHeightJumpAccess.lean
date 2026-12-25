import IGBlueprint.Lib.PrintedHeightJump
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_2Lift

/-! The gap of two lines is the height difference of the caption when the chart of the caption
runs on along the outgoing arm of the receiving line. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2 IGBlueprint.Lib.N4_2

/-- The chart of the caption is given on the upper half plane and on the segment along the incoming
line only; `CaptionAccess` says that it can be continued from there past `0` along the receiving
line `a`: some `ψ'` equal to it on that set is continuous and one-to-one up to a real interval
around `0`, and lays the other side of `0` along `a` from the time `s` on.

`CaptionAccess` is not in the print. It is a premise made here, and it stands for the hypothesis that
the contact is isolated (`a.isolatedIn a.I s` and `b.fresh t`); that the latter implies it is
`caption_access_of_isolated`, proved in `PrintedHeightJumpSolve`. -/
def CaptionAccess (O : Set ℂ) (a b : Passage) (s t : ℝ) (e : Side) : Prop :=
  ∀ C ψ τ, CaptionMap O a b t e C ψ τ →
    ∃ ψ' : ℂ → ℂ, EqOn ψ' ψ (H ∪ ((↑) : ℝ → ℂ) '' Icc (min 0 e.sign) (max 0 e.sign)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ τa : ℝ → ℝ, τa 0 = s ∧
      ChartAlong C ψ' a e (min 0 (-(e.sign * ρ))) (max 0 (-(e.sign * ρ))) τa ∧
      ContinuousOn ψ' (H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ) ∧
      InjOn ψ' (H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ)

lemma ChartAlong.congr {C : Set ℂ} {ψ ψ' : ℂ → ℂ} {a : Passage} {σ : Side} {x₀ x₁ : ℝ} {τ : ℝ → ℝ}
    (h : ChartAlong C ψ a σ x₀ x₁ τ) (he : EqOn ψ' ψ (H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁)) :
    ChartAlong C ψ' a σ x₀ x₁ τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have heH : EqOn ψ' ψ H := he.mono subset_union_left
  exact ⟨h1, h2.congr heH, heH.image_eq.trans h3, h4.congr he, h5.congr he.symm, h6, h7, h8,
    fun x hx => (he (Or.inr ⟨x, hx, rfl⟩)).trans (h9 x hx)⟩

/-- The jump reads the chart on the upper half plane only. -/
lemma JumpAt.congr {M : ℂ → ℝ} {k : ℝ} {ψ ψ' : ℂ → ℂ} {e : Side} {D : ℝ} (h : JumpAt M k ψ e D)
    (he : EqOn ψ ψ' H) : JumpAt M k ψ' e D := by
  obtain ⟨A, ⟨hAc, hA⟩, ε, hε, R, L, hR, hL, hD⟩ := h
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have key : ∀ (x : ℝ) (c : ℝ), Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (x : ℂ)) (𝓝 c) →
      Tendsto (fun w => M (ψ' w) - chi k * A w) (𝓝[H] (x : ℂ)) (𝓝 c) := fun x c hx =>
    hx.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [he hw])
  refine ⟨A, ⟨hAc, fun z hz => ?_⟩, ε, hε, R, L, fun x hx => key x R (hR x hx),
    fun x hx => key x L (hL x hx), hD⟩
  have : deriv ψ' z = deriv ψ z :=
    (Filter.eventuallyEq_of_mem (hH.mem_nhds hz) he.symm).deriv_eq
  rw [this]; exact hA z hz

/-- A continuous argument of the difference quotients of a chart, up to a real interval. -/
lemma lift_strip {ψ : ℂ → ℂ} {S : Set ℂ} (hHS : H ⊆ S) (hS : ∀ z ∈ S, 0 ≤ z.im)
    (hd : DifferentiableOn ℂ ψ H) (hc : ContinuousOn ψ S) (hi : InjOn ψ S) :
    ∃ Θ : ℂ × ℂ → ℝ,
      ContinuousOn Θ {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)} ∧
      (∀ p ∈ {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)},
        ArgOf (Θ p) (diffQuot ψ p)) ∧
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w → Θ (z, w) = Θ (w, z)) := by
  set P := {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)} with hP
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hdq : ∀ p : ℂ × ℂ, diffQuot ψ p = dd ψ p.1 p.2 := by
    intro p
    unfold diffQuot dd
    split_ifs with h
    · rw [h]
    · rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have cs : ContinuousOn (fun p : ℂ × ℂ => dd ψ p.1 p.2) P := by
    intro p hp
    by_cases he : p.1 = p.2
    · have h1 : p.1 ∈ H := hp.2.2.resolve_left (not_not.mpr he)
      have hm : p ∈ H ×ˢ H := ⟨h1, he ▸ h1⟩
      exact ((continuousOn_dd ho hd).continuousAt ((ho.prod ho).mem_nhds hm)).continuousWithinAt
    have c1 : ContinuousOn (fun z : ℂ × ℂ => ψ z.1) P :=
      hc.comp continuousOn_fst (fun _ h => h.1)
    have c2 : ContinuousOn (fun z : ℂ × ℂ => ψ z.2) P :=
      hc.comp continuousOn_snd (fun _ h => h.2.1)
    have cc := ((c1 p hp).sub (c2 p hp)).div
      (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
    refine cc.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
    exact if_neg hz
  have ns : ∀ p ∈ P, dd ψ p.1 p.2 ≠ 0 := by
    intro p hp
    unfold dd
    split_ifs with he
    · have h1 : p.1 ∈ H := hp.2.2.resolve_left (not_not.mpr he)
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd (hi.mono hHS) (he ▸ h1)
    exact div_ne_zero (sub_ne_zero.mpr (hi.ne hp.1 hp.2.1 he)) (sub_ne_zero.mpr he)
  let m := fun (t : unitInterval) (z : ℂ) => (1-t.val) • Complex.I + t.val • z
  have m1 (z : ℂ) : m 1 z = z := by simp [m]
  have m0 (z : ℂ) : m 0 z = Complex.I := by simp [m]
  have incl (t : unitInterval) (z : ℂ) (hz : z ∈ S) (ht : t.val < 1) : m t z ∈ H := by
    change 0 < (m t z).im
    simp only [m, Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    nlinarith [mul_nonneg t.property.1 (hS z hz)]
  have mem (t : unitInterval) (p : ℂ × ℂ) (hp : p ∈ P) : (m t p.1, m t p.2) ∈ P := by
    rcases t.property.2.eq_or_lt with he|ht
    · rw [show t = 1 from Subtype.ext he, m1, m1]
      exact hp
    exact ⟨hHS (incl t _ hp.1 ht), hHS (incl t _ hp.2.1 ht), Or.inr (incl t _ hp.1 ht)⟩
  let q : unitInterval × P → ℂ := fun r => dd ψ (m r.1 r.2.val.1) (m r.1 r.2.val.2)
  have cq : Continuous q := by
    have cm : Continuous (fun r : unitInterval × P => (m r.1 r.2.val.1, m r.1 r.2.val.2)) := by
      unfold m
      fun_prop
    exact cs.comp_continuous cm (fun r => mem r.1 _ r.2.property)
  have hne (r : unitInterval × P) : q r ≠ 0 := ns _ (mem r.1 _ r.2.property)
  have cu : Continuous (fun r => Lib.N4_2.unit (q r)) := by
    refine continuous_induced_rng.mpr ?_
    exact (cq.div (Complex.continuous_ofReal.comp cq.norm) (fun r => by
      change (‖q r‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hne r))).congr (fun r => (coe_unit (hne r)).symm)
  let F : C(unitInterval × P, Circle) := ⟨_,cu⟩
  obtain ⟨c0, hc0⟩ := Circle.exp_surjective (Lib.N4_2.unit (deriv ψ Complex.I))
  let A0 : C(P,ℝ) := ContinuousMap.const P c0
  have hh : ∀ r, F (0,r) = Circle.exp (A0 r) := by
    intro r
    change Lib.N4_2.unit (dd ψ (m 0 _) (m 0 _)) = Circle.exp c0
    rw [m0, m0, hc0, dd, if_pos rfl]
  let R := Circle.isCoveringMap_exp.liftHomotopy F A0 hh
  have he (t : unitInterval) (p : P) :
      Circle.exp (R (t,p)) = Lib.N4_2.unit (dd ψ (m t p.val.1) (m t p.val.2)) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F A0 hh) (t,p)
  have hr (p : P) : R (0,p) = c0 := Circle.isCoveringMap_exp.liftHomotopy_zero F A0 hh p
  let Θ : ℂ × ℂ → ℝ := fun p => if h : p ∈ P then R (1,⟨p,h⟩) else 0
  have hl (p : P) : Θ p.val = R (1,p) := dif_pos p.property
  refine ⟨Θ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr
      (fun p => (hl p).symm)
  · intro p hp
    rw [hdq, show Θ p = R (1,⟨p,hp⟩) from hl ⟨p,hp⟩]
    refine arg_of_exp_unit (ns p hp) ?_
    have := he 1 ⟨p,hp⟩
    rwa [m1, m1] at this
  · intro z hz w hw hzw
    let p : P := ⟨(z,w), hz, hw, Or.inl hzw⟩
    let p' : P := ⟨(w,z), hw, hz, Or.inl hzw.symm⟩
    rw [show Θ (z,w) = R (1,p) from hl p, show Θ (w,z) = R (1,p') from hl p']
    have hs : ∀ u v, dd ψ u v = dd ψ v u := by
      intro u v
      by_cases h : u = v
      · rw [h]
      simp only [dd, if_neg h, if_neg (Ne.symm h)]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have hh' := increment_eq
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p))))
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p'))))
      (fun t => (he t p).trans ((congrArg Lib.N4_2.unit (hs _ _)).trans (he t p').symm))
    change R (1,p) - R (0,p) = R (1,p') - R (0,p') at hh'
    rw [hr, hr] at hh'
    exact sub_left_inj.mp hh'

/-- A continuous function on a preconnected set whose values are whole turns is constant. -/
lemma turns_const {X : Type} [TopologicalSpace X] {D : Set X} (hD : IsPreconnected D)
    {g : X → ℝ} (hg : ContinuousOn g D) (h1 : ∀ p ∈ D, Circle.exp (g p) = 1) (hne : D.Nonempty) :
    ∃ j : ℤ, ∀ p ∈ D, g p = fullTurn * j := by
  have key : ∀ p ∈ D, ∀ q ∈ D, ¬ g p < g q := by
    intro p hp q hq hlt
    obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp (h1 p hp)
    obtain ⟨n',hn'⟩ := Circle.exp_eq_one.mp (h1 q hq)
    have hnn : n < n' := by
      rw [hn, hn'] at hlt
      exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
    have h2 : g p + π ≤ g q := by
      have : (n:ℝ) + 1 ≤ n' := by exact_mod_cast hnn
      rw [hn, hn']
      nlinarith [Real.pi_pos]
    obtain ⟨r,hr,hgr⟩ := hD.intermediate_value hp hq hg
      ⟨(by linarith [Real.pi_pos] : g p ≤ g p + π), h2⟩
    obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp (h1 r hr)
    rw [hgr, hn] at hk
    have h3 : ((2*(k-n) : ℤ) : ℝ) = 1 := by
      have : (2*((k:ℝ)-n) - 1) * π = 0 := by linear_combination -hk
      have := (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
      push_cast
      linarith
    have h4 : 2*(k-n) = 1 := by exact_mod_cast h3
    omega
  obtain ⟨p0,hp0⟩ := hne
  obtain ⟨j,hj⟩ := Circle.exp_eq_one.mp (h1 p0 hp0)
  refine ⟨j, fun p hp => ?_⟩
  have : g p = g p0 := le_antisymm (not_lt.mp (key p0 hp0 p hp)) (not_lt.mp (key p hp p0 hp0))
  rw [this, hj, mul_comm]
  rfl

/-- The turn between the secant angles of a line and the argument lift of a chart which runs along
it, with the real coordinate read on the side `e`. -/
lemma exists_turn {ψ : ℂ → ℂ} {K : Set ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift K ψ L) (c : Passage)
    {α : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi) {J : Set ℝ} (hsec : liftedSecants J c.pos c.arg)
    (e : Side) (hK : ∀ ξ ∈ Icc lo hi, ((e.sign*ξ : ℝ) : ℂ) ∈ K) (hm : MapsTo α (Icc lo hi) J)
    (hc : ContinuousOn α (Icc lo hi)) (ha : StrictAntiOn α (Icc lo hi))
    (hv : ∀ ξ ∈ Icc lo hi, ψ ((e.sign*ξ : ℝ) : ℂ) = c.pos (α ξ)) :
    ∃ j : ℤ, ∀ ξ₁ ∈ Icc lo hi, ∀ ξ₂ ∈ Icc lo hi, ξ₂ < ξ₁ →
      c.arg (α ξ₁) (α ξ₂) =
        L ((e.sign*ξ₁ : ℝ) : ℂ) ((e.sign*ξ₂ : ℝ) : ℂ) + e.select 0 π + fullTurn * j := by
  let D : Set (ℝ × ℝ) := (Icc lo hi ×ˢ Icc lo hi) ∩ {p | p.2 < p.1}
  let X : ℝ → ℂ := fun ξ => ((e.sign*ξ : ℝ) : ℂ)
  have cX : Continuous X := by unfold X; fun_prop
  have hD : Convex ℝ D := by
    refine ((convex_Icc _ _).prod (convex_Icc _ _)).inter ?_
    have : {p : ℝ × ℝ | p.2 < p.1} = {p | (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) p < 0} := by
      ext p
      simp [sub_neg]
    rw [this]
    exact convex_halfSpace_lt (LinearMap.isLinear _) 0
  have gap (p : ℝ × ℝ) (hp : p ∈ D) :
      X p.1 ≠ X p.2 ∧ (X p.2 - X p.1).arg = e.select 0 π := by
    have hh : e.sign * (e.sign * p.2) < e.sign * (e.sign * p.1) := by
      have h2 : p.2 < p.1 := hp.2
      cases e <;> simpa [Side.sign] using h2
    have := ray_gap e hh
    exact ⟨this.1.symm, this.2⟩
  have dom (p : ℝ × ℝ) (hp : p ∈ D) : (α p.1, α p.2) ∈ secantDomain J :=
    ⟨hm hp.1.1, hm hp.1.2, ha hp.1.2 hp.1.1 hp.2⟩
  let g : ℝ × ℝ → ℝ := fun p => c.arg (α p.1) (α p.2) - L (X p.1) (X p.2) - e.select 0 π
  have cg : ContinuousOn g D := by
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (α p.1, α p.2)) D :=
      (hc.comp continuousOn_fst (fun _ h => h.1.1)).prodMk
        (hc.comp continuousOn_snd (fun _ h => h.1.2))
    have c2 : ContinuousOn (fun p : ℝ × ℝ => c.arg (α p.1) (α p.2)) D :=
      hsec.1.comp c1 dom
    have c3 : ContinuousOn (fun p : ℝ × ℝ => L (X p.1) (X p.2)) D :=
      h.1.comp ((cX.comp continuous_fst).prodMk (cX.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hK _ hp.1.1, hK _ hp.1.2, (gap p hp).1⟩)
    exact (c2.sub c3).sub continuousOn_const
  have g1 : ∀ p ∈ D, Circle.exp (g p) = 1 := by
    intro p hp
    have hne := (gap p hp).1
    have h1 := hsec.2 _ (dom p hp)
    have h2 := (h.2 _ (hK _ hp.1.1) _ (hK _ hp.1.2) hne).1
    have h3 : ArgOf (e.select 0 π) (X p.2 - X p.1) := by
      rw [← (gap p hp).2]
      exact ⟨sub_ne_zero.mpr hne.symm, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have h4 := arg_mul h2 h3
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm), hv _ hp.1.1, hv _ hp.1.2] at h4
    have h5 := (exp_eq_unit h1).trans (exp_eq_unit h4).symm
    change Circle.exp (c.arg (α p.1) (α p.2) - L (X p.1) (X p.2) - e.select 0 π) = 1
    rw [sub_sub, Circle.exp_sub]
    exact div_eq_one.mpr h5
  have hne : D.Nonempty :=
    ⟨(hi,lo), ⟨right_mem_Icc.mpr hlt.le, left_mem_Icc.mpr hlt.le⟩, hlt⟩
  obtain ⟨j,hj⟩ := turns_const hD.isPreconnected cg g1 hne
  refine ⟨j, fun ξ₁ h1 ξ₂ h2 h12 => ?_⟩
  have := hj (ξ₁,ξ₂) ⟨⟨h1,h2⟩,h12⟩
  change c.arg (α ξ₁) (α ξ₂) - L (X ξ₁) (X ξ₂) - e.select 0 π = fullTurn*j at this
  change c.arg (α ξ₁) (α ξ₂) = L (X ξ₁) (X ξ₂) + e.select 0 π + fullTurn*j
  linarith
