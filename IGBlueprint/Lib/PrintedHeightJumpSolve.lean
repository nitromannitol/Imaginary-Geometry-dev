import IGBlueprint.Lib.PrintedHeightJumpGlue
import IGBlueprint.Lib.PrintedHeightJumpCut

/-! At an isolated contact the chart of the caption runs on along the outgoing arm of the receiving
line. The left side follows from the right one by reflection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint IGBlueprint.Lib.N27_2

/-- The reflection of a chart in the imaginary axis of its domain and in the real axis of its range. -/
def mir (ψ : ℂ → ℂ) : ℂ → ℂ := fun z => conj (ψ (-conj z))

lemma mir_mir (ψ : ℂ → ℂ) : mir (mir ψ) = ψ := by
  funext z; simp [mir]

lemma mir_maps (a b : ℝ) : MapsTo (fun z : ℂ => -conj z) (dom a b) (dom (-b) (-a)) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl (by simpa using hz)
  · refine Or.inr ⟨-x, ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, ?_⟩
    simp

lemma mir_cont {ψ : ℂ → ℂ} {a b : ℝ} (h : ContinuousOn ψ (dom (-b) (-a))) :
    ContinuousOn (mir ψ) (dom a b) :=
  continuous_conj.comp_continuousOn
    (h.comp (continuous_conj.neg.continuousOn) (mir_maps a b))

lemma mir_inj {ψ : ℂ → ℂ} {a b : ℝ} (h : InjOn ψ (dom (-b) (-a))) : InjOn (mir ψ) (dom a b) := by
  intro z hz w hw e
  have := h (mir_maps a b hz) (mir_maps a b hw) ((starRingEnd ℂ).injective e)
  exact (starRingEnd ℂ).injective (neg_injective this)

lemma mir_diff {ψ : ℂ → ℂ} (h : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (mir ψ) {z : ℂ | 0 < z.im} := by
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  intro z hz
  have h1 : -conj z ∈ {w : ℂ | 0 < w.im} := by simpa using hz
  have h2 := (h.differentiableAt (o.mem_nhds h1)).conj_conj
  have h3 : DifferentiableAt ℂ (conj ∘ ψ ∘ conj) (-z) := by
    have e : conj (-conj z) = -z := by simp
    rwa [e] at h2
  have h4 := h3.comp z (differentiable_neg.differentiableAt)
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).differentiableWithinAt
  simp [mir]

lemma mir_image (ψ : ℂ → ℂ) :
    mir ψ '' {z : ℂ | 0 < z.im} = conj ⁻¹' (ψ '' {z : ℂ | 0 < z.im}) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-conj z, by simpa using hz, by simp [mir]⟩
  · rintro ⟨z, hz, e⟩
    refine ⟨-conj z, by simpa using hz, ?_⟩
    simp [mir, e]

lemma conj_pre (s : Set ℂ) : conj ⁻¹' s = conj '' s := by
  ext y
  constructor
  · exact fun h => ⟨conj y, h, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    simpa using hz

/-- The straightening seen in the reflected plane. -/
def flip (f : Flattening) : Flattening where
  F := conjCLE.toHomeomorph.trans (f.F.trans conjCLE.toHomeomorph)
  L := fun z w => -f.L (conj z) (conj w)

lemma flip_apply (f : Flattening) (z : ℂ) : (flip f).F z = conj (f.F (conj z)) := rfl

lemma flip_lift {f : Flattening} (h : PairLift univ f.F f.L) :
    PairLift univ (flip f).F (flip f).L := by
  have ne : ∀ z w : ℂ, z ≠ w → conj z ≠ conj w := fun z w n e => n ((starRingEnd ℂ).injective e)
  refine ⟨?_, fun z _ w _ n => ?_⟩
  · have c : Continuous (fun p : ℂ × ℂ => (conj p.1, conj p.2)) :=
      (continuous_conj.comp continuous_fst).prodMk (continuous_conj.comp continuous_snd)
    exact (h.1.comp c.continuousOn fun p hp => ⟨mem_univ _, mem_univ _, ne _ _ hp.2.2⟩).neg
  · obtain ⟨⟨q0, q⟩, sym⟩ := h.2 (conj z) (mem_univ _) (conj w) (mem_univ _) (ne _ _ n)
    have e : ((flip f).F w - (flip f).F z) / (w - z)
        = conj ((f.F (conj w) - f.F (conj z)) / (conj w - conj z)) := by
      rw [flip_apply, flip_apply, map_div₀, map_sub, map_sub, conj_conj, conj_conj]
    refine ⟨⟨?_, ?_⟩, congrArg Neg.neg sym⟩
    · rw [e]; exact (map_ne_zero _).2 q0
    · rw [e, RCLike.norm_conj]
      conv_lhs => rw [q]
      rw [map_mul, conj_ofReal]
      congr 1
      show conj (Complex.exp ((f.L (conj z) (conj w) : ℂ) * I))
        = Complex.exp (((-f.L (conj z) (conj w) : ℝ) : ℂ) * I)
      rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]

end IGBlueprint.PrintedHeightJump.Wind

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2 Wind

/-- At an isolated contact the chart of the caption runs on past `0` along the receiving line. -/
theorem captionAccess_of_isolated : caption_access_of_isolated := by
  intro O a b s t e f hO sO pair iso fr str side C ψ τ cap
  obtain ⟨⟨da, da0, asub, ac, ai, -⟩, -, common⟩ := pair.1, pair.2.1, pair.2.2
  obtain ⟨db, db0, bsub, bc, bi, -⟩ := pair.2.1
  obtain ⟨hF, A0, N, hN, Nmono, Nim⟩ := str
  obtain ⟨hC, ⟨-, ψd, ψC, ψc, ψi, τc, τm, τI, ψτ⟩, τ0⟩ := cap
  cases e
  case right =>
    have i01 : Icc (min 0 Side.right.sign) (max 0 Side.right.sign) = Icc (0:ℝ) 1 := by
      simp [Side.sign]
    rw [i01] at ψc ψi τc τm ψτ ⊢
    have Ble : ∀ᶠ v in 𝓝[<] t, (f.F (b.pos v)).im ≤ 0 := by
      refine side.1.mono fun v h => ?_
      simp only [Flattening.height, Side.sign] at h
      linarith
    have Blt : ∃ᶠ v in 𝓝[<] t, (f.F (b.pos v)).im < 0 := by
      refine side.2.mono fun v h => ?_
      simp only [Flattening.height, Side.sign] at h
      linarith
    have anti : StrictAntiOn τ (Icc 0 1) := by
      intro x hx y hy xy
      have := τm hx hy xy
      simp only [Side.sign] at this
      linarith
    obtain ⟨ψ0, avoid, r, r0, φ, g, h, ⟨φc, φi, φd⟩, ⟨gc, gm, g0⟩, ⟨hc, hm, h00, h01, he⟩,
      φA, sub, edge⟩ := arms (A := a.pos) (B := b.pos) (Ia := a.I) (Ib := b.I) hO f hF sO common
        ⟨da, da0, asub, ac, ai⟩ iso.2.2 ⟨db, db0, bsub, bc, bi⟩ fr.2.2 A0 ⟨N, hN, Nmono, Nim⟩
        Ble Blt hC ψd ψC ψc ψi τc anti τ0 ψτ
    obtain ⟨ψ', eq, ρ, ρ0, ρ1, τa, τa0, c', i', τac, τaa, τam, τav⟩ :=
      glue (A := a.pos) (Ia := a.I) (s := s) r0 φc φi φd ψd ψc ψi gc gm g0 hc hm h00 h01 he φA
        sub edge ψ0 avoid
    have i1 : min 0 (-(Side.right.sign * ρ)) = -ρ := by
      simp only [Side.sign, one_mul]; exact min_eq_right (by linarith)
    have i2 : max 0 (-(Side.right.sign * ρ)) = 0 := by
      simp only [Side.sign, one_mul]; exact max_eq_left (by linarith)
    refine ⟨ψ', eq, ρ, ρ0, ρ1, τa, τa0, ?_, c', i'⟩
    rw [ChartAlong, i1, i2]
    have dsub : dom (-ρ) 0 ⊆ dom (-ρ) ρ :=
      union_subset_union_right _ (image_mono (Icc_subset_Icc_right ρ0.le))
    have eqH : EqOn ψ' ψ {z : ℂ | 0 < z.im} := fun z hz => eq (Or.inl hz)
    refine ⟨by linarith, (show DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} from ψd).congr eqH,
      (image_congr eqH).trans ψC, c'.mono dsub, i'.mono dsub, τac, ?_, τam, τav⟩
    intro x hx y hy xy
    have := τaa hx hy xy
    simp only [Side.sign]
    linarith
  case left =>
    have i01 : Icc (min 0 Side.left.sign) (max 0 Side.left.sign) = Icc (-1:ℝ) 0 := by
      simp [Side.sign]
    rw [i01] at ψc ψi τc τm ψτ ⊢
    set A : ℝ → ℂ := fun u => conj (a.pos u) with hA
    set B : ℝ → ℂ := fun v => conj (b.pos v) with hB
    have cj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
    have FA : ∀ u, (flip f).F (A u) = conj (f.F (a.pos u)) := fun u => by
      rw [flip_apply, hA, conj_conj]
    have FB : ∀ v, (flip f).F (B v) = conj (f.F (b.pos v)) := fun v => by
      rw [flip_apply, hB, conj_conj]
    have cl : ∀ (p : ℝ → ℂ) (u : ℝ) (J : Set ℝ), p u ∉ closure (p '' J) →
        conj (p u) ∉ closure ((fun x => conj (p x)) '' J) := by
      intro p u J h hmem
      have h1 := map_mem_closure continuous_conj hmem
        (t := p '' J) (by
          rintro y ⟨x, hx, rfl⟩
          exact ⟨x, hx, by simp⟩)
      rw [conj_conj] at h1
      exact h h1
    set O' : Set ℂ := conj ⁻¹' O with hO'
    have hO'o : IsOpen O' := hO.preimage continuous_conj
    have sO' : A s ∈ O' := by rw [hO', mem_preimage, hA, conj_conj]; exact sO
    have Ble : ∀ᶠ v in 𝓝[<] t, ((flip f).F (B v)).im ≤ 0 := by
      refine side.1.mono fun v h => ?_
      simp only [Flattening.height, Side.sign] at h
      rw [FB, conj_im]; linarith
    have Blt : ∃ᶠ v in 𝓝[<] t, ((flip f).F (B v)).im < 0 := by
      refine side.2.mono fun v h => ?_
      simp only [Flattening.height, Side.sign] at h
      rw [FB, conj_im]; linarith
    have Aflat : ∃ N ∈ 𝓝 s, StrictMonoOn (fun u => ((flip f).F (A u)).re) N ∧
        ∀ u ∈ N, ((flip f).F (A u)).im = 0 := by
      refine ⟨N, hN, ?_, fun u hu => by rw [FA, conj_im, Nim u hu, neg_zero]⟩
      intro x hx y hy xy
      simp only [FA, conj_re]
      exact Nmono hx hy xy
    have hC' : IsComp (O' \ (A '' a.I ∪ B '' (b.I ∩ Iic t))) (conj ⁻¹' C) := by
      have key : O' \ (A '' a.I ∪ B '' (b.I ∩ Iic t)) = conj ⁻¹' (O \ traces a b t) := by
        have img : ∀ (p : ℝ → ℂ) (J : Set ℝ), (fun x => conj (p x)) '' J = conj ⁻¹' (p '' J) := by
          intro p J
          rw [conj_pre, image_image]
        rw [hA, hB, img, img, ← preimage_union, hO', ← preimage_diff]
        rfl
      obtain ⟨z0, hz0, eC⟩ := hC
      refine ⟨conj z0, by rw [key, mem_preimage, conj_conj]; exact hz0, ?_⟩
      rw [key, eC, conj_pre, conj_pre]
      exact conjCLE.toHomeomorph.image_connectedComponentIn hz0
    set ψe := mir ψ with hψe
    set τe : ℝ → ℝ := fun x => τ (-x) with hτe
    have neg01 : MapsTo (fun x : ℝ => -x) (Icc 0 1) (Icc (-1) 0) := fun x hx =>
      ⟨neg_le_neg hx.2, neg_nonpos.2 hx.1⟩
    have i10 : dom (-1) 0 = dom (-(1:ℝ)) (-0) := by rw [neg_zero]
    have ψec : ContinuousOn ψe (dom 0 1) := mir_cont (by rw [← i10]; exact ψc)
    have ψei : InjOn ψe (dom 0 1) := mir_inj (by rw [← i10]; exact ψi)
    have τec : ContinuousOn τe (Icc 0 1) := τc.comp continuous_neg.continuousOn neg01
    have τea : StrictAntiOn τe (Icc 0 1) := by
      intro x hx y hy xy
      have := τm (neg01 hy) (neg01 hx) (neg_lt_neg xy)
      simp only [Side.sign] at this
      show τ (-y) < τ (-x)
      linarith
    have ψeτ : ∀ x ∈ Icc (0:ℝ) 1, ψe (x:ℂ) = B (τe x) := by
      intro x hx
      have := ψτ (-x) (neg01 hx)
      show conj (ψ (-conj (x:ℂ))) = conj (b.pos (τ (-x)))
      rw [conj_ofReal, ← ofReal_neg, this]
    have eC : ψe '' {z : ℂ | 0 < z.im} = conj ⁻¹' C := by
      rw [hψe, mir_image]
      exact congrArg (conj ⁻¹' ·) ψC
    have commonAB : A s = B t := congrArg conj common
    have Aarc : ∃ d > 0, Icc (s-d) (s+d) ⊆ a.I ∧ ContinuousOn A (Icc (s-d) (s+d)) ∧
        InjOn A (Icc (s-d) (s+d)) :=
      ⟨da, da0, asub, continuous_conj.comp_continuousOn ac, cj.comp_injOn ai⟩
    have Barc : ∃ d > 0, Icc (t-d) (t+d) ⊆ b.I ∧ ContinuousOn B (Icc (t-d) (t+d)) ∧
        InjOn B (Icc (t-d) (t+d)) :=
      ⟨db, db0, bsub, continuous_conj.comp_continuousOn bc, cj.comp_injOn bi⟩
    have A0' : (flip f).F (A s) = 0 := by rw [FA, A0, map_zero]
    obtain ⟨ψ0, avoid, r, r0, φ, g, h, ⟨φc, φi, φd⟩, ⟨gc, gm, g0⟩, ⟨hc, hm, h00, h01, he⟩,
      φA, sub, edge⟩ := arms (A := A) (B := B) (Ia := a.I) (Ib := b.I) hO'o (flip f)
        (flip_lift hF) sO' commonAB Aarc (fun M hM => cl a.pos s _ (iso.2.2 M hM)) Barc
        (fun M hM => cl b.pos t _ (fr.2.2 M hM)) A0' Aflat Ble Blt hC' (mir_diff ψd) eC ψec ψei
        τec τea (by rw [hτe]; simpa using τ0) ψeτ
    obtain ⟨ψ'', eq, ρ, ρ0, ρ1, τa, τa0, c', i', τac, τaa, τam, τav⟩ :=
      glue (A := A) (Ia := a.I) (s := s) r0 φc φi φd (mir_diff ψd) ψec ψei gc gm g0 hc hm h00 h01
        he φA sub edge ψ0 avoid
    set ψ' := mir ψ'' with hψ'
    set τr : ℝ → ℝ := fun x => τa (-x) with hτr
    have eq' : EqOn ψ' ψ (dom (-1) 0) := by
      intro z hz
      have h1 : -conj z ∈ dom 0 1 := by
        have := mir_maps (-1) 0 hz
        rwa [neg_zero, neg_neg] at this
      show conj (ψ'' (-conj z)) = ψ z
      rw [eq h1]
      exact congrFun (mir_mir ψ) z
    have c'' : ContinuousOn ψ' (dom (-ρ) ρ) := mir_cont (by rw [neg_neg]; exact c')
    have i'' : InjOn ψ' (dom (-ρ) ρ) := mir_inj (by rw [neg_neg]; exact i')
    have j1 : min 0 (-(Side.left.sign * ρ)) = 0 := by
      simp only [Side.sign, neg_mul, one_mul, neg_neg]; exact min_eq_left ρ0.le
    have j2 : max 0 (-(Side.left.sign * ρ)) = ρ := by
      simp only [Side.sign, neg_mul, one_mul, neg_neg]; exact max_eq_right ρ0.le
    refine ⟨ψ', eq', ρ, ρ0, ρ1, τr, by rw [hτr]; simpa using τa0, ?_, c'', i''⟩
    rw [ChartAlong, j1, j2]
    have dsub : dom 0 ρ ⊆ dom (-ρ) ρ :=
      union_subset_union_right _ (image_mono (Icc_subset_Icc_left (by linarith)))
    have negρ : MapsTo (fun x : ℝ => -x) (Icc 0 ρ) (Icc (-ρ) 0) := fun x hx =>
      ⟨neg_le_neg hx.2, neg_nonpos.2 hx.1⟩
    have eqH : EqOn ψ' ψ {z : ℂ | 0 < z.im} := fun z hz => eq' (Or.inl hz)
    refine ⟨ρ0, (show DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} from ψd).congr eqH,
      (image_congr eqH).trans ψC, c''.mono dsub, i''.mono dsub,
      τac.comp continuous_neg.continuousOn negρ, ?_, τam.comp negρ, fun x hx => ?_⟩
    · intro x hx y hy xy
      have := τaa (negρ hy) (negρ hx) (neg_lt_neg xy)
      simp only [Side.sign, neg_neg, one_mul]
      exact this
    · have := τav (-x) (negρ hx)
      show conj (ψ'' (-conj (x:ℂ))) = a.pos (τa (-x))
      rw [conj_ofReal, ← ofReal_neg, this, hA, conj_conj]

/-- The gap of two lines is the height difference of the caption, in the plane. -/
theorem gapIsJumpPlane : gap_is_jump_plane := gapIsJumpPlane_of_access captionAccess_of_isolated

/-- The same in a domain. -/
theorem gapIsJumpDomain : gap_is_jump_domain := gapIsJumpDomain_of_access captionAccess_of_isolated

/-- The same for the lines of a cone. -/
theorem gapIsJumpConic : gap_is_jump_conic := gapIsJumpConic_of_access captionAccess_of_isolated

end IGBlueprint.PrintedHeightJump
