import IGBlueprint.Lib.N80_5FinJnMkn2

/-! # Node 80.5: `MarkedNull`: the marked cuts are universally measurable (3 of 4)

Taken over from the other group, `80.5/RootMarkedNull.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0

open Set Filter Topology Metric MeasureTheory TopologicalSpace

open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Piece

local instance : BorelSpace Sph := ⟨rfl⟩

theorem ring_unique {M : ℝ} (hM : 0 < M) {Ω1 Ω2 : Set Sph} (h1 : IsOpen Ω1) (h2 : IsOpen Ω2)
    (h21 : Ω2ᶜ ⊆ Ω1) (hpole : pole ∉ Ω1 ∩ Ω2) (hne : (closure (Ω1 ∩ Ω2) ∩ Ω2ᶜ).Nonempty)
    {g1 g2 : ℂ → Sph} (r1 : RingMap M (Ω1 ∩ Ω2) g1) (r2 : RingMap M (Ω1 ∩ Ω2) g2)
    {y1 : Sph} (hy1 : y1 ∉ Ω1) (e1 : g1 1 = y1) (e2 : g2 1 = y1) {κ : Sph → ℂ}
    (n1 : Tendsto (fun x => κ (g1 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (n2 : Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (fits : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] (cis y)) (𝓝 (cis a))) :
    EqOn g1 g2 (closedRing M) := by
  set V := AnnularCut.ring M with hVdef
  set ρ := Real.exp (-M) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  have hVo : IsOpen V := isOpen_ring M
  have hcl : closure V = closedRing M := closure_ring hM
  have hK : IsCompact (closedRing M) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hcl ▸ isClosed_closure)
      fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hsph : ∀ s : ℝ, s = 1 ∨ s = ρ → sphere (0 : ℂ) s ⊆ closedRing M ∧
      Disjoint (sphere (0 : ℂ) s) V := by
    intro s hs
    constructor
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1
      rcases hs with h | h <;> rw [hx, h]
      · exact ⟨hρ1.le, le_rfl⟩
      · exact ⟨le_rfl, hρ1.le⟩
    · refine disjoint_left.2 fun x hx hxV => ?_
      rw [mem_sphere_zero_iff_norm] at hx
      have h' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hxV
      rcases hs with h | h <;> rw [hx, h] at h'
      · exact lt_irrefl _ h'.2
      · exact lt_irrefl _ h'.1
  have hbcl : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ closedRing M,
      g x ∈ closure (Ω1 ∩ Ω2) := by
    intro g r x hx
    have h := (r.cont x hx).mono (show V ⊆ closedRing M from hcl ▸ subset_closure)
    exact h.mem_closure (hcl ▸ hx) r.bij.mapsTo
  have hcirc : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → g 1 = y1 →
      (∀ x, ‖x‖ = 1 → g x ∉ Ω1) ∧ (∀ x, ‖x‖ = ρ → g x ∉ Ω2) := by
    intro g r e
    have hpre : ∀ s : ℝ, s = 1 ∨ s = ρ → (∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω1) ∨
        ∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω2 := by
      intro s hs
      by_contra h
      rw [not_or] at h
      obtain ⟨ha, hb⟩ := h
      push Not at ha hb
      obtain ⟨a, ha, ha1⟩ := ha
      obtain ⟨b, hb, hb2⟩ := hb
      have hs0 : 0 ≤ s := by rcases hs with h | h <;> rw [h]; exacts [zero_le_one, hρ0.le]
      have hconn : IsPreconnected (g '' sphere (0 : ℂ) s) :=
        ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 hs0).isPreconnected).image
          _ (r.cont.mono (hsph s hs).1)
      obtain ⟨y, ⟨x, hx, rfl⟩, hy1', hy2'⟩ := hconn Ω1 Ω2 h1 h2
        (fun y _ => by
          by_cases h : y ∈ Ω2
          · exact Or.inr h
          · exact Or.inl (h21 h))
        ⟨g a, ⟨a, ha, rfl⟩, ha1⟩ ⟨g b, ⟨b, hb, rfl⟩, hb2⟩
      exact r.bd x ((hsph s hs).1 hx) (disjoint_left.1 (hsph s hs).2 hx) ⟨hy1', hy2'⟩
    have hy2 : y1 ∈ Ω2 := by
      by_contra h
      exact hy1 (h21 h)
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hout : ∀ x ∈ sphere (0 : ℂ) 1, g x ∉ Ω1 := by
      rcases hpre 1 (Or.inl rfl) with h | h
      · exact h
      · exact absurd (e ▸ hy2) (h 1 h1s)
    refine ⟨fun x hx => hout x (mem_sphere_zero_iff_norm.2 hx), fun x hx => ?_⟩
    rcases hpre ρ (Or.inr rfl) with h | h
    swap
    · exact h x (mem_sphere_zero_iff_norm.2 hx)
    exfalso
    obtain ⟨y, hy, hy2'⟩ := hne
    have hyK : y ∈ g '' closedRing M := by
      have hcpt := (hK.image_of_continuousOn r.cont).isClosed
      refine closure_minimal (fun w hw => ?_) hcpt hy
      obtain ⟨z, hz, rfl⟩ := r.bij.surjOn hw
      exact ⟨z, hcl ▸ subset_closure hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hyK
    have hzV : z ∉ V := fun h => hy2' (r.bij.mapsTo h).2
    have hz' : ‖z‖ = 1 ∨ ‖z‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hzV ⟨lt_of_le_of_ne hz.1 (Ne.symm hc.2), lt_of_le_of_ne hz.2 hc.1⟩
    have : g z ∉ Ω1 := by
      rcases hz' with h' | h'
      · exact hout z (mem_sphere_zero_iff_norm.2 h')
      · exact h z (mem_sphere_zero_iff_norm.2 h')
    exact this (h21 hy2')
  have c1 := hcirc r1 e1
  have c2 := hcirc r2 e2
  have hnp : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ V, g x ≠ pole :=
    fun r x hx h => hpole (h ▸ r.bij.mapsTo hx)
  have hdv : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g →
      DifferentiableOn ℂ (fun x => value (g x)) V := fun r x hx =>
    (r.hol x hx (hnp r x hx)).differentiableWithinAt
  have hbv : InjOn (fun x => value (g2 x)) V := fun x hx y hy e => by
    refine r2.bij.injOn hx hy ?_
    have e' : value (g2 x) = value (g2 y) := e
    rw [← pt_value (hnp r2 x hx), ← pt_value (hnp r2 y hy), e']
  set E := QuantumZipper.CA.univalentOPH hVo (hdv r2) hbv with hE
  have himg : ∀ x ∈ V, value (g1 x) ∈ (fun x => value (g2 x)) '' V := by
    intro x hx
    obtain ⟨y, hy, e⟩ := r2.bij.surjOn (r1.bij.mapsTo hx)
    exact ⟨y, hy, by simp only [e]⟩
  set h : ℂ → ℂ := fun x => E.symm (value (g1 x)) with hh
  have hm : ∀ x ∈ V, h x ∈ V := fun x hx => E.map_target (himg x hx)
  have he : ∀ x ∈ V, g2 (h x) = g1 x := by
    intro x hx
    have h5 := QuantumZipper.CA.univalentOPH_apply_symm_apply hVo (hdv r2) hbv (himg x hx)
    have e' : value (g2 (h x)) = value (g1 x) := h5
    rw [← pt_value (hnp r2 _ (hm x hx)), ← pt_value (hnp r1 x hx), e']
  have hhd : DifferentiableOn ℂ h V :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo (hdv r2) hbv).comp (hdv r1) himg
  have hbdry : ∀ x0 : ℂ, ∀ s : ℝ, (‖x0‖ = s ∧ (s = 1 ∨ s = ρ)) →
      Tendsto (fun x => ‖h x‖) (𝓝[V] x0) (𝓝 s) := by
    rintro x0 s ⟨hx0, hs⟩
    have hx0K : x0 ∈ closedRing M := (hsph s hs).1 (mem_sphere_zero_iff_norm.2 hx0)
    refine (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
    have hFV : ∀ᶠ x in (F : Filter ℂ), x ∈ V := hF self_mem_nhdsWithin
    have hmapK : ((F.map h : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedRing M) := by
      refine le_principal_iff.2 ?_
      change ∀ᶠ x in (F : Filter ℂ), h x ∈ closedRing M
      filter_upwards [hFV] with x hx
      exact hcl ▸ subset_closure (hm x hx)
    obtain ⟨x', hx'K, hx'⟩ := hK.ultrafilter_le_nhds (F.map h) hmapK
    have hFx : Tendsto h (F : Filter ℂ) (𝓝[closedRing M] x') :=
      tendsto_nhdsWithin_iff.2 ⟨hx', hFV.mono fun x hx => hcl ▸ subset_closure (hm x hx)⟩
    have hA : Tendsto (fun x => g2 (h x)) (F : Filter ℂ) (𝓝 (g2 x')) := Filter.Tendsto.comp
      (show Tendsto g2 (𝓝[closedRing M] x') (𝓝 (g2 x')) from r2.cont x' hx'K) hFx
    have hB : Tendsto g1 (F : Filter ℂ) (𝓝 (g1 x0)) :=
      (r1.cont x0 hx0K).mono_left (hF.trans (nhdsWithin_mono _
        (show V ⊆ closedRing M from hcl ▸ subset_closure)))
    have heq : g2 x' = g1 x0 :=
      tendsto_nhds_unique_of_eventuallyEq hA hB (hFV.mono fun x hx => he x hx)
    have hx0Ω : g1 x0 ∉ Ω1 ∩ Ω2 :=
      r1.bd x0 hx0K (disjoint_left.1 (hsph s hs).2 (mem_sphere_zero_iff_norm.2 hx0))
    have hx'V : x' ∉ V := fun h => hx0Ω (heq ▸ r2.bij.mapsTo h)
    have hx'n : ‖x'‖ = 1 ∨ ‖x'‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hx'V ⟨lt_of_le_of_ne hx'K.1 (Ne.symm hc.2), lt_of_le_of_ne hx'K.2 hc.1⟩
    have hs' : ‖x'‖ = s := by
      rcases hs with rfl | rfl
      · rcases hx'n with h | h
        · exact h
        · have a1 : g1 x0 ∉ Ω1 := c1.1 x0 hx0
          have a2 : g2 x' ∉ Ω2 := c2.2 x' h
          rw [heq] at a2
          exact absurd (h21 a2) a1
      · rcases hx'n with h | h
        · have a1 : g1 x0 ∉ Ω2 := c1.2 x0 hx0
          have a2 : g2 x' ∉ Ω1 := c2.1 x' h
          rw [heq] at a2
          exact absurd (h21 a1) a2
        · exact h
    exact hs' ▸ Filter.Tendsto.norm (show Tendsto h (F : Filter ℂ) (𝓝 x') from hx')
  -- the quotient `h x / x` has modulus one
  have hV0 : ∀ x ∈ V, x ≠ 0 := fun x hx => norm_pos_iff.1 (hρ0.trans hx.1)
  have hVc : IsPreconnected V := (isConnected_ring hM).isPreconnected
  have hmaxm : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q V →
      (∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1)) →
      ∀ x ∈ V, ‖q x‖ ≤ 1 := by
    intro q hq hlim x hx
    classical
    set N : ℂ → ℝ := fun x => if x ∈ V then ‖q x‖ else 1 with hN
    have hNc : ContinuousOn N (closedRing M) := by
      intro x0 hx0
      by_cases h : x0 ∈ V
      · have : N =ᶠ[𝓝 x0] fun x => ‖q x‖ := by
          filter_upwards [hVo.mem_nhds h] with y hy
          simp only [hN, if_pos hy]
        exact ((hq.differentiableAt (hVo.mem_nhds h)).continuousAt.norm.congr
          this.symm).continuousWithinAt
      · have hNx : N x0 = 1 := by simp only [hN, if_neg h]
        refine ContinuousWithinAt.mono (t := V ∪ Vᶜ) ?_ (by rw [union_compl_self]; exact subset_univ _)
        refine ContinuousWithinAt.union ?_ ?_
        · change Tendsto N (𝓝[V] x0) (𝓝 (N x0))
          rw [hNx]
          refine (hlim x0 hx0 h).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp only [hN, if_pos hy]
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => ?_) hNx
          exact if_neg hy
    obtain ⟨m, hmK, hmax⟩ := hK.exists_isMaxOn ⟨x, hcl ▸ subset_closure hx⟩ hNc
    have hNm : N m ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hmV : m ∈ V := by
        by_contra h
        simp only [hN, if_neg h] at hgt
        exact lt_irrefl _ hgt
      have hmq : IsMaxOn (norm ∘ q) V m := by
        intro y hy
        have h6 : N y ≤ N m := hmax (show y ∈ closedRing M from hcl ▸ subset_closure hy)
        simp only [hN, if_pos hy, if_pos hmV] at h6
        exact h6
      have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hq hmV hmq
      have h1K : (1 : ℂ) ∈ closedRing M := by
        change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
      have h1V : (1 : ℂ) ∉ V := fun h => by
        have h' : ‖(1 : ℂ)‖ < 1 := h.2
        rw [norm_one] at h'
        exact lt_irrefl _ h'
      have : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
      have hc' : Tendsto (fun y => ‖q y‖) (𝓝[V] (1 : ℂ)) (𝓝 ‖q m‖) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hcst hy]; rfl
      have := tendsto_nhds_unique hc' (hlim 1 h1K h1V)
      simp only [hN, if_pos hmV, this] at hgt
      exact lt_irrefl _ hgt
    have := hmax (show x ∈ closedRing M from hcl ▸ subset_closure hx)
    have h5 : N x ≤ N m := this
    simp only [hN, if_pos hx] at h5
    exact h5.trans (by simpa only [hN] using hNm)
  have hbn : ∀ x0 ∈ closedRing M, x0 ∉ V → ‖x0‖ = 1 ∨ ‖x0‖ = ρ := by
    intro x0 hx0 h
    by_contra hc
    rw [not_or] at hc
    exact h ⟨lt_of_le_of_ne hx0.1 (Ne.symm hc.2), lt_of_le_of_ne hx0.2 hc.1⟩
  set q : ℂ → ℂ := fun x => h x / x with hq
  have hqd : DifferentiableOn ℂ q V := hhd.div differentiableOn_id hV0
  have hqd' : DifferentiableOn ℂ (fun x => x / h x) V :=
    differentiableOn_id.div hhd fun x hx => hV0 _ (hm x hx)
  have hlimq : ∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have hs0 : ‖x0‖ ≠ 0 := (hρ0.trans_le hx0.1).ne'
    have h5 := (hbdry x0 ‖x0‖ ⟨rfl, hbn x0 hx0 hxV⟩).div
      (continuous_norm.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℂ => ‖x‖)
        (𝓝[V] x0) (𝓝 ‖x0‖)) hs0
    rw [div_self hs0] at h5
    exact h5.congr fun x => (norm_div _ _).symm
  have hlimq' : ∀ x0 ∈ closedRing M, x0 ∉ V →
      Tendsto (fun x => ‖x / h x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have h5 := (hlimq x0 hx0 hxV).inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr fun x => ?_
    rw [hq, ← norm_inv, inv_div]
  have hq1 : ∀ x ∈ V, ‖q x‖ = 1 := by
    intro x hx
    have a := hmaxm q hqd hlimq x hx
    have b := hmaxm _ hqd' hlimq' x hx
    refine le_antisymm a ?_
    have hpos : 0 < ‖q x‖ :=
      norm_pos_iff.2 (div_ne_zero (hV0 _ (hm x hx)) (hV0 x hx))
    have : ‖x / h x‖ = ‖q x‖⁻¹ := by rw [hq, ← norm_inv, inv_div]
    rw [this] at b
    exact (inv_le_one₀ hpos).1 b
  obtain ⟨x1, hx1⟩ := (isConnected_ring hM).nonempty
  have hqc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hqd hx1
    (fun y hy => by
      change ‖q y‖ ≤ ‖q x1‖
      rw [hq1 y hy, hq1 x1 hx1])
  set lam : ℂ := q x1 with hlam
  have hlam1 : ‖lam‖ = 1 := hq1 x1 hx1
  have hlin : ∀ x ∈ V, g1 x = g2 (lam * x) := by
    intro x hx
    have h5 : q x = lam := hqc hx
    rw [← he x hx, ← h5, hq]
    simp only [div_mul_cancel₀ _ (hV0 x hx)]
  have h1K : (1 : ℂ) ∈ closedRing M := by
    change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
  have hne1 : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
  have hlam2 : lam = 1 := by
    by_contra hl
    have hcis : cis (Complex.arg lam) = lam := by
      have := Complex.norm_mul_exp_arg_mul_I lam
      rwa [hlam1, Complex.ofReal_one, one_mul] at this
    have harg : Complex.arg lam ≠ 0 := fun h => hl (by
      rw [← hcis, h]; simp [cis])
    obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Ioo 0 fullTurn, cis y = lam := by
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨Complex.arg lam + 2 * π, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg lam, Real.pi_pos]
        · unfold fullTurn; linarith
        · refine Eq.trans ?_ hcis
          unfold cis
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          push_cast
          rw [Complex.exp_two_pi_mul_I, mul_one]
      · exact ⟨Complex.arg lam, ⟨h, lt_of_le_of_lt (Complex.arg_le_pi lam)
          (by unfold fullTurn; linarith [Real.pi_pos])⟩, hcis⟩
    obtain ⟨a, ha, hlim⟩ := fits y hy
    rw [hyl] at hlim
    have hmul : Tendsto (fun x => lam * x) (𝓝[V] 1) (𝓝[V] lam) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x => lam * x) (𝓝 1) (𝓝 (lam * 1)) :=
          (continuous_const.mul continuous_id).tendsto 1
        rw [mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hx
        change ρ < ‖lam * x‖ ∧ ‖lam * x‖ < 1
        rwa [norm_mul, hlam1, one_mul]
    have h5 : Tendsto (fun x => κ (g1 x)) (𝓝[V] 1) (𝓝 (cis a)) := by
      refine (hlim.comp hmul).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, hlin x hx]
    have h6 : cis a = 1 := tendsto_nhds_unique h5 n1
    unfold cis at h6
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
    have h7 : a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have ha1 : (0 : ℝ) < n * (2 * π) := h7 ▸ ha.1
    have ha2 : (n : ℝ) * (2 * π) < 2 * π := h7 ▸ ha.2
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have n1' : (0 : ℝ) < n := pos_of_mul_pos_left ha1 hπ.le
    have n2' : (n : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      rw [one_mul] at this
      linarith
    have m1 : (0 : ℤ) < n := by exact_mod_cast n1'
    have m2 : n < 1 := by exact_mod_cast n2'
    omega
  have heq : EqOn g1 g2 V := fun x hx => by rw [hlin x hx, hlam2, one_mul]
  exact heq.of_subset_closure r1.cont r2.cont (hcl ▸ subset_closure) (hcl ▸ Subset.rfl)

/-! ### Components that move with a compact set -/

theorem isOpen_comp_compl {P : Type*} [TopologicalSpace P] (S : P → Set Sph)
    (hSc : ∀ p, IsClosed (S p)) (hS : ∀ K : Set Sph, IsCompact K → IsOpen {p | Disjoint K (S p)})
    (z0 : Sph) : IsOpen {q : P × Sph | q.2 ∈ connectedComponentIn (S q.1)ᶜ z0} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, y⟩ (hy : y ∈ connectedComponentIn (S p)ᶜ z0)
  set C := connectedComponentIn (S p)ᶜ z0 with hC
  have hCo : IsOpen C := (hSc p).isOpen_compl.connectedComponentIn
  have hz0S : z0 ∈ (S p)ᶜ := by
    by_contra h
    rw [hC, connectedComponentIn_eq_empty h] at hy
    exact hy
  have hz0 : z0 ∈ C := mem_connectedComponentIn hz0S
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hnb : ∀ y ∈ C, ∃ V : Set Sph, IsOpen V ∧ y ∈ V ∧ IsPreconnected (closure V) ∧
      closure V ⊆ C := by
    intro y hy
    obtain ⟨t, ht, htc, htC⟩ := exists_mem_nhds_isClosed_subset (hCo.mem_nhds hy)
    have hyt : y ∈ interior t := mem_interior_iff_mem_nhds.2 ht
    refine ⟨connectedComponentIn (interior t) y, isOpen_interior.connectedComponentIn,
      mem_connectedComponentIn hyt, isPreconnected_connectedComponentIn.closure, ?_⟩
    exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) htc).trans htC
  set A := {y : Sph | ∃ K : Set Sph, IsCompact K ∧ IsPreconnected K ∧ K ⊆ C ∧ z0 ∈ K ∧ K ∈ 𝓝 y}
    with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro a ⟨K, h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_mem_nhds_iff.2 h5] with b hb
    exact ⟨K, h1, h2, h3, h4, hb⟩
  have h0A : z0 ∈ A := by
    obtain ⟨V, hVo, hyV, hVp, hVC⟩ := hnb z0 hz0
    exact ⟨closure V, isClosed_closure.isCompact, hVp, hVC, subset_closure hyV,
      mem_of_superset (hVo.mem_nhds hyV) subset_closure⟩
  have hCA : C ⊆ A := by
    refine hCp.subset_of_closure_inter_subset hAo ⟨z0, hz0, h0A⟩ ?_
    rintro a ⟨haA, haC⟩
    obtain ⟨V, hVo, haV, hVp, hVC⟩ := hnb a haC
    obtain ⟨b, hbV, K, h1, h2, h3, h4, h5⟩ := mem_closure_iff.1 haA V hVo haV
    refine ⟨K ∪ closure V, h1.union isClosed_closure.isCompact,
      h2.union b (mem_of_mem_nhds h5) (subset_closure hbV) hVp, union_subset h3 hVC, Or.inl h4,
      mem_of_superset (hVo.mem_nhds haV) (subset_closure.trans subset_union_right)⟩
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := hCA hy
  have hd : Disjoint K (S p) :=
    disjoint_left.2 fun a ha => connectedComponentIn_subset _ _ (h3 ha)
  refine mem_of_superset (prod_mem_nhds ((hS K h1).mem_nhds hd) h5) ?_
  rintro ⟨p', y'⟩ ⟨hp', hy'⟩
  exact h2.subset_connectedComponentIn h4 (fun a ha => disjoint_left.1 hp' ha) hy'

theorem isOpen_range_disjoint {K : Set Sph} (hK : IsCompact K) :
    IsOpen {p : RawCurve | Disjoint K (range p)} := by
  have h : {p : RawCurve | Disjoint K (range p)} = {p : RawCurve | MapsTo p univ Kᶜ} := by
    ext p
    constructor
    · intro h u _ hu
      exact disjoint_left.1 h hu ⟨u, rfl⟩
    · intro h
      refine disjoint_left.2 fun a ha => ?_
      rintro ⟨u, rfl⟩
      exact h (mem_univ u) ha
  rw [h]
  exact ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hK.isClosed.isOpen_compl

theorem isClosed_range_raw (p : RawCurve) : IsClosed (range p) :=
  (isCompact_range p.continuous).isClosed

/-! ### The trace of a curve given by a path -/

theorem range_subset_of_cost {f g : RawCurve} (h : matchCost f g = 0) : range f ⊆ range g := by
  letI := CurveBorel.sphMetric
  rintro _ ⟨u, rfl⟩
  rw [← (isClosed_range_raw g).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (f := f) (g := g) (r := ε) (by rw [h]; exact hε)
  exact ⟨g (e u), ⟨e u, rfl⟩, ((CurveBorel.dist_le_sdist _ _).trans
    (CurveBorel.le_mc f g e u)).trans_lt he⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  set c := Curve.ofRaw p with hc
  have h1 : c.trace = range c.rep := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, (IGBlueprint.Lib.N17_2Chart.run_coe c ⟨u, hu⟩).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u
  have h2 : Curve.ofRaw c.rep = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofRaw_rep c
  rw [h1]
  exact Subset.antisymm
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2)))
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2.symm)))

/-! ### The path of a ray up to a time -/

theorem continuous_stubFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    Continuous fun u : ℝ => if u ≤ 0 then (0 : ℂ) else η (T + Real.log u) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | hu | hu
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    rw [if_pos hv.le]
  · subst hu
    rw [ContinuousAt, if_pos le_rfl, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (N - T))] with v hv
    split_ifs with h
    · simpa using hε
    · have hv0 : 0 < v := not_le.1 h
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hv0.le] at hv
      have := (Real.log_lt_iff_lt_exp hv0).2 hv
      exact hN _ (by linarith)
  · have h : ContinuousAt (fun v : ℝ => η (T + Real.log v)) u :=
      hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hu.ne'))
    refine h.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v)
    rw [if_neg (not_le.2 hv)]

noncomputable def stubPath (η : ℝ → ℂ) (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    RawCurve :=
  ⟨fun u => pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)),
    isOpenEmbedding_pt.continuous.comp
      ((continuous_stubFun hη h0 T).comp continuous_subtype_val)⟩

theorem stubPath_apply {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ)
    (u : unitInterval) : stubPath η hη h0 T u =
      if (u : ℝ) ≤ 0 then pt 0 else pt (η (T + Real.log u)) := by
  change pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)) = _
  split_ifs <;> rfl

theorem range_stubPath {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    range (stubPath η hη h0 T) = pt '' insert 0 (η '' Iic T) := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    rw [stubPath_apply]
    split_ifs with h
    · exact ⟨0, mem_insert _ _, rfl⟩
    · refine ⟨_, mem_insert_of_mem _ ⟨T + Real.log u, ?_, rfl⟩, rfl⟩
      have := Real.log_nonpos (not_le.1 h).le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
    · refine ⟨0, ?_⟩
      rw [stubPath_apply, if_pos (le_of_eq (by rfl))]
    · have hu : Real.exp (s - T) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := mem_Iic.1 hs; linarith)⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [stubPath_apply]
      change (if Real.exp (s - T) ≤ 0 then pt 0 else pt (η (T + Real.log (Real.exp (s - T))))) = _
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem prefixTo_eq_ofRaw {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (T : ℝ) : e.prefixTo T = Curve.ofRaw (stubPath e.η hη h0 T) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => stubPath_apply hη h0 T u

/-! ### Limits along an open set, through a dense sequence -/

theorem tendsto_inverse_iff {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) {S : Set ℂ}
    (hS : IsOpen S) {F : ℂ → Sph} (hF : ContinuousOn F S) (hm : MapsTo F S U) (zs c : ℂ)
    {d : ℕ → ℂ} (hd : DenseRange d) :
    Tendsto (fun x => value (InverseOn f disc (F x))) (𝓝[S] zs) (𝓝 c) ↔
      ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ S → dist (d n) zs < 1 / (k + 1) →
        ∃ w ∈ closedBall (0 : ℂ) 1, dist w c ≤ 1 / (m + 1) ∧ f (pt w) = F (d n) := by
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨hc, hbij, -, hbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  rw [hcl] at hc hbd
  have hinv : ∀ x ∈ S, ∃ w ∈ ball (0 : ℂ) 1, f (pt w) = F x ∧
      value (InverseOn f disc (F x)) = w := by
    intro x hx
    obtain ⟨w, hw, hfw⟩ := hbij.surjOn (hm hx)
    have hex : ∃ y, y ∈ disc ∧ f y = F x := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    obtain ⟨w', hw', he⟩ := h1
    refine ⟨w', hw', ?_, ?_⟩
    · rw [he]; exact h2
    · unfold InverseOn
      rw [← he]; rfl
  constructor
  · intro h m
    have hm' : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h _ hm'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv _ hn
    have := hδ' hn (hdist.trans hk)
    rw [hv] at this
    exact ⟨w, ball_subset_closedBall hw, this.le, hfw⟩
  · intro h
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    refine ⟨1 / (k + 1), by positivity, fun x hx hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv x hx
    rw [hv]
    set C := (fun w => f (pt w)) '' (closedBall c (1 / (m + 1)) ∩ closedBall 0 1) with hC
    have hCc : IsClosed C :=
      (((isCompact_closedBall _ _).inter_left isClosed_closedBall).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    have hFx : F x ∈ C := by
      set T := S ∩ ball zs (1 / (k + 1)) with hT
      have hTo : IsOpen T := hS.inter isOpen_ball
      have hxT : x ∈ T := ⟨hx, hdist⟩
      have hxc : x ∈ closure (T ∩ range d) := hd.open_subset_closure_inter hTo hxT
      have : NeBot (𝓝[T ∩ range d] x) := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have ht : Tendsto F (𝓝[T ∩ range d] x) (𝓝 (F x)) :=
        ((hF.continuousAt (hS.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
      refine hCc.mem_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨⟨hyS, hyb⟩, n, rfl⟩ := hy
      obtain ⟨w', hw', hdw, hfw'⟩ := hk n hyS hyb
      exact ⟨w', ⟨hdw, hw'⟩, hfw'⟩
    obtain ⟨w', ⟨hw'1, hw'2⟩, hfw'⟩ := hFx
    have hw'b : w' ∈ ball (0 : ℂ) 1 := by
      by_contra hn
      refine hbd w' hw'2 hn ?_
      rw [show f (pt w') = F x from hfw']
      exact hm hx
    have : w' = w := hbij.injOn hw'b hw (hfw'.trans hfw.symm)
    rw [this] at hw'1
    exact (mem_closedBall.1 hw'1).trans_lt hm'

/-! ### Derivatives at the centre as circle integrals -/

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    change (0 : ℂ) = (0 : ℂ)⁻¹
    rw [inv_zero]
  | coe z =>
    change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    split_ifs with h
    · rw [h, inv_zero]; rfl
    · rfl

noncomputable def circleD (h : ℂ → ℂ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), 1 / 2), ((z - 0) ^ 2)⁻¹ • h z

theorem circleD_congr {h h' : ℂ → ℂ} (he : EqOn h h' (closedBall 0 1)) :
    circleD h = circleD h' := by
  unfold circleD
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have hz' : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_sphere] at hz
    rw [mem_closedBall, hz]; norm_num
  simp only [he hz']

theorem circleD_eq_deriv {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) :
    circleD h = deriv h 0 :=
  Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
    (closedBall_subset_ball (by norm_num)) hd (mem_ball_self (by norm_num))

theorem circleD_value {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) (hU : pole ∉ U) :
    circleD (fun z => value (f (pt z))) = deriv (localCoord f) 0 := by
  refine circleD_eq_deriv fun z hz => ?_
  have hz' : pt z ∈ disc := mem_image_of_mem pt hz
  refine (hf.1.2.2.2.2 z hz' fun h => hU ?_).differentiableWithinAt
  rw [← h]
  exact hf.1.2.2.1.mapsTo hz'

theorem circleD_invValue {f : SphereMap} {U : Set Sph} (hf : Extended f disc U)
    (h0 : f (pt 0) = pole) (hU : pt 0 ∉ U) :
    circleD (fun z => (value (f (pt z)))⁻¹) = deriv (localCoord (invert ∘ f)) 0 := by
  have he : localCoord (invert ∘ f) = fun z => (value (f (pt z)))⁻¹ := by
    funext z
    exact value_invert _
  rw [he]
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  obtain ⟨hc, hbij, hh, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine circleD_eq_deriv ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds h0b)).1 ⟨?_, ?_⟩)
  · rintro z ⟨hz, hz0 : z ≠ 0⟩
    have hp : f (pt z) ≠ pole := fun h => hz0 (hbij.injOn hz h0b (h.trans h0.symm))
    have h0' : value (f (pt z)) ≠ 0 := fun h => hU (by
      have := hbij.mapsTo hz
      have e := pt_value hp
      rw [h] at e
      rwa [e])
    exact ((hh z hz hp).inv h0').differentiableWithinAt
  · have hco : ContinuousAt (fun z => f (pt z)) 0 :=
      (hc.mono subset_closure).continuousAt (isOpen_ball.mem_nhds h0b)
    have hne : f (pt 0) ≠ pt 0 := by
      rw [h0]; exact (pt_ne_pole 0).symm
    have := ContinuousAt.comp (f := fun z : ℂ => f (pt z)) (x := (0 : ℂ)) (continuousAt_invValue hne) hco
    exact this.congr (Eventually.of_forall fun z => rfl)

/-! ### The ring and its strip -/

theorem map_strip_nhds (M : ℝ) (w0 : ℂ) :
    map (fun w => Complex.exp (w - M)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) =
      𝓝[AnnularCut.ring M] (Complex.exp (w0 - M)) := by
  have hpre : (fun w : ℂ => Complex.exp (w - M)) ⁻¹' AnnularCut.ring M =
      {w : ℂ | w.re ∈ Ioo 0 M} := by
    ext w
    change (Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1) ↔
      (0 < w.re ∧ w.re < M)
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp,
      Real.exp_lt_one_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (w - M))
      (Complex.exp (w0 - M) * 1) w0 :=
    (Complex.hasStrictDerivAt_exp (w0 - M)).comp w0 ((hasStrictDerivAt_id w0).sub_const _)
  have hm := hd.map_nhds_eq (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero)
  rw [← hpre, nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull, hm]

theorem tendsto_strip_iff (M : ℝ) (w0 : ℂ) {β : Type*} (g : ℂ → β) (l : Filter β) :
    Tendsto (fun w => g (Complex.exp (w - M))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) l ↔
      Tendsto g (𝓝[AnnularCut.ring M] (Complex.exp (w0 - M))) l := by
  rw [← map_strip_nhds M w0, tendsto_map'_iff]
  rfl

theorem exp_strip_mem {M : ℝ} {w : ℂ} (hw : w.re ∈ Ioo 0 M) :
    Complex.exp (w - M) ∈ AnnularCut.ring M := by
  have h1 := hw.1
  have h2 := hw.2
  change Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp, Real.exp_lt_one_iff]
  exact ⟨by linarith, by linarith⟩

theorem ringMap_of_extended {M : ℝ} (hM : 0 < M) {Ω : Set Sph} {f : SphereMap}
    (hf : Extended f (pt '' AnnularCut.ring M) Ω) : RingMap M Ω (fun z => f (pt z)) := by
  have hcl := closure_ring hM
  have hb : closure (AnnularCut.ring M) ⊆ closedBall 0 1 := by
    rw [hcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts (isOpen_ring M) hb hf
  rw [hcl] at hc hbd
  exact ⟨hc, hbij, hh, hbd⟩

/-! ### Charts of the closed disc and of the closed ring -/

abbrev K1 : Type := closedBall (0 : ℂ) 1

abbrev K2 : Type := unitInterval × sphere (0 : ℂ) 1

noncomputable def proj (x : ℂ) : K1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.max continuous_norm).inv₀ fun x => ?_).smul continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem proj_val {x : ℂ} (h : x ∈ closedBall (0 : ℂ) 1) : (proj x : ℂ) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left (mem_closedBall_zero_iff.1 h), inv_one, one_smul]

theorem proj_coe (w : K1) : proj (w : ℂ) = w := Subtype.ext (proj_val w.2)

noncomputable def dirS (z : ℂ) : sphere (0 : ℂ) 1 :=
  ⟨if z = 0 then 1 else ‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h
    · exact norm_one
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem measurable_dirS : Measurable dirS := by
  refine Measurable.subtype_mk ?_
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem continuousOn_dirS : ContinuousOn dirS {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : {z : ℂ | z ≠ 0} => ‖(z : ℂ)‖⁻¹ • (z : ℂ) :=
    ((continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
      continuous_subtype_val
  refine h.congr fun z => ?_
  exact (if_neg z.2).symm

noncomputable def rc (L : ℝ) (z : ℂ) : K2 :=
  (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / Real.exp L), dirS z)

theorem measurable_rc : Measurable fun p : ℝ × ℂ => rc p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_dirS.comp measurable_snd)
  refine continuous_projIcc.measurable.comp (Measurable.div ?_ ?_)
  · exact ((Real.measurable_log.comp measurable_snd.norm)).neg
  · exact Real.measurable_exp.comp measurable_fst

theorem continuousOn_rc (L : ℝ) : ContinuousOn (rc L) {z | z ≠ 0} := by
  refine ContinuousOn.prodMk ?_ continuousOn_dirS
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div_const ?_ _)
  exact ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)).neg

theorem continuousOn_rc2 {P : Type*} [TopologicalSpace P] {l : P → ℝ} (hl : Continuous l) :
    ContinuousOn (fun p : P × ℂ => rc (l p.1) p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.prodMk ?_
    (continuousOn_dirS.comp continuous_snd.continuousOn fun p hp => hp)
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p _ => ?_)
  · exact ((continuous_snd.norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 hp)).neg
  · exact (Real.continuous_exp.comp (hl.comp continuous_fst)).continuousOn
  · exact (Real.exp_pos _).ne'

noncomputable def ringPt (M : ℝ) (p : K2) : ℂ := Real.exp (-M * (p.1 : ℝ)) • (p.2 : ℂ)

theorem continuous_ringPt (M : ℝ) : Continuous (ringPt M) := by
  unfold ringPt
  fun_prop

theorem ringPt_mem {M : ℝ} (hM : 0 < M) (p : K2) : ringPt M p ∈ closedRing M := by
  have h1 : ‖ringPt M p‖ = Real.exp (-M * (p.1 : ℝ)) := by
    unfold ringPt
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-M) ≤ ‖ringPt M p‖ ∧ ‖ringPt M p‖ ≤ 1
  rw [h1]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 ?_⟩
  · have := mul_le_mul_of_nonneg_left p.1.2.2 hM.le
    linarith
  · have := mul_nonneg hM.le p.1.2.1
    linarith

theorem ringPt_rc {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ closedRing M) :
    ringPt M (rc (Real.log M) z) = z := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlog1 : -M ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz.1
  have hlog2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le hz.2
  have hr : -Real.log ‖z‖ / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
  unfold ringPt rc
  dsimp only
  rw [Real.exp_log hM, projIcc_of_mem zero_le_one hr]
  change Real.exp (-M * (-Real.log ‖z‖ / M)) • (if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z) = z
  rw [if_neg hzne, show -M * (-Real.log ‖z‖ / M) = Real.log ‖z‖ by field_simp,
    Real.exp_log hz0, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]

theorem isClosed_hit (r : ℝ) :
    IsClosed {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} := by
  have h : IsClosed {q : (C(K1, Sph) × ℂ × Sph) × K1 |
      dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    have h1 : Continuous fun q : (C(K1, Sph) × ℂ × Sph) × K1 => dist (q.2 : ℂ) q.1.2.1 :=
      (continuous_subtype_val.comp continuous_snd).dist
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  have e : {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} =
      Prod.fst '' {q : (C(K1, Sph) × ℂ × Sph) × K1 |
        dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(p, w), hw, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

/-! ### The Borel code of the cut condition -/

end IGBlueprint.Piece

end Piece
