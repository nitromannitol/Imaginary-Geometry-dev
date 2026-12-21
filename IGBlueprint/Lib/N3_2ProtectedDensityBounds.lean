import IGBlueprint.Lib.N3_2ExtendedDensityBox
import InteractingSLE.Spec.ZhanGT4.DualSeedInstSource

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The actual two seed gaps factor through their protected
divided-difference slopes in the common physical corner. -/
theorem actual_seed_gap_slopes {H₁ H₂ : Set ℂ} {δ p q d Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    {x y : ℝ} (hx : x∈Icc 0 S) (hy : y∈Icc 0 T)
    (hord₁ : W₁ x≤V₁ x) (hord₂ : V₂ y≤W₂ y) :
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let b := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
    let V := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
    let c := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
    let L₁ := dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) x z).re) (W₁ x) (V₁ x)
    let L₂ := dslope (fun z : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0) V b
      (frzChart (fun u=>W₁ u-W₂ 0) x) y z).re) (W₂ y-W₂ 0) (V₂ y-W₂ 0)
    0<L₁→0<L₂→ |c.A-c.B|=|W₁ x-V₁ x|*L₁ ∧ |c.O-c.C|=|W₂ y-V₂ y|*L₂ := by
  intro a U b V c L₁ L₂ hL₁ hL₂
  have h1 := sub_smul_dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) x z).re) (W₁ x) (V₁ x)
  change (V₁ x-W₁ x)*L₁=c.B-c.A at h1
  have hswap := h.actual_seed_corner_swap hV₁ hV₂ hx hy
  have hC := congrArg IntermediateCorner.B hswap
  have hO := congrArg IntermediateCorner.A hswap
  simp only [IntermediateCorner.swap,intermediateCornerAt,frzA,Function.iterate_zero,id_eq] at hC hO
  have h2 := sub_smul_dslope (fun z : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0) V b
      (frzChart (fun u=>W₁ u-W₂ 0) x) y z).re) (W₂ y-W₂ 0) (V₂ y-W₂ 0)
  change ((V₂ y-W₂ 0)-(W₂ y-W₂ 0))*L₂=_ at h2
  rw [hC,hO] at h2
  have he₂ : c.O-c.C=(W₂ y-V₂ y)*L₂ := by linarith only [h2]
  have he₁ : c.A-c.B=(W₁ x-V₁ x)*L₁ := by linarith only [h1]
  rw [he₁,he₂,abs_mul,abs_mul,abs_of_pos hL₁,abs_of_pos hL₂]

/-- The real original remote target seen from a driver, before the
other curve is inserted. -/
def originalTargetRead (W : ℝ→ℝ) (p t : ℝ) : ℝ := (fwdMap W t p).re+W t

/-- The actual prefix density is uniformly bounded and bounded
away from zero on every protected rectangle, including both axes.
The constants depend only on the protected pair, finite horizon,
and physical parameters. -/
theorem exists_protected_prefix_density_bounds {H₁ H₂ : Set ℂ} {δ p q d Tm k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q d)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) :
    ∃ c C : ℝ,0<c ∧ ∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T→
      IsSeedCoordinate W₁ V₁ S→IsSeedCoordinate W₂ V₂ T→
      (∀ x∈Icc 0 S,W₁ x≤V₁ x)→(∀ y∈Icc 0 T,V₂ y≤W₂ y)→
      (∀ x∈Ioc 0 S,W₁ x<V₁ x)→(∀ y∈Ioc 0 T,V₂ y<W₂ y)→
      ∀ x∈Icc 0 S,∀ y∈Icc 0 T,
        let M := canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂
          (originalTargetRead W₁ p) (originalTargetRead W₂ 0) x y
        c≤M ∧ M≤C := by
  have hp0 := hp.prot_pos.trans hp.prot_lt
  have hpH := disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src
  have h0H := disjoint_ball_of_enclosure_source hp.sep_pos
    (fun a ha z hz=>by rw [norm_sub_rev];exact hp.sep z hz a ha) h0
  have hqH₁ := hp.prot.mono_right subset_union_left
  have hqH₂ := hp.prot.mono_right subset_union_right
  obtain ⟨l₁,L₁,hl₁,hL₁,hP₁⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*d by positivity) hpH hqH₁ hp.prot_lt.ne' Tm
  obtain ⟨l₂,L₂,hl₂,hL₂,hP₂⟩ := exists_original_factor_parameters hp.hull₂ hp.sep_pos
    (show 0<2*d by positivity) h0H hqH₂ hp.prot_pos.ne' Tm
  obtain ⟨a₁,b₁,ha₁,hB₁⟩ := intermediate_one_factor_ext_compact_bounds k ρ hl₁ hL₁
  obtain ⟨a₂,b₂,ha₂,hB₂⟩ := intermediate_one_factor_ext_compact_bounds k ρ hl₂ hL₂
  have hab₁ : a₁≤b₁ := (hB₁ l₁ l₁ l₁ ⟨le_rfl,hL₁⟩ ⟨le_rfl,hL₁⟩ ⟨le_rfl,hL₁⟩).1.trans
    (hB₁ l₁ l₁ l₁ ⟨le_rfl,hL₁⟩ ⟨le_rfl,hL₁⟩ ⟨le_rfl,hL₁⟩).2
  have hab₂ : a₂≤b₂ := (hB₂ l₂ l₂ l₂ ⟨le_rfl,hL₂⟩ ⟨le_rfl,hL₂⟩ ⟨le_rfl,hL₂⟩).1.trans
    (hB₂ l₂ l₂ l₂ ⟨le_rfl,hL₂⟩ ⟨le_rfl,hL₂⟩ ⟨le_rfl,hL₂⟩).2
  let a := min a₁ a₂
  let b := max b₁ b₂
  obtain ⟨m,M₀,hm,hM₀,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨M₁,hM₁,hSize⟩ := exists_actual_corner_size (Tm:=Tm) hp
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) hp
  let M := max m (max γ (max M₀ M₁))
  have hmM : m≤M := le_max_left _ _
  have hγM : γ≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0<M := hm.trans_le hmM
  have hM₀M : M₀≤M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₁M : M₁≤M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c,C,hc,hBound⟩ := protected_corner_extended_density_bounds hk hk4 hρ hp0 hm hM hγ
    (lt_min ha₁ ha₂) ((min_le_left _ _).trans (hab₁.trans (le_max_left _ _)))
    hmM (by linarith)
  refine ⟨min c 1,max C 1,lt_min hc one_pos,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ x hx y hy Mread
  rcases hx.1.eq_or_lt with hzero|hxpos
  · rw [←hzero]
    simpa [Mread,(canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂
      (originalTargetRead W₁ p) (originalTargetRead W₂ 0)).1] using
      (show min c 1≤1 ∧ 1≤max C 1 from ⟨min_le_right _ _,le_max_right _ _⟩)
  rcases hy.1.eq_or_lt with hzero|hypos
  · rw [←hzero]
    simpa [Mread,(canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂
      (originalTargetRead W₁ p) (originalTargetRead W₂ 0)).2] using
      (show min c 1≤1 ∧ 1≤max C 1 from ⟨min_le_right _ _,le_max_right _ _⟩)
  obtain ⟨u₁,hu₁,hPar₁⟩ := hP₁ h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  obtain ⟨u₂,hu₂,hPar₂⟩ := hP₂ h.cont₂ h.pos₂.le h.le₂
    (by rw [h.zero₂];exact hp.src) h.K₂ hV₂ (Or.inr ⟨hp.prot_pos,by rw [h.zero₂];exact hp.prot_lt⟩)
  let r₁ := intermediateOneFactorExt k ρ |W₁ x-originalTargetRead W₁ p x|
    |V₁ x-originalTargetRead W₁ p x| (deriv (fwdMap W₁ x) p).re
  let r₂ := intermediateOneFactorExt k ρ |W₂ y-originalTargetRead W₂ 0 y|
    |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re
  have hPr₁ := hPar₁ x hx
  have hPr₂ := hPar₂ y hy
  rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu₁ hx] at hPr₁
  rw [←fwdMap_eq_of_isForwardSol h.cont₂ hu₂ hy] at hPr₂
  have hr₁ : r₁∈Icc a b := by
    have hh := hB₁ _ _ _ hPr₁.1 hPr₁.2.1 hPr₁.2.2
    exact ⟨(min_le_left _ _).trans hh.1,hh.2.trans (le_max_left _ _)⟩
  have hr₂ : r₂∈Icc a b := by
    have hh := hB₂ _ _ _ hPr₂.1 hPr₂.2.1 hPr₂.2.2
    exact ⟨(min_le_right _ _).trans hh.1,hh.2.trans (le_max_right _ _)⟩
  let sA := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
  let sW := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
  let tA := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  let tW := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  let D := intermediateCornerAt W₁ sW sA V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
  let λ₁ := dslope (fun z : ℝ=>(ownExt W₁ sW sA (frzChart W₂ y) x z).re) (W₁ x) (V₁ x)
  let λ₂ := dslope (fun z : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0) tW tA
    (frzChart (fun u=>W₁ u-W₂ 0) x) y z).re) (W₂ y-W₂ 0) (V₂ y-W₂ 0)
  obtain ⟨hDA,hDB,hDC,hDO,hλ₁,hλ₂⟩ := hD h hV₁ hV₂ x hx y hy
  obtain ⟨hA,hB,hC,hO,hF⟩ := hSize h hV₁ hV₂ hord₁ hord₂ x hx y ⟨hypos,hy.2⟩
  obtain ⟨hAB,hBC,hCO,hAB',hCO'⟩ := hGap h hV₁ hV₂ hord₁ hord₂ x hx y hy
  have hDext {z : ℝ} (hz : z∈Icc m M₀) : z∈Icc m M := ⟨hz.1,hz.2.trans hM₀M⟩
  have hλ₁p : 0<λ₁ := hm.trans_le hλ₁.1
  have hλ₂p : 0<λ₂ := hm.trans_le hλ₂.1
  obtain ⟨hSlope₁,hSlope₂⟩ := actual_seed_gap_slopes h hV₁ hV₂ hx hy
    (hord₁ x hx) (hord₂ y hy) hλ₁p hλ₂p
  have hxy₁ := hsep₁ x ⟨hxpos,hx.2⟩
  have hxy₂ := hsep₂ y ⟨hypos,hy.2⟩
  have hg₁ : 0<|W₁ x-V₁ x| := abs_pos.2 (sub_ne_zero.2 hxy₁.ne)
  have hg₂ : 0<|W₂ y-V₂ y| := abs_pos.2 (sub_ne_zero.2 hxy₂.ne')
  have hext := cornerDensity_eq_ext (k:=k) (ρ:=ρ) (s:=p) (r₁:=r₁) (r₂:=r₂)
    (hAB' hxy₁) (by linarith : D.B<D.C) (hCO' hxy₂) hg₁ hg₂ hλ₁p hλ₂p hSlope₁ hSlope₂
  have hBound' := hBound D r₁ r₂ λ₁ λ₂ hAB hBC hCO (hA.trans hM₁M) (hB.trans hM₁M)
    (hC.trans hM₁M) (hO.trans hM₁M) (hF.trans hM₁M)
    (hDext hDA) (hDext hDB) (hDext hDC) (hDext hDO) (hDext hλ₁) (hDext hλ₂) hr₁ hr₂
  have he₁ : intermediateOneFactor k ρ |W₁ x-V₁ x| |W₁ x-originalTargetRead W₁ p x|
      |V₁ x-originalTargetRead W₁ p x| (deriv (fwdMap W₁ x) p).re=
      |W₁ x-V₁ x|^(-ρ/k)*r₁ := by unfold r₁ intermediateOneFactorExt intermediateOneFactor;ring
  have he₂ : intermediateOneFactor k ρ |W₂ y-V₂ y| |W₂ y-originalTargetRead W₂ 0 y|
      |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re=
      |W₂ y-V₂ y|^(-ρ/k)*r₂ := by unfold r₂ intermediateOneFactorExt intermediateOneFactor;ring
  have hpos : 0<cornerDensity k ρ p (|W₁ x-V₁ x|^(-ρ/k)*r₁) (|W₂ y-V₂ y|^(-ρ/k)*r₂) D := by
    rw [hext]
    exact hc.trans_le hBound'.1
  have hread := canonicalPrefixDensity_eq_corner h ⟨hxpos,hx.2⟩ ⟨hypos,hy.2⟩
    (w₁:=W₁) (w₂:=W₂) (V₁:=V₁) (V₂:=V₂) (P₁:=originalTargetRead W₁ p)
    (P₂:=originalTargetRead W₂ 0) (fun _ _=>rfl) (fun _ _=>rfl)
    (by rw [he₁,he₂];exact hpos)
  rw [show Mread=canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂
    (originalTargetRead W₁ p) (originalTargetRead W₂ 0) x y from rfl,hread,he₁,he₂,hext]
  exact ⟨(min_le_left _ _).trans hBound'.1,hBound'.2.trans (le_max_left _ _)⟩

end IGBlueprint.Lib.N3_2
