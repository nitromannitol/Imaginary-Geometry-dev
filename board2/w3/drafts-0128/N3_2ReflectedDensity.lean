import IGBlueprint.Lib.N3_2ReflectedCorner
import IGBlueprint.Lib.N3_2CanonicalDensity
import IGBlueprint.Lib.N3_2ProtectedDensityBounds

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The reflected physical own driver, after rebasement at the
other source, gives exactly its reflected target read and derivative. -/
theorem reflected_target_read {W : ℝ→ℝ} {t p q : ℝ} (ht : 0≤t) :
    originalTargetRead (fun u=>p-W u) (p-q) t=p-originalTargetRead W q t ∧
      (deriv (fwdMap (fun u=>p-W u) t) (p-q:ℝ)).re=(deriv (fwdMap W t) q).re := by
  have hW : (fun u=>p-W u)= -(fun u=>W u-p) := by funext u;simp;ring
  rw [hW,reflected_fwdMap _ ht]
  have he : LP.reflectC ((p-q:ℝ):ℂ)=(q-p:ℝ) := by rw [LP.reflectC_ofReal];congr 1;ring
  refine ⟨?_,?_⟩
  · unfold originalTargetRead reflectedChart
    rw [he,fwdMap_sub_const]
    rw [show ((q-p:ℝ):ℂ)+p=(q:ℂ) by push_cast;ring]
    simp [LP.reflectC]
    ring
  · rw [reflected_chart_deriv,he,Complex.conj_re]
    have hh := congrArg (fun f : ℂ→ℂ=>deriv f ((q-p:ℝ):ℂ))
      (funext (fun z=>fwdMap_sub_const W p t z))
    rw [deriv_comp_add_const] at hh
    rw [hh,show ((q-p:ℝ):ℂ)+p=(q:ℂ) by push_cast;ring]

/-- The genuine positive corner of the reflected row is exactly
the reflected, rebased opposite corner of the original rectangle. -/
theorem actual_reflected_row_corner {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    {x y : ℝ} (hx : x∈Icc 0 S) (hy : y∈Icc 0 T) :
    let W₁' := fun u=>p-W₂ u
    let W₂' := fun u=>p-W₁ u
    let V₁' := fun u=>p-V₂ u
    intermediateCornerAt W₁' (sSelW W₁' W₂' (fun _ : Unit=>T) (fun _ : Unit=>S) x)
      (sSelA W₁' W₂' (fun _ : Unit=>T) (fun _ : Unit=>S) x) V₁' (frzChart W₂' x)
      (p-V₁ x) (p-W₁ x) y=
      ((intermediateCornerAt W₁
        (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
        (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
        V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x).swap p).reflect := by
  intro W₁' W₂' V₁'
  let W := fun u=>W₂ u-p
  let K := fun u=>W₁ u-p
  let V := fun u=>V₂ u-p
  let U := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  let a := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
  have hW : W₁'= -W := by funext u;simp [W₁',W];ring
  have hK : W₂'= -K := by funext u;simp [W₂',K];ring
  have hV : V₁'= -V := by funext u;simp [V₁',V];ring
  have hown : OwnData W (fwdHull K x) (frzChart K x) T a U := by
    simpa [W,K,U,a,h.zero₂] using (h.tOwn hx).1
  have hRefOwn := hown.reflect_actual
  rw [←LP.fwdHull_neg,←reflected_frzChart K hx.1,←hW,←hK] at hRefOwn
  have hChosen := ((h.reflected h0).sOwn hx).1
  have hwidth := intermediate_corner_width hChosen hRefOwn (by simpa using hy)
    V₁' (p-V₁ x) (p-W₁ x)
  rw [hwidth]
  obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := h.both_seed_clearances hV₁ hV₂
  have hclear (s : ℝ) (hs : s∈Icc 0 T) (v : ℝ) (hv : v∈uIcc (W s) (V s)) :
      Disjoint (ball (v:ℂ) r') ((fun z=>fwdMap W s z+W s) '' fwdHull K x) := by
    simpa [W,V,K,h.zero₂] using hcl' x hx s hs v (by simpa [W,V,h.zero₂] using hv)
  have hcorner := actual_corner_reflect (V:=V) (ζ:=V₁ x-p) (ζ₀:=W₁ x-p) hown hy hr' hclear
  rw [hW,hK,hV,reflected_frzChart K hx.1,show p-V₁ x= -(V₁ x-p) by ring,
    show p-W₁ x= -(W₁ x-p) by ring,hcorner]
  rw [show (intermediateCornerAt W U a V (frzChart K x) (V₁ x-p) (W₁ x-p) y)=
      _ by simpa [W,U,a,V,K,h.zero₂] using h.actual_seed_corner_swap hV₁ hV₂ hx hy]

/-- Reflection and exchange of the two actual finite-target
coordinates preserve the exact canonical prefix density on the
entire closed protected rectangle. -/
theorem canonical_density_reflected_row {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {x y : ℝ} (hx : x∈Icc 0 S) (hy : y∈Icc 0 T) :
    let W₁' := fun u=>p-W₂ u
    let W₂' := fun u=>p-W₁ u
    let V₁' := fun u=>p-V₂ u
    let V₂' := fun u=>p-V₁ u
    canonicalPrefixDensity k ρ p W₁' W₂' V₁' V₂' (originalTargetRead W₁' p) (originalTargetRead W₂' 0) y x=
      canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ (originalTargetRead W₁ p) (originalTargetRead W₂ 0) x y := by
  intro W₁' W₂' V₁' V₂'
  rcases hx.1.eq_or_lt with hzero|hxpos
  · rw [←hzero]
    simp only [(canonicalPrefixDensity_axes k ρ p W₁' W₂' V₁' V₂' _ _).2,
      (canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂ _ _).1]
  rcases hy.1.eq_or_lt with hzero|hypos
  · rw [←hzero]
    simp only [(canonicalPrefixDensity_axes k ρ p W₁' W₂' V₁' V₂' _ _).1,
      (canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂ _ _).2]
  have hp := h.pp.prot_pos.trans h.pp.prot_lt
  have h0H := disjoint_ball_of_enclosure_source h.pp.sep_pos
    (fun a ha z hz=>by rw [norm_sub_rev];exact h.pp.sep z hz a ha) h0
  have hpH := disjoint_ball_of_enclosure_source h.pp.sep_pos h.pp.sep h.pp.src
  obtain ⟨l₁,L₁,hl₁,-,hP₁⟩ := exists_original_factor_parameters h.pp.hull₁ h.pp.sep_pos
    (show 0<2*dd by positivity) hpH (h.pp.prot.mono_right subset_union_left) h.pp.prot_lt.ne' Tm
  obtain ⟨l₂,L₂,hl₂,-,hP₂⟩ := exists_original_factor_parameters h.pp.hull₂ h.pp.sep_pos
    (show 0<2*dd by positivity) h0H (h.pp.prot.mono_right subset_union_right) h.pp.prot_pos.ne' Tm
  obtain ⟨u₁,hu₁,hPar₁⟩ := hP₁ h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact h.pp.prot_pos,h.pp.prot_lt⟩)
  obtain ⟨u₂,hu₂,hPar₂⟩ := hP₂ h.cont₂ h.pos₂.le h.le₂
    (by rw [h.zero₂];exact h.pp.src) h.K₂ hV₂ (Or.inr ⟨h.pp.prot_pos,by rw [h.zero₂];exact h.pp.prot_lt⟩)
  have hPr₁ := hPar₁ x hx
  have hPr₂ := hPar₂ y hy
  rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu₁ hx] at hPr₁
  rw [←fwdMap_eq_of_isForwardSol h.cont₂ hu₂ hy] at hPr₂
  let r₁ := intermediateOneFactor k ρ |W₁ x-V₁ x| |W₁ x-originalTargetRead W₁ p x|
    |V₁ x-originalTargetRead W₁ p x| (deriv (fwdMap W₁ x) p).re
  let r₂ := intermediateOneFactor k ρ |W₂ y-V₂ y| |W₂ y-originalTargetRead W₂ 0 y|
    |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re
  have hpos₁ : 0<r₁ := by
    have hG := abs_pos.2 (sub_ne_zero.2 (hsep₁ x ⟨hxpos,hx.2⟩).ne)
    have hA := hl₁.trans_le hPr₁.1.1
    have hB := hl₁.trans_le hPr₁.2.1.1
    have hC := hl₁.trans_le hPr₁.2.2.1
    unfold r₁ intermediateOneFactor
    positivity
  have hpos₂ : 0<r₂ := by
    have hG := abs_pos.2 (sub_ne_zero.2 (hsep₂ y ⟨hypos,hy.2⟩).ne')
    have hA := hl₂.trans_le hPr₂.1.1
    have hB := hl₂.trans_le hPr₂.2.1.1
    have hC := hl₂.trans_le hPr₂.2.2.1
    unfold r₂ intermediateOneFactor
    positivity
  let d := intermediateCornerAt W₁ (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y)
    (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y) V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨m,M,hm,-,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
  obtain ⟨-,hBC,-,hAB,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ x hx y hy
  obtain ⟨hA1,hB1,hC1,hO1,-,-⟩ := hD h hV₁ hV₂ x hx y hy
  have hd : 0<cornerDensity k ρ p r₁ r₂ d :=
    corner_density_pos hk hk4 hρ hp hpos₁ hpos₂ (hAB (hsep₁ x ⟨hxpos,hx.2⟩))
      (by linarith) (hCO (hsep₂ y ⟨hypos,hy.2⟩))
      (hm.trans_le hA1.1) (hm.trans_le hB1.1) (hm.trans_le hC1.1) (hm.trans_le hO1.1)
  have hd' := actual_reflected_row_corner h h0 hV₁ hV₂ hx hy
  have hr₁ : intermediateOneFactor k ρ |W₁' y-V₁' y| |W₁' y-originalTargetRead W₁' p y|
      |V₁' y-originalTargetRead W₁' p y| (deriv (fwdMap W₁' y) p).re=r₂ := by
    have hR := reflected_target_read (W:=W₂) (p:=p) (q:=0) hy.1
    rw [sub_zero] at hR
    rcases hR with ⟨hQ,hJ⟩
    change intermediateOneFactor k ρ |p-W₂ y-(p-V₂ y)| |p-W₂ y-originalTargetRead W₁' p y|
      |p-V₂ y-originalTargetRead W₁' p y| (deriv (fwdMap W₁' y) p).re=r₂
    rw [hQ,hJ]
    simp only [show p-W₂ y-(p-V₂ y)= -(W₂ y-V₂ y) by ring,
      show p-W₂ y-(p-originalTargetRead W₂ 0 y)= -(W₂ y-originalTargetRead W₂ 0 y) by ring,
      show p-V₂ y-(p-originalTargetRead W₂ 0 y)= -(V₂ y-originalTargetRead W₂ 0 y) by ring,abs_neg,r₂]
  have hr₂ : intermediateOneFactor k ρ |W₂' x-V₂' x| |W₂' x-originalTargetRead W₂' 0 x|
      |V₂' x-originalTargetRead W₂' 0 x| (deriv (fwdMap W₂' x) 0).re=r₁ := by
    have hR := reflected_target_read (W:=W₁) (p:=p) (q:=p) hx.1
    rw [sub_self] at hR
    rcases hR with ⟨hQ,hJ⟩
    change intermediateOneFactor k ρ |p-W₁ x-(p-V₁ x)| |p-W₁ x-originalTargetRead W₂' 0 x|
      |p-V₁ x-originalTargetRead W₂' 0 x| (deriv (fwdMap W₂' x) 0).re=r₁
    rw [hQ,hJ]
    simp only [show p-W₁ x-(p-V₁ x)= -(W₁ x-V₁ x) by ring,
      show p-W₁ x-(p-originalTargetRead W₁ p x)= -(W₁ x-originalTargetRead W₁ p x) by ring,
      show p-V₁ x-(p-originalTargetRead W₁ p x)= -(V₁ x-originalTargetRead W₁ p x) by ring,abs_neg,r₁]
  have hread := canonicalPrefixDensity_eq_corner h ⟨hxpos,hx.2⟩ ⟨hypos,hy.2⟩
    (fun _ _=>rfl) (fun _ _=>rfl) hd
  have hread' := canonicalPrefixDensity_eq_corner (h.reflected h0) ⟨hypos,hy.2⟩ ⟨hxpos,hx.2⟩
    (fun _ _=>rfl) (fun _ _=>rfl) (by
      rw [hr₁,hr₂,hd',cornerDensity_reflect,cornerDensity_swap]
      exact hd)
  rw [hread,hread',hr₁,hr₂,hd',cornerDensity_reflect,cornerDensity_swap]

end IGBlueprint.Lib.N3_2
