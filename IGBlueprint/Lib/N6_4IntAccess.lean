import IGBlueprint.Lib.N6_4IntWindow
import IGBlueprint.Lib.N4_6MatchedAccess
import IGBlueprint.Lib.N29_3L

/-! Node 6.4, interior tips. At an interior stop the post-stop half-plane has
a small collar inside any open physical window around the tip. If the two
earlier traces agree on the window and the two post-stop coordinates are
related by a comparison chart tending to zero at the tip, both collars enter
one component of the window minus the past. That component carries one
normalized disk chart and reflected accesses with the same opening. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6ComponentLive IGBlueprint.Lib.N4_6MatchedAccess
open IGBlueprint.Lib.N4_6CommonReceiver IGBlueprint.Lib.N4_6ChartMeas
open QuantumZipper (Hbar fwdMapInv fwdHull)

/-- **Interior collar.** -/
theorem exists_int_collar {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVC : V ⊆ points C.inside)
    {p₀ : ℂ} (hp₀ : p₀ ∈ V)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (htip : pt (a.η t) = A.f (pt p₀)) :
    ∃ r > 0, ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) ∧
      postPhys C A a t 0 = p₀ ∧
      (∀ z ∈ ball (0 : ℂ) r ∩ Hbar, postPhys C A a t z ∈ V ∧
        pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
        A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) ∧
      MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) (localOff V A (a.segment t)) := by
  obtain ⟨hZc,-,hZH,hZ0⟩ := zipChart_geom hg hW h0 ht0 ht
  have h0cl : pt (0 : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  obtain ⟨ρ,hρ,hρV⟩ := Metric.isOpen_iff.1 hV p₀ hp₀
  have hK (w : ℂ) (hw : w ∈ points C.inside) : pt w ∈ closure (onSphere C.inside) :=
    subset_closure ⟨w,hw,rfl⟩
  have hne (w : ℂ) (hw : w ∈ points C.inside) : A.f (pt w) ≠ pole :=
    fun he => hA.2.2.2.2.1 ⟨pt w,hK w hw,he⟩
  have hgpt (w : ℂ) (hw : w ∈ points C.inside) : pt (localCoord A.f w) = A.f (pt w) :=
    N4_5.pt_value' (hne w hw)
  have hball : ball p₀ ρ ⊆ points C.inside := hρV.trans hVC
  have hgd : DifferentiableOn ℂ (localCoord A.f) (ball p₀ ρ) := hA.2.2.2.2.2.1.mono hball
  have hp₁ : p₀ + ((ρ/2 : ℝ) : ℂ) ∈ ball p₀ ρ := by
    rw [Metric.mem_ball,Complex.dist_eq,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ρ/2)]
    linarith
  have hnc : ∃ x ∈ ball p₀ ρ, ∃ y ∈ ball p₀ ρ, localCoord A.f x ≠ localCoord A.f y := by
    refine ⟨p₀,mem_ball_self hρ,p₀ + ((ρ/2 : ℝ) : ℂ),hp₁,fun he => ?_⟩
    have h1 : A.f (pt p₀) = A.f (pt (p₀ + ((ρ/2 : ℝ) : ℂ))) := by
      rw [← hgpt _ (hball (mem_ball_self hρ)),← hgpt _ (hball hp₁),he]
    have h2 := OnePoint.coe_injective (hA.2.2.1 (hK _ (hball (mem_ball_self hρ))) (hK _ (hball hp₁)) h1)
    have h3 := congrArg Complex.re h2
    simp only [Complex.add_re,Complex.ofReal_re] at h3
    linarith
  have hWo : IsOpen (localCoord A.f '' ball p₀ ρ) :=
    IGBlueprint.Lib.N29_3L.isOpen_image_ball hgd hnc le_rfl
  have hO : IsOpen ((fun w : ℂ => pt w) '' (localCoord A.f '' ball p₀ ρ)) :=
    OnePoint.isOpenMap_coe _ hWo
  have hZO : a.zipChart t (pt 0) ∈ (fun w : ℂ => pt w) '' (localCoord A.f '' ball p₀ ρ) := by
    rw [hZ0,htip,← hgpt p₀ (hball (mem_ball_self hρ))]
    exact ⟨localCoord A.f p₀,⟨p₀,mem_ball_self hρ,rfl⟩,rfl⟩
  have hpt : Tendsto (fun z : ℂ => pt z) (𝓝[Hbar] (0 : ℂ)) (𝓝[closure half] (pt 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => IGBlueprint.Lib.N1_1.pt_mem_cl hz⟩
  have hev : ∀ᶠ z in 𝓝[Hbar] (0 : ℂ),
      a.zipChart t (pt z) ∈ (fun w : ℂ => pt w) '' (localCoord A.f '' ball p₀ ρ) :=
    hpt.eventually ((hZc _ h0cl).tendsto.eventually (hO.mem_nhds hZO))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hpre (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) :
      ∃ w ∈ ball p₀ ρ, a.zipChart t (pt z) = A.f (pt w) := by
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hr' hz.1 hz.2
    exact ⟨w,hw,by rw [← he]; exact hgpt w (hball hw)⟩
  have hval (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) :
      ∃ w ∈ ball p₀ ρ, a.zipChart t (pt z) = A.f (pt w) ∧ postPhys C A a t z = w ∧
        InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)) = pt w := by
    obtain ⟨w,hw,he⟩ := hpre z hz
    have hinv : InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)) = pt w := by
      rw [he]
      exact inverse_left hA (hK w (hball hw))
    refine ⟨w,hw,he,?_,hinv⟩
    unfold postPhys
    rw [hinv]
    rfl
  have hZpt : ContinuousOn (fun z : ℂ => a.zipChart t (pt z)) (ball (0 : ℂ) r ∩ Hbar) :=
    hZc.comp OnePoint.continuous_coe.continuousOn fun z hz => IGBlueprint.Lib.N1_1.pt_mem_cl hz.2
  have hnb (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) : a.zipChart t (pt z) ∈ A.neighborhood C := by
    obtain ⟨w,hw,he⟩ := hpre z hz
    exact ⟨pt w,hK w (hball hw),he.symm⟩
  have hcontF : ContinuousOn
      (fun z : ℂ => InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)))
      (ball (0 : ℂ) r ∩ Hbar) :=
    (continuousOn_inverse hA).comp hZpt hnb
  have hcont : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) := by
    intro z hz
    obtain ⟨w,-,-,-,hinv⟩ := hval z hz
    have hnp : InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)) ≠ pole := by
      rw [hinv]
      exact OnePoint.coe_ne_infty w
    exact ContinuousAt.comp_continuousWithinAt (g := value)
      (f := fun z : ℂ => InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)))
      (N4_5.continuousAt_value hnp) (hcontF z hz)
  have hP0 : postPhys C A a t 0 = p₀ := by
    unfold postPhys
    rw [hZ0,htip,inverse_left hA (hK p₀ (hball (mem_ball_self hρ)))]
    rfl
  refine ⟨r,hr,hcont,hP0,fun z hz => ?_,?_⟩
  · obtain ⟨w,hw,he,hpw,-⟩ := hval z hz
    rw [hpw]
    exact ⟨hρV hw,hK w (hball hw),he.symm⟩
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) r ∩ Hbar :=
      ⟨hz.1,show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz.2)⟩
    obtain ⟨w,hw,he,hpw,-⟩ := hval z hz'
    rw [hpw]
    refine ⟨hρV hw,?_⟩
    change A.f (pt w) ∉ (a.segment t).trace
    rw [← he,show a.zipChart t (pt z) = pt (a.unzip t z) from hZH z hz.2,
      N4_6PrefixGeom.trace_segment_generated hg]
    rintro ⟨w',hw',he'⟩
    have hw'' : w' = a.unzip t z := OnePoint.coe_injective he'
    have hmem : a.unzip t z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t := by
      change fwdMapInv (a.W ∘ Real.toNNReal) t z ∈ QuantumZipper.H \ fwdHull (a.W ∘ Real.toNNReal) t
      rw [← QuantumZipper.RS.image_fwdMapInv_H (hW.comp continuous_real_toNNReal)
        (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg]
      exact ⟨z,hz.2,rfl⟩
    have hhull := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
    exact hmem.2 (hhull.symm ▸ ⟨hmem.1,Or.inl (subset_closure (hw'' ▸ hw'))⟩)

/-- **Interior shared component.** -/
theorem exists_int_shared_component {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {V : Set ℂ} (hV : IsOpen V)
    (hVC : V ⊆ points C.inside) {p₀ : ℂ} (hp₀ : p₀ ∈ V)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
    (ht : (t : ℝ≥0∞) < a.life) (hq : (q : ℝ≥0∞) < b.life)
    (hAt : pt (a.η t) = A.f (pt p₀)) (hBq : pt (b.η q) = B.f (pt p₀))
    (hpast : ∀ z ∈ V, A.f (pt z) ∈ (a.segment t).trace ↔ B.f (pt z) ∈ (b.segment q).trace)
    {χ : ℂ → ℂ} (hχ : Tendsto χ (𝓝[QuantumZipper.H] 0) (𝓝[QuantumZipper.H] 0))
    (hχe : ∀ᶠ z in 𝓝[QuantumZipper.H] 0, postPhys C A a t z = postPhys C B b q (χ z)) :
    localOff V A (a.segment t) = localOff V B (b.segment q) ∧
    ∃ j : ℚ × ℚ, ∃ r > 0, ∃ R > 0,
      WangWu.ratPt j.1 j.2 ∈ localOff V A (a.segment t) ∧
      MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H)
        (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2)) ∧
      MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ QuantumZipper.H)
        (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2)) ∧
      ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) ∧
      ContinuousOn (postPhys C B b q) (ball (0 : ℂ) R ∩ Hbar) ∧
      (∀ z ∈ ball (0 : ℂ) r ∩ Hbar, postPhys C A a t z ∈ V ∧
        pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
        A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) ∧
      (∀ z ∈ ball (0 : ℂ) R ∩ Hbar, postPhys C B b q z ∈ V ∧
        pt (postPhys C B b q z) ∈ closure (onSphere C.inside) ∧
        B.f (pt (postPhys C B b q z)) = b.zipChart q (pt z)) ∧
      MapsTo (localCoord A.f) (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2))
        (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) ∧
      MapsTo (localCoord B.f) (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2))
        (QuantumZipper.H \ fwdHull b.toDrive.realDriver q) := by
  have heU : localOff V A (a.segment t) = localOff V B (b.segment q) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,fun he => hz.2 ((hpast z hz.1).2 he)⟩
    · intro hz
      exact ⟨hz.1,fun he => hz.2 ((hpast z hz.1).1 he)⟩
  have hUo : IsOpen (localOff V A (a.segment t)) := localOff_open hA hV hVC _
  obtain ⟨r,hr,hAc,-,hAp,hAm⟩ := exists_int_collar hA hV hVC hp₀ ha hWa ha0 ht0 ht hAt
  obtain ⟨R,hR,hBc,-,hBp,hBm⟩ := exists_int_collar hB hV hVC hp₀ hb hWb hb0 hq0 hq hBq
  have hBm' : MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ QuantumZipper.H)
      (localOff V A (a.segment t)) := by rw [heU]; exact hBm
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
  have h1 : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have h2 : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), χ z ∈ ball (0 : ℂ) R ∩ QuantumZipper.H :=
    hχ (Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin)
  obtain ⟨z₁,⟨hz₁A,hz₁B⟩,hz₁e⟩ := ((h1.and h2).and hχe).exists
  have hw₁ : postPhys C A a t z₁ ∈ localOff V A (a.segment t) := hAm hz₁A
  have hHsub : QuantumZipper.H ⊆ Hbar := fun z hz => le_of_lt (show 0 < z.im from hz)
  have hAimg : postPhys C A a t '' (ball (0 : ℂ) r ∩ QuantumZipper.H) ⊆
      connectedComponentIn (localOff V A (a.segment t)) (postPhys C A a t z₁) := by
    have hpc : IsPreconnected (ball (0 : ℂ) r ∩ QuantumZipper.H) :=
      ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
    exact (hpc.image _ (hAc.mono (inter_subset_inter subset_rfl hHsub))).subset_connectedComponentIn
      ⟨z₁,hz₁A,rfl⟩ (image_subset_iff.2 hAm)
  have hBimg : postPhys C B b q '' (ball (0 : ℂ) R ∩ QuantumZipper.H) ⊆
      connectedComponentIn (localOff V A (a.segment t)) (postPhys C A a t z₁) := by
    have hpc : IsPreconnected (ball (0 : ℂ) R ∩ QuantumZipper.H) :=
      ((convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
    exact (hpc.image _ (hBc.mono (inter_subset_inter subset_rfl hHsub))).subset_connectedComponentIn
      ⟨χ z₁,hz₁B,hz₁e.symm⟩ (image_subset_iff.2 hBm')
  obtain ⟨j,hj⟩ := WangWu.denseRange_ratPt.exists_mem_open hUo.connectedComponentIn
    ⟨_,mem_connectedComponentIn hw₁⟩
  have hj' : WangWu.ratPt j.1 j.2 ∈
      connectedComponentIn (localOff V A (a.segment t)) (postPhys C A a t z₁) := hj
  have hLeq : connectedComponentIn (localOff V A (a.segment t)) (postPhys C A a t z₁) =
      connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2) :=
    connectedComponentIn_eq hj'
  have hALm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H)
      (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2)) := by
    intro z hz
    rw [← hLeq]
    exact hAimg ⟨z,hz,rfl⟩
  have hBLm : MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ QuantumZipper.H)
      (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2)) := by
    intro z hz
    rw [← hLeq]
    exact hBimg ⟨z,hz,rfl⟩
  have hLlive {c : Stage} {u : ℝ≥0} {D : BankView} (hD : D.good C v s)
      (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0 = 0) (hu0 : 0 < u)
      (hu : (u : ℝ≥0∞) < c.life) {ρ : ℝ} (hρ : 0 < ρ)
      (hDL : MapsTo (postPhys C D c u) (ball (0 : ℂ) ρ ∩ QuantumZipper.H)
        (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2)))
      (hDp : ∀ z ∈ ball (0 : ℂ) ρ ∩ Hbar, postPhys C D c u z ∈ V ∧
        pt (postPhys C D c u z) ∈ closure (onSphere C.inside) ∧
        D.f (pt (postPhys C D c u z)) = c.zipChart u (pt z))
      (hU' : localOff V A (a.segment t) = localOff V D (c.segment u)) :
      MapsTo (localCoord D.f) (connectedComponentIn (localOff V A (a.segment t)) (WangWu.ratPt j.1 j.2))
        (QuantumZipper.H \ fwdHull c.toDrive.realDriver u) := by
    let z := ((ρ/2 : ℝ) : ℂ)*I
    have hz : z ∈ ball (0 : ℂ) ρ ∩ QuantumZipper.H := by
      refine ⟨?_,?_⟩
      · rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      · change 0 < z.im
        simp [z,show 0 < ρ/2 by linarith]
    have hzL := hDL hz
    have hpz := (hDp z ⟨hz.1,show z ∈ Hbar from le_of_lt (show 0 < z.im from hz.2)⟩).2.2
    have hZ := zipChart_geom hc hcW hc0 hu0 hu
    have hval : localCoord D.f (postPhys C D c u z) = c.unzip u z := by
      change value (D.f (pt (postPhys C D c u z))) = _
      rw [hpz,hZ.2.2.1 z hz.2]
      rfl
    have hmem : localCoord D.f (postPhys C D c u z) ∈ QuantumZipper.H \ fwdHull c.toDrive.realDriver u := by
      rw [hval]
      change QuantumZipper.fwdMapInv (c.W ∘ Real.toNNReal) u z ∈
        QuantumZipper.H \ fwdHull (c.W ∘ Real.toNNReal) u
      rw [← QuantumZipper.RS.image_fwdMapInv_H (hcW.comp continuous_real_toNNReal)
        (show (c.W ∘ Real.toNNReal) 0 = 0 by simpa using hc0) u.coe_nonneg]
      exact ⟨z,hz.2,rfl⟩
    rw [hU'] at hzL ⊢
    exact component_maps_live hD hVC hc hu hzL hmem
  exact ⟨heU,j,r,hr,R,hR,connectedComponentIn_subset _ _ hj',hALm,hBLm,hAc,hBc,hAp,hBp,
    hLlive hA ha hWa ha0 ht0 ht hr hALm hAp rfl,hLlive hB hb hWb hb0 hq0 hq hR hBLm hBp heU⟩

/-- **Interior matched access.** One normalized interior disk chart and its
inverse serve both banks, with reflected accesses having the same opening. -/
theorem int_matched_access {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) (j : IntWindowIndex C)
    {p₀ : ℂ} (hp₀ : p₀ ∈ ratDisk j.1)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
    (ht : (t : ℝ≥0∞) < a.life) (hq : (q : ℝ≥0∞) < b.life)
    (hAt : pt (a.η t) = A.f (pt p₀)) (hBq : pt (b.η q) = B.f (pt p₀))
    (hpast : ∀ z ∈ ratDisk j.1, A.f (pt z) ∈ (a.segment t).trace ↔ B.f (pt z) ∈ (b.segment q).trace)
    {χ : ℂ → ℂ} (hχ : Tendsto χ (𝓝[QuantumZipper.H] 0) (𝓝[QuantumZipper.H] 0))
    (hχe : ∀ᶠ z in 𝓝[QuantumZipper.H] 0, postPhys C A a t z = postPhys C B b q (χ z))
    (D : ∀ i : IntDiskIndex C, IntDiskCharts C A i) (D' : ∀ i : IntDiskIndex C, IntDiskCharts C B i) :
    ∃ p : ℚ × ℚ,
      let i : IntDiskIndex C := (j,p)
      let U := connectedComponentIn (localOff (ratDisk j.1) A (a.segment t)) (WangWu.ratPt p.1 p.2)
      let ψ := (D i).Φ (a.segment t)
      let Ψ := (D i).Ψ (a.segment t)
      IsOpen U ∧ U ⊆ points C.inside ∧
      IsConformalBijection ψ U (ball 0 1) ∧ IsConformalBijection Ψ (ball 0 1) U ∧
      (∀ z ∈ U, Ψ (ψ z) = z) ∧
      ψ = (D' i).Φ (b.segment q) ∧ EqOn Ψ ((D' i).Ψ (b.segment q)) (ball 0 1) ∧
      MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) ∧
      MapsTo (localCoord B.f) U (QuantumZipper.H \ fwdHull b.toDrive.realDriver q) ∧
      ∃ A₀ : ReflectedAccess C A a t U ψ, ∃ B₀ : ReflectedAccess C B b q U ψ, A₀.G 0 = B₀.G 0 := by
  obtain ⟨he,p,r,hr,R,hR,hp,hAm,hBm,hAc,hBc,hAp,hBp,hAliveA,hAliveB⟩ :=
    exists_int_shared_component hA hB (ratDisk_open j.1) j.2.2 hp₀ ha hb hWa hWb ha0 hb0 ht0 hq0
      ht hq hAt hBq hpast hχ hχe
  let i : IntDiskIndex C := (j,p)
  let ψ := (D i).Φ (a.segment t)
  have hUo : IsOpen (connectedComponentIn (localOff (ratDisk j.1) A (a.segment t)) (WangWu.ratPt p.1 p.2)) :=
    (localOff_open hA (ratDisk_open j.1) j.2.2 _).connectedComponentIn
  have hUC : connectedComponentIn (localOff (ratDisk j.1) A (a.segment t)) (WangWu.ratPt p.1 p.2) ⊆
      points C.inside :=
    (connectedComponentIn_subset _ _).trans (inter_subset_left.trans j.2.2)
  obtain ⟨haS,haFin⟩ := prefix_rooted_finite ha hWa ha0 ht
  obtain ⟨hbS,hbFin⟩ := prefix_rooted_finite hb hWb hb0 hq
  have hp' : WangWu.ratPt p.1 p.2 ∈ localOff (ratDisk j.1) B (b.segment q) := he ▸ hp
  obtain ⟨hψ,hψ0,hψd,hψz,hΨ,hI⟩ := (D i).chart _ haS haFin hp
  obtain ⟨hψ',hψ'0,hψ'd,hψ'z,hΨ',hI'⟩ := (D' i).chart _ hbS hbFin hp'
  rw [← he] at hψ' hψ'z hΨ' hI'
  have hψeq : ψ = (D' i).Φ (b.segment q) := normalized_chart_eq hUo (mem_connectedComponentIn hp)
    hψ hψ' hψ0 hψ'0 hψd hψ'd hψz hψ'z
  have hI'' (z : ℂ)
      (hz : z ∈ connectedComponentIn (localOff (ratDisk j.1) A (a.segment t)) (WangWu.ratPt p.1 p.2)) :
      (D' i).Ψ (b.segment q) (ψ z) = z := by
    rw [hψeq]
    exact hI' z hz
  have hΨeq := inverse_chart_eq hψ hI hI''
  obtain ⟨A₀⟩ := exists_reflected_access hA ha hWa ha0 ht0 ht hUo hUC hAliveA hψ hr hAc hAm
    (fun z hz => (hAp z hz).2)
  obtain ⟨B₀⟩ := exists_reflected_access hB hb hWb hb0 hq0 hq hUo hUC hAliveB hψ hR hBc hBm
    (fun z hz => (hBp z hz).2)
  have hsame : A₀.G 0 = B₀.G 0 := by
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
    have hlimB := B₀.limit.comp hχ
    refine tendsto_nhds_unique A₀.limit (hlimB.congr' ?_)
    filter_upwards [hχe] with z hz
    simp only [Function.comp_apply]
    rw [hz]
  exact ⟨p,hUo,hUC,hψ,hΨ,hI,hψeq,hΨeq,hAliveA,hAliveB,A₀,B₀,hsame⟩

end IGBlueprint.Lib.N6_4
