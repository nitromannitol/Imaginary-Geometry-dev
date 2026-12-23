import IGBlueprint.Lib.N63_6FinLau

/-!
# Node 63.6: two charts of a marked window

`mark_launch`: any two samples of the full carrier have the same launched segments in common code coordinates, for any two symmetric
charts in which the fields and the heights agree. The proof follows `N62_4.actual_common_chart_launch`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open N62_4 N62_4ChartLaw N6_3Nest N4_1

theorem mark_launch {k : ℝ} (hk : 0 < k) {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready) (hn₁ : cn k w₁ = w₁) (hn₂ : cn k w₂ = w₂)
    {c₁ c₂ : Curve} (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    {h₁ h₂ : HField}
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈cnSet k →
      G i (cw k i (w₁,X),E i (X,h₁))=S i (X,c₁))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈cnSet k →
      G i (cw k i (w₂,X),E i (X,h₂))=S i (X,c₂))
    (hCode : ∀ i X (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {L₁ L₂ θ₁ θ₂ : ℂ→ℂ} (S₁ : Sym L₁ θ₁) (S₂ : Sym L₂ θ₂)
    (hheight : ∃ T : Set ℝ, T.Finite ∧ ∀ u ∈ Ioo (-1:ℝ) 1, u ∉ T → w₁.heights k (L₁ u).re = w₂.heights k (L₂ u).re)
    (hfield : coordField (hCap 1) L₁ (fun z=>(θ₁ z).im) (chi k) h₁ =
      coordField (hCap 1) L₂ (fun z=>(θ₂ z).im) (chi k) h₂)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    ∃ i : DiskRadii, ∃ X : ℕ→ℝ, ∃ A B : Launch,
      A.valid (diskRadiiNest i) ∧ B.valid (diskRadiiNest i) ∧
      A.segment (diskRadiiNest i) c₁=B.segment (diskRadiiNest i) c₂ ∧
      EqOn A.embed (fun z=>pt (L₁ (primCode X (value z)))) (closure (onSphere (diskRadiiNest i).outer.inside)) ∧
      EqOn B.embed (fun z=>pt (L₂ (primCode X (value z)))) (closure (onSphere (diskRadiiNest i).outer.inside)) ∧
      closedBall (0:ℂ) r⊆primCode X '' ball 0 (i.1.1:ℝ) ∧ Good X ∧ X∈ChartCodeGood := by
  obtain ⟨a,b,c,ha,hab,hbc,hc,E₀,hEm,hE0,hGood,hUniv,hRoom⟩ := exists_room hr0 hr1
  let i : DiskRadii := ⟨(a,b,c),ha,hab,hbc,by exact_mod_cast hc⟩
  have hAC (θ : ℂ→ℂ) (hd : DifferentiableOn ℂ θ (ball 0 1)) :
      (gauss.restrict E₀).map (composeCode θ) ≪ gauss :=
    (Measure.map_mono (Measure.restrict_mono_set _ hGood) (measurable_composeCode θ)).absolutelyContinuous.trans (compose_ac hd)
  obtain ⟨X,hX,hTestA,hTestB⟩ := exists_common_coordinate hEm hE0
    (measurable_composeCode θ₁) (measurable_composeCode θ₂) (hAC θ₁ S₁.thol) (hAC θ₂ S₂.thol) hTest₁ hTest₂
  have hXg := hGood hX
  have hXu := hUniv hX
  obtain ⟨hRi,⟨ρ,hρ,hρmap⟩,hcover⟩ := hRoom X hX
  let Y₁ := composeCode θ₁ X
  let Y₂ := composeCode θ₂ X
  obtain ⟨hY₁,hA₁,hF₁⟩ := chart_compose_univ S₁.hol S₁.inj S₁.zero S₁.thol S₁.texp S₁.treal hXg hXu.2 hρ hρmap
  obtain ⟨hY₂,hA₂,hF₂⟩ := chart_compose_univ S₂.hol S₂.inj S₂.zero S₂.thol S₂.texp S₂.treal hXg hXu.2 hρ hρmap
  have hc0 : 0≤(c:ℝ) := by exact_mod_cast (ha.trans (hab.trans hbc)).le
  have hGeomX := chart_code_geometry hXu
  have hV₁ : (w₁,Y₁)∈cnSet k := ⟨hn₁,hY₁⟩
  have hV₂ : (w₂,Y₂)∈cnSet k := ⟨hn₂,hY₂⟩
  have hw₁₂ : cw k i (w₁,Y₁)=cw k i (w₂,Y₂) := by
    obtain ⟨T,hT,hTe⟩ := hheight
    have W₁ := (code_sym hY₁).wl (radii_pos i) (radii_lt i).le
    have W₂ := (code_sym hY₂).wl (radii_pos i) (radii_lt i).le
    have W := (code_sym hXu).wl (radii_pos i) (radii_lt i).le
    refine W₁.eq W₂ (W.pre hT) fun y hy hyT => ?_
    have hyB : (y:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
      exact (abs_lt.2 hy).trans (radii_lt i)
    have hyR : ((primCode X y).re:ℂ)=primCode X y := ((code_sym hXu).real (abs_lt.1 (by
      rwa [mem_ball_zero_iff,norm_real,Real.norm_eq_abs] at hyB))).symm
    have hyI : (primCode X y).re∈Ioo (-1:ℝ) 1 := by
      have h1 := hXg.mapsTo hyB
      rw [←hyR,mem_ball_zero_iff,norm_real,Real.norm_eq_abs] at h1
      exact abs_lt.1 h1
    have h2 := hTe _ hyI (fun h => hyT ⟨hy,h⟩)
    rw [hyR] at h2
    show w₁.heights k (primCode Y₁ y).re=w₂.heights k (primCode Y₂ y).re
    rw [hF₁ hyB,hF₂ hyB]
    exact h2
  obtain ⟨h0₁,hd₁,hi₁,ha₁,he₁,hs₁,htheta₁⟩ := chart_code_geometry hY₁
  obtain ⟨h0₂,hd₂,hi₂,ha₂,he₂,hs₂,htheta₂⟩ := chart_code_geometry hY₂
  obtain ⟨A,hAw,hAv,-,hAm,hAf,hAa,hAl⟩ := code_launch hk i hw₁ hV₁
  obtain ⟨B,hBw,hBv,-,hBm,hBf,hBa,hBl⟩ := code_launch hk i hw₂ hV₂
  obtain ⟨hSA,hEA⟩ := hCode i Y₁ A hAv hAf hAa hAl
  obtain ⟨hSB,hEB⟩ := hCode i Y₂ B hBv hBf hBa hBl
  let V := hCap 1
  let W := (diskRadiiNest i).middle.inside
  have hW_eq : points W=halfDisk (b:ℝ) := N6_3Arg.points_hCap _
  have hV_eq : points V=halfDisk 1 := N6_3Arg.points_hCap _
  have hWV : points W⊆points V := by
    rw [hW_eq,hV_eq]
    exact fun z hz=>⟨hz.1,ball_subset_ball (show (b:ℝ)≤1 from (by exact_mod_cast hbc.le : (b:ℝ)≤c).trans hc.le) hz.2⟩
  have hVB : points V⊆ball (0:ℂ) 1 := by rw [hV_eq]; exact inter_subset_right
  have hWB := hWV.trans hVB
  have hRm : MapsTo (primCode X) (points W) (points V) := by
    intro z hz
    rw [hV_eq]
    exact ⟨chart_code_upper hXu (hV_eq ▸ hWV hz),hXg.mapsTo (hWB hz)⟩
  have hL₁m : MapsTo L₁ (points V) (points hWin) := fun z hz=>S₁.maps (hV_eq ▸ hz)
  have hL₂m : MapsTo L₂ (points V) (points hWin) := fun z hz=>S₂.maps (hV_eq ▸ hz)
  have hRarg : ContinuousOn (fun z=>(logCode X z).im) (points W) :=
    Complex.continuous_im.comp_continuousOn (hGeomX.2.2.2.1.continuousOn.mono hWB)
  have hFieldEq : A.localField (diskRadiiNest i) k h₁=B.localField (diskRadiiNest i) k h₂ := by
    unfold Launch.localField
    apply composite_field_read (V:=V) (R:=primCode X) (θ₁:=fun z=>(θ₁ z).im) (θ₂:=fun z=>(θ₂ z).im)
      (a:=fun z=>(logCode X z).im)
      (S₁.hol.mono hVB) (S₁.inj.mono hVB) hL₁m (S₂.hol.mono hVB) (S₂.inj.mono hVB) hL₂m
      (hGeomX.2.1.mono hWB) (hGeomX.2.2.1.mono hWB) hRm
      (Complex.continuous_im.comp_continuousOn (S₁.thol.continuousOn.mono hVB))
      (Complex.continuous_im.comp_continuousOn (S₂.thol.continuousOn.mono hVB)) hRarg hfield
    · exact hAf.symm.trans (hF₁.mono hWB)
    · exact hBf.symm.trans (hF₂.mono hWB)
    · intro z hz
      change A.arg z=(θ₁ (primCode X z)).im+(logCode X z).im
      rw [←hAa hz]
      change (logCode (composeCode θ₁ X) z).im = _
      rw [hA₁ (hWB hz),Complex.add_im]
      ring
    · intro z hz
      change B.arg z=(θ₂ (primCode X z)).im+(logCode X z).im
      rw [←hBa hz]
      change (logCode (composeCode θ₂ X) z).im = _
      rw [hA₂ (hWB hz),Complex.add_im]
      ring
  have hAgraph := hTestA i hV₁
  have hBgraph := hTestB i hV₂
  rw [hSA c₁ hc₁ ht₁,hEA,hw₁₂,hFieldEq] at hAgraph
  rw [hSB c₂ hc₂ ht₂,hEB] at hBgraph
  have hAE := disk_code_embed_eq hd₁.continuousOn hAl
  have hBE := disk_code_embed_eq hd₂.continuousOn hBl
  have hval : MapsTo value (closure (onSphere (diskRadiiNest i).outer.inside)) (ball (0:ℂ) 1) := by
    change MapsTo value (closure (onSphere (hCap (c:ℝ)))) _
    rw [onSphere_hCap,closure_semi (by exact_mod_cast ha.trans (hab.trans hbc))]
    rintro z ⟨u,hu,rfl⟩
    rw [N4_1.value_pt,mem_ball_zero_iff]
    exact hu.2.trans_lt hc
  exact ⟨i,X,A,B,hAv,hBv,hAgraph.symm.trans hBgraph,
    fun z hz=>(hAE hz).trans (congrArg pt (hF₁ (hval hz))),
    fun z hz=>(hBE hz).trans (congrArg pt (hF₂ (hval hz))),hcover,hXg,hXu⟩

end IGBlueprint.Lib.N63_6Fin
