import IGBlueprint.Lib.N62_4ChartCompose
import IGBlueprint.Lib.N26_2Base
import IGBlueprint.Lib.N62_4DiskUniform
import IGBlueprint.Lib.N62_4CompositeClear
import IGBlueprint.Lib.N62_4CompositeField
import IGBlueprint.Lib.N62_4CodeEmbed
import IGBlueprint.Lib.N62_4CommonCoordinate

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw N6_3Nest N4_1

def ChartCodeGood : Set (ℕ→ℝ) := {X | AbsGood X ∧ Univ X}

theorem chart_code_geometry {X : ℕ→ℝ} (hx : X∈ChartCodeGood) :
    primCode X 0=0 ∧ DifferentiableOn ℂ (primCode X) (ball 0 1) ∧
      InjOn (primCode X) (ball 0 1) ∧ DifferentiableOn ℂ (logCode X) (ball 0 1) ∧
      (∀ z∈ball (0:ℂ) 1,deriv (primCode X) z=exp (logCode X z)) ∧
      (∀ z∈ball (0:ℂ) 1,primCode X (conj z)=conj (primCode X z)) ∧
      (∀ z∈ball (0:ℂ) 1,logCode X (conj z)=conj (logCode X z)) :=
  ⟨primCode_zero X,differentiableOn_primCode hx.1,hx.2.injOn,differentiableOn_logCode hx.1,
    fun z hz=>(hasDerivAt_primCode hx.1 hz).deriv,fun z _=>primCode_conj X z,fun z _=>logCode_conj X z⟩

theorem chart_code_upper {X : ℕ→ℝ} (hx : X∈ChartCodeGood) :
    MapsTo (primCode X) (halfDisk 1) QuantumZipper.H := by
  have h := chart_code_geometry hx
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hA := logCode_conj X 0
  rw [map_zero] at hA
  have he : logCode X 0=((logCode X 0).re:ℂ) :=
    Complex.ext rfl (by simp [conj_eq_iff_im.mp hA.symm])
  have hpos : 0<deriv (primCode X) 0 := by
    rw [h.2.2.2.2.1 0 h0,he,←ofReal_exp]
    exact Complex.pos_iff.mpr ⟨by change 0<Real.exp (logCode X 0).re; exact Real.exp_pos _,by rfl⟩
  exact fun z hz=>symmetric_disk_upper h.2.1 h.2.2.1 hpos h.2.2.2.2.2.1 ⟨hz.2,hz.1⟩

/-- The exact simultaneous comparison at any two fixed good samples.
The local charts may be chosen after fixing the samples. One positive
room event supplies the common strict interior enclosure. -/
theorem actual_common_chart_launch {k : ℝ} {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    {c₁ c₂ : Curve} (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    {h₁ h₂ : HField}
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hW : openingWord w₁=openingWord w₂)
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₁,E i (X,h₁))=S i (X,c₁))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₂,E i (X,h₂))=S i (X,c₂))
    (hCode : ∀ i X (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {L₁ L₂ θ₁ θ₂ : ℂ→ℂ}
    (hL₁d : DifferentiableOn ℂ L₁ (ball 0 1)) (hL₂d : DifferentiableOn ℂ L₂ (ball 0 1))
    (hL₁i : InjOn L₁ (ball 0 1)) (hL₂i : InjOn L₂ (ball 0 1))
    (hL₁0 : L₁ 0=0) (hL₂0 : L₂ 0=0)
    (hL₁H : MapsTo L₁ (halfDisk 1) QuantumZipper.H)
    (hL₂H : MapsTo L₂ (halfDisk 1) QuantumZipper.H)
    (hθ₁d : DifferentiableOn ℂ θ₁ (ball 0 1))
    (hθ₂d : DifferentiableOn ℂ θ₂ (ball 0 1))
    (hθ₁e : ∀ z∈ball (0:ℂ) 1,exp (θ₁ z)=deriv L₁ z)
    (hθ₂e : ∀ z∈ball (0:ℂ) 1,exp (θ₂ z)=deriv L₂ z)
    (hθ₁r : ∀ n : ℕ,(iteratedDeriv n θ₁ 0).im=0)
    (hθ₂r : ∀ n : ℕ,(iteratedDeriv n θ₂ 0).im=0)
    (hclear₁ : ∀ s,∀ y∈w₁.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₁ u).re → y=0)
    (hclear₂ : ∀ s,∀ y∈w₂.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₂ u).re → y=0)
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
    (measurable_composeCode θ₁) (measurable_composeCode θ₂) (hAC θ₁ hθ₁d) (hAC θ₂ hθ₂d) hTest₁ hTest₂
  have hXg := hGood hX
  have hXu := hUniv hX
  obtain ⟨hRi,⟨ρ,hρ,hρmap⟩,hcover⟩ := hRoom X hX
  let Y₁ := composeCode θ₁ X
  let Y₂ := composeCode θ₂ X
  obtain ⟨hY₁,hA₁,hF₁⟩ := chart_compose_univ hL₁d hL₁i hL₁0 hθ₁d hθ₁e hθ₁r hXg hXu.2 hρ hρmap
  obtain ⟨hY₂,hA₂,hF₂⟩ := chart_compose_univ hL₂d hL₂i hL₂0 hθ₂d hθ₂e hθ₂r hXg hXu.2 hρ hρmap
  have hc0 : 0≤(c:ℝ) := by exact_mod_cast (ha.trans (hab.trans hbc)).le
  have hGeomX := chart_code_geometry hXu
  have hV₁ : (w₁,Y₁)∈diskCodeValid ChartCodeGood primCode i :=
    ⟨hY₁,composite_disk_clear hc0 hc hL₁d.continuousOn hGeomX.2.1.continuousOn hXg.mapsTo hGeomX.2.2.2.2.2.1 hF₁ hclear₁⟩
  have hV₂ : (w₂,Y₂)∈diskCodeValid ChartCodeGood primCode i :=
    ⟨hY₂,composite_disk_clear hc0 hc hL₂d.continuousOn hGeomX.2.1.continuousOn hXg.mapsTo hGeomX.2.2.2.2.2.1 hF₂ hclear₂⟩
  obtain ⟨h0₁,hd₁,hi₁,ha₁,he₁,hs₁,htheta₁⟩ := chart_code_geometry hY₁
  obtain ⟨h0₂,hd₂,hi₂,ha₂,he₂,hs₂,htheta₂⟩ := chart_code_geometry hY₂
  obtain ⟨A,hAw,hAv,hAm,hAf,hAa,hAl⟩ := disk_code_certificate hw₁ hV₁ k h0₁ hd₁ hi₁ ha₁ he₁ hs₁ htheta₁
  obtain ⟨B,hBw,hBv,hBm,hBf,hBa,hBl⟩ := disk_code_certificate hw₂ hV₂ k h0₂ hd₂ hi₂ ha₂ he₂ hs₂ htheta₂
  obtain ⟨hSA,hEA⟩ := hCode i Y₁ A hAv hAf hAa hAl
  obtain ⟨hSB,hEB⟩ := hCode i Y₂ B hBv hBf hBa hBl
  let V := hCap 1
  let W := (diskRadiiNest i).middle.inside
  have hW_eq : points W=halfDisk (b:ℝ) := (N26_2.isOpen_halfDisk _).interior_eq
  have hV_eq : points V=halfDisk 1 := (N26_2.isOpen_halfDisk _).interior_eq
  have hWV : points W⊆points V := by
    rw [hW_eq,hV_eq]
    exact fun z hz=>⟨hz.1,ball_subset_ball (show (b:ℝ)≤1 from (by exact_mod_cast hbc.le : (b:ℝ)≤c).trans hc.le) hz.2⟩
  have hVB : points V⊆ball (0:ℂ) 1 := by rw [hV_eq]; exact inter_subset_right
  have hWB := hWV.trans hVB
  have hRm : MapsTo (primCode X) (points W) (points V) := by
    intro z hz
    rw [hV_eq]
    exact ⟨chart_code_upper hXu (hV_eq ▸ hWV hz),hXg.mapsTo (hWB hz)⟩
  have hL₁m : MapsTo L₁ (points V) (points hWin) := fun z hz=>hL₁H (hV_eq ▸ hz)
  have hL₂m : MapsTo L₂ (points V) (points hWin) := fun z hz=>hL₂H (hV_eq ▸ hz)
  have hRarg : ContinuousOn (fun z=>(logCode X z).im) (points W) :=
    Complex.continuous_im.comp_continuousOn (hGeomX.2.2.2.1.continuousOn.mono hWB)
  have hFieldEq : A.localField (diskRadiiNest i) k h₁=B.localField (diskRadiiNest i) k h₂ := by
    unfold Launch.localField
    apply composite_field_read (V:=V) (R:=primCode X) (θ₁:=fun z=>(θ₁ z).im) (θ₂:=fun z=>(θ₂ z).im)
      (a:=fun z=>(logCode X z).im)
      (hL₁d.mono hVB) (hL₁i.mono hVB) hL₁m (hL₂d.mono hVB) (hL₂i.mono hVB) hL₂m
      (hGeomX.2.1.mono hWB) (hGeomX.2.2.1.mono hWB) hRm
      (Complex.continuous_im.comp_continuousOn (hθ₁d.continuousOn.mono hVB))
      (Complex.continuous_im.comp_continuousOn (hθ₂d.continuousOn.mono hVB)) hRarg hfield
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
  rw [hSA c₁ hc₁ ht₁,hEA,hW,hFieldEq] at hAgraph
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

end IGBlueprint.Lib.N62_4
