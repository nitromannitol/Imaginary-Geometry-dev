import IGBlueprint.Lib.N62_4ProbeEvent
import IGBlueprint.Lib.N62_4BufferedLaunch
import IGBlueprint.Lib.N62_4RoomExtendInitial
import IGBlueprint.Lib.N62_4InitialPiece
import IGBlueprint.Lib.N62_4CapacitySubprefix

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom
open QuantumZipper (H Hbar)

theorem initial_buffered_extension {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    {h₁ h₂ : HField} {O : Set ℂ}
    (hO : IsOpen O) (hOs : MapsTo conj O O)
    {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O) (hTi : InjOn T O)
    (hT0 : T 0=0) (hTp : 0<deriv T 0) (hTs : ∀ z∈O,T (conj z)=conj (T z))
    (hTH : MapsTo T (O∩H) H) (hTR : ∀ z∈O,(T z).im=0 ↔ z.im=0)
    {μ : ℂ→ℝ} (hμ : Lift O T μ) (hμ0 : μ 0=0)
    (hfield : let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V T μ (chi k) h₂)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hW : openingWord w₁=openingWord w₂)
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₁,E i (X,h₁))=S i (X,a.path))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₂,E i (X,h₂))=S i (X,b.path))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hA : a.path.trace⊆K₁) (hB : b.path.trace⊆K₂)
    (hFc : ContinuousOn F K₁) (hFi : InjOn F K₁)
    (hGc : ContinuousOn G' K₂) (hGi : InjOn G' K₂)
    (hPhysical : ∀ z∈O∩Hbar,pt z∈K₁ ∧ pt (T z)∈K₂ ∧ F (pt z)=G' (pt (T z)))
    {t u : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφs : SurjOn φ (Icc 0 t) (Icc 0 u))
    (hMatch : ∀ τ∈Icc 0 t,T (a.η τ)=b.η (φ τ))
    (hRet : a.η '' Icc 0 t⊆O)
    (hInterior : ∀ τ∈Ioc 0 t,0<(a.η τ).im) :
    let A := N17_2Chart.comp F a.path.rep hFc (fun z=>hA (N17_2Chart.rep_mem_trace a.path z))
    let B := N17_2Chart.comp G' b.path.rep hGc (fun z=>hB (N17_2Chart.rep_mem_trace b.path z))
    ∃ p∈Ioo (N4_3Rep.Phi A ⟨cl a t,cl_mem a t⟩:ℝ) 1,
    ∃ q∈Ioo (N4_3Rep.Phi B ⟨cl b u,cl_mem b u⟩:ℝ) 1,
      (a.path.map F).part 0 p=(b.path.map G').part 0 q := by
  have hA0 : a.path.start=pt 0 := by
    have hLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
    have hL := clock_raw_pos_alive ha haW ha0 hLife
    have hc0 : cl a 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change a.path.run 0=pt 0
    rw [←hc0,run_cl_eq ha hL,ha.1.1]
  have hB0 : b.path.start=pt 0 := by
    have hLife : 0<b.life := by rw [hbTop]; exact ENNReal.zero_lt_top
    have hL := clock_raw_pos_alive hb hbW hb0 hLife
    have hc0 : cl b 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change b.path.run 0=pt 0
    rw [←hc0,run_cl_eq hb hL,hb.1.1]
  have haFin : a.path.finish=pole := by rw [finish_eq_endpoint ha,Stage.endPoint,if_pos haTop]
  have hbFin : b.path.finish=pole := by rw [finish_eq_endpoint hb,Stage.endPoint,if_pos hbTop]
  have hAN : ¬a.path.trace.Subsingleton := by
    intro h
    exact OnePoint.coe_ne_infty (0:ℂ) (h (hA0 ▸ ⟨0,unitInterval.zero_mem,rfl⟩)
      (haFin ▸ ⟨1,unitInterval.one_mem,rfl⟩))
  have hBN : ¬b.path.trace.Subsingleton := by
    intro h
    exact OnePoint.coe_ne_infty (0:ℂ) (h (hB0 ▸ ⟨0,unitInterval.zero_mem,rfl⟩)
      (hbFin ▸ ⟨1,unitInterval.one_mem,rfl⟩))
  obtain ⟨K,hK,hKc,hKfull,hKs,hK0,hKt,hKr,hKO⟩ := initial_retained_piece
    (N2_5.continuous_eta_of_generated ha) (haS.1.mono (fun z _=>by rw [haTop]; exact ENNReal.coe_lt_top))
    ha.1.1 hInterior hO hOs hRet
  have hMark₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0 := fun y _ hy=>hKr y hy
  have hMark₂ : ∀ y∈w₂.marks,(y:ℂ)∈T '' K → y=0 := by
    rintro y hy ⟨z,hz,he⟩
    have hzr := (hTR z (hKO hz)).mp (by rw [he,ofReal_im])
    have hze : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzr])
    have hz0 : z.re=0 := hKr z.re (hze ▸ hz)
    rw [hze,hz0,ofReal_zero,hT0] at he
    exact_mod_cast he.symm
  have hGround (V : Set ℂ) (hV : IsOpen V) (hV0 : (0:ℂ)∈V) :
      ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[O∩H] (p:ℂ)) (𝓝 0) := by
    refine ⟨0,by simpa using hV0,?_⟩
    rw [ofReal_zero,←hμ0]
    exact ((hμ.1.continuousAt (hO.mem_nhds (hKO hK0))).tendsto).mono_left nhdsWithin_le_nhds
  have hRet₁ : (a.path.part 0 (cl a t)).trace⊆pt '' K := by
    rw [capacity_prefix_trace ha haW ha0 haTop haS]
    exact image_mono hKt
  have hRet₂ : (b.path.part 0 (cl b u)).trace⊆pt '' (T '' K) := by
    rw [capacity_prefix_trace hb hbW hb0 hbTop hbS]
    apply image_mono
    rintro z ⟨τ,hτ,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hφs hτ
    exact ⟨a.η v,hKt ⟨v,hv,rfl⟩,hMatch v hv⟩
  obtain ⟨i,A,B,hAv,hBv,hSeg,hAm,hBm,hP,hAvoid₁,hAvoid₂⟩ :=
    buffered_common_launch hK hKc hK0 hKfull hKs hO hKO hTd hTi hT0 hTp hTs hTH
      (⟨hμ.1.mono inter_subset_left,fun z hz=>hμ.2 z hz.1⟩) hw₁ hw₂ hMark₁ hMark₂ hGround hfield
      hA0 hB0 (N4_1.trace_path_subset ha) (N4_1.trace_path_subset hb)
      hW hTest₁ hTest₂ hCode
      ⟨(cl_mem a t).1,cl_lt_one ha haS (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))
        (by rw [haTop]; exact ENNReal.coe_lt_top)⟩
      ⟨(cl_mem b u).1,cl_lt_one hb hbS (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))
        (by rw [hbTop]; exact ENNReal.coe_lt_top)⟩ hRet₁ hRet₂
  have hAmap : MapsTo A.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₁ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he]
    exact (hPhysical v hv).1
  have hBmap : MapsTo B.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₂ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he']
    exact (hPhysical v hv).2.1
  have hEq : EqOn (F ∘ A.embed) (G' ∘ B.embed) (closure (onSphere (diskRadiiNest i).outer.inside)) := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    change F (A.embed z)=G' (B.embed z)
    rw [he,he']
    exact (hPhysical v hv).2.2
  exact extend_from_initial_launch (diskRadiiNest_valid i) hAv hBv hA0 hB0
    (N4_1.trace_path_subset ha) (N4_1.trace_path_subset hb)
    hSeg hK₁ hK₂ hFc hGc hA hB hFi hGi hAN hBN hAmap hBmap hEq
    ⟨(cl_mem a t).1,cl_lt_one ha haS (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))
      (by rw [haTop]; exact ENNReal.coe_lt_top)⟩
    ⟨(cl_mem b u).1,cl_lt_one hb hbS (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))
      (by rw [hbTop]; exact ENNReal.coe_lt_top)⟩ hAvoid₁ hAvoid₂ haFin hbFin

end IGBlueprint.Lib.N62_4
