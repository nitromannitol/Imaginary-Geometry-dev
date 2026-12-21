import IGBlueprint.Lib.N28_2UniformReceivingRoom
import IGBlueprint.Lib.N28_2MatchedReceivingData
import IGBlueprint.Lib.N28_2RetainedRecordPrefix
import IGBlueprint.Lib.N4_6TipClass

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N28_2
open IGBlueprint InteractingSLE N62_4 N62_4ChartLaw N4_6RegularBase
open N4_6LaunchGeometry N4_6PostForward N4_6TipClass N4_6ClockAlive N4_6PrefixGeom
open N4_6ReceiverIndex N4_6RationalWindow N4_6BankSample N2_8 StrongMarkov
open QuantumZipper (H Hbar)

/-- Once the two actual reference stages are on a chart-independent
carrier, the matched landing comparison extends beyond both retained
positive observations, even for a subsequently selected common chart. -/
theorem uniform_landing_pieces {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l))
    {a b a' b' : Stage} (ha : a.generated) (hb : b.generated) (ha' : a'.generated) (hb' : b'.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (ha'W : Continuous a'.W) (hb'W : Continuous b'.W) (ha'0 : a'.W 0=0) (hb'0 : b'.W 0=0)
    (hla : 0<a.life) (hlb : 0<b.life) (hSimpleA : SimpleStage a) (hSimpleB : SimpleStage b)
    {Ba Bb : ℝ≥0→ℝ}
    (hpa : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i=>a.toDrive.left A.w i) (fun j=>a.toDrive.right A.w j) Ba a.life)
    (hpb : IsIntegratedSLEPath k B.w.xL B.w.xR B.w.ρL B.w.ρR b.W
      (fun i=>b.toDrive.left B.w i) (fun j=>b.toDrive.right B.w j) Bb b.life)
    {x : ℝ} (hx : x∈Ioo C.l C.r)
    (j : WindowIndex C) (hxO : realPt x∈rationalNeighborhood j.1)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j.1=rationalWindow j.1)
    (hbase : ∀ y : ℝ,realPt y∈rationalNeighborhood j.1 → y∈Ioo C.l C.r)
    {t q : ℝ≥0} (ht : a.landingEnd A.w s v t) (hq : b.landingEnd B.w s v q)
    (hAt : pt (a.η t)=A.f (realPt x)) (hBq : pt (b.η q)=B.f (realPt x))
    (hla' : a'.life=a.life-t) (hlb' : b'.life=b.life-q)
    (hshiftA : ∀ u : ℝ≥0,(u:ℝ≥0∞)<a'.life → a'.W u=a.W (t+u)-a.W t)
    (hshiftB : ∀ u : ℝ≥0,(u:ℝ≥0∞)<b'.life → b'.W u=b.W (q+u)-b.W q)
    (hpast : ∀ z∈rationalNeighborhood j.1 ∩ closure (onSphere C.inside),
      A.f z∈(a.segment t).trace ↔ B.f z∈(b.segment q).trace)
    {d e : ℝ} (hd : cl a t<d) (hd1 : d<1) (he : cl b q<e) (he1 : e<1)
    (hobsA : ∀ τ∈Icc (cl a t) d,a.path.run τ∈A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ)∈rationalNeighborhood j.1)
    (hobsB : ∀ τ∈Icc (cl b q) e,b.path.run τ∈B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ)∈rationalNeighborhood j.1)
    {h h' : HField} (hField : A.read C k h=B.read C k h')
    (hWA : (a.reword A.w t).ready) (hWB : (b.reword B.w q).ready)
    {G : ∀ i : DiskRadii,Word×Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ)×Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ)×HField→Fld (diskRadiiNest i).middle.inside}
    (hTestA : ∀ᵐ X∂gauss,∀ i,(a.reword A.w t,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord (a.reword A.w t),E i (X,a.active k h t))=S i (X,a'.path))
    (hTestB : ∀ᵐ X∂gauss,∀ i,(b.reword B.w q,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord (b.reword B.w q),E i (X,b.active k h' q))=S i (X,b'.path))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,a'.path)=L.segment (diskRadiiNest i) c) ∧
      ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h) :
    ∃ d'∈Icc d 1,∃ e'∈Icc e 1,
      a.path.run '' Icc (cl a t) d'⊆A.neighborhood C ∧
      b.path.run '' Icc (cl b q) e'⊆B.neighborhood C ∧
      A.piece C a.path (cl a t) d'=B.piece C b.path (cl b q) e' := by
  obtain ⟨P,θ,l,r,n,T,Q,Z,Z',hl,hr,hPd,hPi,hPm,hθ,hLA,hLB,hreg,hA0',hB0',
    hturnA,hturnB,hT0,hT,hTd,hQ0,hQ,hQe,hZ0,hZ'0,hK,hKH,hKbase,hZ,hZ'⟩ :=
    matched_receiving_data hC hA hB hangle ha hb ha' hb' haW hbW ha0 hb0 ha'W hb'W ha'0 hb'0 hla hlb
      hSimpleA hSimpleB hpa hpb hx j hxO hVeq hbase ht hq hAt hBq hla' hlb' hshiftA hshiftB hpast
      hd hd1 he he1 hobsA hobsB
  obtain ⟨ht0,htL,_⟩ := N4_6LandingStop.exists_landing_stop_index ha ht
  obtain ⟨hq0,hqL,_⟩ := N4_6LandingStop.exists_landing_stop_index hb hq
  obtain ⟨hclT,hTr,hRunT⟩ := retained_record_prefix ha ha' haW ha'W ha0 ha'0 hSimpleA ht0 hla' hshiftA hT
  obtain ⟨hclQ,hQr,hRunQ⟩ := retained_record_prefix hb hb' hbW hb'W hb0 hb'0 hSimpleB hq0 hlb' hshiftB hQ
  let K := Z '' Icc 0 T ∪ Z' '' Icc 0 Q
  have hK0 : (0:ℂ)∈K := Or.inl ⟨0,⟨le_rfl,bot_le⟩,hZ0⟩
  have hretA : (a'.path.part 0 (cl a' T)).trace⊆pt '' ((closedValue (postForward A a t∘P)) '' K) := by
    rw [hTr]
    rintro _ ⟨y,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨closedValue (postForward A a t∘P) (Z u),⟨Z u,Or.inl (mem_image_of_mem Z hu),rfl⟩,congrArg pt (hZ u hu)⟩
  have hretB : (b'.path.part 0 (cl b' Q)).trace⊆pt '' ((closedValue (postForward B b q∘P)) '' K) := by
    rw [hQr]
    rintro _ ⟨y,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨closedValue (postForward B b q∘P) (Z' u),⟨Z' u,Or.inr (mem_image_of_mem Z' hu),rfl⟩,congrArg pt (hZ' u hu)⟩
  have hOpen : openingWord (a.reword A.w t)=openingWord (b.reword B.w q) := by
    obtain ⟨ha₁,ha₂⟩ := cum_of_landingEnd hA.1.1 ha hpa ht
    obtain ⟨hb₁,hb₂⟩ := cum_of_landingEnd hB.1.1 hb hpb hq
    unfold openingWord
    cases s
    · change (a.reword A.w t).cum .right 0=0 at ha₂
      change (b.reword B.w q).cum .right 0=0 at hb₂
      rw [ha₁,ha₂,hb₁,hb₂]
    · change (a.reword A.w t).cum .left 0=0 at ha₂
      change (b.reword B.w q).cum .left 0=0 at hb₂
      rw [ha₁,ha₂,hb₁,hb₂]
  have hcH : a'.path.trace⊆closure half := by
    rw [path_eq_raw (PathMeasurable.good_of_generated ha')]
    exact N3_2.trace_raw ha'
  have hdH : b'.path.trace⊆closure half := by
    rw [path_eq_raw (PathMeasurable.good_of_generated hb')]
    exact N3_2.trace_raw hb'
  obtain ⟨i,L,M,J,hL,hM,hGraph,hJc,hJm,hEqA,hEqB,havoidA,havoidB⟩ :=
    uniform_receiving_room hA hB ha hb haW hbW ha0 hb0 ht0 hq0 htL hqL hField
      hl hr hPd hPi hPm hθ hLA hLB hreg hA0' hB0'
      (by simpa only [fullTurn] using hturnA 0 ⟨hl,hr⟩)
      (by simpa only [fullTurn] using hturnB 0 ⟨hl,hr⟩)
      hK hK0 hKH hKbase (N4_3Start.path_start ha') (N4_3Start.path_start hb')
      hcH hdH hclT hclQ hretA hretB hWA hWB hOpen hTestA hTestB hCode
  have hsafeA (z : ℝ≥0) (hz : z∈Icc 0 T) : pt (a'.η z)∉L.embed '' (diskRadiiNest i).inner.edge.trace := by
    rw [←(hRunT z hz).2]
    exact havoidA _ (hRunT z hz).1
  have hsafeB (z : ℝ≥0) (hz : z∈Icc 0 Q) : pt (b'.η z)∉M.embed '' (diskRadiiNest i).inner.edge.trace := by
    rw [←(hRunQ z hz).2]
    exact havoidB _ (hRunQ z hz).1
  have hi : (diskRadiiNest i).valid := diskNest_valid (by exact_mod_cast i.2.1)
    (by exact_mod_cast i.2.2.1) (by exact_mod_cast i.2.2.2.1)
  have h := common_observed_prefix hA hB hi hL hM ha hb ha' hb' haW hbW ha'W hb'W ha0 hb0 ha'0 hb'0
    hSimpleA hSimpleB ht0 hq0 htL hqL hla' hlb' hshiftA hshiftB hT0 hQ0 hT hQ
    hJc hJm hEqA hEqB hsafeA hsafeB hGraph
  rwa [hTd,hQe] at h

end IGBlueprint.Lib.N28_2
