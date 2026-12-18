import IGBlueprint.Lib.N4_6ReceiverSample
import IGBlueprint.Lib.N4_6LaunchMatch
import IGBlueprint.Lib.N4_6ObservedPrefix
import IGBlueprint.Lib.N4_6PhysicalClosed
import IGBlueprint.Lib.N4_6RegularBase
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6TipClass

/-! An actual receiving launch with a sufficiently large compact nest
gives exactly the first-edge physical continuation via the reference
graph applied to the common physical field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ReceivingPiece

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6LaunchMatch
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6PhysicalClosed
open IGBlueprint.Lib.N4_6RegularBase IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6LaunchLift IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint.Lib.N4_6ObservedPrefix IGBlueprint.Lib.N4_6TipClass
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N2_8
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.StrongMarkov
open QuantumZipper (fwdHull)

/-- Every listed force site is a mark. -/
theorem site_mem_marks {w : Word} {s : Side} {x : ℝ} (hx : x ∈ w.sites s) : x ∈ w.marks := by
  obtain ⟨b,hb⟩ := hx
  cases s
  · obtain ⟨i,hi⟩ := List.mem_iff_get.1 hb
    exact Or.inr (Or.inl ⟨i,congrArg Prod.fst hi⟩)
  · obtain ⟨i,hi⟩ := List.mem_iff_get.1 hb
    exact Or.inr (Or.inr ⟨i,congrArg Prod.fst hi⟩)

/-- A compact normalized observed arc strictly inside a receiving edge
yields a physical original-clock prefix strictly past its prescribed
positive observation time. -/
theorem receiving_piece {C : Cap} (hC : C.valid) {A : BankView} {k v : ℝ} {s : Side}
    (hv : -2 < v) (hA : A.good C v s)
    {D : ∀ i : DiskIndex C, DiskCharts C A i}
    {R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1)}
    {G : ReferenceGraphs}
    {a b : Stage} {h : HField} {t : ℝ≥0} {K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w}
    (ha : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0) (hsa : SimpleStage a)
    {B : ℝ≥0 → ℝ} (hp : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life)
    (ht0 : 0 < t) (he : a.landingEnd A.w s v t)
    (hSample : LandingSample R G k v s a h t K b)
    (i : ReceiverIndex C) {P : ℂ → ℂ} {θ : ℂ → ℝ}
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hPi : InjOn P QuantumZipper.H)
    (hPm : MapsTo P QuantumZipper.H (points C.inside)) (hθ : Lift QuantumZipper.H P θ)
    (hLive : MapsTo (localCoord A.f ∘ P) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {l r : ℝ} (hbase : (nest i.2.1).outer.flat ⊆ Ioo l r)
    (hPext : ∀ x ∈ Ioo l r, PhysicalAt P x)
    (hEext : ∀ x ∈ Ioo l r, RegularAt (postForward A a t ∘ P) x)
    (hE0 : Tendsto (postForward A a t ∘ P) (𝓝[QuantumZipper.H] 0) (𝓝 0))
    (hmarks : ∀ x ∈ Ioo l r, realValue (postForward A a t ∘ P) x ∈ (a.reword A.w t).marks →
      realValue (postForward A a t ∘ P) x = 0)
    (hcodeF : EqOn ((R i.1).F K) (postForward A a t ∘ P) QuantumZipper.H)
    (hcodeArg : EqOn ((R i.1).arg K) (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))) QuantumZipper.H)
    (hturn : ∀ x ∈ Ioo l r, Tendsto (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z)))
      (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((i.2.2 : ℝ)*(2*Real.pi))))
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < b.life)
    {ζ : ℝ≥0 → ℂ}
    (hζ : ∀ u ∈ Icc 0 T, pt (ζ u) ∈ closure (onSphere (nest i.2.1).inner.inside) ∧
      pt (ζ u) ∉ (nest i.2.1).inner.edge.trace)
    (hζval : ∀ u ∈ Icc 0 T, closedValue (postForward A a t ∘ P) (ζ u) = b.η u) :
    ∃ e ∈ Icc (cl a (t+T)) 1, a.path.run '' Icc (cl a t) e ⊆ A.neighborhood C ∧
      (G i.2 (coordField (nest i.2.1).middle.inside P θ (chi k) (A.read C k h))).map
        (atInfinity (closedValue P)) = A.piece C a.path (cl a t) e := by
  obtain ⟨hpre,hchar,hb,hWb,hb0,hbl,hshift,-,hTest⟩ := hSample
  let N := nest i.2.1
  have hN := nest_valid i.2.1
  let E := postForward A a t ∘ P
  let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))
  let L : Launch := ⟨a.reword A.w t,atInfinity (closedValue E),α⟩
  have hW := continued_lift hA hWa ha0 QuantumZipper.isOpen_H hPd hθ hPm hLive
  have hW0 := ready_reword_of_path hp he.1
  let U := P '' QuantumZipper.H
  have hUC : U ⊆ points C.inside := image_subset_iff.2 hPm
  have hUlive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hLive hz
  obtain ⟨hFd,hFi,hFm⟩ := postForward_conformal hA hWa ha0 hUC hUlive
  have hPU : MapsTo P QuantumZipper.H U := mapsTo_image _ _
  have hEd : DifferentiableOn ℂ E QuantumZipper.H := hFd.comp hPd hPU
  have hEi : InjOn E QuantumZipper.H := hFi.comp hPi hPU
  have hEm : MapsTo E QuantumZipper.H QuantumZipper.H := hFm.comp hPU
  obtain ⟨hL,hLE,hwall,hlim⟩ := reflected_launch_valid hN hEd hEi hEm hW hbase hEext hE0 hW0
  have hsubmid : points N.middle.inside ⊆ QuantumZipper.H := inside_le_hWin hN.2.1
  have hword := cum_of_landingEnd hA.1.1 ha hp he
  have hcum (s' : Side) : (Word.one s 0 v).cum s' 0 = L.word.cum s' 0 := by
    cases s <;> cases s' <;> first | exact (cum_one_self _ _).trans hword.1.symm | exact (cum_one_opp _ _).trans hword.2.symm
  have hmarks' (s' : Side) (z : ℝ) (hz : z ∈ L.word.sites s')
      (hzw : z ∈ Icc (L.wall N.outer.l) (L.wall N.outer.r)) : z = 0 := by
    have hleft : N.outer.l ∈ N.outer.flat := ⟨le_rfl,(hN.2.2.1.1.trans hN.2.2.1.2.1).le⟩
    have hright : N.outer.r ∈ N.outer.flat := ⟨hleft.2,le_rfl⟩
    rw [hwall _ hleft,hwall _ hright] at hzw
    obtain ⟨hc,-⟩ := forward_real_mono hEext
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc hleft.2 (hc.mono hbase) hzw
    rw [← hxz]
    exact hmarks x (hbase hx) (hxz.symm ▸ site_mem_marks hz)
  have hmatch := matches_turn_of_interval hN k (ready_one s hv).1 (unobstructed_one N s v) hL hmarks' hcum i.2.2
    (fun x hx => (hturn x (hbase (Ioo_subset_Icc_self hx))).mono_left (nhdsWithin_mono _ (inside_le_hWin hN.2.2.1)))
  have hFieldEq : L.localField N k (a.active k h t) =
      coordField N.middle.inside P θ (chi k) (A.read C k h) := by
    apply receiving_read hA hN hL hWa ha0 (hPd.mono hsubmid) (hPi.mono hsubmid)
      (hPm.mono hsubmid subset_rfl) (hθ.1.mono hsubmid)
    · intro z hz
      change a.unzip t (localCoord L.embed z) = localCoord A.f (P z)
      rw [hLE (hsubmid hz)]
      exact unzip_postForward hWa ha0 (hLive (hsubmid hz))
    · intro z hz
      change α z = _
      rw [hLE (hsubmid hz)]
      rfl
  have hgraph := hTest i L rfl hL hmatch
    ((hcodeF.trans hLE.symm).mono hsubmid) (hcodeArg.mono hsubmid) (fun z hz => by
      refine ⟨(hlim z hz).1,(hlim z hz).2.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact congrArg pt (hcodeF hu).symm)
  rw [hFieldEq] at hgraph
  obtain ⟨hPc,hPmap⟩ := physical_cap_map hN hPd.continuousOn hPm hbase hPext
  have hZ := zipChart_geom ha hWa ha0 ht0 he.1
  have hzip := zip_launch_closed hA hN hL hWa ha0 hPc hPmap hPm hLive hLE hZ.1 hZ.2.2.1
  have hav (u : ℝ≥0) (hu : u ∈ Icc 0 T) : pt (b.η u) ∉ L.embed '' N.inner.edge.trace := by
    rintro ⟨z,hz,hze⟩
    have hzK : z ∈ closure (onSphere N.inner.inside) := by
      apply frontier_subset_closure
      rw [hN.1.2.2.2.2.2.2.1]
      exact Or.inl hz
    have hzK' := closure_inner_subset hN hzK
    have hζK := closure_inner_subset hN (hζ u hu).1
    have hEq : L.embed (pt (ζ u)) = pt (b.η u) := by change pt (closedValue E (ζ u)) = _; rw [hζval u hu]
    exact (hζ u hu).2 (hL.2.2.2.1 hzK' hζK (hze.trans hEq.symm) ▸ hz)
  obtain ⟨e,he',hInside,hPiece⟩ := observed_prefix hA hN hL ha hb hWa hWb ha0 hb0 hsa ht0 he.1 hbl hshift hT0 hT
    hPc hPmap hzip hav
  exact ⟨e,he',hInside,by rw [hgraph]; exact hPiece⟩

end IGBlueprint.Lib.N4_6ReceivingPiece
