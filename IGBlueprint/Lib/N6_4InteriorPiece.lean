import IGBlueprint.Lib.N4_6ReceivingPiece
import IGBlueprint.Lib.N4_6ReceiverSample
import IGBlueprint.Lib.N4_6LaunchMatch
import IGBlueprint.Lib.N4_6ObservedPrefix
import IGBlueprint.Lib.N4_6PhysicalClosed
import IGBlueprint.Lib.N4_6RegularBase
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6TipClass

/-! Node 6.4, interior tips. The interior mirror of
`N4_6ReceivingPiece.receiving_piece`: at an interior tip the restarted word
has zero cumulative weight on both sides at the tip, so the zero-weight
turned reference launch of the receiving index matches the actual reflected
launch, and the reference graph applied to the common physical field gives
the first-edge physical continuation. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6LaunchMatch
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6PhysicalClosed
open IGBlueprint.Lib.N4_6RegularBase IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6LaunchLift IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint.Lib.N4_6ObservedPrefix IGBlueprint.Lib.N4_6TipClass
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N2_8
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ReceivingPiece
open QuantumZipper (fwdHull Hbar)
open IGBlueprint.Lib.N4_6TurnGraph

/-- At an interior tip the restarted word has zero cumulative weight at the
tip on both sides. -/
theorem interior_cum_zero {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0 → ℝ} (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hH : a.η t ∈ QuantumZipper.H) (s : Side) : (a.reword w t).cum s 0 = 0 := by
  obtain ⟨hL,hR⟩ := collision_bounds hg hp ht
  cases s
  · rw [cum_left_open]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro h
    have hh : 0 < (a.η t).im := hH
    rw [(hL i h).1] at hh
    exact (lt_irrefl 0) hh
  · rw [cum_right_open]
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    intro h
    have hh : 0 < (a.η t).im := hH
    rw [(hR j h).1] at hh
    exact (lt_irrefl 0) hh

/-- **Interior receiving piece**, for any receiving chart, nest, turn and
graph satisfying the restarted receiving test at an interior cut. -/
theorem interior_receiving_piece {C : Cap} (hC : C.valid) {A : BankView} {k v₀ : ℝ} {s : Side}
    (hA : A.good C v₀ s)
    {a b : Stage} {h : HField} {t : ℝ≥0}
    (ha : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0) (hsa : SimpleStage a)
    {B : ℝ≥0 → ℝ} (hp : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life)
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hH : a.η t ∈ QuantumZipper.H)
    (hb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0) (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {N : Nest} (hN : N.valid) {n : ℤ} {Gi : Fld N.middle.inside → Curve}
    {F : ℂ → ℂ} {arg : ℂ → ℝ}
    (hTest : ∀ L : Launch, L.word = a.reword A.w t → L.valid N →
      (turnLaunch (Word.one s 0 0) n).matchesOn N k L →
      EqOn F (localCoord L.embed) (points N.middle.inside) →
      EqOn arg L.arg (points N.middle.inside) →
      (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
        Tendsto (fun u => pt (F u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      Gi (L.localField N k (a.active k h t)) = L.segment N b.path)
    {P : ℂ → ℂ} {θ : ℂ → ℝ}
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hPi : InjOn P QuantumZipper.H)
    (hPm : MapsTo P QuantumZipper.H (points C.inside)) (hθ : Lift QuantumZipper.H P θ)
    (hLive : MapsTo (localCoord A.f ∘ P) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {l r : ℝ} (hbase : N.outer.flat ⊆ Ioo l r)
    (hPext : ∀ x ∈ Ioo l r, PhysicalAt P x)
    (hEext : ∀ x ∈ Ioo l r, RegularAt (postForward A a t ∘ P) x)
    (hE0 : Tendsto (postForward A a t ∘ P) (𝓝[QuantumZipper.H] 0) (𝓝 0))
    (hmarks : ∀ x ∈ Ioo l r, realValue (postForward A a t ∘ P) x ∈ (a.reword A.w t).marks →
      realValue (postForward A a t ∘ P) x = 0)
    (hcodeF : EqOn F (postForward A a t ∘ P) QuantumZipper.H)
    (hcodeArg : EqOn arg (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))) QuantumZipper.H)
    (hturn : ∀ x ∈ Ioo l r, Tendsto (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z)))
      (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))))
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < b.life)
    {ζ : ℝ≥0 → ℂ}
    (hζ : ∀ u ∈ Icc 0 T, pt (ζ u) ∈ closure (onSphere N.inner.inside) ∧
      pt (ζ u) ∉ N.inner.edge.trace)
    (hζval : ∀ u ∈ Icc 0 T, closedValue (postForward A a t ∘ P) (ζ u) = b.η u) :
    ∃ e ∈ Icc (cl a (t+T)) 1, a.path.run '' Icc (cl a t) e ⊆ A.neighborhood C ∧
      (Gi (coordField N.middle.inside P θ (chi k) (A.read C k h))).map
        (atInfinity (closedValue P)) = A.piece C a.path (cl a t) e := by
  let E := postForward A a t ∘ P
  let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))
  let L : Launch := ⟨a.reword A.w t,atInfinity (closedValue E),α⟩
  have hW := continued_lift hA hWa ha0 QuantumZipper.isOpen_H hPd hθ hPm hLive
  have hW0 := ready_reword_of_path hp ht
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
  have hword := interior_cum_zero ha hp ht hH
  have hcum (s' : Side) : (Word.one s 0 0).cum s' 0 = L.word.cum s' 0 := by
    rw [hword s']
    cases s <;> cases s' <;> first | exact cum_one_self _ _ | exact cum_one_opp _ _
  have hmarks' (s' : Side) (z : ℝ) (hz : z ∈ L.word.sites s')
      (hzw : z ∈ Icc (L.wall N.outer.l) (L.wall N.outer.r)) : z = 0 := by
    have hleft : N.outer.l ∈ N.outer.flat := ⟨le_rfl,(hN.2.2.1.1.trans hN.2.2.1.2.1).le⟩
    have hright : N.outer.r ∈ N.outer.flat := ⟨hleft.2,le_rfl⟩
    rw [hwall _ hleft,hwall _ hright] at hzw
    obtain ⟨hc,-⟩ := forward_real_mono hEext
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc hleft.2 (hc.mono hbase) hzw
    rw [← hxz]
    exact hmarks x (hbase hx) (hxz.symm ▸ site_mem_marks hz)
  have hmatch := matches_turn_of_interval hN k (ready_one s (by norm_num)).1 (unobstructed_one N s 0) hL hmarks' hcum n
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
  have hgraph := hTest L rfl hL hmatch
    ((hcodeF.trans hLE.symm).mono hsubmid) (hcodeArg.mono hsubmid) (fun z hz => by
      refine ⟨(hlim z hz).1,(hlim z hz).2.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact congrArg pt (hcodeF hu).symm)
  rw [hFieldEq] at hgraph
  obtain ⟨hPc,hPmap⟩ := physical_cap_map hN hPd.continuousOn hPm hbase hPext
  have hZ := zipChart_geom ha hWa ha0 ht0 ht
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
  obtain ⟨e,he',hInside,hPiece⟩ := observed_prefix hA hN hL ha hb hWa hWb ha0 hb0 hsa ht0 ht hbl hshift hT0 hT
    hPc hPmap hzip hav
  exact ⟨e,he',hInside,by rw [hgraph]; exact hPiece⟩

end IGBlueprint.Lib.N6_4
