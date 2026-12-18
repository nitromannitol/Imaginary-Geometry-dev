import IGBlueprint.Lib.N4_6ForwardClear
import IGBlueprint.Lib.N4_6PhysicalConformal
import IGBlueprint.Lib.N4_6ComponentLive
import InteractingSLE.Spec.Supplement.WalkInfMeas

/-! A matched landing end puts both post-stop half-plane charts into the same
locally observed simply connected receiving component. A rational probe
selects it, and its interior is live in both original domains. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PairedComponent

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6ForwardClear
open IGBlueprint.Lib.N4_6ComponentAccess IGBlueprint.Lib.N4_6ComponentLive
open IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

/-- Both post-stop images enter the same physical receiving component when
the two stopped pasts coincide on an open cleared neighborhood. -/
theorem exists_shared_component {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {O : Set Sph} (hO : IsOpen O) (hxO : realPt x ∈ O)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
    (ht : (t : ℝ≥0∞) < a.life) (hq : (q : ℝ≥0∞) < b.life)
    (hrecA : NewRecord a s t) (hrecB : NewRecord b s q)
    (hAt : pt (a.η t) = A.f (realPt x)) (hBq : pt (b.η q) = B.f (realPt x))
    (hpast : ∀ z ∈ O ∩ closure (onSphere C.inside),
      A.f z ∈ (a.segment t).trace ↔ B.f z ∈ (b.segment q).trace) :
    let V := points C.inside ∩ pt ⁻¹' O
    let U := localOff V A (a.segment t)
    U = localOff V B (b.segment q) ∧
    ∃ j : ℚ × ℚ, ∃ r > 0, ∃ R > 0,
      let probe := WangWu.ratPt j.1 j.2
      let L := connectedComponentIn U probe
      probe ∈ U ∧
      MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) L ∧
      MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ H) L ∧
      ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) ∧
      ContinuousOn (postPhys C B b q) (ball (0 : ℂ) R ∩ Hbar) ∧
      (∀ z ∈ ball (0 : ℂ) r ∩ Hbar,
        pt (postPhys C A a t z) ∈ O ∩ closure (onSphere C.inside) ∧
        A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) ∧
      (∀ z ∈ ball (0 : ℂ) R ∩ Hbar,
        pt (postPhys C B b q z) ∈ O ∩ closure (onSphere C.inside) ∧
        B.f (pt (postPhys C B b q z)) = b.zipChart q (pt z)) ∧
      MapsTo (localCoord A.f) L (H \ fwdHull a.toDrive.realDriver t) ∧
      MapsTo (localCoord B.f) L (H \ fwdHull b.toDrive.realDriver q) := by
  let V := points C.inside ∩ pt ⁻¹' O
  let U := localOff V A (a.segment t)
  have heU : U = localOff V B (b.segment q) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,fun he => hz.2 ((hpast _ ⟨hz.1.2,subset_closure ⟨z,hz.1.1,rfl⟩⟩).2 he)⟩
    · intro hz
      exact ⟨hz.1,fun he => hz.2 ((hpast _ ⟨hz.1.2,subset_closure ⟨z,hz.1.1,rfl⟩⟩).1 he)⟩
  obtain ⟨r,hr,hAc,hA0,hAp,hAm⟩ := exists_postPhys_collar hC hA hx hO hxO ha hWa ha0 ht0 ht hAt
  obtain ⟨R,hR,hBc,hB0,hBp,hBm⟩ := exists_postPhys_collar hC hB hx hO hxO hb hWb hb0 hq0 hq hBq
  obtain ⟨p,hplim,hp⟩ := exists_bank_access hC hA hx ha hWa ha0 ht0 ht hrecA hAt
  obtain ⟨p',hp'lim,hp'⟩ := exists_bank_access hC hB hx hb hWb hb0 hq0 hq hrecB hBq
  have hxcl := forward_closure (s := s) hx
  haveI : (𝓝[forward C s x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hOevent : ∀ᶠ y in 𝓝[forward C s x] x, realPt y ∈ O :=
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (hO.mem_nhds hxO)
  have hpevent : ∀ᶠ y in 𝓝[forward C s x] x, (p y : ℂ) ∈ ball (0 : ℂ) r := by
    have hh := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hplim
    rw [Complex.ofReal_zero] at hh
    exact hh.eventually (ball_mem_nhds (0 : ℂ) hr)
  have hp'event : ∀ᶠ y in 𝓝[forward C s x] x, (p' y : ℂ) ∈ ball (0 : ℂ) R := by
    have hh := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hp'lim
    rw [Complex.ofReal_zero] at hh
    exact hh.eventually (ball_mem_nhds (0 : ℂ) hR)
  have hself : ∀ᶠ y in 𝓝[forward C s x] x, y ∈ forward C s x := self_mem_nhdsWithin
  obtain ⟨y,hy,hyO,hpr,hpR⟩ := (hself.and (hOevent.and (hpevent.and hp'event))).exists
  obtain ⟨ε,hε,hcol⟩ := forward_bank_collar hC hA hx ha hrecA hAt hO hy hyO
  have hcol' : ball (y : ℂ) ε ∩ H ⊆ U := hcol
  have hnonempty : (ball (y : ℂ) ε ∩ H).Nonempty := by
    let d := (y : ℂ) + ((ε/2 : ℝ) : ℂ)*I
    refine ⟨d,?_,?_⟩
    · change dist ((y : ℂ)+((ε/2 : ℝ) : ℂ)*I) (y : ℂ) < ε
      rw [Complex.dist_eq,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      linarith
    · change 0 < d.im
      simp [d,show 0 < ε/2 by linarith]
  obtain ⟨j,hj⟩ := WangWu.denseRange_ratPt.exists_mem_open (isOpen_ball.inter QuantumZipper.isOpen_H) hnonempty
  let probe := WangWu.ratPt j.1 j.2
  let L := connectedComponentIn U probe
  have hUH : U ⊆ H := fun z hz => IGBlueprint.Lib.N4_1.inside_le_hWin hC hz.1.1
  have hGm : MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ H) U := by rw [heU]; exact hBm
  obtain ⟨hAL,hBL,-⟩ := common_component_of_access hUH hr hR hAc hBc hAm hGm hpr hpR
    (hp _ hy).2.2 (hp' _ hy).2.2 hε hcol' hj
  have hALm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) L := image_subset_iff.1 hAL
  have hBLm : MapsTo (postPhys C B b q) (ball (0 : ℂ) R ∩ H) L := image_subset_iff.1 hBL
  have hLsub : L ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hLlive {c : Stage} {u : ℝ≥0} {D : BankView} (hD : D.good C v s)
      (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0 = 0) (hu0 : 0 < u)
      (hu : (u : ℝ≥0∞) < c.life) {ρ : ℝ} (hρ : 0 < ρ)
      (hDL : MapsTo (postPhys C D c u) (ball (0 : ℂ) ρ ∩ H) L)
      (hDp : ∀ z ∈ ball (0 : ℂ) ρ ∩ Hbar,
        pt (postPhys C D c u z) ∈ O ∩ closure (onSphere C.inside) ∧
        D.f (pt (postPhys C D c u z)) = c.zipChart u (pt z))
      (hU' : U = localOff V D (c.segment u)) :
      MapsTo (localCoord D.f) L (H \ fwdHull c.toDrive.realDriver u) := by
    let z := ((ρ/2 : ℝ) : ℂ)*I
    have hz : z ∈ ball (0 : ℂ) ρ ∩ H := by
      refine ⟨?_,?_⟩
      · rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
      · change 0 < z.im; simp [z,show 0 < ρ/2 by linarith]
    have hzL := hDL hz
    have hpz := (hDp z ⟨hz.1,show z ∈ Hbar from le_of_lt (show 0 < z.im from hz.2)⟩).2
    have hZ := zipChart_geom hc hcW hc0 hu0 hu
    have hval : localCoord D.f (postPhys C D c u z) = c.unzip u z := by
      change value (D.f (pt (postPhys C D c u z))) = _
      rw [hpz,hZ.2.2.1 z hz.2]
      rfl
    have hmem : localCoord D.f (postPhys C D c u z) ∈ H \ fwdHull c.toDrive.realDriver u := by
      rw [hval]
      change QuantumZipper.fwdMapInv (c.W ∘ Real.toNNReal) u z ∈
        QuantumZipper.H \ fwdHull (c.W ∘ Real.toNNReal) u
      rw [← QuantumZipper.RS.image_fwdMapInv_H (hcW.comp continuous_real_toNNReal)
        (show (c.W ∘ Real.toNNReal) 0 = 0 by simpa using hc0) u.coe_nonneg]
      exact ⟨z,hz.2,rfl⟩
    change MapsTo (localCoord D.f) (connectedComponentIn U probe) _
    change postPhys C D c u z ∈ connectedComponentIn U probe at hzL
    rw [hU'] at hzL ⊢
    exact component_maps_live hD inter_subset_left hc hu hzL hmem
  exact ⟨heU,j,r,hr,R,hR,hcol' hj,hALm,hBLm,hAc,hBc,hAp,hBp,
    hLlive hA ha hWa ha0 ht0 ht hr hALm hAp rfl,hLlive hB hb hWb hb0 hq0 hq hR hBLm hBp heU⟩

end IGBlueprint.Lib.N4_6PairedComponent
