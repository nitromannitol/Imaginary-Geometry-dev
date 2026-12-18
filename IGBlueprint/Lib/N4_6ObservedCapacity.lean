import IGBlueprint.Lib.N4_6BankGeometry
import IGBlueprint.Lib.N4_6InitialEntry
import IGBlueprint.Lib.N4_6ObservedArc

/-! Passing from a proper original observed clock to the actual restarted
capacity interval, with both its physical and normalized compact arcs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ObservedCapacity

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6BankGeometry IGBlueprint.Lib.N4_6ObservedArc
open IGBlueprint.Lib.N4_6RationalWindow IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6InitialEntry
open IGBlueprint.Lib.N4_6PhysicalContinuation IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6LandingDensity
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6RegularBase IGBlueprint.Lib.N4_6PhysicalClosed
open IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

theorem physical_opening {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hcontact : pt (a.η t) = A.f (realPt x)) :
    postPhys C A a t 0 = (x : ℂ) := by
  unfold postPhys
  rw [(zipChart_geom ha hW h0 ht0 ht).2.2.2,hcontact,
    inverse_left hA (IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hx))]
  rfl

/-- The physical opening is in the closure of the selected interior
component, even when it is a slit access. -/
theorem opening_mem_component_closure {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ}
    (hc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U) :
    F 0 ∈ closure U := by
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
  have he : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hl := (hc 0 ⟨mem_ball_self hr,by simp [Hbar]⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (he.mono fun z hz => ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩)))
  exact isClosed_closure.mem_of_tendsto hl (he.mono fun z hz => subset_closure (hm hz))

/-- An observed proper original interval becomes a positive alive capacity
interval of the actual restarted stage and a compact normalized path. -/
theorem exists_observed_capacity {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {j : ℚ × ℚ}
    (hxO : realPt x ∈ rationalNeighborhood j)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j = rationalWindow j)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hsa : SimpleStage a)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x))
    (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {d : ℝ} (hd : cl a t < d) (hd1 : d < 1)
    (hobs : ∀ τ ∈ Icc (cl a t) d, a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j)
    {p₀ : ℂ} {U : Set ℂ}
    (hUeq : U = connectedComponentIn (localOff (rationalWindow j) A (a.segment t)) p₀)
    (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {P Q : ℂ → ℂ} (hQc : ContinuousOn Q U) (hQm : MapsTo Q U QuantumZipper.H)
    (hQP : ∀ z ∈ U, P (Q z) = z)
    {J : Set ℝ} (hJ : J = forward C s x ∩ {y | realPt y ∈ rationalNeighborhood j})
    (hcol : ∀ y ∈ J, ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U)
    (F : BankGeometry C A a t U J P Q) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < b.life ∧ cl a (t+T) = d ∧
      let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
      let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
      ContinuousOn γ (Icc 0 T) ∧ MapsTo γ (Icc 0 T) (pt ⁻¹' rationalNeighborhood j) ∧
      ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
      (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0 ∨ ∃ y ∈ J, γ u = y ∧ ζ u = (realValue Q y : ℂ)) ∧
      ∀ u ∈ Icc 0 T, closedValue (postForward A a t ∘ P) (ζ u) = b.η u := by
  have hl : 0 < a.life := zero_le.trans_lt ht
  have hL := clock_raw_pos_alive ha hWa ha0 hl
  obtain ⟨e,heL,he,-⟩ := exists_alive_time_of_run ha hWa ha0 hl ⟨(cl_mem a t).1.trans hd.le,hd1⟩
  have hte : t < e := by
    by_contra! h
    have hh := cl_mono a h
    rw [he] at hh
    exact hd.not_ge hh
  let T := e-t
  have hT0 : 0 < T := tsub_pos_of_lt hte
  have hTe : t+T = e := by rw [add_comm,tsub_add_cancel_of_le hte.le]
  have hT : (T : ℝ≥0∞) < b.life := by
    rw [hbl]
    apply lt_tsub_iff_right.2
    rw [← ENNReal.coe_add,add_comm,hTe]
    exact heL
  have hTcl : cl a (t+T) = d := by rw [hTe,he]
  let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
  let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
  have hclock (u : ℝ≥0) (hu : u ∈ Icc 0 T) : cl a (t+u) ∈ Icc (cl a t) d := by
    refine ⟨cl_mono a (le_add_of_nonneg_right (show 0 ≤ u from bot_le)),?_⟩
    rw [← hTcl]
    exact cl_mono a (add_le_add_right hu.2 t)
  have hγobs : ∀ u ∈ Icc 0 T, a.path.run (cl a (t+u)) ∈ A.neighborhood C := fun u hu => (hobs _ (hclock u hu)).1
  have hxU : (x : ℂ) ∈ closure U := by
    rw [← physical_opening hC hA hx ha hWa ha0 ht0 ht hcontact]
    exact opening_mem_component_closure F.normalizedRadiusPos F.incomingContinuous F.incomingMaps
  obtain ⟨z,hz,hzU⟩ := continuation_enters ha hb hWa hWb ha0 hb0 hsa ht0 ht hbl hshift F.normalizedRadiusPos F.incomingMaps hd
  have hUeq' : U = connectedComponentIn (localOff (points C.inside ∩ pt ⁻¹' rationalNeighborhood j) A (a.segment t)) p₀ := by
    rw [hVeq]; exact hUeq
  have hcol' (y : ℝ) (hy : y ∈ forward C s x) (hyO : realPt y ∈ rationalNeighborhood j) :
      ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U := hcol y (hJ.symm ▸ ⟨hy,hyO⟩)
  have hdom := (continuation_in_receiving_domain hC hA hx hxO hVeq hbase ha hWa ha0 hl hsa ht hrec hcontact hd hd1 hobs
    (p₀ := p₀) (by rw [← hUeq']; exact hcol') (by rw [← hUeq']; exact hxU)
    ⟨z,hz,by rw [← hUeq']; exact subset_closure hzU⟩).2
  rw [← hUeq',← hJ] at hdom
  have hγdom (u : ℝ≥0) (hu : u ∈ Ioc 0 T) : γ u ∈ U ∪ Complex.ofReal '' J := by
    have huL : ((t+u : ℝ≥0) : ℝ≥0∞) < a.life := by
      have hs : t+u ≤ e := by rw [← hTe]; exact add_le_add_right hu.2 t
      exact (ENNReal.coe_le_coe.2 hs).trans_lt heL
    exact hdom ⟨cl_strict ha hsa hL ht huL (lt_add_of_pos_right t hu.1),(hclock u ⟨hu.1.le,hu.2⟩).2⟩
  have hγc : ContinuousOn γ (Icc 0 T) := by
    let I := (fun u : ℝ≥0 => cl a (t+u)) '' Icc 0 T
    have hI : I ⊆ unitInterval := by rintro _ ⟨u,hu,rfl⟩; exact cl_mem a (t+u)
    exact (continuousOn_bankRun hC hA hI (by rintro _ ⟨u,hu,rfl⟩; exact hγobs u hu)).comp
      ((continuous_cl a).comp (continuous_const.add continuous_id)).continuousOn (mapsTo_image _ _)
  have hγO : MapsTo γ (Icc 0 T) (pt ⁻¹' rationalNeighborhood j) := by
    intro u hu
    change pt (γ u) ∈ rationalNeighborhood j
    rw [(bankRun_spec hC hA (hγobs u hu)).1]
    exact (hobs _ (hclock u hu)).2
  have hE0 : closedValue (postForward A a t ∘ P) 0 = 0 := by
    have hh := closedValue_eq_extension F.openingLaunchD.continuousOn F.openingLaunchEq
      ⟨mem_ball_self F.openingRadiusPos,by simp [Hbar]⟩
    simpa only [Complex.ofReal_zero,F.openingLaunchZero] using hh
  have hQext (y : ℝ) (hy : y ∈ J) : ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (y : ℂ) δ ∩ Hbar) ∧ EqOn G Q (ball (y : ℂ) δ ∩ QuantumZipper.H) := by
    obtain ⟨δ,hδ,G,hGd,hGe,-⟩ := (F.forward y hy).1
    exact ⟨δ,hδ,G,hGd.continuousOn.mono inter_subset_left,hGe⟩
  obtain ⟨hζc,hζH,hζreal,hζval⟩ := observed_normalized_arc hC hA hx ha hb hWa hWb ha0 hb0 ht0 ht hrec hcontact hbl hshift hT
    hU hUH hUC hLive (show J ⊆ forward C s x by rw [hJ]; exact inter_subset_left) hγobs hγdom hQc hQm hQP (fun _ _ => rfl) hE0 hQext
    (fun y hy => (F.forward y hy).2.1) (fun y hy => (F.forward y hy).2.2.2.2.2.1)
    F.normalizedRadiusPos F.incomingContinuous F.incomingMaps F.incomingBoundary
    F.normalizedOpeningC F.normalizedOpeningZero F.normalizedOpeningEq
  exact ⟨T,hT0,hT,hTcl,hγc,hγO,hζc,hζH,hζreal,hζval⟩

end IGBlueprint.Lib.N4_6ObservedCapacity
