import IGBlueprint.Lib.N4_6ReceiverCharts
import IGBlueprint.Lib.N4_6CommonReceiver
import IGBlueprint.Lib.N4_6PairedComponent
import IGBlueprint.Lib.N4_6ForwardStrip

/-! The two actual stopped prefixes with equal physical past determine a
common receiving component and normalized disk chart, including their
reflected access to the same opening and every genuine forward point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal ComplexOrder

namespace IGBlueprint.Lib.N4_6MatchedAccess

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6RationalWindow IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6PairedComponent IGBlueprint.Lib.N4_6ReflectAccess
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6ActualRotation
open IGBlueprint.Lib.N4_6CommonReceiver IGBlueprint.Lib.N4_6ChartMeas
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6ForwardStrip
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N2_8
open IGBlueprint.Lib.StrongMarkov
open QuantumZipper (Hbar fwdHull)

/-- An actual reflected opening collar in a specified normalized disk chart. -/
structure ReflectedAccess (C : Cap) (A : BankView) (a : Stage) (t : ℝ≥0) (U : Set ℂ) (ψ : ℂ → ℂ) where
  r : ℝ
  rpos : 0 < r
  physicalContinuous : ContinuousOn (postPhys C A a t) (ball 0 r ∩ Hbar)
  physicalMaps : MapsTo (postPhys C A a t) (ball 0 r ∩ QuantumZipper.H) U
  zip : ∀ z ∈ ball (0 : ℂ) r ∩ Hbar,
    pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
    A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)
  G : ℂ → ℂ
  Gd : DifferentiableOn ℂ G (ball 0 r)
  Ge : EqOn G (ψ ∘ postPhys C A a t) (ball 0 r ∩ QuantumZipper.H)
  Greal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → ‖G z‖ = 1
  limit : Tendsto (ψ ∘ postPhys C A a t) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 (G 0))

theorem exists_reflected_access {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hU : IsOpen U) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball 0 r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball 0 r ∩ QuantumZipper.H) U)
    (hP : ∀ z ∈ ball (0 : ℂ) r ∩ Hbar,
      pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) :
    Nonempty (ReflectedAccess C A a t U ψ) := by
  obtain ⟨δ,hδ,hδr,G,hGd,hGe,hGr,hGl,-⟩ := reflected_access hA hg hW h0 ht0 ht hU hUC hLive hψ hr hPc hPm hP
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 r := ball_subset_ball hδr.le
  exact ⟨⟨δ,hδ,hPc.mono (inter_subset_inter hsub subset_rfl),
    hPm.mono (inter_subset_inter hsub subset_rfl) subset_rfl,
    fun z hz => hP z ⟨hsub hz.1,hz.2⟩,G,hGd,hGe,hGr,hGl⟩⟩

/-- A genuine finite prefix is a rooted finite curve. -/
theorem prefix_rooted_finite {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    (a.segment t).start = pt 0 ∧ pole ∉ (a.segment t).trace := by
  have hL := clock_raw_pos_alive hg hW h0 (zero_le.trans_lt ht)
  constructor
  · rw [segment_eq_part_alive hg hL,IGBlueprint.Lib.N4_5B.part_eq,IGBlueprint.Lib.N4_3Rep.start_ofRaw]
    change a.path.run (0+(cl a t-0)*((0 : unitInterval) : ℝ)) = pt 0
    simp only [Set.Icc.coe_zero,mul_zero,add_zero]
    exact N4_3Start.path_start hg
  · rw [trace_segment_generated hg]
    rintro ⟨z,hz,he⟩
    exact OnePoint.coe_ne_infty z he

/-- The same normalized selected disk chart and its inverse work for both
banks, with access collars and the equality of their opening values. -/
theorem exists_matched_access {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    (j : WindowIndex C) (hxO : realPt x ∈ rationalNeighborhood j.1)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j.1 = rationalWindow j.1)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j.1 → y ∈ Ioo C.l C.r)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
    (ht : (t : ℝ≥0∞) < a.life) (hq : (q : ℝ≥0∞) < b.life)
    (hrecA : NewRecord a s t) (hrecB : NewRecord b s q)
    (hAt : pt (a.η t) = A.f (realPt x)) (hBq : pt (b.η q) = B.f (realPt x))
    (hpast : ∀ z ∈ rationalNeighborhood j.1 ∩ closure (onSphere C.inside),
      A.f z ∈ (a.segment t).trace ↔ B.f z ∈ (b.segment q).trace)
    (D : ∀ i : DiskIndex C, DiskCharts C A i) (D' : ∀ i : DiskIndex C, DiskCharts C B i) :
    ∃ p : ℚ × ℚ,
      let i : DiskIndex C := (j,p)
      let U := connectedComponentIn (localOff (rationalWindow j.1) A (a.segment t)) (WangWu.ratPt p.1 p.2)
      let ψ := (D i).Φ (a.segment t)
      let Ψ := (D i).Ψ (a.segment t)
      IsOpen U ∧ U ⊆ points C.inside ∧
      IsConformalBijection ψ U (ball 0 1) ∧ IsConformalBijection Ψ (ball 0 1) U ∧
      (∀ z ∈ U, Ψ (ψ z) = z) ∧
      ψ = (D' i).Φ (b.segment q) ∧ EqOn Ψ ((D' i).Ψ (b.segment q)) (ball 0 1) ∧
      MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) ∧
      MapsTo (localCoord B.f) U (QuantumZipper.H \ fwdHull b.toDrive.realDriver q) ∧
      (∀ y ∈ forward C s x, realPt y ∈ rationalNeighborhood j.1 → ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U) ∧
      ∃ A₀ : ReflectedAccess C A a t U ψ, ∃ B₀ : ReflectedAccess C B b q U ψ, A₀.G 0 = B₀.G 0 := by
  let O := rationalNeighborhood j.1
  let V := rationalWindow j.1
  obtain ⟨he,p,r,hr,R,hR,hp,hAm,hBm,hAc,hBc,hAp,hBp,hAliveA,hAliveB⟩ :=
    exists_shared_component hC hA hB hx (rationalNeighborhood_open j.1) hxO ha hb hWa hWb ha0 hb0 ht0 hq0 ht hq hrecA hrecB hAt hBq hpast
  rw [hVeq] at he hp hAm hBm hAliveA hAliveB
  let i : DiskIndex C := (j,p)
  let probe := WangWu.ratPt p.1 p.2
  let U := connectedComponentIn (localOff V A (a.segment t)) probe
  let ψ := (D i).Φ (a.segment t)
  let Ψ := (D i).Ψ (a.segment t)
  have hUo : IsOpen U := (localOff_open hA (window_open j) j.2.2 _).connectedComponentIn
  have hUC : U ⊆ points C.inside := (connectedComponentIn_subset _ _).trans (inter_subset_left.trans j.2.2)
  obtain ⟨haS,haFin⟩ := prefix_rooted_finite ha hWa ha0 ht
  obtain ⟨hbS,hbFin⟩ := prefix_rooted_finite hb hWb hb0 hq
  have hp' : probe ∈ localOff V B (b.segment q) := he ▸ hp
  obtain ⟨hψ,hψ0,hψd,hψz,hΨ,hI⟩ := (D i).chart _ haS haFin hp
  obtain ⟨hψ',hψ'0,hψ'd,hψ'z,hΨ',hI'⟩ := (D' i).chart _ hbS hbFin hp'
  rw [← he] at hψ' hψ'z hΨ' hI'
  have hψeq : ψ = (D' i).Φ (b.segment q) := normalized_chart_eq hUo (mem_connectedComponentIn hp)
    hψ hψ' hψ0 hψ'0 hψd hψ'd hψz hψ'z
  have hI'' (z : ℂ) (hz : z ∈ U) : (D' i).Ψ (b.segment q) (ψ z) = z := by rw [hψeq]; exact hI' z hz
  have hΨeq := inverse_chart_eq hψ hI hI''
  obtain ⟨A₀⟩ := exists_reflected_access hA ha hWa ha0 ht0 ht hUo hUC hAliveA hψ hr hAc hAm
    (fun z hz => ⟨(hAp z hz).1.2,(hAp z hz).2⟩)
  obtain ⟨B₀⟩ := exists_reflected_access hB hb hWb hb0 hq0 hq hUo hUC hAliveB hψ hR hBc hBm
    (fun z hz => ⟨(hBp z hz).1.2,(hBp z hz).2⟩)
  have hforward := forward_strip_in_component hC hA hx hxO hbase ha hWa ha0 ht0 ht hrecA hAt hr hAc
    (by rwa [hVeq])
  have hag := actual_same_opening hC hA hB hx (rationalNeighborhood_open j.1) hxO ha hb hWa hWb ha0 hb0 ht0 hq0 ht hq hrecA hrecB hAt hBq
    (p₀ := probe) (ψ := ψ) A₀.rpos B₀.rpos A₀.physicalContinuous B₀.physicalContinuous A₀.Gd.continuousOn B₀.Gd.continuousOn
  rw [hVeq] at hag
  refine ⟨p,hUo,hUC,hψ,hΨ,hI,hψeq,hΨeq,hAliveA,hAliveB,?_,A₀,B₀,?_⟩
  · rw [hVeq] at hforward
    exact hforward
  · exact hag hψ A₀.physicalMaps B₀.physicalMaps A₀.Ge B₀.Ge

end IGBlueprint.Lib.N4_6MatchedAccess
