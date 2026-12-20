import IGBlueprint.Lib.N6_4IntCodes
import IGBlueprint.Lib.N4_6ObservedCapacity

/-! Node 6.4, interior tips. After a stop at an interior point of a physical
window, the observed continuation of a simple curve stays in the receiving
component it enters, and its restarted capacity arc has a compact image in
the normalized receiving coordinate which meets the real line only at its start. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6BankGeometry IGBlueprint.Lib.N4_6ObservedArc
open IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6InitialEntry
open IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6LandingDensity
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6RegularBase IGBlueprint.Lib.N4_6PhysicalClosed
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6CommonPrefix
open IGBlueprint.Lib.N4_6NormalizedArc IGBlueprint.Lib.N4_6ObservedValue
open IGBlueprint.Lib.N4_6PathTip
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

/-- **Interior continuation.** In an open physical window, a proper later
interval of a simple curve that enters one component of the window minus the
earlier trace stays in that component. -/
theorem int_continuation {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ}
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : 0 < a.life)
    (hs : SimpleStage a) (i : ℝ≥0) {b : ℝ} (hb : b < 1)
    (hobs : ∀ τ ∈ Icc (cl a i) b, a.path.run τ ∈ A.neighborhood C ∧ bankRun C A a.path τ ∈ V)
    {p₀ : ℂ}
    (hentry : ∃ τ ∈ Ioc (cl a i) b,
      bankRun C A a.path τ ∈ connectedComponentIn (localOff V A (a.segment i)) p₀) :
    MapsTo (bankRun C A a.path) (Ioc (cl a i) b)
      (connectedComponentIn (localOff V A (a.segment i)) p₀) := by
  let γ := bankRun C A a.path
  have hL := clock_raw_pos_alive hg hW h0 hl
  have hci := cl_mem a i
  have hD : Icc (cl a i) b ⊆ unitInterval := fun r hr => ⟨hci.1.trans hr.1,hr.2.trans hb.le⟩
  have hγc := continuousOn_bankRun hC hA hD (fun r hr => (hobs r hr).1)
  have hoff (τ : ℝ) (hτ : τ ∈ Ioc (cl a i) b) : γ τ ∈ localOff V A (a.segment i) := by
    refine ⟨(hobs τ ⟨hτ.1.le,hτ.2⟩).2,?_⟩
    change A.f (pt (γ τ)) ∉ (a.segment i).trace
    rw [(bankRun_spec hC hA (hobs τ ⟨hτ.1.le,hτ.2⟩).1).2.2,segment_eq_part_alive hg hL,
      N15_1.trace_part a.path le_rfl hci.1 hci.2]
    rintro ⟨u,hu,he⟩
    have hinj := injOn_run_before_end hg hW h0 hl hs
    have he' := hinj ⟨hu.1,hu.2.trans_lt (hτ.1.trans (hτ.2.trans_lt hb))⟩
      ⟨hci.1.trans hτ.1.le,hτ.2.trans_lt hb⟩ he
    rw [he'] at hu
    exact hτ.1.not_ge hu.2
  obtain ⟨τ₀,hτ₀,hτ₀U⟩ := hentry
  have hpc : IsPreconnected (γ '' Ioc (cl a i) b) :=
    isPreconnected_Ioc.image γ (hγc.mono Ioc_subset_Icc_self)
  have hsub : γ '' Ioc (cl a i) b ⊆ connectedComponentIn (localOff V A (a.segment i)) (γ τ₀) :=
    hpc.subset_connectedComponentIn ⟨τ₀,hτ₀,rfl⟩ (image_subset_iff.2 hoff)
  rw [connectedComponentIn_eq hτ₀U]
  exact fun τ hτ => hsub ⟨τ,hτ,rfl⟩

/-- **The interior observed normalized arc.** -/
theorem int_observed_arc {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < b.life)
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    (hobs : ∀ u ∈ Icc 0 T, a.path.run (cl a (t+u)) ∈ A.neighborhood C)
    (hdom : ∀ u ∈ Ioc 0 T, bankRun C A a.path (cl a (t+u)) ∈ U)
    {Q P E : ℂ → ℂ}
    (hQc : ContinuousOn Q U) (hQm : MapsTo Q U QuantumZipper.H)
    (hQP : ∀ z ∈ U, P (Q z) = z)
    (hE : EqOn E (postForward A a t ∘ P) QuantumZipper.H)
    (hE0 : closedValue E 0 = 0)
    {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hPb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → postPhys C A a t p ∉ U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hG0 : G 0 = 0)
    (hGe : EqOn G (Q ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H)) :
    let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
    let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
    ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
      (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0) ∧
      ∀ u ∈ Icc 0 T, closedValue E (ζ u) = b.η u := by
  let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
  let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
  have hL := clock_raw_pos_alive ha hWa ha0 (zero_le.trans_lt ht)
  have hγF (u : ℝ≥0) (hu : u ∈ Icc 0 T) : γ u = postPhys C A a t (b.η u) := by
    change value (InverseOn A.f (closure (onSphere C.inside)) (a.path.run (cl a (t+u)))) = _
    rw [run_cl_eq ha hL,← tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hbl hshift
      ((ENNReal.coe_le_coe.2 hu.2).trans_lt hT)]
    rfl
  have hγc : ContinuousOn γ (Icc 0 T) := by
    let D := (fun u : ℝ≥0 => cl a (t+u)) '' Icc 0 T
    have hD : D ⊆ unitInterval := by rintro _ ⟨u,hu,rfl⟩; exact cl_mem a (t+u)
    have hc := continuousOn_bankRun hC hA hD (by rintro _ ⟨u,hu,rfl⟩; exact hobs u hu)
    exact hc.comp ((continuous_cl a).comp (continuous_const.add continuous_id)).continuousOn
      (mapsTo_image _ _)
  have hc := normalized_arc (J := ∅) hU hUH hQc (fun y hy => absurd hy (notMem_empty y))
    (fun y hy => absurd hy (notMem_empty y)) (N2_5.continuous_eta_of_generated hb) hb.1.1
    (fun u _ => eta_mem_Hbar hb u) hγc (fun u hu => Or.inl (hdom u hu)) hr hPc hPm hPb hGc hG0
    hGe hγF
  change ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
    (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0) ∧ ∀ u ∈ Icc 0 T, closedValue E (ζ u) = b.η u
  refine ⟨hc,?_,?_,?_⟩
  · intro u hu
    by_cases h0 : u = 0
    · simp [ζ,h0,Hbar]
    · rw [show ζ u = closedValue Q (γ u) from if_neg h0]
      have hU' := hdom u ⟨pos_iff_ne_zero.2 h0,hu.2⟩
      rw [closedValue,if_pos (hUH hU')]
      exact le_of_lt (show 0 < (Q (γ u)).im from hQm hU')
  · intro u hu hur
    by_contra hu0
    rw [show ζ u = closedValue Q (γ u) from if_neg hu0] at hur
    have hU' := hdom u ⟨pos_iff_ne_zero.2 hu0,hu.2⟩
    rw [closedValue,if_pos (hUH hU')] at hur
    exact (show 0 < (Q (γ u)).im from hQm hU').ne' hur
  · intro u hu
    by_cases hu0 : u = 0
    · rw [show ζ u = 0 from if_pos hu0,hE0,hu0,hb.1.1]
    · have hzip : a.zipChart t (pt (b.η u)) = A.f (pt (γ u)) := by
        rw [tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hbl hshift
          ((ENNReal.coe_le_coe.2 hu.2).trans_lt hT)]
        exact (run_cl_eq ha hL (t+u)).symm.trans (bankRun_spec hC hA (hobs u hu)).2.2.symm
      rw [show ζ u = closedValue Q (γ u) from if_neg hu0]
      have hU' : γ u ∈ U := hdom u ⟨pos_iff_ne_zero.2 hu0,hu.2⟩
      rw [show closedValue Q (γ u) = Q (γ u) from if_pos (hUH hU'),
        show closedValue E (Q (γ u)) = E (Q (γ u)) from if_pos (hQm hU'),
        hE (hQm hU'),Function.comp_apply,hQP _ hU']
      exact zip_live_interior hA ha hWa ha0 ht0 ht (hUC hU') (hLive hU') (eta_mem_Hbar hb u) hzip

/-- **Interior observed capacity.** A proper observed original interval after
an interior stop becomes a positive alive capacity interval of the restarted
stage, with a compact physical arc in the window and a compact normalized arc
meeting the real line only at its start. -/
theorem int_observed_capacity {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ}
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hsa : SimpleStage a)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {d : ℝ} (hd : cl a t < d) (hd1 : d < 1)
    (hobs : ∀ τ ∈ Icc (cl a t) d, a.path.run τ ∈ A.neighborhood C ∧ bankRun C A a.path τ ∈ V)
    {p₀ : ℂ} {U : Set ℂ}
    (hUeq : U = connectedComponentIn (localOff V A (a.segment t)) p₀)
    (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {P Q : ℂ → ℂ} (hQc : ContinuousOn Q U) (hQm : MapsTo Q U QuantumZipper.H)
    (hQP : ∀ z ∈ U, P (Q z) = z)
    (F : BankGeometry C A a t U ∅ P Q) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < b.life ∧ cl a (t+T) = d ∧
      let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
      let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
      ContinuousOn γ (Icc 0 T) ∧ MapsTo γ (Icc 0 T) V ∧
      ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
      (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0) ∧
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
  have hclock (u : ℝ≥0) (hu : u ∈ Icc 0 T) : cl a (t+u) ∈ Icc (cl a t) d := by
    refine ⟨cl_mono a (le_add_of_nonneg_right (show 0 ≤ u from bot_le)),?_⟩
    rw [← hTcl]
    exact cl_mono a (add_le_add_right hu.2 t)
  have hγobs : ∀ u ∈ Icc 0 T, a.path.run (cl a (t+u)) ∈ A.neighborhood C :=
    fun u hu => (hobs _ (hclock u hu)).1
  obtain ⟨z,hz,hzU⟩ := continuation_enters ha hb hWa hWb ha0 hb0 hsa ht0 ht hbl hshift
    F.normalizedRadiusPos F.incomingMaps hd
  have hdom' := int_continuation hC hA ha hWa ha0 hl hsa t hd1 hobs (p₀ := p₀)
    ⟨z,hz,by rw [← hUeq]; exact hzU⟩
  rw [← hUeq] at hdom'
  have hγdom (u : ℝ≥0) (hu : u ∈ Ioc 0 T) : γ u ∈ U := by
    have huL : ((t+u : ℝ≥0) : ℝ≥0∞) < a.life := by
      have hs : t+u ≤ e := by rw [← hTe]; exact add_le_add_right hu.2 t
      exact (ENNReal.coe_le_coe.2 hs).trans_lt heL
    exact hdom' ⟨cl_strict ha hsa hL ht huL (lt_add_of_pos_right t hu.1),
      (hclock u ⟨hu.1.le,hu.2⟩).2⟩
  have hγc : ContinuousOn γ (Icc 0 T) := by
    let I := (fun u : ℝ≥0 => cl a (t+u)) '' Icc 0 T
    have hI : I ⊆ unitInterval := by rintro _ ⟨u,hu,rfl⟩; exact cl_mem a (t+u)
    exact (continuousOn_bankRun hC hA hI (by rintro _ ⟨u,hu,rfl⟩; exact hγobs u hu)).comp
      ((continuous_cl a).comp (continuous_const.add continuous_id)).continuousOn (mapsTo_image _ _)
  have hγV : MapsTo γ (Icc 0 T) V := fun u hu => (hobs _ (hclock u hu)).2
  have hE0 : closedValue (postForward A a t ∘ P) 0 = 0 := by
    have hh := closedValue_eq_extension F.openingLaunchD.continuousOn F.openingLaunchEq
      ⟨mem_ball_self F.openingRadiusPos,by simp [Hbar]⟩
    simpa only [Complex.ofReal_zero,F.openingLaunchZero] using hh
  obtain ⟨hζc,hζH,hζreal,hζval⟩ := int_observed_arc hC hA ha hb hWa hWb ha0 hb0 ht0 ht hbl hshift hT
    hU hUH hUC hLive hγobs hγdom hQc hQm hQP (fun _ _ => rfl) hE0
    F.normalizedRadiusPos F.incomingContinuous F.incomingMaps F.incomingBoundary
    F.normalizedOpeningC F.normalizedOpeningZero F.normalizedOpeningEq
  exact ⟨T,hT0,hT,hTcl,hγc,hγV,hζc,hζH,hζreal,hζval⟩

end IGBlueprint.Lib.N6_4
