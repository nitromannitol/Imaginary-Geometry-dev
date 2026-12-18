import IGBlueprint.Lib.N4_6NormalizedArc
import IGBlueprint.Lib.N4_6ObservedValue
import IGBlueprint.Lib.N4_6PhysicalContinuation

/-! The actual finite observed post-landing path has a compact image in
the normalized receiving coordinate. Its real contacts are exactly on the
cleared forward bank or at its opening. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ObservedArc

open IGBlueprint IGBlueprint.Lib.N4_6NormalizedArc IGBlueprint.Lib.N4_6ObservedValue
open IGBlueprint.Lib.N4_6LaunchGeometry IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6PathTip IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.StrongMarkov
open QuantumZipper (Hbar fwdHull)

theorem observed_normalized_arc {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hrec : IGBlueprint.Lib.N2_8.NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x))
    (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < b.life)
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {J : Set ℝ} (hJ : J ⊆ forward C s x)
    (hobs : ∀ u ∈ Icc 0 T, a.path.run (cl a (t+u)) ∈ A.neighborhood C)
    (hdom : ∀ u ∈ Ioc 0 T, bankRun C A a.path (cl a (t+u)) ∈ U ∪ Complex.ofReal '' J)
    {Q P E : ℂ → ℂ}
    (hQc : ContinuousOn Q U) (hQm : MapsTo Q U QuantumZipper.H)
    (hQP : ∀ z ∈ U, P (Q z) = z)
    (hE : EqOn E (postForward A a t ∘ P) QuantumZipper.H)
    (hE0 : closedValue E 0 = 0)
    (hext : ∀ y ∈ J, ∃ δ > 0, ∃ G : ℂ → ℂ,
      ContinuousOn G (ball (y : ℂ) δ ∩ Hbar) ∧ EqOn G Q (ball (y : ℂ) δ ∩ QuantumZipper.H))
    (hlim : ∀ y ∈ J, Tendsto Q (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (realValue Q y : ℂ)))
    (hEforward : ∀ y ∈ J, closedValue E (realValue Q y : ℂ) = postForward A a t y)
    {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hPb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → postPhys C A a t p ∉ U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r)) (hG0 : G 0 = 0)
    (hGe : EqOn G (Q ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H)) :
    let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
    let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
    ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
      (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0 ∨ ∃ y ∈ J, γ u = y ∧ ζ u = (realValue Q y : ℂ)) ∧
      ∀ u ∈ Icc 0 T, closedValue E (ζ u) = b.η u := by
  let γ := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
  let ζ := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γ u)
  have hL := clock_raw_pos_alive ha hWa ha0 (zero_le.trans_lt ht)
  have hts (u : ℝ≥0) (hu : u ∈ Icc 0 T) : ((t+u : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [ENNReal.coe_add,add_comm]
    apply lt_tsub_iff_right.1
    rw [← hbl]
    exact (ENNReal.coe_le_coe.2 hu.2).trans_lt hT
  have hγF (u : ℝ≥0) (hu : u ∈ Icc 0 T) : γ u = postPhys C A a t (b.η u) := by
    change value (InverseOn A.f (closure (onSphere C.inside)) (a.path.run (cl a (t+u)))) = _
    rw [run_cl_eq ha hL,← tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hbl hshift
      ((ENNReal.coe_le_coe.2 hu.2).trans_lt hT)]
    rfl
  have hγc : ContinuousOn γ (Icc 0 T) := by
    let D := (fun u : ℝ≥0 => cl a (t+u)) '' Icc 0 T
    have hD : D ⊆ unitInterval := by rintro _ ⟨u,hu,rfl⟩; exact cl_mem a (t+u)
    have hc := continuousOn_bankRun hC hA hD (by rintro _ ⟨u,hu,rfl⟩; exact hobs u hu)
    exact hc.comp ((continuous_cl a).comp (continuous_const.add continuous_id)).continuousOn (mapsTo_image _ _)
  have hc := normalized_arc hU hUH hQc hext hlim (N2_5.continuous_eta_of_generated hb) hb.1.1
    (fun u _ => eta_mem_Hbar hb u) hγc hdom hr hPc hPm hPb hGc hG0 hGe hγF
  have hQreal (y : ℝ) (hy : y ∈ J) : closedValue Q y = (realValue Q y : ℂ) := by
    haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
    rw [closedValue,if_neg (by change ¬ 0 < (y : ℂ).im; simp),Tendsto.limUnder_eq (hlim y hy)]
  change ContinuousOn ζ (Icc 0 T) ∧ MapsTo ζ (Icc 0 T) Hbar ∧
    (∀ u ∈ Icc 0 T, (ζ u).im = 0 → u = 0 ∨ ∃ y ∈ J, γ u = y ∧ ζ u = (realValue Q y : ℂ)) ∧
    ∀ u ∈ Icc 0 T, closedValue E (ζ u) = b.η u
  refine ⟨hc,?_,?_,?_⟩
  · intro u hu
    by_cases h0 : u = 0
    · simp [ζ,h0,Hbar]
    · rw [show ζ u = closedValue Q (γ u) from if_neg h0]
      rcases hdom u ⟨pos_iff_ne_zero.2 h0,hu.2⟩ with hU' | ⟨y,hy,hyγ⟩
      · rw [closedValue,if_pos (hUH hU')]
        exact le_of_lt (show 0 < (Q (γ u)).im from hQm hU')
      · change (y : ℂ) = γ u at hyγ
        rw [← hyγ,hQreal y hy]; simp [Hbar]
  · intro u hu hur
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      rw [show ζ u = closedValue Q (γ u) from if_neg hu0] at hur ⊢
      rcases hdom u ⟨pos_iff_ne_zero.2 hu0,hu.2⟩ with hU' | ⟨y,hy,hyγ⟩
      · rw [closedValue,if_pos (hUH hU')] at hur
        exact ((show 0 < (Q (γ u)).im from hQm hU').ne' hur).elim
      · change (y : ℂ) = γ u at hyγ
        exact ⟨y,hy,hyγ.symm,by rw [← hyγ,hQreal y hy]⟩
  · intro u hu
    by_cases hu0 : u = 0
    · rw [show ζ u = 0 from if_pos hu0,hE0,hu0,hb.1.1]
    · have hzip : a.zipChart t (pt (b.η u)) = A.f (pt (γ u)) := by
        rw [tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hbl hshift ((ENNReal.coe_le_coe.2 hu.2).trans_lt hT)]
        exact (run_cl_eq ha hL (t+u)).symm.trans (bankRun_spec hC hA (hobs u hu)).2.2.symm
      rw [show ζ u = closedValue Q (γ u) from if_neg hu0]
      rcases hdom u ⟨pos_iff_ne_zero.2 hu0,hu.2⟩ with hU' | ⟨y,hy,hyγ⟩
      · change γ u ∈ U at hU'
        rw [show closedValue Q (γ u) = Q (γ u) from if_pos (hUH hU'),
          show closedValue E (Q (γ u)) = E (Q (γ u)) from if_pos (hQm hU'),
          hE (hQm hU'),Function.comp_apply,hQP _ hU']
        exact zip_live_interior hA ha hWa ha0 ht0 ht (hUC hU') (hLive hU') (eta_mem_Hbar hb u) hzip
      · change (y : ℂ) = γ u at hyγ
        rw [← hyγ,hQreal y hy,hEforward y hy]
        rw [← hyγ] at hzip
        exact zip_live_forward hC hA hx ha hWa ha0 ht0 ht hrec hcontact (hJ hy) (eta_mem_Hbar hb u) hzip

end IGBlueprint.Lib.N4_6ObservedArc
