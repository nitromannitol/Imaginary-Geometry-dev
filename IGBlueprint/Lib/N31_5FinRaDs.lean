import IGBlueprint.Lib.N31_5FinRaPr
import IGBlueprint.Lib.N31_5FinRaFm
import IGBlueprint.Lib.N27_1Q15
import IGBlueprint.Lib.N27_1Q1
import IGBlueprint.Lib.N27_3FinFam

/-!
# Node 31.5, step `ReadAll`: a ray over the zero boundary field of a proper window

`post_disc`: at each live time almost surely the field has the boundary values of its mean given the past, through all
canonical charts. `readable_disc`: the rays of a proper window are readable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (rcdAt hul Rcd exists_read_family)
open IGBlueprint.Lib.N27_1Q14 (recOf cap read_rec meas_recOf around_proper)
open IGBlueprint.Lib.N27_5FinHR (Val lv measurable_lv hasV measurableSet_hasV val_shift)
open IGBlueprint.Lib.N21_2Fin (GivenL givenL_of_map_eq)
open IGBlueprint.Lib.N25_1Fin (Rg)

/-- Two arguments of the same derivative differ by whole turns. -/
theorem lift_turns {f f' : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : Lift H f τ) (h' : Lift H f' τ') (he : EqOn f f' H) :
    ∃ N : ℤ, ∀ u ∈ H, τ u = τ' u + N * fullTurn := by
  have hHo : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hint : ∀ u ∈ H, ∃ j : ℤ, τ u - τ' u = j * fullTurn := fun u hu => by
    have h1 := h'.2 u hu
    rw [← (eventuallyEq_of_mem (hHo.mem_nhds hu) he).deriv_eq] at h1
    exact N27_1Fin.argOf_diff (h.2 u hu) h1
  obtain ⟨N, hN⟩ := hint _ hI
  refine ⟨N, fun u hu => ?_⟩
  have h1 := N29_1.connected_turn_constant N27_1Fin.convex_H.isPreconnected (h.1.sub h'.1) hint hu hI
  have h2 : τ u - τ' u = N * fullTurn := h1.trans hN
  linarith

theorem Lift.congrOn {f f' : ℂ → ℂ} {τ : ℂ → ℝ} (h : Lift H f τ) (he : EqOn f' f H) : Lift H f' τ :=
  ⟨h.1, fun u hu => by
    rw [(eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hu) he).deriv_eq]; exact h.2 u hu⟩

section

variable {k : ℝ} {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ}
  {θ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray}

omit [IsProbabilityMeasure P] in
/-- The history at a constant time is a random variable. -/
theorem aemeas_history {p : Seed} {b : Background} (hp : p.good) (hb : b.fits p) {f : Ω → Fld b.U}
    (hs : RaySample b p P z θ f γ) (q : ℝ) : AEMeasurable (fun x => Ray.history (around b.U z) (γ x) q) P := by
  have h1 : AEMeasurable (fun x => N27_1Q1.hist (around b.U z) (q, γ x)) P :=
    (N27_1Q1.meas_hist _).comp_aemeasurable (aemeasurable_const.prodMk hs.2.1)
  refine h1.congr ?_
  filter_upwards [N27_1Q1.ae_frz hp hb hs] with x hx
  exact (N27_1Q1.history_eq hx q).symm

omit [IsProbabilityMeasure P] in
/-- The value through one canonical chart, with a jointly measurable reading. -/
theorem one_chart {F : Ω → Ray} {K : Kernel Ray (Fld U)} [IsMarkovKernel K] (hK : GivenL P F h K) (n : ℕ) (q : ℝ)
    (c w : ℂ) (ρ β σ : ℝ) (hcU : ball c ρ ⊆ points U) :
    ∀ᵐ x ∂P, let r := recOf U z n q (F x)
      r.2 ∈ IGBlueprint.Lib.N22_1Fin.Good → r.2.geometricTo r.1 → z ∉ ball c ρ → z ∈ hul z r →
      ∀ f, CellChart (hul z r) c ρ w β f → ∀ τ, Lift H f τ → ∀ v,
        (∀ (τ' : ℂ → ℝ) (N : ℤ), Lift H f τ' → (∀ u ∈ H, τ' u = τ u + N * fullTurn) →
          ∀ᵐ u ∂K (F x), Val (coordField hWin f τ' σ u) (v - σ * (N * fullTurn))) →
        Val (coordField hWin f τ σ (h x)) v := by
  obtain ⟨Φ, G, hΦm, hG, hΦG, hΦ⟩ := exists_family c ρ z w β
  obtain ⟨a, ha, h𝒳⟩ := exists_read_family hΦm hG (U := U) (fun s hs => ⟨(hΦG s hs).1, (hΦG s hs).2.1,
    (hΦG s hs).2.2.mono_right hcU⟩) σ
  obtain ⟨𝒳, h𝒳m, h𝒳e⟩ := h𝒳 hWin subset_rfl
  let E : Ray × Fld U → HField := fun p => 𝒳 (recOf U z n q p.1, p.2)
  have hE : Measurable E := h𝒳m.comp (((meas_recOf n q).comp measurable_fst).prodMk measurable_snd)
  filter_upwards [fib_const hK (measurable_lv.comp hE), fib_prop hK (hE measurableSet_hasV)] with x h1 h2
  intro r hr1 hr2 hz hzh f hf τ hτ v hfib
  have hw : w ∈ ball c ρ \ hul z r := by
    obtain ⟨F', φ', hF', a1, -⟩ := hf
    exact N30_2Fin.cell_subset _ _ _ _ (a1 ▸ hF'.mF (mem_ball_self one_pos))
  obtain ⟨hrG, hc⟩ := hΦ r hr1 hr2 (fun h' => hz (h' hzh)) hw
  have hu : EqOn f (Φ r) H := hf.unique hc
  have hA := ha r hrG
  have hA' : Lift H f (a r) := Lift.congrOn hA hu
  obtain ⟨N, hN⟩ := lift_turns hA' hτ fun _ _ => rfl
  have h3 := hfib (a r) N hA' hN
  have hEe : ∀ u : Fld U, E (F x, u) = coordField hWin f (a r) σ u := fun u => by
    refine (h𝒳e r hrG u).trans ?_
    exact N14_1.pullAdd_congrOn (fun v hv => (hu hv).symm) (fun _ _ => rfl) u
  have h4 : lv (E (F x, h x)) = v - σ * (N * fullTurn) := h1 _ (h3.mono fun u hu' => by
    show lv (E (F x, u)) = _
    rw [hEe]; exact hu'.lv_eq)
  have h5 : E (F x, h x) ∈ hasV := h2 (h3.mono fun u hu' => by
    show Val (E (F x, u)) (lv (E (F x, u)))
    rw [hEe, hu'.lv_eq]; exact hu')
  have h6 : Val (coordField hWin f (a r) σ (h x)) (v - σ * (N * fullTurn)) := by
    rw [← hEe, ← h4]; exact h5
  have hfU : MapsTo f H (points U) := fun u hu' => hcU (hf.maps_ball hu').1
  have h7 := val_shift (Φ := f) (Ψ := f) (b := fun u => -σ * a r u) (b' := fun u => -σ * τ u)
    (K := σ * (N * fullTurn)) hf.diff hf.inj hfU (continuousOn_const.mul hA'.1) (fun _ _ => rfl)
    (fun u hu' => by rw [hN u hu']; ring) h6
  rw [sub_add_cancel] at h7
  exact h7

/-- **The boundary values of the field given the past.** -/
theorem post_disc (hk : flowing k) (hU : N27_3K1.Dom U 0) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U 0) (.flow k 0 0) P z θ h γ) (q : ℝ) :
    ∀ᵐ x ∂P, Ray.live (around U z) (γ x) q → ∃ (W : Window) (m : ℂ → ℝ), Post k U z θ (h x) (γ x) q W m := by
  have hp := N26_1Fin.flow_good k hk
  have hfits : (Background.proper U 0).fits (.flow k 0 0) :=
    ⟨.inl ⟨hU.1, hU.2.2.1, hU.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.1⟩
  have hr : ∀ᵐ x ∂P, Rg (.flow k 0 0) (around U z) (γ x) := N43_1Fin.ae_rg_one hp hfits hs
  have hfine : ∀ᵐ x ∂P, N28_2Fin.Fine (around U z) (γ x) :=
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hs
  have hV := around_proper hU.2.2.1 z
  have hF0 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hN1 : Nonempty (Fld U) := ⟨0⟩
  let F : Ω → Ray := fun x => Ray.history (around U z) (γ x) q
  have hF : AEMeasurable F P := aemeas_history hp hfits hs q
  let K : Kernel Ray (Fld U) := condDistrib h F P
  have hK : GivenL P F h K := givenL_of_map_eq hF hh (compProd_map_condDistrib hF hh).symm
  have hone : ∀ᵐ x ∂P, ∀ (n : ℕ) (c w : ℚ × ℚ) (ρ β : ℚ), ball (rp c) ρ ⊆ points U → _ :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun c => ae_all_iff.2 fun w => ae_all_iff.2 fun ρ => ae_all_iff.2 fun β => by
      by_cases hcU : ball (rp c) ρ ⊆ points U
      · exact (one_chart (z := z) hK n q (rp c) (rp w) ρ β (chi k) hcU).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => absurd h' hcU
  filter_upwards [hr, hfine, N27_1Q14.posterior hk hU hs q hK.given, hone] with x hrx hFx hpx hox hlive
  obtain ⟨W, m, hW, hWz, hm, hlaw, hbank⟩ := hpx hlive
  refine ⟨W, m, hW, hbank, ?_⟩
  intro c w ρ β hcU hzc f hf τ hτ δ v hb hlim
  obtain ⟨n, hn⟩ := hFx.walks.level hlive
  have hrec : recOf U z n q (F x) = (q, (γ x n).absolute q) := by
    rw [← read_rec hV hrx n q]
    have hc : cap U z n q (γ x n) = q := min_eq_left hn.le
    show (cap U z n q (γ x n), (γ x n).absolute (cap U z n q (γ x n))) = _
    rw [hc]
  have hhul : hul z (recOf U z n q (F x)) = (Passage.ray U z (γ x) k θ).earlier q := by
    rw [hrec]; exact N27_3K12.hul_eq hFx hn.le
  have hWU : W ≤ U := fun v hv => by
    have : v ∈ points W := hv
    rw [hW] at this; exact this.1
  refine hox n c w ρ β hcU ?_ ?_ hzc ?_ f (by rw [hhul]; exact hf) τ hτ v fun τ' N hτ' hN => ?_
  · rw [hrec]; exact N22_1Fin.good_absolute (hrx.adm n).good q
  · rw [hrec]; exact N27_3K1.rcd_geo (hFx.walks.geo n) hn.le
  · exact ⟨0, mem_insert _ _, zero_add z⟩
  · have hfW : MapsTo f H (points W) := fun u hu => by
      rw [hW]
      exact ⟨hcU (hf.maps_ball hu).1, (hf.maps_ball hu).2⟩
    refine val_of_bank hWU hWz hm hlaw hf.diff hf.inj hfW hτ' hb fun t ht => ?_
    refine ((hlim t ht).sub_const (chi k * (N * fullTurn))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hN u hu.1]; ring

/-- **The rays of a proper window are readable.** -/
theorem readable_disc (hk : flowing k) (hU : N27_3K1.Dom U 0) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U 0) (.flow k 0 0) P z θ h γ) : ∀ᵐ x ∂P, Readable k U z θ (h x) (γ x) := by
  have hp := N26_1Fin.flow_good k hk
  have hfits : (Background.proper U 0).fits (.flow k 0 0) :=
    ⟨.inl ⟨hU.1, hU.2.2.1, hU.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.1⟩
  have hr : ∀ᵐ x ∂P, Rg (.flow k 0 0) (around U z) (γ x) := N43_1Fin.ae_rg_one hp hfits hs
  have hfine : ∀ᵐ x ∂P, N28_2Fin.Fine (around U z) (γ x) :=
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hs
  filter_upwards [hr, hfine, N27_1Q15.ae_plane hk hU hs, ae_all_iff.2 fun q : ℚ => post_disc hk hU hh hs q]
    with x h1 h2 h3 h4
  refine ⟨h2, fun q hq => ?_⟩
  obtain ⟨e, he, hc⟩ := h3 q hq
  obtain ⟨W, m, hP⟩ := h4 q hq
  have hR := N27_1Fin.reads_of_clock h1 h2 hq hc
  exact ⟨e, he, hR, readable_of_post he hR hc hP⟩

end

end IGBlueprint.Lib.N31_5Fin
