import IGBlueprint.Lib.N47_4FinMov
import IGBlueprint.Lib.N47_4FinTrs

/-!
# Node 47.4: the last cell of the limit and of a late band

`end_cell`: the last cell of a late band lies in the last cell of the limit, and contains it off a small half-disc of its chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (edge_free contact_on contact_of front_cases across_open across_sub open_sub)

theorem far_conn {r : ℝ} (hr : 0 < r) : IsPreconnected (H ∩ {z : ℂ | r < ‖z‖}) := by
  have h1 : H ∩ {z : ℂ | r < ‖z‖} = (fun p : ℝ × ℝ => (Real.exp p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi (Real.log r) ×ˢ Ioo 0 Real.pi) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have h0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
      refine ⟨(Real.log ‖z‖, z.arg), ⟨Real.log_lt_log hr hz', ?_, ?_⟩, ?_⟩
      · exact (Complex.arg_nonneg_iff.2 (le_of_lt hz)).lt_of_ne fun e => by
          have := (Complex.arg_eq_zero_iff.1 e.symm).2
          exact absurd (show (0 : ℝ) < z.im from hz) (by rw [this]; exact lt_irrefl _)
      · exact (Complex.arg_le_pi z).lt_of_ne fun e => by
          have := (Complex.arg_eq_pi_iff.1 e).2
          exact absurd (show (0 : ℝ) < z.im from hz) (by rw [this]; exact lt_irrefl _)
      · show ((Real.exp (Real.log ‖z‖) : ℝ) : ℂ) * _ = z
        rw [Real.exp_log (norm_pos_iff.2 h0)]
        exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have e1 : ‖(Real.exp p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ = Real.exp p.1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine ⟨?_, ?_⟩
      · show 0 < ((Real.exp p.1 : ℂ) * Complex.exp (p.2 * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
      · show r < ‖_‖
        rw [e1, ← Real.log_lt_iff_lt_exp hr]; exact h1
  rw [h1]
  exact ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected.image _ (by fun_prop)

namespace Bnd

variable {K : ℝ} {Z Y : BankPair} {X X' : Curve} {τ τ' : Sph} {V : Region} (h : Bnd K Z X τ)
include h

theorem contact_move (h' : Bnd K Y X' τ') (hV : V ⊆ disc) (hJ : ∀ s, Joined V (Z s) (Y s)) {w : Sph} (hw : w ∈ Z.contacts) (hn : w ∉ disc) :
    w ∈ Y.contacts := by
  have h3 : ∀ s, w ∈ (Y s).trace := fun s => by
    obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (h'.simple s) (hJ s)
    exact hφ.trace (contact_on s hw) fun hh => hn (hV hh)
  exact ⟨h3 .left, h3 .right⟩

theorem trace_move (h' : Bnd K Y X' τ') (hJ : ∀ s, Joined V (Z s) (Y s)) {s : Side} {w : Sph} (hw : w ∈ (Z s).trace) (hn : w ∉ V) :
    w ∈ (Y s).trace := by
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (h'.simple s) (hJ s)
  exact hφ.trace hw hn

theorem start_mem (h' : Bnd K Y X' τ') (hJ : ∀ s, Joined V (Z s) (Y s)) : τ ∈ V := by
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple .left) (h'.simple .left) (hJ .left)
  rw [← h.start .left]; exact hφ.inc 0 ⟨le_rfl, hφ.ha.1.le⟩

omit h in
theorem rim_of {s : Side} {w : Sph} (hw : w ∈ (Z s).trace) : w ∈ Z.rim := by cases s; exacts [Or.inl hw, Or.inr hw]

end Bnd

/-- The last cell of the late band against the last cell of the limit. -/
structure Ends (Z Y : BankPair) (T T' : Chamber) (τ' : Sph) (f : SphereMap) (r : ℝ) : Prop where
  mem : T' ∈ Y.disks
  leave : T'.leave = τ'
  enter : T'.enter = T.enter
  sub : T'.U ⊆ T.U
  big : ∀ z ∈ H, r < ‖z‖ → f (pt z) ∈ T'.U
  edge : ∀ s : Side, ∀ x ∈ s.ray, r < |x| → f (realPt x) ∈ (Y.across T' s).openTrace

/-- **The last cell of a late band.** -/
theorem end_cell {K : ℝ} {Z Y : BankPair} {X X' : Curve} {τ τ' : Sph} {V : Region} (h : Bnd K Z X τ) (h' : Bnd K Y X' τ') {T : Chamber} (hT : T ∈ Z.disks)
    (hTl : T.leave = τ) {f : SphereMap} (hf : Z.fits T f) {r : ℝ} (hr : 0 < r) (hV : V ⊆ disc)
    (hVf : ∀ z ∈ closure H, f (pt z) ∈ V → ‖z‖ ≤ r) (hJ : ∀ s, Joined V (Z s) (Y s)) (hs : Y.closed ⊆ Z.closed)
    (hm : ∃ z ∈ H, r < ‖z‖ ∧ f (pt z) ∈ Y.closed) : ∃ T', Ends Z Y T T' τ' f r := by
  obtain ⟨hf1, hf2⟩ := hf
  have hJ' : ∀ s, Joined V (Y s) (Z s) := fun s => (hJ s).symm
  have fcts : ContinuousOn f (closure half) := hf1.1.1.2
  have fin : ∀ z ∈ H, f (pt z) ∈ T.U := fun z hz => hf1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hZocc : T.U ⊆ Z.occupied := fun x hx => mem_iUnion₂.2 ⟨T, hT, hx⟩
  set S : Set Sph := (f ∘ pt) '' (H ∩ {z : ℂ | r < ‖z‖}) with eS
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcomp : ContinuousOn (f ∘ pt) (closure H) := fcts.comp hpt.continuousOn fun z hz => N47_2FinLaw.pt_cl hz
  have hSc : IsPreconnected S := (far_conn hr).image _ (hcomp.mono fun z hz => subset_closure hz.1)
  have hSrim : Disjoint S Y.rim := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ hw
    have hn : f (pt z) ∉ V := fun hh => absurd (hVf z (subset_closure hz) hh) (not_le.2 hz')
    have h1 : f (pt z) ∈ Z.rim := by
      rcases hw with hw | hw
      · exact Or.inl (h'.trace_move h hJ' (s := .left) hw hn)
      · exact Or.inr (h'.trace_move h hJ' (s := .right) hw hn)
    exact Set.disjoint_left.1 h.occ_rim (hZocc (fin z hz)) h1
  obtain ⟨z₀, hz₀, hr₀, hc₀⟩ := hm
  have hw₀ : f (pt z₀) ∈ S := ⟨z₀, ⟨hz₀, hr₀⟩, rfl⟩
  have hw₀' : f (pt z₀) ∈ Y.occupied := hc₀.resolve_right fun hh => Set.disjoint_left.1 hSrim hw₀ hh
  have hYo : IsOpen Y.occupied := isOpen_biUnion fun C hC => (Bnd.cell_open hC).1
  have hSocc : S ⊆ Y.occupied := by
    refine hSc.subset_left_of_subset_union hYo (v := Y.closedᶜ) h'.band.1.2.2.2.2.2.2.2.2.2.2.1.isOpen_compl ?_ (fun x hx => ?_) ⟨_, hw₀, hw₀'⟩
    · exact Set.disjoint_left.2 fun x hx hx' => hx' (Or.inl hx)
    · by_cases hx' : x ∈ Y.closed
      · exact Or.inl (hx'.resolve_right fun hh => Set.disjoint_left.1 hSrim hx hh)
      · exact Or.inr hx'
  obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw₀'
  have hSC : S ⊆ C.U := h'.one_cell hSc hSocc hC hw₀ hwC
  have hYZ : Y.occupied ⊆ Z.occupied := h.occ_sub hs
  have hCsub : C.U ⊆ T.U := h.one_cell (Bnd.cell_open hC).2 (fun x hx => hYZ (mem_iUnion₂.2 ⟨C, hC, hx⟩)) hT hwC (fin z₀ hz₀)
  have hCl : C.leave = τ' := by
    by_contra hne
    have h1 : C.leave ∉ disc := fun hd => hne (h'.inner hC.2.1 hd)
    obtain ⟨h2, -⟩ := h'.move h hV hJ' hC h1
    have h3 : C ≠ T := fun e => h1 (by rw [e, hTl]; exact h.mem)
    exact Set.disjoint_left.1 (h.band.1.2.2.2.2.1 C h2 T hT h3) hwC (fin z₀ hz₀)
  have hclS : ∀ z ∈ closure H, r < ‖z‖ → f (pt z) ∈ closure C.U := fun z hz hz' => by
    have h1 : z ∈ closure (H ∩ {z : ℂ | r < ‖z‖}) := (isOpen_lt continuous_const continuous_norm).closure_inter ⟨hz, hz'⟩
    exact closure_mono hSC ((hcomp z hz).mono (inter_subset_left.trans subset_closure) |>.mem_closure_image h1)
  have hCrim : ∀ {w}, w ∈ Z.rim → w ∉ C.U := fun {w} hw hh => Set.disjoint_left.1 h.occ_rim (hZocc (hCsub hh)) hw
  have hCo := (Bnd.cell_open hC).1
  have hτV : τ' ∈ V := h'.start_mem h hJ'
  refine ⟨C, hC, hCl, ?_, hCsub, fun z hz hz' => hSC ⟨z, ⟨hz, hz'⟩, rfl⟩, fun s x hx hx' => ?_⟩
  · have h1 : T.enter ∉ disc := h.enter_off hT
    have h2 : T.enter ∈ Y.contacts := h.contact_move h' hV hJ hT.1 h1
    have h3 : T.enter ∈ closure C.U := by
      have h4 : pole ∈ closure (pt '' (H ∩ {z : ℂ | r < ‖z‖})) := by
        rw [mem_closure_iff_nhdsWithin_neBot]
        have h5 : Tendsto (fun t : ℝ => pt ((t : ℂ) * Complex.I)) atTop (𝓝[pt '' (H ∩ {z : ℂ | r < ‖z‖})] pole) := by
          have hn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * Complex.I‖ = t := fun t ht => by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h6 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (coclosedCompact ℂ) := by
              rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
              refine tendsto_id.congr' ?_
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hn t ht).symm
            exact OnePoint.tendsto_coe_infty.comp h6
          · filter_upwards [eventually_gt_atTop r] with t ht
            have ht0 := hr.trans ht
            exact ⟨_, ⟨by show 0 < ((t : ℂ) * Complex.I).im; simpa using ht0, by show r < ‖_‖; rw [hn t ht0]; exact ht⟩, rfl⟩
        exact h5.neBot
      have h5 : pole ∈ closure half := N17_2Chart.pole_mem
      have h6 := ((fcts pole h5).mono (show pt '' (H ∩ {z : ℂ | r < ‖z‖}) ⊆ closure half by
        rintro _ ⟨z, hz, rfl⟩; exact N47_2FinLaw.pt_cl (subset_closure hz.1))).mem_closure_image h4
      rw [hf1.1.2.2, ← image_comp] at h6
      exact closure_mono hSC h6
    have h4 : T.enter ∈ frontier C.U := by
      rw [hCo.frontier_eq]; exact ⟨h3, hCrim (Or.inl hT.1.1)⟩
    rcases front_cases hC h4 with e | e | ⟨s, e⟩
    · exact absurd (by rw [e, hCl]; exact h'.mem) h1
    · exact e.symm
    · exact absurd h2 (edge_free h'.simple h'.order hC e)
  · have hp : f (realPt x) ∈ (Z.across T s).openTrace := by rw [← hf2 s]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hpZ : f (realPt x) ∈ (Z s).trace := across_sub hT (open_sub _ hp)
    have hxc : (x : ℂ) ∈ closure H := N47_2FinLaw.real_cl x
    have hxn : r < ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hpV : f (realPt x) ∉ V := fun hh => absurd (hVf x hxc hh) (not_le.2 hxn)
    have hpY := h.trace_move h' hJ hpZ hpV
    have hpc : f (realPt x) ∉ Z.contacts := edge_free h.simple h.order hT hp
    have hpτ : f (realPt x) ≠ τ' := fun e => hpV (e ▸ hτV)
    have hpcY : f (realPt x) ∉ Y.contacts := fun hh => by
      have h1 : f (realPt x) ∉ disc := fun hd => hpτ (h'.inner hh hd)
      exact hpc (h'.contact_move h hV hJ' hh h1)
    have h4 : f (realPt x) ∈ frontier C.U := by
      rw [hCo.frontier_eq]; exact ⟨hclS x hxc hxn, hCrim (Bnd.rim_of hpZ)⟩
    rcases front_cases hC h4 with e | e | ⟨s', e⟩
    · exact absurd (e.trans hCl) hpτ
    · exact absurd (e ▸ hC.1) hpcY
    · by_cases hss : s = s'
      · rw [hss]; exact e
      · exact absurd (contact_of hpY (across_sub hC (open_sub _ e)) hss) hpcY

end IGBlueprint.Lib.N47_4Fin
