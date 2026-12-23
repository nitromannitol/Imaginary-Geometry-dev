import IGBlueprint.Lib.N48_4FinClk
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N48_3FinEnd

/-!
# Node 48.4: the block in a disk of the past

`bwc c z`: the contour with the reversed time, with the same time of `z`. `link'`: the traversal of a disk follows the path (the proof is the
one of `N36_2Fin.link`, for one contour and one point). `exists_blk`: a disk of the past gives the data `Blk` in the time of the contour.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin

local notation "I" => unitInterval

/-- **The traversal of a disk follows the path**, one contour and one point. -/
theorem link' {c : Contour} {z : ℂ} {l : Lens} (ha : c.atArea) (hf : Extended (l.chartAt z) half (vis l z))
    (ho : l.orderedBlock z (c.side z .right)) (h5 : ∀ p, {x ∈ closure half | l.chartAt z x = p}.Countable) :
    ∃ g, Lnk (l.traversalOf z (c.side z .right)) (l.chartAt z) (fw c z) (vis l z) g := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  set a := c.side z .right with had
  set A := l.traversalOf z a with hAd
  obtain ⟨a1, a2, a3, a4⟩ : l.inCoordinates z a A := Classical.epsilon_spec h4.exists
  set S := l.hits z a with hSd
  have hSI : S ⊆ I := fun t ht => ht.1
  have hb : BddBelow S := bddBelow_Icc.mono hSI
  have hb' : BddAbove S := bddAbove_Icc.mono hSI
  have hα : sInf S ∈ I := ⟨le_csInf h1 fun t ht => (hSI ht).1, (csInf_le hb h1.some_mem).trans (hSI h1.some_mem).2⟩
  have hβ : sSup S ∈ I := ⟨(hSI h1.some_mem).1.trans (le_csSup hb' h1.some_mem), csSup_le h1 fun t ht => (hSI ht).2⟩
  have hle : sInf S ≤ sSup S := (csInf_le hb h1.some_mem).trans (le_csSup hb' h1.some_mem)
  have hlt : sInf S < sSup S := by
    refine lt_of_le_of_ne hle fun e => ?_
    have h6 : (l.block z a).trace = a.run '' Icc (sInf S) (sSup S) := N15_1.trace_part a hα.1 hle hβ.2
    rw [← e, Icc_self, image_singleton] at h6
    rw [h6] at h3
    have h7 : (vis l z).Subsingleton := fun x hx y hy => by
      have e1 := h3 ▸ subset_closure hx
      have e2 := h3 ▸ subset_closure hy
      exact (mem_singleton_iff.1 e1).trans (mem_singleton_iff.1 e2).symm
    have h8 := hf.1.2.2.1
    have n1 : pt Complex.I ∈ half := ⟨_, by show (0:ℝ) < _; simp, rfl⟩
    have n2 : pt (2 * Complex.I) ∈ half := ⟨_, by show (0:ℝ) < _; simp, rfl⟩
    have := OnePoint.coe_injective (h8.injOn n1 n2 (h7 (h8.mapsTo n1) (h8.mapsTo n2)))
    have := congrArg Complex.im this
    norm_num at this
  have hne : A.start ≠ A.finish := by rw [a1, a2]; exact OnePoint.coe_ne_infty _
  have hmap : MapsTo A.run I (closure half) := fun t ht => a3 ▸ ⟨t, ht, rfl⟩
  have hc1 : ContinuousOn (l.chartAt z ∘ A.run) I := hf.2.comp (N36_2Fin.cont A).continuousOn hmap
  obtain ⟨e, g, g1, g2, g3, g4, g5, g6⟩ := sync (fw_cont ha.1) (fw_nc ha.2.2) (side_fw c z) hα hβ hlt hc1
    (nc_comp (rep_nc hne) a3.subset h5) a4
  have hits : ∀ t : I, fw c z t ∈ vis l z ↔ (e t : ℝ) ∈ S := fun t => by
    rw [← g5]; exact ⟨fun h => ⟨(e t).2, h⟩, fun h => h.2⟩
  have himg : e '' {t : I | fw c z t ∈ vis l z} = Subtype.val ⁻¹' S := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hits x).1 hx
    · intro ht
      refine ⟨e.symm t, (hits _).2 ?_, e.apply_symm_apply t⟩
      rw [e.apply_symm_apply]; exact ht
  refine ⟨g, g1, g2, g6, fun t ht => ?_, ?_, fun s => ?_, hf.1.2.2.1, hf.2, bd_of hf (pole_vis _), a1, a2, a3⟩
  · have h7 := (hits t).1 ht
    have m1 : g 0 ≤ t := by rw [← e.le_iff_le, g3]; exact csInf_le hb h7
    have m2 : t ≤ g 1 := by rw [← e.le_iff_le, g4]; exact le_csSup hb' h7
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one' I) g2.continuousOn ⟨m1, m2⟩
    exact ⟨x, hx⟩
  · refine Cvx.preimage e.continuous e.strictMono ?_
    rw [himg]
    exact Cvx.of_closure hSI h2
  · have m1 : sInf S ≤ e (g s) := by
      have : e (g 0) ≤ e (g s) := e.monotone (g1.monotone s.2.1)
      rw [g3] at this; exact this
    have m2 : (e (g s) : ℝ) ≤ sSup S := by
      have : e (g s) ≤ e (g 1) := e.monotone (g1.monotone s.2.2)
      rw [g4] at this; exact this
    have m3 : (e (g s) : ℝ) ∈ closure S := by rw [h2]; exact ⟨m1, m2⟩
    have m4 : e (g s) ∈ closure (e '' {t : I | fw c z t ∈ vis l z}) := by
      rw [himg, closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hSI]; exact m3
    rw [e.continuous.isClosedMap.closure_image_eq_of_continuous e.continuous] at m4
    obtain ⟨x, hx, h6⟩ := m4
    rwa [← e.injective h6]

/-! ### The contour with the reversed time -/

/-- The contour with the reversed time; the time of `z` is the same. -/
def bwc (c : Contour) (z : ℂ) : Contour := ⟨fun t => c.η (2 * c.through z - t)⟩

variable {c : Contour} {z : ℂ} {l : Lens}

theorem bwc_through (hm : ∀ t, c.η t = z ↔ t = c.through z) : (bwc c z).through z = c.through z := by
  show sInf {t | c.η (2 * c.through z - t) = z} = _
  have : {t | c.η (2 * c.through z - t) = z} = {c.through z} := by
    ext t
    show c.η (2 * c.through z - t) = z ↔ t = c.through z
    rw [hm]
    constructor <;> intro h <;> linarith
  rw [this, csInf_singleton]

theorem bwc_area (ha : c.atArea) : (bwc c z).atArea := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := ha
  refine ⟨⟨h1.comp (by fun_prop), ?_, ?_⟩, fun w => ?_, fun s t hst => ?_⟩
  · exact h3.comp (show Tendsto (fun t => 2 * c.through z - t) atBot atTop from
      tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop))
  · exact h2.comp (show Tendsto (fun t => 2 * c.through z - t) atTop atBot from
      tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot))
  · obtain ⟨t, ht⟩ := h4 w
    exact ⟨2 * c.through z - t, by show c.η (2 * c.through z - (2 * c.through z - t)) = w; rw [sub_sub_cancel, ht]⟩
  · have : (bwc c z).interval s t = c.interval (2 * c.through z - t) (2 * c.through z - s) := by
      show (fun r => c.η (2 * c.through z - r)) '' Icc s t = c.η '' _
      rw [show (fun r => c.η (2 * c.through z - r)) = c.η ∘ fun r => 2 * c.through z - r from rfl, image_comp, image_const_sub_Icc]
    rw [this, h5 _ _ (by linarith)]
    congr 1; ring

theorem outward_bwc (hm : ∀ t, c.η t = z ↔ t = c.through z) : c.outward z .left = (bwc c z).side z .right := by
  have h1 : c.side z .left = (Curve.ofFun fun u => if u < 1 then pt (c.η (c.through z + Side.left.sign*u/(1-u))) else pole).rev := by
    unfold Contour.side Side.select
    exact ite_eq_left rfl
  have h2 : c.outward z .left = (c.side z .left).rev := by
    unfold Contour.outward Side.select
    exact ite_eq_left rfl
  rw [h2, h1, N6_5Fin.rev_rev, side_fw]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  unfold fw
  rw [bwc_through hm]
  show _ = if u < 1 then pt (c.η (2 * c.through z - (c.through z + u/(1-u)))) else pole
  congr 3
  simp only [Side.sign]
  ring

/-- The chart of a bounded lens at the origin has its values in the plane without the origin. -/
theorem chart_ne (hc : IsCompact (closure (points l.dom))) (hf : Extended (l.chartAt 0) half (vis l 0)) {x : Sph} (hx : x ∈ closure half) :
    ∃ w, l.chartAt 0 x = pt (Complex.exp w) := by
  have h1 : l.chartAt 0 x ∈ closure (vis l 0) := by
    have := hf.2.image_closure ⟨x, hx, rfl⟩
    rwa [hf.1.2.2.1.image_eq] at this
  have h2 : vis l 0 ⊆ (pt ∘ Complex.exp) '' closure (points l.dom) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [N34_5FinPrj.points_window] at hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hy
    exact ⟨w, subset_closure hw, by simp⟩
  have h3 := closure_minimal h2 (hc.image (OnePoint.continuous_coe.comp Complex.continuous_exp)).isClosed h1
  obtain ⟨w, -, e⟩ := h3
  exact ⟨w, e.symm⟩

/-- **A disk of the past.** -/
theorem exists_blk (ha : c.atArea) (hm : ∀ t, c.η t = 0 ↔ t = c.through 0) (hv : l.valid) (hc : IsCompact (closure (points l.dom)))
    (hf : Extended (l.chartAt 0) half (vis l 0)) (ho : l.orderedBlock 0 (c.outward 0 .left)) :
    ∃ θ, Blk c (l.chartAt 0 ∘ exchange) (points (l.window 0)) (l.lowerBlock 0 c) θ := by
  have ew := outward_bwc hm
  have eT := bwc_through hm
  set T := c.through 0 with hT
  have hcn := fib_countable hv hc 0
  obtain ⟨g, K⟩ := link' (bwc_area (z := 0) ha) hf (ew ▸ ho) hcn
  unfold Lens.lowerBlock
  rw [ew]
  set A := l.traversalOf 0 ((bwc c 0).side 0 .right) with hA
  have hne : A.start ≠ A.finish := by rw [K.start, K.finish]; exact OnePoint.coe_ne_infty _
  obtain ⟨e, he⟩ := N48_3Fin.rev_run hne
  rw [← N48_1Fin.rev_exchange]
  set a := (A.map exchange).rev with ha'
  have he' : ∀ s : I, a.run s = exchange (A.run (unitInterval.symm (e.symm s) : I)) := fun s => by
    have := he (e.symm s)
    rwa [e.apply_symm_apply] at this
  have hAc : ∀ s : I, A.run s ∈ closure half := fun s => K.trace ▸ ⟨s, s.2, rfl⟩
  have hg0 : ∀ s : I, 0 < (g s : ℝ) := fun s => by
    refine lt_of_le_of_ne (g s).2.1 fun h => ?_
    obtain ⟨w, hw⟩ := chart_ne hc hf (hAc s)
    have h1 := K.eq s
    rw [hw, ← h, fw_lt zero_lt_one, eT, zero_div, add_zero] at h1
    have h2 : Complex.exp w = c.η (2 * T - T) := OnePoint.coe_injective h1
    rw [show 2 * T - T = T by ring, (hm T).2 rfl] at h2
    exact Complex.exp_ne_zero _ h2
  have hg1 : ∀ s : I, (g s : ℝ) < 1 := fun s => by
    refine lt_of_le_of_ne (g s).2.2 fun h => ?_
    obtain ⟨w, hw⟩ := chart_ne hc hf (hAc s)
    have h1 := K.eq s
    rw [hw, h, fw_one] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hE : ∀ s : I, l.chartAt 0 (A.run s) = pt (c.η (T - g s / (1 - g s))) := fun s => by
    rw [K.eq s, fw_lt (hg1 s), eT]
    show pt (c.η (2 * T - (T + _))) = _
    rw [show 2 * T - (T + (g s:ℝ) / (1 - g s)) = T - g s / (1 - g s) by ring]
  set v : I → I := fun s => unitInterval.symm (e.symm s) with hvd
  have hva : StrictAnti v := fun s t hst => unitInterval.symm_lt_symm.2 (e.symm.strictMono hst)
  have hvc : Continuous v := unitInterval.continuous_symm.comp e.symm.continuous
  have hvs : ∀ x : I, v (e (unitInterval.symm x)) = x := fun x => by
    show unitInterval.symm (e.symm (e (unitInterval.symm x))) = x
    rw [e.symm_apply_apply, unitInterval.symm_symm]
  have mex := N16_1Fin.mob_exchange
  have hpre := mex.pre hf
  refine ⟨fun s => T - g (v s) / (1 - g (v s)), ?_⟩
  refine ⟨(l.window 0).2, fun s t hst => ?_, ?_, fun s => ?_, fun t ht hC => ?_, fun s => ?_, hpre.1, hpre.2, fun x hx h => ?_, fun p => ?_, ?_,
    ?_, fun s t hst => ?_⟩
  · have := inv_lt (K.mono (hva hst)) (hg1 (v s))
    show T - _ < T - _
    linarith
  · have h1 : Continuous fun s : I => (g (v s) : ℝ) := continuous_subtype_val.comp (K.cont.comp hvc)
    exact continuous_const.sub (h1.div (continuous_const.sub h1) fun s => by have := hg1 (v s); linarith)
  · show l.chartAt 0 (exchange (a.run s)) = _
    rw [he', N3_2.exchange_exchange]
    exact hE _
  · have h0 : 0 ≤ T - t := sub_nonneg.2 ht
    obtain ⟨m1, m2⟩ := usr_mem h0
    have h1 : fw (bwc c 0) 0 (usr (T - t)) = pt (c.η t) := by
      rw [fw_lt m2, usr_inv h0, eT]
      show pt (c.η (2 * T - (T + (T - t)))) = _
      rw [show 2 * T - (T + (T - t)) = t by ring]
    obtain ⟨x, hx⟩ := K.ran ⟨_, m1⟩ (by show fw (bwc c 0) 0 (usr (T - t)) ∈ _; rw [h1]; exact ⟨_, hC, rfl⟩)
    refine ⟨e (unitInterval.symm x), ?_⟩
    show T - (g (v (e (unitInterval.symm x))) : ℝ) / (1 - g (v (e (unitInterval.symm x)))) = t
    rw [hvs, hx]
    show T - usr (T - t) / (1 - usr (T - t)) = t
    rw [usr_inv h0]; ring
  · have := div_pos (hg0 (v s)) (sub_pos.2 (hg1 (v s)))
    show T - _ < T
    linarith
  · have h1 := K.bd _ (mex.closed hx) h
    have := mex.half.mapsTo h1
    rwa [N3_2.exchange_exchange] at this
  · refine ((hcn p).image exchange).mono ?_
    rintro x ⟨hx, h⟩
    exact ⟨exchange x, ⟨mex.closed hx, h⟩, N3_2.exchange_exchange x⟩
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨r, hr, rfl⟩
      have := he' ⟨r, hr⟩
      rw [this]
      exact mex.closed (hAc _)
    · obtain ⟨r, hr, h⟩ : exchange x ∈ A.trace := K.trace.symm ▸ mex.closed hx
      refine ⟨_, (e (unitInterval.symm ⟨r, hr⟩)).2, ?_⟩
      rw [he']
      show exchange (A.run (v (e (unitInterval.symm ⟨r, hr⟩)))) = x
      rw [hvs]
      show exchange (A.run r) = x
      rw [h, N3_2.exchange_exchange]
  · have := he' 0
    rw [map_bot e.symm |> fun h => (show e.symm 0 = 0 from h), unitInterval.symm_zero] at this
    show a.run ((0:I):ℝ) = _
    rw [this, show A.run ((1:I):ℝ) = pole from K.finish, N17_2Ends.exchange_pole]
  · have h1 : v t < v s := hva hst
    obtain ⟨x, x1, x2⟩ := exists_between h1
    obtain ⟨y, ⟨y1, y2⟩, hy⟩ := mem_closure_iff.1 (K.ends x) (Ioo (g (v t)) (g (v s))) isOpen_Ioo ⟨K.mono x1, K.mono x2⟩
    obtain ⟨w, rfl⟩ := K.ran y hy
    have w1 := K.mono.lt_iff_lt.1 y1
    have w2 := K.mono.lt_iff_lt.1 y2
    refine ⟨e (unitInterval.symm w), ?_, ?_, ?_⟩
    · exact hva.lt_iff_gt.1 (by rw [hvs]; exact w2)
    · exact hva.lt_iff_gt.1 (by rw [hvs]; exact w1)
    · rw [he']
      show exchange (A.run (v (e (unitInterval.symm w)))) ∈ _
      rw [hvs]
      refine mex.half.mapsTo (K.bd _ (hAc w) ?_)
      rw [K.eq w]; exact hy

end IGBlueprint.Lib.N48_4Fin
