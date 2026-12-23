import IGBlueprint.Lib.N42_1FinTerm
import IGBlueprint.Lib.N42_1FinSkel
import IGBlueprint.Lib.N43_1FinPre
import IGBlueprint.Lib.N62_4StoppedLift
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 42.2: the retained field is the first field read in the retained chart

`Read422 k f q h h'`: the field `h'` is the field `h` read in the chart `f`, with the branch of the
argument of the derivative which tends to `0` at the real points whose image is real and off `q`.
`read_path`: along a good path of states, the current field is the first field read in the current
chart. The proof is by steps: a flow piece adds the logarithmic term of its own inverse map, which
tends to `0` at the real points that are still alive; a walk piece is a translation.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N6_4Fin InteractingSLE
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

/-- The field `h'` is `h` read in the chart `f`, with the argument normalised at the real points
whose image is real and off `q`. -/
def Read422 (k : ℝ) (f : SphereMap) (q : Curve) (h h' : HField) : Prop :=
  ∃ α : ℂ → ℝ, Lift IGBlueprint.H (localCoord f) α ∧
    (∀ s : Side, ∀ x ∈ s.ray, ∀ y : ℝ, f (realPt x) = realPt y → realPt y ∉ q.trace →
      Tendsto α (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)) ∧
    h' = pullAdd hWin (localCoord f) (fun z => -(chi k * α z)) h

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem read_translate (h : HField) :
    Read422 k (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) h
      (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h) := by
  refine ⟨fun _ => 0, ⟨continuousOn_const, fun z _ => ?_⟩, fun _ _ _ _ _ _ => tendsto_const_nhds, ?_⟩
  · have e : deriv (localCoord (translate ((0 : ℝ) : ℂ))) z = 1 := by
      have : localCoord (translate ((0 : ℝ) : ℂ)) = fun z => z + ((0 : ℝ) : ℂ) := rfl
      rw [this, deriv_add_const, deriv_id'']
    rw [e]
    refine ⟨one_ne_zero, ?_⟩
    simp [cis]
  · refine pullAdd_congr (fun _ _ => rfl) (fun z _ => ?_) h
    simp

/-- The inverse map near a real point which it sends to a real point. -/
theorem cut_tendsto {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} (h : Cut W t A Z) {u y : ℝ}
    (he : Z (realPt u) = realPt y) :
    Tendsto (fwdMapInv W t) (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) := by
  have h1 : Tendsto pt (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (h.chart _ (N7_3Fin.realPt_mem u)).tendsto.comp h1
  rw [he] at h2
  have h3 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp h2
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
    (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cont h.zero h.pos.le hw).1⟩
  refine h3.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (Z (pt w)) = _
  rw [h.inv w hw]
  rfl

/-- The inverse map and its logarithmic term near a real point off the piece. -/
theorem piece_limit {w : Word} {a : Stage} (hr : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life)
    {x y : ℝ} (he : a.zipChart t (realPt x) = realPt y)
    (hy : realPt y ∉ (a.segment t).trace) :
    Tendsto (a.unzip t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) ∧
      Tendsto (N37_3.logTerm a.toDrive.realDriver t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · obtain rfl : (0 : ℝ≥0) = t := h0
    have h1 : ∀ z ∈ IGBlueprint.H, a.unzip 0 z = z := fun z hz =>
      InteractingSLE.fwdMapInv_zero_time hW hW0 hz
    have hxy : x = y := by
      rw [zipChart_zero hr (N7_3Fin.realPt_mem x)] at he
      exact Complex.ofReal_injective (OnePoint.coe_injective he)
    subst hxy
    refine ⟨tendsto_id.congr' (eventually_nhdsWithin_of_forall fun z hz => (h1 z hz).symm), ?_⟩
    refine tendsto_const_nhds.congr fun z => ?_
    unfold N37_3.logTerm logDerivFwd
    simp
  · obtain ⟨b, hb, hbW, hbη, hbZ, hbs, -⟩ := hr.exists_fine h0 ht
    have hcut := cut_of hb.good h0
    have htr := StrongMarkov.trace_segment hb.good h0
    have e : b.toDrive.realDriver = a.toDrive.realDriver := by
      unfold Drive.realDriver
      rw [hbW]
    rw [← hbs, htr] at hy
    rw [← hbZ] at he
    have h2 := cut_tendsto hcut he
    have hy0 : y ≠ 0 := by
      rintro rfl
      refine hy ⟨0, ⟨0, ⟨le_rfl, bot_le⟩, hb.good.1.1.1⟩, ?_⟩
      show pt 0 = pt ((0 : ℝ) : ℂ)
      rw [Complex.ofReal_zero]
    have hal := hcut.live hy0 (fun h => hy ⟨_, h, rfl⟩) (hcut.clos he)
    rw [e] at h2 hal
    obtain ⟨v, hv⟩ := hal
    exact ⟨h2, (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hW t.coe_nonneg hv).comp h2⟩

/-- **One flow piece.** -/
theorem Read422.flow {f : SphereMap} {q : Curve} {h' : HField} (hR : Read422 k f q h h')
    (hG : Geo f q) (hf : Hol f) {w : Word} {a : Stage} (hr : Reg w a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) :
    Read422 k (f ∘ a.zipChart t) (q.join ((a.segment t).map f)) h (a.active k h' t) := by
  obtain ⟨α, hα, hα0, rfl⟩ := hR
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  obtain ⟨h1, h2, h3, h4⟩ := hr.unzip ht
  have hu : Conf (a.unzip t) := ⟨h2, h4, h3⟩
  have hc := hG.conf hf
  have hlog := N37_3.continuousOn_logTerm hW hW0 t.coe_nonneg
  have hL : Lift IGBlueprint.H (a.unzip t) fun z => -N37_3.logTerm a.toDrive.realDriver t z := by
    refine ⟨hlog.neg, fun z hz => ?_⟩
    have hd := (N6_4.hasDerivAt_fwdMapInv' hW hW0 t.coe_nonneg hz).deriv
    have := N4_5X.argOf_exp (-logDerivFwd a.toDrive.realDriver t (a.unzip t z))
    rw [Complex.neg_im] at this
    exact hd ▸ this
  have heq : EqOn (localCoord f ∘ a.unzip t) (localCoord (f ∘ a.zipChart t)) IGBlueprint.H :=
    fun z hz => (localCoord_comp h1 hz).symm
  have hcomp := N14_1.lift_comp_on (D := IGBlueprint.H) (U := IGBlueprint.H) hWin.isOpen hWin.isOpen
    hc.hol hu.hol hu.maps hα hL
  have hsseg : (a.segment t).trace ⊆ closure half ∧ (a.segment t).start = pt 0 := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
    · obtain rfl : (0 : ℝ≥0) = t := h0
      rw [StrongMarkov.segment_zero hr.gen]
      constructor
      · rintro _ ⟨r, hr', rfl⟩
        have : StrongMarkov.c0.run r = pt 0 := by
          show (Curve.ofFun fun _ => pt 0).run r = _
          have h5 : (Curve.const (pt 0)).run r ∈ (Curve.const (pt 0)).trace := ⟨r, hr', rfl⟩
          rw [N7_4.curve_trace_const] at h5
          exact h5
        rw [this]
        exact N17_2Chart.pt_zero_mem
      · exact N7_4.curve_start_eq_run_zero _ |>.trans (by
          have h5 : (Curve.const (pt 0)).run 0 ∈ (Curve.const (pt 0)).trace :=
            ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          rw [N7_4.curve_trace_const] at h5
          exact h5)
    · exact ⟨(hr.geo h0 ht).sub, (hr.geo h0 ht).start⟩
  have hcpt : IsCompact (closure half) := isClosed_closure.isCompact
  refine ⟨fun z => α (a.unzip t z) + -N37_3.logTerm a.toDrive.realDriver t z,
    ⟨hcomp.1, fun z hz => ?_⟩, fun s x hx y hy hyq => ?_, ?_⟩
  · have e := (heq.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hz)).deriv_eq
    rw [← e]
    exact hcomp.2 z hz
  · -- the point below the current piece
    have hjoin : q.finish = ((a.segment t).map f).start := by
      rw [N7_4.start_map_of_continuousOn hcpt hsseg.1 hG.cont, hsseg.2, hG.tip]
    have htr : (q.join ((a.segment t).map f)).trace = q.trace ∪ f '' (a.segment t).trace := by
      rw [N7_3Fin.trace_join hjoin, N4_1.trace_map_compact hcpt hsseg.1 hG.cont]
    rw [htr] at hyq
    have hyq1 : realPt y ∉ q.trace := fun h => hyq (Or.inl h)
    have hnot : a.zipChart t (realPt x) ∉ (a.segment t).trace := fun h =>
      hyq (Or.inr ⟨_, h, hy⟩)
    have hreal : ∃ x' ∈ s.ray, a.zipChart t (realPt x) = realPt x' := by
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
      · obtain rfl : (0 : ℝ≥0) = t := h0
        exact ⟨x, hx, zipChart_zero hr (N7_3Fin.realPt_mem x)⟩
      · rcases (hr.geo h0 ht).bd s x hx with h5 | h5
        · exact absurd h5 hnot
        · exact h5
    obtain ⟨x', hx', hxx⟩ := hreal
    rw [hxx] at hnot
    obtain ⟨l1, l2⟩ := piece_limit hr ht hxx hnot
    have hfx : f (realPt x') = realPt y := by rw [← hxx]; exact hy
    have := ((hα0 s x' hx' y hfx hyq1).comp l1).add l2.neg
    simpa using this
  · show pullAdd hWin (a.unzip t)
      (fun z => chi k * N37_3.logTerm a.toDrive.realDriver t z) _ = _
    have ha : ContinuousOn (fun z => -(chi k * α z)) IGBlueprint.H := (continuousOn_const.mul hα.1).neg
    have hb : ContinuousOn (fun z => chi k * N37_3.logTerm a.toDrive.realDriver t z) IGBlueprint.H :=
      continuousOn_const.mul hlog
    rw [hc.pullAdd_comp hu ha hb]
    refine pullAdd_congr heq (fun z _ => ?_) h
    simp only
    ring

/-- **One walk piece.** -/
theorem Read422.walk {f : SphereMap} {q q' : Curve} {h' : HField} (hR : Read422 k f q h h')
    (hG : Geo f q) (hf : Hol f) (e : ℝ) (hsub : q.trace ⊆ q'.trace) :
    Read422 k (f ∘ translate (e : ℂ)) q' h
      (pullAdd hWin (fun z => z + (e : ℂ)) (fun _ => 0) h') := by
  obtain ⟨α, hα, hα0, rfl⟩ := hR
  have hc := hG.conf hf
  have hu := conf_shift e
  have hL : Lift IGBlueprint.H (fun z => z + (e : ℂ)) fun _ => 0 := by
    refine ⟨continuousOn_const, fun z _ => ?_⟩
    rw [deriv_add_const, deriv_id'']
    refine ⟨one_ne_zero, ?_⟩
    simp [cis]
  have hcomp := N14_1.lift_comp_on (D := IGBlueprint.H) (U := IGBlueprint.H) hWin.isOpen hWin.isOpen
    hc.hol hu.hol hu.maps hα hL
  have heq : localCoord f ∘ (fun z => z + (e : ℂ)) = localCoord (f ∘ translate (e : ℂ)) := rfl
  rw [heq] at hcomp
  refine ⟨_, hcomp, fun s x hx y hy hyq => ?_, ?_⟩
  · have hy' : f (realPt (x + e)) = realPt y := by
      rw [← hy]
      show f (pt ((x + e : ℝ) : ℂ)) = f (pt ((x : ℂ) + (e : ℂ)))
      rw [Complex.ofReal_add]
    have hxe : x + e ≠ 0 := by
      intro h1
      refine hyq (hsub ?_)
      rw [← hy', h1, show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero, hG.tip]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨s', hs'⟩ := exists_side hxe
    have h1 := hα0 s' (x + e) hs' y hy' fun h => hyq (hsub h)
    have h2 : Tendsto (fun z : ℂ => z + (e : ℂ)) (𝓝[IGBlueprint.H] (x : ℂ))
        (𝓝[IGBlueprint.H] ((x + e : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hu.maps hz⟩
      rw [Complex.ofReal_add]
      exact ((continuous_id.add continuous_const).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    simpa using (h1.comp h2).add (tendsto_const_nhds (x := (0 : ℝ)))
  · have ha : ContinuousOn (fun z => -(chi k * α z)) IGBlueprint.H :=
      (continuousOn_const.mul hα.1).neg
    rw [hc.pullAdd_comp hu ha continuousOn_const]
    refine pullAdd_congr (fun _ _ => rfl) (fun z _ => ?_) h
    simp

/-- **Along a good path of states the current field is the first field read in the current chart.** -/
theorem read_path (hp : Path k b u h) (n : ℕ)
    (hd : (Outward.atStage k b u h n).state.done = false) :
    Read422 k (Outward.atStage k b u h n).state.chart (Outward.atStage k b u h n).state.past h
      (Outward.atStage k b u h n).state.h := by
  induction n with
  | zero => exact read_translate h
  | succ n ih =>
    have hst := hp.st n
    have hl := hp.launch n
    rw [atStage_succ] at hd ⊢
    set c := Outward.atStage k b u h n
    by_cases he : c.ended u
    · rw [step_ended he] at hd ⊢
      exact ih hd
    obtain ⟨hd0, i, hi, hidx⟩ := exists_turn he
    obtain ⟨hfit, hhol⟩ := hst.live hd0
    have hR := ih hd0
    have hcpt : IsCompact (closure half) := isClosed_closure.isCompact
    by_cases hr : c.state.runs k i.θ
    · rw [step_flow he hidx hr] at hd ⊢
      have hs := (hl i hidx hr).ok
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
          rw [ENNReal.coe_toNNReal ht.ne]
          exact min_le_right _ _
        exact hR.flow hfit.geo hhol hs.reg ht'
      · rw [flow_top ht] at hd
        exact Bool.noConfusion hd
    · rw [step_walk he hidx hr] at hd ⊢
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        refine hR.walk hfit.geo hhol _ ?_
        have h1 := N7_4.linePiece_trace_sub_closure_half 0 (wend c k i)
        have h2 : c.state.past.finish = ((linePiece 0 (wend c k i)).map c.state.chart).start := by
          rw [N7_4.start_map_of_continuousOn hcpt h1 hfit.geo.cont, N7_4.linePiece_start,
            show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero, hfit.geo.tip]
        rw [N7_3Fin.trace_join h2]
        exact subset_union_left
      · rw [walk_top ht] at hd
        exact Bool.noConfusion hd

end IGBlueprint.Lib.N42_2
