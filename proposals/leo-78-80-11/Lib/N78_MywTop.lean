import IGBlueprint.Lib.N78_MywArr
import IGBlueprint.Lib.N78_MywHed
import IGBlueprint.Lib.N78_MwdEnd
import IGBlueprint.Lib.N78_MxhAes

/-!
# Node 78.1, `cx_mass`, `ReadStepB`: `HeadStep`

`headStep`: for each level there is one prefix stop which cuts the boundary line at the end of the stub, for all witnesses. If the held path is the first one
(`j = false`), the stub is a part of the held path, it is not in the lens, and the stop is `none`. If the held path is the second one, the stop is `stopAt`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look edgeOf TipFits HeadClaim HeadStep)
open IGBlueprint.Lib.N78_Mxf (Stop Conull SameLens)
open IGBlueprint.Lib.N78_SlnFin (phys)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (ex)

local notation "I" => unitInterval

/-- What is used of a pair. -/
structure Gx (x : DirectedPair) : Prop where
  first : x.1 ∈ properCurves
  second : x.2 ∈ properCurves
  st : stubGeometry x.1
  lifts : orderedLifts (liftA x) (liftB x) x

theorem gx_ae {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) : ∀ᵐ x ∂P, Gx x := by
  filter_upwards [hP.2.1, N77_1Fin.lifts_ordered p P hP] with x a b
  exact ⟨a.1, a.2, (N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered b).1 b.1).1, b⟩

theorem full_ae {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) : ∀ᵐ x ∂P, Full (pr x j) := by
  cases j
  exacts [N78_Mxh.whole_ae measurable_fst hP.2.2.1, N78_Mxh.whole_ae measurable_snd hP.2.2.2]

theorem gx_conull {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (e : Exp) :
    Conull p P e {z | Gx z.1} := fun S => by
  have h : ∀ᵐ x ∂S.μ.map S.X, Gx x := by rw [S.law]; exact gx_ae hP
  exact ae_of_ae_map S.hX h

theorem ov {x : DirectedPair} (h : Gx x) (j : Bool) : Ov (pr x j) (pr x (!j)) := by
  cases j
  · exact h.lifts
  · exact N77_5FinFst.ord_lifts ((N77_1Fin.ordered_iff _).2 ⟨_, _, h.lifts⟩)

theorem edge_congr {l l' : Lens} (h : look l = look l') (o : OuterObservation) : edgeOf l o = edgeOf l' o := by
  unfold edgeOf; rw [h]

theorem sub_hull (A : Curve) : A.trace ⊆ stubHull A := fun _ hz h => connectedComponentIn_subset _ _ h hz

variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}

/-- The stub of a successful trial. -/
theorem suc_stub {u D : ℝ} {j : Bool} {k : ℕ} (h : Succeeds e δ u D x γ) (hk : cutLevel u D (obs e δ x γ) = k) :
    (wOf e δ u D j x γ).1.stub = orderedPrefix x.1 (u - (k : ℝ)) ∧ (orderedPrefix x.1 (u - (k : ℝ))).trace ⊆ (obs e δ x γ).region ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace := by
  have hd : DeepCut u D (obs e δ x γ) x k := by have h := h.2; rw [hk] at h; exact h
  rw [N78_Mwd.wOf_suc h _ rfl k hk.symm]
  exact ⟨(deep_cut hd).2.1, (sub_hull _).trans hd.1, hd.2.1.2.1⟩

theorem region_at (hB : Base e x γ) {j : Bool} {F B : Curve} (hF : pr x j = F) (hB' : pr x (!j) = B) (ho : Ov F B) {i : lensIdx F} {s t : ℝ}
    (S : Span (Lf F i) (lf F B) s t) (hs : pt (e.seed (!j)) ∈ phys (Lf F i)) :
    pt 0 ∉ edgeOf (Lf F i) (obs e δ x γ) ∧ ∃ θ ∈ Ioo s t, ex (lf F B) θ ∉ (obs e δ x γ).region := by
  subst hF hB'
  obtain ⟨θ, h1, -, h2⟩ := region_before (δ := δ) hB j ho S hs
  exact ⟨entry_free hB j ho hs, θ, h1, h2⟩

/-- **`HeadStep`.** -/
theorem headStep : HeadStep := by
  intro p P hp hP u hu δ hδ hδ' hT e D j
  refine ⟨{z | Gx z.1}, gx_conull hP e, ?_⟩
  filter_upwards [gx_ae hP, full_ae hP j] with x hx hF hsame k
  obtain ⟨hl, -, i, el, et, ed, hseed⟩ := seed_lens (ov hx j) hF hsame.1
  cases j with
  | false =>
    refine ⟨none, trivial, Eventually.of_forall fun h x' γ hw hk => ?_⟩
    obtain ⟨hG, hsuc, he, -⟩ := hw
    have ho : Ov (pr x false) (pr x' (!false)) := he ▸ ov hG false
    obtain ⟨s, t, S⟩ := span ho i
    obtain ⟨h1, -⟩ := region_at (δ := δ) hsuc.1 he rfl ho S hseed
    obtain ⟨h2, -, -⟩ := suc_stub (j := false) hsuc hk
    refine ⟨?_, ?_, fun h => (h rfl).elim⟩
    · show pt 0 ∉ edgeOf (N78_Mxf.lensAtSeed _ _) _
      rw [edge_congr el]; exact h1
    · rw [el, h2]
      have hsub : (orderedPrefix x'.1 (u - (k : ℝ))).trace ⊆ (pr x false).trace := by
        rw [← he]
        show _ ⊆ x'.1.trace
        rw [show orderedPrefix x'.1 (u - (k : ℝ)) = x'.1.part 0 _ from (prefix_cap hG.first hG.st _).symm]
        have hm := Ioo_subset_Icc_self (N77_5RayMeas.capTime_mem hG.st (u - (k : ℝ)))
        rw [part_sub hm]
        exact image_mono (Icc_subset_Icc_right hm.2)
      refine (eq_empty_iff_forall_notMem.2 ?_).trans (eq_empty_iff_forall_notMem.2 ?_).symm
      · rintro z ⟨hzh, hzS⟩
        exact disjoint_left.1 (N78_Mxi.phys_off (ov hx false) (Lf_inc i).1) (look_phys hzh) (hsub hzS)
      · rintro z ⟨hz, hzh⟩
        have hz : z ∈ (Curve.const (pt 0)).trace := hz
        rw [DefectA06.trace_const] at hz
        exact StrongMarkov.pt_zero_not_mem_half (hz ▸ hzh)
  | true =>
    obtain ⟨s, t, S⟩ := span (ov hx true) i
    obtain ⟨c₀, hc⟩ := first (ov hx true) S
    refine ⟨stopAt hc.fits s (u - (k : ℝ)), stopAt_good _ _ _, Eventually.of_forall fun h x' γ hw hk => ?_⟩
    obtain ⟨hG, hsuc, he, hch, hX, -⟩ := hw
    have ho : Ov (pr x true) (pr x' (!true)) := he ▸ ov hG true
    have G : Good (pr x true) (pr x' (!true)) := ⟨ho, hG.first, hG.st⟩
    obtain ⟨s', t', S'⟩ := span ho i
    obtain ⟨h1, θ, hθ, hθU⟩ := region_at (δ := δ) hsuc.1 he rfl ho S' hseed
    obtain ⟨h2, h3, h4⟩ := suc_stub (j := true) hsuc hk
    have hin := init hF (ov hx true) ho S S' fun m hm => (hch (Lf (pr x true) m) (Lf_inc m).1 (Lf_inc m).2 (fun e' =>
      hm ((fam (ov hx true) hF).inj (e'.trans ed)))).symm
    have hXe : lensPart (pr x true) (Lf (pr x true) i) (pr x' (!true)) = N78_Mxy.lineAt p true h := by
      exact (et _).symm.trans hX
    obtain ⟨m1, m2, m3⟩ := head_main G hF (s₀ := s) S' hc.fits (hc.trace.trans hin) ⟨init_zero ho S S', init_zero (ov hx true) S' S⟩ hθ hθU h3
      (by rw [← he]; exact h4)
    rw [hXe] at m1 m2 m3
    refine ⟨?_, ?_⟩
    · show Stop.alive _ (edgeOf (N78_Mxf.lensAtSeed _ _) _) _
      rw [edge_congr el]
      rcases m3 with e0 | ⟨T, e0, m4, m5, m6⟩
      · rw [e0]; exact h1
      · rw [e0]
        exact ⟨m4, disjoint_left.2 fun z hz => off_edge (m5 z hz).1 (h3 (m5 z hz).2), m6⟩
    · unfold TipFits
      rw [el, h2]
      exact ⟨m1, m2⟩

end IGBlueprint.Lib.N78_Myw
