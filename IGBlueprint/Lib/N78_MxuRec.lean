import IGBlueprint.Lib.N78_MxuLaw
import IGBlueprint.Lib.N78_MvmRec
import IGBlueprint.Lib.N78_MvaAsm
import IGBlueprint.Lib.N78_MvaFin
import IGBlueprint.Lib.N78_MvpFin

/-!
# Node 78.1, `StopStep`: the record of the three lines and the stopped head

`head_rec`: the three lines and the head of the boundary line, stopped at the first hit of the three lines, are one record with a density, with the values
of the word on the walls. `head_sides`: the clauses at the boundary line (as `N78_Mvk.cutSidesStep_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Mvk
open IGBlueprint.Lib.N78_Mct (SetRec Loc setRec_trace)

attribute [local instance] CurveBorel.sph_secondCountable

/-- The record: the three lines and the head, stopped at the three lines. -/
def headRec (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (S : PrefixStop) (h : HField) : (Ray × Curve × Ray) × Curve :=
  (three p j σ zm zh Cn h, (headOf S (graphPath p.q (movingWord p j) h)).through (triSet zm zh (three p j σ zm zh Cn h)))

section Record

variable {p : PairParameters} (j σ : Bool) {zm zh : ℂ} {Cn : HField → Curve} {S : PrefixStop}

theorem headRec_meas (hS : S.Valid) (hCn : Measurable Cn) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) : Measurable (headRec p j σ zm zh Cn S) := by
  have hK := three_meas hp j σ hm hh hCn
  exact hK.prodMk (N78_Mct.stop_meas (D := triSet zm zh) (setRec_triSet zm zh) hK ((head_meas hS).comp (N78_Msp.graphStep p hp j).1))

/-- **The record**, with a density as harmonic part and the values of the word on the walls. -/
theorem head_rec (hS : S.Valid) (hJ : JoinReadStep) (hCn : Measurable Cn) (hk : ThreeKern p j σ zm zh Cn) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) :
    ∃ g, Rec ((movingWord p j).field p.q) (headRec p j σ zm zh Cn S) (cutSet zm zh) g ∧
      ∀ᵐ h ∂(movingWord p j).field p.q, WallValues p.q (movingWord p j) (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h)) := by
  have hq := hp.1
  have hl := N78_Moc.moving_legal hp j
  have hrd := N78_Mst.moving_ready p hp j
  have hG := N78_Msp.graphStep p hp j
  have hP : IsProbabilityMeasure (gffLaw hWin ((movingWord p j).mean p.q)) := N15_8Fin.isProb_field p.q (movingWord p j)
  have hK := three_meas hp j σ hm hh hCn
  have hW : Measurable fun h => headOf S (graphPath p.q (movingWord p j) h) := (head_meas hS).comp hG.1
  obtain ⟨T, k⟩ := hk.1
  obtain ⟨g₀, R₀, -⟩ := rec_of_kern (S := threeSet zm zh) hK (fun O hO => threeSet_meas zm zh hO) (three_open zm zh) k hk.2
  have hthin : ∀ᵐ h ∂(movingWord p j).field p.q, ThinIn (headOf S (graphPath p.q (movingWord p j) h)).finiteTrace := by
    filter_upwards [graph_thin hq.1 hq.2 hrd hG] with h a
    exact ThinIn.mono (preimage_mono (prefix_trace (head_prefix hS _))) a
  have hJt : ∀ F, IsClosed F → Loc ((movingWord p j).mean p.q)
      (fun h => (three p j σ zm zh Cn h, (headOf S (graphPath p.q (movingWord p j) h)).through F))
      (fun k : (Ray × Curve × Ray) × Curve => triSet zm zh k.1 ∪ k.2.trace) := fun F hF => by
    obtain ⟨g₁, R₁⟩ := rec_head hq hl (thru_valid hS hF)
    simp only [head_thru] at R₁
    obtain ⟨g₂, R₂⟩ := N78_Mvm.pair_rec hJ hq R₀ R₁
    exact ⟨g₂, R₂.local⟩
  have hcut := cut_loc' (C := ∅) (N78_Msp.mean_harmonic p.q (movingWord p j)) hP hK hW (setRec_triSet zm zh) isClosed_empty hthin ⟨g₀, R₀.local⟩ hJt
  simp only [empty_union] at hcut
  refine rec_of_loc (S := fun k : (Ray × Curve × Ray) × Curve => triSet zm zh k.1 ∪ k.2.trace) (headRec_meas j σ hS hCn hp hm hh)
    (((setRec_triSet zm zh).comp measurable_fst).union (setRec_trace.comp measurable_snd)) hcut ?_
  filter_upwards [hk.2, hthin, N79_1PosSta.ae_graph hq hrd] with h a b c
  have b' : ThinIn ((headOf S (graphPath p.q (movingWord p j) h)).through (triSet zm zh (three p j σ zm zh Cn h))).finiteTrace :=
    ThinIn.mono (preimage_mono (N78_Mct.trace_through _ _)) b
  refine ⟨a.1.union b', Attached.union a.2 (attached_curve ?_)⟩
  show ((headOf S (graphPath p.q (movingWord p j) h)).through _).start ∉ half
  rw [N78_Mct.start_through, prefix_start (head_prefix hS _), c.2.1]
  exact zero_not_half

end Record

/-- **The clauses at a prefix of the boundary line**, beside any record from which it is read. -/
theorem head_sides {q : ℝ} {w : Word} (hq : flowing q) (hw : w.ready) {K : Type} [MeasurableSpace K] {F : HField → K} {T : K → Set ℂ}
    {f : K → Curve} (hf : Measurable f) {g : K → ℂ → ℝ} (R : Rec (w.field q) F T g)
    (hpre : ∀ᵐ h ∂w.field q, (f (F h)).Prefix (graphPath q w h) ∧ (f (F h)).finiteTrace ⊆ T (F h)) :
    ∀ᵐ h ∂w.field q, PathSides q (T (F h)) (g (F h)) (f (F h)) := by
  have hchi : chi q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  choose g₀ R₀ using fun i => stop_rec hq hw (fam_closed i)
  have h1 : ∀ i, ∀ᵐ h ∂w.field q, PathSides q ((graphPath q w h).through (fam i)).finiteTrace (g₀ i ((graphPath q w h).through (fam i)))
      ((graphPath q w h).through (fam i)) := fun i => N78_Mvp.pathSidesStep q w hq hw _ (fam_closed i) (g₀ i) (R₀ i)
  have h2 := fun i => followStep q w hq _ _ F (fun h => (graphPath q w h).through (fam i)) T Curve.finiteTrace g (g₀ i)
    {k : K | ((f k).trace ∩ fam i).Nonempty} (fun k => (f k).through (fam i)) (hf (setRec_trace.2 _ (fam_closed i))) ((thr_meas (fam_closed i)).comp hf)
    R (R₀ i) (hpre.mono fun h hp hh => by
      have e := prefix_through (fam_closed i) hp.1 hh
      refine ⟨e.symm, fun x hx => hp.2 ?_⟩
      have hx' : pt x ∈ ((graphPath q w h).through (fam i)).trace := hx
      rw [← e] at hx'
      exact N78_Mct.trace_through _ _ hx')
  have : Countable (TopologicalSpace.countableBasis Sph × Bool) := by
    have := (TopologicalSpace.countable_countableBasis Sph).to_subtype
    infer_instance
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, N79_1PosSta.ae_graph hq hw, hpre] with h a b c hp
  obtain ⟨s, hs, e⟩ := hp.1
  rcases hs.1.eq_or_lt with h0 | h0
  · refine path_const fun u hu => ?_
    rw [← e, N17_1Fin.part_run _ hs hu, ← h0, zero_mul, show (graphPath q w h).run 0 = pt 0 from c.2.1]
    exact N78_Mse.zero_not_half
  · have hsim : (f (F h)).Simple := by
      intro u hu v hv e'
      rw [← e, N17_1Fin.part_run _ hs hu, N17_1Fin.part_run _ hs hv] at e'
      exact mul_left_cancel₀ h0.ne' (c.1 (unitInterval.mul_mem hs hu) (unitInterval.mul_mem hs hv) e')
    refine path_of_cuts hchi hsim fun i hi => ?_
    rw [prefix_through (fam_closed i) hp.1 hi]
    exact (b i hi).path hchi subset_rfl (a i)

end IGBlueprint.Lib.N78_Mxu
