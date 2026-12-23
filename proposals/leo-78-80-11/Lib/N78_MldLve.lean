import IGBlueprint.Lib.N78_MldTxt
import IGBlueprint.Lib.N78_MshTop
import IGBlueprint.Lib.N8_3Slices

/-!
# Node 78.1: `LeaveStep`

The continuation leaves the seed line at once. `leaves_image`: the image under the slit chart of a line which avoids the near bank and the far corner does not meet the seed
line for a short time. `leaveStep : LeaveStep`: Fubini over the seed line, as in `N78_Msh.shape_ae`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Msh
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q A B : ℝ} {z : ℂ}

/-- The curve `C` does not meet `L` for a short time after its start. -/
def Leaves (L C : Curve) : Prop := ∃ δ ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) δ, C.run s ∉ L.trace

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem meas_disjoint : MeasurableSet {x : Curve × Curve | Disjoint x.1.trace x.2.trace} := by
  have h1 : IsClosed {y : Sph × (Curve × Curve) | y.1 ∈ y.2.1.trace ∧ y.1 ∈ y.2.2.trace} :=
    (N8_3.isClosed_trace_graph.preimage (f := fun y : Sph × (Curve × Curve) => (y.1, y.2.1)) (by fun_prop)).inter
      (N8_3.isClosed_trace_graph.preimage (f := fun y : Sph × (Curve × Curve) => (y.1, y.2.2)) (by fun_prop))
  have h2 := (isClosedMap_snd_of_compactSpace _ h1).isOpen_compl
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h2.measurableSet
  constructor
  · intro h
    refine Set.disjoint_left.2 fun p hp hp' => h ⟨(p, x), ⟨hp, hp'⟩, rfl⟩
  · rintro h ⟨⟨p, y⟩, ⟨hp, hp'⟩, rfl⟩
    exact Set.disjoint_left.1 h hp hp'

end

theorem meas_leaves : MeasurableSet {x : Curve × Curve | Leaves x.1 x.2} := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hd : ∀ n, d n ∈ Ioo (0:ℝ) 1 := fun n => by
    have h : (0:ℝ) ≤ n := n.cast_nonneg
    exact ⟨by positivity, by show 1 / ((n:ℝ) + 2) < 1; rw [div_lt_one (by positivity)]; linarith⟩
  have hk : ∀ n k : ℕ, 0 < d n / ((k:ℝ) + 1) ∧ d n / ((k:ℝ) + 1) ≤ d n := fun n k => by
    have h : (0:ℝ) ≤ k := k.cast_nonneg
    exact ⟨div_pos (hd n).1 (by positivity), div_le_self (hd n).1.le (by linarith)⟩
  have h1 : MeasurableSet (⋃ n : ℕ, ⋂ k : ℕ, {x : Curve × Curve | Disjoint (x.2.part (d n / ((k:ℝ) + 1)) (d n)).trace x.1.trace}) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
      (((N17_2Step.measurable_part (a := fun _ => d n / ((k:ℝ) + 1)) (b := fun _ => d n) measurable_const measurable_const).comp measurable_snd).prodMk
        measurable_fst) meas_disjoint
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h1
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨d n, hd n, fun s hs hs' => ?_⟩
    obtain ⟨k, hk'⟩ := exists_nat_gt (d n / s)
    have h2 : d n / ((k:ℝ) + 1) ≤ s := by
      rw [div_lt_iff₀ hs.1] at hk'
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hs.1]
    refine Set.disjoint_left.1 (h k) ?_ hs'
    rw [N15_1.trace_part x.2 (hk n k).1.le (hk n k).2 (hd n).2.le]
    exact ⟨s, ⟨h2, hs.2⟩, rfl⟩
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have h2 : d n ≤ δ := by
      rw [div_lt_iff₀ hδ.1] at hn
      show 1 / ((n:ℝ) + 2) ≤ δ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hδ.1]
    refine ⟨n, fun k => Set.disjoint_left.2 fun p hp hp' => ?_⟩
    rw [N15_1.trace_part x.2 (hk n k).1.le (hk n k).2 (hd n).2.le] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact h s ⟨(hk n k).1.trans_le hs.1, hs.2.trans h2⟩ hp'

/-- **The image of a line leaves the seed line.** -/
theorem leaves_image {L : Curve} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (s : Side) {c : Curve} (hc : Whole c) (ho : Off c (p - e s) (e s.opp - e s))
    (hm : p - e s ≠ 0) (hside : 0 < s.opp.sign * (p - e s)) : Leaves L (c.map (Fy L (e s))) := by
  obtain ⟨f1, f2, -, -⟩ := image_whole S s hc ho
  obtain ⟨c1, c2, c3, c4⟩ := hc
  set F := Fy L (e s) with hF
  set C := c.map F with hC
  have ht : C.trace = F '' c.trace := N19_2.trace_map_eq c4 (Fy_cont S (e s))
  -- where the chart gives a point of the seed line
  have key : ∀ q ∈ c.trace, F q ∈ L.trace → ∃ v : ℝ, q = realPt v ∧ v + e s ∈ Icc (e .left) (e .right) := by
    intro q hq hL
    rcases N7_3Fin.closed_cases (c4 hq) with h | rfl | ⟨v, rfl⟩
    · exfalso
      have h1 : F q ∈ pt '' N59_2Fin.ext L := Fy_half S (e s) ▸ mem_image_of_mem _ h
      obtain ⟨w, hw, hw'⟩ := h1
      exact (S.ext_sub_H hw).2 (show pt w ∈ L.trace from hw' ▸ hL)
    · exact absurd (Fy_pole S (e s)) (S.trace_sub hL).2
    · refine ⟨v, rfl, ?_⟩
      by_contra hn
      obtain ⟨h1, h2⟩ := S.out_real hn
      have h3 : F (realPt v) = realPt (N59_2Fin.hf L ((v + e s : ℝ) : ℂ)).re := (Fy_real S (e s) v).trans (congrArg pt h2)
      obtain ⟨t, ht, ht'⟩ := hL
      exact h1 (S.run_real ht (ht'.trans h3)).2
  -- only the origin goes to the landing point
  have only : ∀ q ∈ c.trace, F q = L.finish → q = pt 0 := by
    intro q hq h
    obtain ⟨v, rfl, -⟩ := key q hq (h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have h1 : L.hydroChart (realPt (v + e s)) = realPt x := by
      rw [S.f_real]; exact (Fy_real S (e s) v).symm.trans (h.trans S.finish)
    have h2 : v = 0 ∨ v = e s.opp - e s := by
      rcases (S.corner _).1 h1 with h2 | h2 <;> cases s <;> simp only [Side.opp] at * <;> first | (left; linarith) | (right; linarith)
    rcases h2 with rfl | rfl
    · exact congrArg pt Complex.ofReal_zero
    · exact absurd hq ho.2
  set r := |p - e s| with hr
  have hr0 : 0 < r := abs_pos.2 hm
  have hU : IsOpen (pt '' ball (0:ℂ) r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hK : IsCompact (F '' (c.trace \ pt '' ball (0:ℂ) r)) :=
    ((N19_2.isCompact_trace c).diff hU).image_of_continuousOn ((Fy_cont S (e s)).mono (sdiff_subset.trans c4))
  have hn : C.run 0 ∈ (F '' (c.trace \ pt '' ball (0:ℂ) r))ᶜ := by
    rintro ⟨q, hq, h⟩
    have := only q hq.1 (h.trans f2)
    exact hq.2 (this ▸ mem_image_of_mem _ (mem_ball_self hr0))
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), C.run s ∈ (F '' (c.trace \ pt '' ball (0:ℂ) r))ᶜ :=
    (N17_2Window.continuous_run C).continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (η / 2) (1 / 2), ⟨lt_min (half_pos hη) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht' hL => ?_⟩
  have t1 : t ≤ 1 := ht'.2.trans ((min_le_right _ _).trans (by norm_num))
  have t2 : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht'.1]
    exact (ht'.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have h2 := h1 t2
  obtain ⟨q, hq, hq'⟩ : C.run t ∈ F '' c.trace := ht ▸ mem_image_of_mem _ ⟨ht'.1.le, t1⟩
  have h3 : q ∈ pt '' ball (0:ℂ) r := by
    by_contra h; exact h2 ⟨q, ⟨hq, h⟩, hq'⟩
  obtain ⟨v, rfl, hv⟩ := key q hq (hq' ▸ hL)
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h4 : C.run t = C.run 0 := by
      rw [f2, ← hq', S.finish]
      refine (Fy_real S (e s) 0).trans ?_
      rw [zero_add, ← S.f_real]
      exact (S.corner _).2 (by cases s; exacts [.inl rfl, .inr rfl])
    exact ht'.1.ne' (f1 ⟨ht'.1.le, t1⟩ ⟨le_rfl, zero_le_one⟩ h4)
  have hvr : |v| < r := by
    obtain ⟨w, hw, hw'⟩ := h3
    have : w = (v : ℂ) := OnePoint.coe_injective hw'
    rw [this, mem_ball_zero_iff, Complex.norm_real] at hw
    exact hw
  refine ho.1 v ⟨?_, hv0⟩ hq
  rw [mem_uIcc]
  cases s
  · have h5 : 0 < p - e .left := by simpa [Side.opp, Side.sign] using hside
    have h6 : 0 ≤ v := by linarith [hv.1]
    rw [hr, abs_of_pos h5, abs_of_nonneg h6] at hvr
    exact .inr ⟨h6, hvr.le⟩
  · have h5 : p - e .right < 0 := by simpa [Side.opp, Side.sign] using hside
    have h6 : v ≤ 0 := by linarith [hv.2]
    rw [hr, abs_of_neg h5, abs_of_nonpos h6] at hvr
    exact .inl ⟨by linarith, h6⟩

/-- **The continuation leaves the seed line**, for the word of two weights. -/
theorem leave_ae (hq : flowing q) (hw : (Word.adjacent A B).legal) (hz : z ∈ H) : ∀ᵐ h ∂(Word.adjacent A B).field q,
    Goes (arr q (Word.adjacent A B) z h) → Leaves (arr q (Word.adjacent A B) z h).stem (contLine q (Word.adjacent A B) z h) := by
  set w := Word.adjacent A B with hwd
  have hj : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit → (arr q w z h).jumpLaw := by
    have h := N62_1Fin.jumps (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
    rwa [N43_2Fin.law_stepsOf w] at h
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (N62_5Fin.meas_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).aemeasurable.congr (N78_Moc.ae_stem hq hz)
  have hN : NullMeasurableSet {h | Goes (arr q w z h) → Leaves (arr q w z h).stem (contLine q w z h)} (w.field q) := by
    have h1 := (hstem.prodMk (aem_contLine hq hw hz)).nullMeasurableSet_preimage meas_leaves
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union h1)
    exact imp_iff_not_or.symm
  refine N43_5Fin.ae_of_fib (d := cod q w z) hN ?_
  filter_upwards [fibres (w := w) hq hz, hj] with h₀ F hj₀
  by_cases hG : Goes (arr q w z h₀)
  · obtain ⟨S, hc, hl, hs⟩ := F.goes hG
    obtain ⟨r1, r2⟩ := shape_word hq hw S (hj₀ hG.1) hG
    obtain ⟨o1, o2⟩ := offsets S (arr q w z h₀).chosen
    have h1 := ae_whole hq r1 o1 o2 r2
    rw [← hl] at h1
    have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
    filter_upwards [chord_fib hq hw F hG, F.same, hs, ae_of_ae_map hY.aemeasurable h1] with h a b c d hGh
    rw [← a.1] at d
    have h2 := leaves_image S (arr q w z h₀).chosen d.1 d.2 (fun h => by rw [h, mul_zero] at o1; exact lt_irrefl _ o1) o1
    rw [contLine_eq hGh, b.2.1, c.1, Fy_map S _ d.1.2.2.2]
    exact h2
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- **`LeaveStep`.** -/
theorem leaveStep : LeaveStep := by
  intro p hp j z hz
  have hl := moving_legal hp j
  filter_upwards [stem_seed (w := movingWord p j) hp.1 hz, (by
    cases j
    · exact leave_ae hp.1 hl hz
    · exact leave_ae hp.1 hl hz : ∀ᵐ h ∂(movingWord p j).field p.q,
      Goes (arr p.q (movingWord p j) z h) → Leaves (arr p.q (movingWord p j) z h).stem (contLine p.q (movingWord p j) z h))] with h a b hG
  rw [← a]; exact b hG

end IGBlueprint.Lib.N78_Mld
