import IGBlueprint.Lib.N30_1Proof
import IGBlueprint.Lib.N30_1FinRuleContact
import IGBlueprint.Lib.PrintedP5Parts
import IGBlueprint.Lib.PrintedP5Start

/-!
# IG IV, Theorem 1.7: the stopped line has finitely many exceptional accesses

`ae_finiteExceptions`: almost surely, for every positive time `t`, every smooth window `V` which contains the line up
to time `t`, and every component `A` of `V` minus this past, all but finitely many boundary points of `A` are reached
through one-sided accesses of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background} {u : ℂ} {v φ : ℝ}
  {k : ℝ} {α : ℝ → ℂ} {z : ℝ → ℂ} {t : ℝ}

/-- The trace of a recorded path. -/
theorem trace_arc {s r : ℝ} (hsr : s ≤ r) (hc : ContinuousOn α (Icc s r)) :
    (arc α s r).trace = pt '' (α '' Icc s r) := by
  rw [arc_eq hsr hc, N15_3G1Cut.trace_ofRaw]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    have hd : 0 ≤ r - s := by linarith
    exact ⟨_, ⟨s + (r - s) * q, ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rcases hsr.eq_or_lt with rfl | hlt
    · refine ⟨0, ?_⟩
      show pt (α (s + (s - s) * _)) = pt (α q)
      rw [sub_self, zero_mul, add_zero, le_antisymm hq.2 hq.1]
    · have hd : 0 < r - s := by linarith
      refine ⟨⟨(q - s) / (r - s), div_nonneg (by linarith [hq.1]) hd.le,
        (div_le_one hd).2 (by linarith [hq.2])⟩, ?_⟩
      show pt (α (s + (r - s) * ((q - s) / (r - s)))) = pt (α q)
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem finiteTrace_arc {s r : ℝ} (hsr : s ≤ r) (hc : ContinuousOn α (Icc s r)) :
    (arc α s r).finiteTrace = α '' Icc s r := by
  show pt ⁻¹' (arc α s r).trace = _
  rw [trace_arc hsr hc]
  exact preimage_image_eq _ OnePoint.coe_injective

/-- **The parts of a path below its cut have finitely many exceptions.** The path `α` is read in logarithmic time as
`exp ∘ z`, and `z` does not retrace its past before time `T`. -/
theorem exceptions_of_parts (hα : Continuous α) (hl : ∀ s > 0, LocArc α s) (ht : 0 < t) {u₀ : ℂ}
    (hz : Rul k u₀ z) (hfin : {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite) {T : ℝ}
    (hT : ∀ s r, s < r → r < T → ¬ Co (ex z) (ex z) s r) (hTt : Real.exp T ≤ t)
    (hzα : ∀ s ≤ T, ex z s = α (Real.exp s)) {S : ℝ} (hS : 0 ≤ S) (hST : S < Real.exp T)
    (h0 : S = 0 → ∃ r > 0, InjOn α (Icc 0 r)) {V : Window} (hV : smoothBoundary V)
    (hVc : IsCompact (closure (points V))) (hαV : α '' Icc 0 t ⊆ points V) {A : Set ℂ}
    (hA : IsComp (points V \ α '' Icc S (Real.exp T)) A) :
    finiteExceptions (fun _ : Fin 1 => arc α 0 t) V A := by
  obtain ⟨n, a, c, g, h1, h2, h3⟩ := exists_simple_parts (T := t) hα hl hS hST hTt h0
  have htr : (arc α 0 t).trace ⊆ pt '' (univ : Set ℂ) := by
    rw [trace_arc ht.le hα.continuousOn]; exact image_mono (subset_univ _)
  have hf : ∀ i, ((arc α 0 t).part (a i) (c i)).trace ⊆ pt '' (univ : Set ℂ) := fun i =>
    (N30_1Subparts.trace_part_subset (h1 i).1 (h1 i).2.1.le (h1 i).2.2.1).trans htr
  -- a clock with values below the cut
  let θ : ℝ → ℝ := fun s => T - Real.exp (-s)
  have hθ : Continuous θ := by fun_prop
  have hθm : StrictMono θ := fun x y hxy => by
    have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    show T - _ < T - _
    linarith
  have hθT : ∀ s, θ s < T := fun s => sub_lt_self _ (Real.exp_pos _)
  let ι : ℝ → ℝ := fun x => -Real.log (T - Real.log x)
  have hpos : ∀ x ∈ Ioo S (Real.exp T), 0 < x ∧ 0 < T - Real.log x := fun x hx =>
    ⟨hS.trans_lt hx.1, sub_pos.2 ((Real.log_lt_iff_lt_exp (hS.trans_lt hx.1)).2 hx.2)⟩
  have hθι : ∀ x ∈ Ioo S (Real.exp T), θ (ι x) = Real.log x := fun x hx => by
    show T - Real.exp (- -Real.log (T - Real.log x)) = _
    rw [neg_neg, Real.exp_log (hpos x hx).2]; ring
  have hιc : ContinuousOn ι (Ioo S (Real.exp T)) := by
    have h4 : ContinuousOn Real.log (Ioo S (Real.exp T)) :=
      Real.continuousOn_log.mono fun x hx => (hpos x hx).1.ne'
    exact ((continuousOn_const.sub h4).log fun x hx => (hpos x hx).2.ne').neg
  have hιm : StrictMonoOn ι (Ioo S (Real.exp T)) := fun x hx y hy hxy => by
    have h4 := Real.log_lt_log (hpos x hx).1 hxy
    exact neg_lt_neg (Real.log_lt_log (hpos y hy).2 (by linarith))
  have hC : N30_1SurveyGeometry.ContactGeometry fun i => (arc α 0 t).part (a i) (c i) := by
    refine N30_1Fin.goalContact n _ (fun _ => ex z ∘ θ) (fun i => ι ∘ g i) (fun i => (h1 i).2.2.2) hf
      (fun _ => hz.cont_ex.comp hθ) (fun i => hιc.comp (h3 i).1 (h3 i).2.2.1)
      (fun i => hιm.comp (h3 i).2.1 (h3 i).2.2.1) (fun i r hr => ?_)
      fun _ _ => hz.pairRule hT hfin hθ hθm hθT
    have hx := (h3 i).2.2.1 hr
    have hx0 := (hpos _ hx).1
    show value _ = ex z (θ (ι (g i r)))
    rw [(h3 i).2.2.2 r hr, hθι _ hx, hzα _ (by linarith [(hpos _ hx).2]), Real.exp_log hx0]
  refine N30_1SurveyGeometry.finiteExceptions_of_part_geometry hV hVc (fun _ : Fin 1 => arc α 0 t)
    (fun _ => htr) (fun _ => ?_) (fun _ => 0) a c h1
    (N30_1Fin.circularFaces_of N30_1Proof.faces hV hVc _ (fun i => (h1 i).2.2.2) hf) hC ?_
  · rw [finiteTrace_arc ht.le hα.continuousOn]; exact hαV
  · rw [h2]; exact hA

/-- **A stopped line has finitely many exceptional accesses.** -/
theorem exceptions_of_line (hα : Continuous α) (hl : ∀ s > 0, LocArc α s) (ht : 0 < t) {u₀ : ℂ}
    (hα0 : α 0 = Complex.exp u₀) (hst : (∃ r > 0, InjOn α (Icc 0 r)) ∨ Loops α (Complex.exp u₀))
    (hz : Rul k u₀ z) (hfin : {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite)
    (hzα : ∀ s, Real.exp s ≤ t → ex z s = α (Real.exp s)) {V : Window} (hV : smoothBoundary V)
    (hVc : IsCompact (closure (points V))) (hαV : α '' Icc 0 t ⊆ points V) {A : Set ℂ}
    (hA : IsComp (points V \ α '' Icc 0 t) A) : finiteExceptions (fun _ : Fin 1 => arc α 0 t) V A := by
  obtain ⟨T, hTL, hT, hsh⟩ := hz.cut (Real.log t)
  have hTt : Real.exp T ≤ t := (Real.le_log_iff_exp_le ht).1 hTL
  have hzT : ∀ s ≤ T, ex z s = α (Real.exp s) := fun s hs => hzα s ((Real.exp_le_exp.2 hs).trans hTt)
  -- the past up to the cut is the whole past
  have hK : α '' Icc 0 t = α '' Icc 0 (Real.exp T) := by
    refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc le_rfl hTt))
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with rfl | h0
    · exact ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, rfl⟩
    have h1 : ex z (Real.log r) = α r := by
      rw [hzα _ (by rw [Real.exp_log h0]; exact hr.2), Real.exp_log h0]
    rcases hsh (Real.log r) (Real.log_le_log h0 hr.2) with h2 | ⟨q, hq, h2⟩
    · exact ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, by rw [hα0, ← h2, h1]⟩
    · exact ⟨Real.exp q, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 hq⟩, by rw [← hzT q hq, h2, h1]⟩
  rcases hst with hst | hst
  · rw [hK] at hA
    exact exceptions_of_parts hα hl ht hz hfin hT hTt hzT le_rfl (Real.exp_pos _) (fun _ => hst) hV hVc
      hαV hA
  -- early loops: the beginning is not seen from the component
  have hK' : α '' Icc 0 t = ⋃ _ : Fin 1, insert (Complex.exp u₀) (ex z '' Iic T) := by
    rw [iUnion_const, hK]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with rfl | h0
      · exact Or.inl hα0
      · have h1 : Real.log r ≤ T := (Real.log_le_iff_le_exp h0).2 hr.2
        exact Or.inr ⟨Real.log r, h1, by rw [hzT _ h1, Real.exp_log h0]⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, hα0⟩
      · exact ⟨Real.exp q, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 hq⟩, (hzT q hq).symm⟩
  have himg : ∀ m n, 0 < m → m ≤ n → n ≤ Real.exp T →
      ex z '' Icc (Real.log m) (Real.log n) = α '' Icc m n := fun m n hm hmn hn => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h2 : Real.exp q ≤ n := (Real.le_log_iff_exp_le (hm.trans_le hmn)).1 hq.2
      refine ⟨Real.exp q, ⟨(Real.log_le_iff_le_exp hm).1 hq.1, h2⟩, ?_⟩
      exact (hzT q (Real.exp_le_exp.1 (h2.trans hn))).symm
    · rintro ⟨r, hr, rfl⟩
      have h0 : 0 < r := hm.trans_le hr.1
      refine ⟨Real.log r, ⟨Real.log_le_log hm hr.1, Real.log_le_log h0 hr.2⟩, ?_⟩
      rw [hzT _ ((Real.log_le_iff_le_exp h0).2 (hr.2.trans hn)), Real.exp_log h0]
  rw [hK'] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨s, hs, hcomp⟩ := N30_1EarlyLoopReduction.exists_compact_truncation
    (fun _ : Fin 1 => Complex.exp u₀) (fun _ => ex z) (fun _ => T) (fun _ => hz.bot_ex) (fun _ S => by
      obtain ⟨m, n, hm, hmn, hn, j1, j2⟩ := hst (min (Real.exp S) (Real.exp T))
        (lt_min (Real.exp_pos _) (Real.exp_pos _))
      have h1 := himg m n hm hmn.le (hn.trans (min_le_right _ _))
      exact ⟨Real.log m, Real.log n, Real.log_lt_log hm hmn,
        (Real.log_le_iff_le_exp (hm.trans hmn)).2 (hn.trans (min_le_left _ _)), by rw [h1]; exact j1,
        by rw [h1]; exact j2⟩) hx
  have h1 : (⋃ i : Fin 1, ex z '' Icc (s i) T) = α '' Icc (Real.exp (s 0)) (Real.exp T) := by
    rw [← himg _ _ (Real.exp_pos _) (Real.exp_le_exp.2 (hs 0).le) le_rfl, Real.log_exp, Real.log_exp]
    exact iSup_unique (f := fun i : Fin 1 => ex z '' Icc (s i) T)
  rw [h1] at hcomp
  refine exceptions_of_parts hα hl ht hz hfin hT hTt hzT (Real.exp_pos (s 0)).le
    (Real.exp_lt_exp.2 (hs 0)) (fun h => absurd h (Real.exp_pos _).ne') hV hVc hαV ⟨x, ⟨hx.1, fun hm => hx.2 ?_⟩, hcomp⟩
  rw [← hK']
  exact image_mono (Icc_subset_Icc (Real.exp_pos _).le hTt) hm

/-- **A5.** Almost surely, at every positive time, the line has finitely many exceptional accesses. -/
theorem ae_finiteExceptions (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (u : ℂ) (v : ℝ)
    (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ t > 0, ∀ V : Window, smoothBoundary V → insideCompactly V b.U →
      ((offGraph b p u v h).front t).finiteTrace ⊆ points V →
      ∀ A, IsComp (points V \ ((offGraph b p u v h).front t).finiteTrace) A →
        finiteExceptions (fun _ : Fin 1 => (offGraph b p u v h).front t) V A := by
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hk
  have hσ : (sd p.q).σ ≠ 0 := N28_2Fin.σ_ne (good hk) hk.2
  filter_upwards [ae_line (v := v) (φ := v / (sd p.q).σ) hb hp hk hG hF (div_mul_cancel₀ _ hσ) hu]
    with h ⟨h1, h2, h3⟩ t ht V hV hVU hsub A hA
  obtain ⟨z, hz, hfin, hzu⟩ := h3 t ht
  have hc : Continuous (offGraph b p u v h).pos := Complex.continuous_exp.comp h1.1.1
  rw [front_arc] at hsub hA ⊢
  rw [finiteTrace_arc ht.le hc.continuousOn] at hsub hA
  refine exceptions_of_line hc (fun s hs => locArc_of (h1.1.2.2.2.1 s hs)) ht ?_
    (start_cases (div_mul_cancel₀ _ hσ) h2 h1 hu) hz hfin (fun s hs => ?_) hV hVU.1 hsub hA
  · show Complex.exp ((offGraph b p u v h).u 0) = _
    rw [h1.1.2.1 0 le_rfl]
  · show Complex.exp (z s) = Complex.exp _
    rw [hzu s hs]

end IGBlueprint.PrintedP5
