import IGBlueprint.Lib.PrintedP4DiskAgree

/-!
# Flow lines from the current tip: uniqueness up to the first contact

At the current tip of a line, off the other lines, two rays which continue the line as flow lines
of the field are the same curve up to the time at which the first of them ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinSMe

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric in
theorem cont_cost {X : Type*} [TopologicalSpace X] {F G : X → RawCurve} (hF : Continuous F)
    (hG : Continuous G) : Continuous fun x => matchCost (F x) (G x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun x => π/2 * dist (F x) (F x₀) + π/2 * dist (G x) (G x₀))
    (fun _ => dist_nonneg) (fun x => ?_) ?_
  · rw [Real.dist_eq, abs_le]
    have a := matchCost_le_dist (F x) (F x₀)
    have b := matchCost_le_dist (G x) (G x₀)
    have t1 := CurveBorel.matchCost_triangle (F x) (F x₀) (G x)
    have t2 := CurveBorel.matchCost_triangle (F x₀) (G x₀) (G x)
    have t3 := CurveBorel.matchCost_triangle (F x₀) (F x) (G x₀)
    have t4 := CurveBorel.matchCost_triangle (F x) (G x) (G x₀)
    rw [CurveBorel.matchCost_comm (G x₀) (G x)] at t2
    rw [CurveBorel.matchCost_comm (F x₀) (F x)] at t3
    constructor <;> linarith
  · have h1 := (tendsto_iff_dist_tendsto_zero.1 (hF.tendsto x₀)).const_mul (π/2)
    have h2 := (tendsto_iff_dist_tendsto_zero.1 (hG.tendsto x₀)).const_mul (π/2)
    simpa using h1.add h2

theorem cont_rawSeg {f : ℝ → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous fun u => rawSeg f hf s u := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact OnePoint.continuous_coe.comp (hf.comp (by fun_prop))

/-- A part of the trace of a stopped ray is a stretch of the ray before the stopping time. -/
theorem part_stopped {e : PlaneRay} {T : ℝ} {c : Curve} (hS : Stp e T c) {w : ℂ}
    (hη : Continuous e.η) {c₁ c₂ : ℝ} (h0 : 0 < c₁) (h12 : c₁ < c₂) (h1 : c₂ < 1) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < 1 ∧ (c.map (translate w)).part c₁ c₂
      = Curve.ofFun (fun y => pt (e.η (T + Real.log (τ₁+(τ₂-τ₁)*y)) + w)) := by
  set H : ℝ → ℂ := fun τ => if τ ≤ 0 then w else e.η (T + Real.log τ) + w with hH
  have hHc : ContinuousOn H unitInterval := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h | h
    · subst h
      have h2 : ContinuousWithinAt H (Ioi 0) 0 := by
        have h3 : Tendsto (fun τ => e.η (T + Real.log τ) + w) (𝓝[>] 0) (𝓝 (0 + w)) := by
          refine Tendsto.add_const w ?_
          exact hS.geo.1.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
        have h4 : H 0 = 0 + w := by rw [hH]; simp
        rw [ContinuousWithinAt, h4]
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hH]; exact (if_neg (not_le.2 hy)).symm
      have h5 : ContinuousWithinAt H (Ici 0) 0 := by
        rw [← Ioi_insert]; exact h2.insert
      exact h5.mono fun y hy => hy.1
    · have h2 : H =ᶠ[𝓝 τ] fun τ => e.η (T + Real.log τ) + w := by
        filter_upwards [lt_mem_nhds h] with y hy
        rw [hH]; exact if_neg (not_le.2 hy)
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ h2.symm)
      exact (hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))).add
        continuousAt_const
  set G : ℝ → Sph := fun τ => pt (H τ) with hG
  have hGc : ContinuousOn G unitInterval := OnePoint.continuous_coe.comp_continuousOn hHc
  have hcG : c.map (translate w) = Curve.ofFun G := by
    rw [← hS.pre]
    unfold PlaneRay.prefixTo
    have hF : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
        unitInterval := by
      have : ContinuousOn (fun τ => pt (H τ - w)) unitInterval :=
        OnePoint.continuous_coe.comp_continuousOn (hHc.sub continuousOn_const)
      refine this.congr fun τ _ => ?_
      rw [hH]; dsimp only
      split_ifs
      · rw [sub_self]
      · rw [add_sub_cancel_right]
    rw [IGBlueprint.Lib.N77_4Stubs.map_ofFun hF
      (IGBlueprint.Lib.N30_2Trace.continuous_translate w).continuousOn]
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun τ _ => ?_
    show translate w (if τ ≤ 0 then pt 0 else pt (e.η (T + Real.log τ))) = pt (H τ)
    rw [hH]; dsimp only
    split_ifs
    · show pt (0 + w) = pt w
      rw [zero_add]
    · rfl
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  obtain ⟨τ₁, hτ1, e1⟩ := hφ.surj (show c₁ ∈ Icc (0:ℝ) 1 from ⟨h0.le, (h12.trans h1).le⟩)
  obtain ⟨τ₂, hτ2, e2⟩ := hφ.surj (show c₂ ∈ Icc (0:ℝ) 1 from ⟨(h0.trans h12).le, h1.le⟩)
  have t12 : τ₁ < τ₂ := by
    by_contra h
    have := hφ.mono hτ2 hτ1 (not_lt.1 h)
    linarith
  have t0 : 0 < τ₁ := by
    refine lt_of_le_of_ne hτ1.1 fun h => ?_
    rw [← h, hφ.toClk.zero] at e1
    linarith
  have t1 : τ₂ < 1 := by
    refine lt_of_le_of_ne hτ2.2 fun h => ?_
    rw [h, hφ.toClk.one] at e2
    linarith
  have hsub : Icc τ₁ τ₂ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc t0.le t1.le
  have key := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun G) (G := G) («σ» := φ) t12.le
    (hφ.toClk.cont.mono hsub) (hφ.mono.mono hsub) (fun t ht => hφ.run t (hsub ht))
  rw [e1, e2] at key
  refine ⟨τ₁, τ₂, t0, t12, t1, ?_⟩
  rw [hcG, key]
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun y hy => ?_
  have : 0 < τ₁ + (τ₂-τ₁)*y := by
    have := mul_nonneg (sub_nonneg.2 t12.le) hy.1
    linarith
  show pt (H _) = _
  rw [hH]; exact congrArg pt (if_neg (not_le.2 this))

/-- A piece of a ray which is a part of the trace of a stopped flow line is a stretch of that flow
line before the stopping time. -/
theorem chart_of {e : PlaneRay} {T : ℝ} {c : Curve} (hS : Stp e T c) {w z : ℂ} {A : Passage}
    (hA : Tame A) (eA : A.pos = pos e w) {f : PlaneRay} {a b c₁ c₂ : ℝ} (hab : a < b)
    (hf : Continuous f.η) (mf : Moves f.η a b) (h0 : 0 < c₁) (h12 : c₁ < c₂) (h1 : c₂ < 1)
    (J : (f.portion a b).map (translate z) = (c.map (translate w)).part c₁ c₂) :
    ∃ (φ : ℝ → ℝ) (α₁ α₂ : ℝ), α₂ < T ∧ Clk2 (fun y => f.η y + z) A.pos a b α₁ α₂ φ := by
  have hη : Continuous e.η := by
    have h2 : e.η = fun y => A.pos y - w := by
      rw [eA]; funext y; simp [pos]
    rw [h2]; exact hA.cont.sub continuous_const
  obtain ⟨τ₁, τ₂, t0, t12, t1, hpart⟩ := part_stopped hS (w := w) hη h0 h12 h1
  set q : ℝ → ℝ := fun y => τ₁ + (τ₂-τ₁) * (projIcc (0:ℝ) 1 zero_le_one y : ℝ) with hq
  have qpos : ∀ y, 0 < q y := fun y => by
    have := mul_nonneg (sub_nonneg.2 t12.le) (projIcc (0:ℝ) 1 zero_le_one y).2.1
    simp only [hq]; linarith
  have qI : ∀ y ∈ Icc (0:ℝ) 1, q y = τ₁ + (τ₂-τ₁)*y := fun y hy => by
    simp only [hq, projIcc_of_mem zero_le_one hy]
  set κ : ℝ → ℝ := fun y => T + Real.log (q y) with hκ
  have κc : Continuous κ := by
    refine continuous_const.add (Continuous.log ?_ fun y => (qpos y).ne')
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_projIcc))
  have κm : StrictMonoOn κ (Icc 0 1) := fun x hx y hy hxy => by
    have h2 : q x < q y := by
      rw [qI x hx, qI y hy]
      have := mul_lt_mul_of_pos_left hxy (sub_pos.2 t12)
      linarith
    exact (add_lt_add_iff_left T).2 (Real.log_lt_log (qpos x) h2)
  set g : ℝ → ℂ := fun y => e.η (κ y) + w with hg
  have gc : Continuous g := (hη.comp κc).add continuous_const
  have κT : ∀ y ∈ Icc (0:ℝ) 1, κ y < T := fun y hy => by
    have h2 : q y < 1 := by
      rw [qI y hy]
      have := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 t12.le)
      linarith
    have := Real.log_neg (qpos y) h2
    simp only [hκ]; linarith
  have mg : Moves g 0 1 := fun p r hp hpr hr hc => by
    have pI : p ∈ Icc (0:ℝ) 1 := ⟨hp, hpr.le.trans hr⟩
    have rI : r ∈ Icc (0:ℝ) 1 := ⟨hp.trans hpr.le, hr⟩
    refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to hS.geo (κm pI rI hpr) (κT r rI).le
      fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hpr.le κc.continuousOn hy
    exact add_right_cancel (hc x hx)
  have hfz : Continuous fun y => f.η y + z := hf.add continuous_const
  have mfz : Moves (fun y => f.η y + z) a b := fun p r hp hpr hr hc =>
    mf p r hp hpr hr fun y hy => add_right_cancel (hc y hy)
  have hL : (f.portion a b).map (translate z) = (bare fun y => f.η y + z).piece a b := by
    unfold PlaneRay.portion
    have hFc : ContinuousOn (fun u => pt (f.η (a+(b-a)*u))) unitInterval :=
      (OnePoint.continuous_coe.comp (hf.comp (by fun_prop))).continuousOn
    refine (IGBlueprint.Lib.N77_4Stubs.map_ofFun hFc
      (IGBlueprint.Lib.N30_2Trace.continuous_translate z).continuousOn).trans ?_
    rfl
  have hR : (c.map (translate w)).part c₁ c₂ = (bare g).piece 0 1 := by
    rw [hpart]
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun y hy => ?_
    show pt (e.η (T + Real.log (τ₁+(τ₂-τ₁)*y)) + w) = pt (g (0+(1-0)*y))
    rw [sub_zero, one_mul, zero_add, hg]
    simp only [hκ, qI y hy]
  rw [hL, hR, piece_rawSeg _ hfz, piece_rawSeg _ gc] at J
  obtain ⟨E, hE⟩ := clk_of_cost hfz gc hab zero_lt_one mfz mg (cost_of_eq J)
  have Em := hE.maps hab.le
  refine ⟨κ ∘ E, κ 0, κ 1, κT 1 ⟨zero_le_one, le_rfl⟩, κm.comp hE.mono Em,
    κc.comp_continuousOn hE.cont, congrArg κ hE.left, congrArg κ hE.right, fun y hy => ?_⟩
  show A.pos (κ (E y)) = f.η y + z
  rw [eA]; exact hE.pos hy

/-- What `followsNear` says of a ray which replaces line `i`. -/
theorem follows_data {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s v : ℝ} {Y : Ray}
    (hfield : (withRay r i Y).field x = r.field x) {k : ℝ} (hp : d.p = sd k)
    (h : followsNear (withRay r i Y) x i s v) :
    ∃ (D : TravelDisk) (w : ℂ) (a b c c' : ℝ),
      (0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer d.b.U) ∧
      ratPoint w ∧ w ∈ points D.inside ∧ a < v ∧ v < b ∧
      Ray.live (around d.b.U (d.z i)) Y b ∧ 0 < c ∧ c < c' ∧ c' < 1 ∧
      ((Ray.atClock (around d.b.U (d.z i)) Y b).portion a b).map (translate (d.z i))
        = ((diskLine D k (d.θ i) w (r.h x)).map (translate w)).part c c' := by
  obtain ⟨D, w, a, b, c, c', h1, h2, h3, h4, -, h6, h7, -, h9, h10, h11, h12, h13, h14, hJ⟩ := h
  have lb := (h11 b ⟨(h9.trans h10).le, le_rfl⟩).1.1
  rw [withRay_line] at lb
  refine ⟨D, w, a, b, c, c', ⟨h1, h2, h3, h4⟩, h6, h7, h9, h10, lb, h12, h13, h14, ?_⟩
  rw [withRay_line] at hJ
  simp only [] at hJ
  rw [hfield] at hJ
  refine hJ.trans ?_
  have hcU : ∀ u ∈ points (around D.collar w), u + w ∈ points d.b.U := fun u hu => by
    have h5 : u + w ∈ Metric.ball D.z (2 * D.r) := interior_subset (N28_2Fin.around_maps u hu)
    refine h4.2 (subset_closure ?_)
    exact mem_interior_iff_mem_nhds.2 (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) h5))
  have h5 : moveField (around D.collar w) w (d.θ i * d.p.σ) (r.field x) =
      shift (moveField (around D.collar w) w (d.θ i * d.p.σ) (r.h x))
        (((-r.origin x : ℤ) : ℝ) * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply hcU, N25_2Pin.shift_apply, N28_2Fin.moveField_apply hcU,
      field_shift, N25_2Pin.shift_apply, N28_2Fin.mass_bk, ← show d.p.r = (sd k).r from
      congrArg Seed.r hp]
    ring
  unfold diskLine
  rw [h5, hp]
  exact congrArg (fun q => ((D.graph k w q).map (translate w)).part c c')
    (reduce_shift (sd k).r _ _)

/-- The two runs with the same field have the same origin. -/
theorem origin_same {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {Y Z : Ray} {k : ℝ} (hp : d.p = sd k)
    (hk : flowing k) (h : (withRay r i Y).field x = (withRay r i Z).field x) :
    (withRay r i Y).origin x = (withRay r i Z).origin x := by
  by_cases hU : d.b.U = ⊤
  · have hr : 0 < d.p.r := hp ▸ IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
    have hne : (points d.b.U).Nonempty := by
      rw [hU]; exact ⟨0, by simp [points]⟩
    obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one hne
    have h1 := congrArg (fun f : Fld d.b.U => f φ) h
    change shift (r.h x) (-((withRay r i Y).origin x : ℝ)*d.p.r) φ
      = shift (r.h x) (-((withRay r i Z).origin x : ℝ)*d.p.r) φ at h1
    simp only [N25_2Pin.shift_apply, hφ, mul_one, add_right_inj] at h1
    exact_mod_cast neg_inj.1 (mul_right_cancel₀ hr.ne' h1)
  · show Request.origin d.b.U d.z _ _ = Request.origin d.b.U d.z _ _
    unfold Request.origin
    rw [if_neg hU, if_neg hU]

/-- **Uniqueness of the flow lines from the current tip.** For almost every sample: any two rays
which continue line `i` after the time `s` as flow lines of the field are the same curve up to the
time at which the first of them ends. -/
theorem flows_agree (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P)
    (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s t t₁ : ℝ) (Y Z : Ray), FlowFromTip r x i s t Y →
      FlowFromTip r x i s t₁ Z →
      SameUpTo (fun u => (Ray.atClock (around d.b.U (d.z i)) Z u).portion s u)
        (fun u => (Ray.atClock (around d.b.U (d.z i)) Y u).portion s u) s t₁ t := by
  obtain ⟨k, hp⟩ : ∃ k, d.p = sd k := ⟨_, ho⟩
  have hs := hl.1
  have hk : flowing k := by
    have h1 := hs.1
    have h2 := hs.2.1
    rw [hp] at h1 h2
    exact ⟨h1.1, h2⟩
  have hf := hs.2.2.2
  have hbf : d.b.fits (sd k) := hp ▸ hf.1
  have hlaw := hf.2.2.1
  set rc : ℚ × ℚ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I with hrc
  set DD : (ℚ × ℚ) × ℚ × (ℚ × ℚ) → TravelDisk := fun q => ⟨rc q.1, (q.2.1 : ℝ)⟩ with hDD
  set ww : (ℚ × ℚ) × ℚ × (ℚ × ℚ) → ℂ := fun q => rc q.2.2 with hww
  have hst : ∀ᵐ x ∂P, ∀ (i : Fin n) (q q' : (ℚ × ℚ) × ℚ × (ℚ × ℚ)),
      (0 < (DD q).r ∧ ratPoint (DD q).z ∧ (∃ a : ℚ, (DD q).r = a) ∧
        insideCompactly (DD q).outer d.b.U) →
      (0 < (DD q').r ∧ ratPoint (DD q').z ∧ (∃ a : ℚ, (DD q').r = a) ∧
        insideCompactly (DD q').outer d.b.U) →
      ww q ∈ points (DD q).inside → ww q' ∈ points (DD q').inside →
      Stretches (ww q) (ww q') (diskLine (DD q) k (d.θ i) (ww q) (r.h x))
        (diskLine (DD q') k (d.θ i) (ww q') (r.h x)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases h : (0 < (DD q).r ∧ ratPoint (DD q).z ∧ (∃ a : ℚ, (DD q).r = a) ∧
        insideCompactly (DD q).outer d.b.U) ∧
      (0 < (DD q').r ∧ ratPoint (DD q').z ∧ (∃ a : ℚ, (DD q').r = a) ∧
        insideCompactly (DD q').outer d.b.U) ∧
      ww q ∈ points (DD q).inside ∧ ww q' ∈ points (DD q').inside
    · obtain ⟨h1, h2, h3, h4⟩ := h
      filter_upwards [disk_lines_stretches hk hbf hlaw (d.θ i) (DD q) (DD q') h1 h2 h3 h4]
        with x hx _ _ _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 h3 h4 => (h ⟨h1, h2, h3, h4⟩).elim
  filter_upwards [hst] with x hx
  intro i s t t₁ Y Z hY hZ
  set V := around d.b.U (d.z i) with hV
  obtain ⟨tg, tg', htg, htg', freeY, freeZ, heq⟩ :=
    germ_shared (r := withRay r i Z) (r' := withRay r i Y) (x := x) (i := i) (s := s)
      (by rw [withRay_line]; exact hZ.regular) (by rw [withRay_line]; exact hY.regular)
      (hY.field.trans hZ.field.symm) (origin_same hp hk (hY.field.trans hZ.field.symm))
      (fun v hv => by rw [withRay_line, withRay_line]; exact (hY.past v hv).trans (hZ.past v hv).symm)
      hZ.start hY.start
  rw [withRay_line, withRay_line, ← hV] at heq
  set MY := max t tg with hMY
  set MZ := max t₁ tg' with hMZ
  have live_of : ∀ (W : Ray) (t t' : ℝ), s < t → s < t' →
      (∀ v ∈ Icc s t, tipFree (withRay r i W) x i v) →
      (∀ v ∈ Icc s t', tipFree (withRay r i W) x i v) → Ray.live V W (max t t') := by
    intro W t t' h h' f f'
    rcases max_choice t t' with e | e <;> rw [e]
    · have := (f t ⟨h.le, le_rfl⟩).1; rwa [withRay_line] at this
    · have := (f' t' ⟨h'.le, le_rfl⟩).1; rwa [withRay_line] at this
  have lY : Ray.live V Y MY := live_of Y t tg hY.lt htg hY.free freeY
  have lZ : Ray.live V Z MZ := live_of Z t₁ tg' hZ.lt htg' hZ.free freeZ
  set kY := sInf {n | MY ≤ Ray.endTime V Y n} with hkY
  set kZ := sInf {n | MZ ≤ Ray.endTime V Z n} with hkZ
  have eY : MY ≤ Ray.endTime V Y kY := Rg.clock_le lY
  have eZ : MZ ≤ Ray.endTime V Z kZ := Rg.clock_le lZ
  set γ := (Y kY).η with hγdef
  set β := (Z kZ).η with hβdef
  have hγ : Continuous γ := (hY.regular.adm kY).continuous_η
  have hβ : Continuous β := (hZ.regular.adm kZ).continuous_η
  have gY := (hY.regular.adm kY).geometricTo_le eY
  have gZ := (hZ.regular.adm kZ).geometricTo_le eZ
  have mγ : ∀ u ≤ MY, Moves γ s u := fun u hu p q _ h2 h3 =>
    IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to gY h2 (h3.trans hu)
  have mβ : ∀ u ≤ MZ, Moves β s u := fun u hu p q _ h2 h3 =>
    IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to gZ h2 (h3.trans hu)
  have portion_stage : ∀ (W : Ray), Rg d.p V W → ∀ (k : ℕ) (M u : ℝ), Ray.live V W M →
      M ≤ Ray.endTime V W k → s ≤ u → u ≤ M →
      (Ray.atClock V W u).portion s u = (bare (W k).η).piece s u := by
    intro W hW k M u lM eM su uM
    have h1 := (clock_past hW (le_refl u) (lM.imp fun _ => uM.trans) (uM.trans eM)).η
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun y hy => congrArg pt (h1 ?_).symm
    show s + (u-s)*y ≤ u
    have := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 su)
    linarith
  have pY : ∀ u, s ≤ u → u ≤ MY → (Ray.atClock V Y u).portion s u = (bare γ).piece s u :=
    fun u h1 h2 => portion_stage Y hY.regular kY MY u lY eY h1 h2
  have pZ : ∀ u, s ≤ u → u ≤ MZ → (Ray.atClock V Z u).portion s u = (bare β).piece s u :=
    fun u h1 h2 => portion_stage Z hZ.regular kZ MZ u lZ eZ h1 h2
  have tgM : tg ≤ MY := le_max_right _ _
  have tgM' : tg' ≤ MZ := le_max_right _ _
  have tM : t ≤ MY := le_max_left _ _
  have tM' : t₁ ≤ MZ := le_max_left _ _
  -- the first piece
  have germ : matchCost (rawSeg β hβ s tg') (rawSeg γ hγ s tg) = 0 := by
    refine cost_of_eq ?_
    rw [← piece_rawSeg, ← piece_rawSeg, ← pY tg htg.le tgM, ← pZ tg' htg'.le tgM', heq]
  obtain ⟨ψ₀, h₀⟩ := clk_of_cost hβ hγ htg' htg (mβ tg' tgM') (mγ tg tgM) germ
  obtain ⟨u₀, hv0t, hu0⟩ : ∃ u, ψ₀ u < t ∧ u ∈ Ioo s (min tg' t₁) := by
    have hm : s < min tg' t₁ := lt_min htg' hZ.lt
    have h2 : ContinuousWithinAt ψ₀ (Ioi s) s := by
      refine (h₀.cont s (left_mem_Icc.2 htg'.le)).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioo_mem_nhdsGT htg') fun y hy => ⟨hy.1.le, hy.2.le⟩
    have h1 : ∀ᶠ y in 𝓝[>] s, ψ₀ y < t :=
      h2.eventually (gt_mem_nhds (h₀.left.symm ▸ hY.lt))
    have h3 : ∀ᶠ y in 𝓝[>] s, y ∈ Ioo s (min tg' t₁) := Ioo_mem_nhdsGT hm
    exact (h1.and h3).exists
  set v₀ := ψ₀ u₀ with hv₀
  have u0tg : u₀ ≤ tg' := hu0.2.le.trans (min_le_left _ _)
  have u0t : u₀ ≤ t₁ := hu0.2.le.trans (min_le_right _ _)
  have sv0 : s < v₀ := by
    have := h₀.mono (left_mem_Icc.2 htg'.le) ⟨hu0.1.le, u0tg⟩ hu0.1
    rwa [h₀.left] at this
  have h00 : Clk2 β γ s u₀ s v₀ ψ₀ := by
    have := h₀.restrict (a := s) le_rfl u0tg
    rwa [h₀.left] at this
  -- the largest pair
  set K : Set (ℝ × ℝ) := (Icc u₀ t₁ ×ˢ Icc v₀ t) ∩
    {p | matchCost (rawSeg β hβ s p.1) (rawSeg γ hγ s p.2) = 0} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (cont_cost ((cont_rawSeg hβ s).comp continuous_fst)
      ((cont_rawSeg hγ s).comp continuous_snd)) continuous_const)
  have inK : ∀ u v ψ, u₀ ≤ u → u ≤ t₁ → v₀ ≤ v → v ≤ t → Clk2 β γ s u s v ψ → (u,v) ∈ K := by
    intro u v ψ a1 a2 a3 a4 h
    refine ⟨⟨⟨a1, a2⟩, a3, a4⟩, cost_of_eq ?_⟩
    rw [← piece_rawSeg, ← piece_rawSeg]
    exact h.piece hβ hγ (hu0.1.trans_le a1)
  obtain ⟨⟨u, v⟩, hmem, hmax⟩ := hKc.exists_isMaxOn
    ⟨_, inK u₀ v₀ ψ₀ le_rfl u0t le_rfl hv0t.le h00⟩ (continuous_fst.add continuous_snd).continuousOn
  obtain ⟨⟨⟨au, ut⟩, av, vt⟩, hcost⟩ := hmem
  dsimp only at au ut av vt hcost
  have su : s < u := hu0.1.trans_le au
  have sv : s < v := sv0.trans_le av
  obtain ⟨ψ, hψ⟩ := clk_of_cost hβ hγ su sv (mβ u (ut.trans tM')) (mγ v (vt.trans tM)) hcost
  have hpiece := hψ.piece hβ hγ su
  rcases ut.eq_or_lt with e | ut'
  · refine Or.inr ⟨v, ⟨sv, vt⟩, ?_⟩
    show (Ray.atClock V Y v).portion s v = (Ray.atClock V Z t₁).portion s t₁
    rw [pY v sv.le (vt.trans tM), pZ t₁ hZ.lt.le tM', ← hpiece, e]
  rcases vt.eq_or_lt with e | vt'
  · refine Or.inl ⟨u, ⟨su, ut⟩, ?_⟩
    show (Ray.atClock V Z u).portion s u = (Ray.atClock V Y t).portion s t
    rw [pZ u su.le (ut.trans tM'), pY t hY.lt.le tM, hpiece, e]
  exfalso
  obtain ⟨D, w, a, b, c, c', hD, hwr, hw, aa, bb, lb, c0, c12, c1, J⟩ :=
    follows_data hZ.field hp (hZ.goes u su ut')
  obtain ⟨D', w', a', b', e, e', hD', hwr', hw', aa', bb', lb', e0, e12, e1, J'⟩ :=
    follows_data hY.field hp (hY.goes v sv vt')
  have code : ∀ (D : TravelDisk) (w : ℂ), ratPoint D.z → (∃ q : ℚ, D.r = q) → ratPoint w →
      ∃ q, DD q = D ∧ ww q = w := by
    rintro ⟨z, ρ⟩ w ⟨zx, zy, hz⟩ ⟨q, hq⟩ ⟨wx, wy, hw⟩
    refine ⟨((zx, zy), q, (wx, wy)), ?_, hw.symm⟩
    have hq' : ρ = (q:ℝ) := hq
    have hz' : z = rc (zx, zy) := hz
    simp only [hDD]; rw [hq', hz']
  obtain ⟨q, qD, qw⟩ := code D w hD.2.1 hD.2.2.1 hwr
  obtain ⟨q', qD', qw'⟩ := code D' w' hD'.2.1 hD'.2.2.1 hwr'
  have hS := hx i q q'
  rw [qD, qD', qw, qw'] at hS
  obtain ⟨g, g', T, T', A, B, hA, hB, eA, eB, sA, sB, H⟩ := hS hD hD' hw hw'
  have chart : ∀ (W : Ray), Rg d.p V W → ∀ (a b : ℝ), a < b → Ray.live V W b →
      Continuous (Ray.atClock V W b).η ∧ Moves (Ray.atClock V W b).η a b := by
    intro W hW a b _ lW
    set kb := sInf {n | b ≤ Ray.endTime V W n}
    have eb : b ≤ Ray.endTime V W kb := Rg.clock_le lW
    have h1 : (Ray.atClock V W b).η = fun y => (W kb).η (min b y) := rfl
    refine ⟨?_, fun p q _ h2 h3 hc => ?_⟩
    · rw [h1]; exact (hW.adm kb).continuous_η.comp (continuous_const.min continuous_id)
    · refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to ((hW.adm kb).geometricTo_le eb)
        h2 h3 fun y hy => ?_
      have := hc y hy
      rw [h1] at this
      simpa only [min_eq_right (hy.2.trans h3), min_eq_right (h2.le.trans h3)] using this
  have cZ := chart Z hZ.regular a b (aa.trans bb) lb
  have cY := chart Y hY.regular a' b' (aa'.trans bb') lb'
  obtain ⟨φ, α₁, α₂, αT, hφ⟩ := chart_of sA hA eA (aa.trans bb) cZ.1 cZ.2 c0 c12 c1 J
  obtain ⟨χ, α₁', α₂', αT', hχ⟩ := chart_of sB hB eB (aa'.trans bb') cY.1 cY.2 e0 e12 e1 J'
  have agree : ∀ (W : Ray), Rg d.p V W → ∀ (k : ℕ) (b T M : ℝ), Ray.live V W b → T ≤ M →
      M ≤ Ray.endTime V W k → ∀ y ≤ min b T,
      (Ray.atClock V W b).η y + d.z i = (W k).η y + d.z i := by
    intro W hW k b T M lW TM eM y hy
    have h1 := (clock_past hW (min_le_left b T) lW
      (((min_le_right b T).trans TM).trans eM)).η
    exact congrArg (· + d.z i) (h1 hy).symm
  obtain ⟨u', v', ψ', uu, u't, vv, v't, hψ'⟩ :=
    step_on hβ hγ (mβ t₁ tM') (mγ t tM) hψ su ut' vt' hA hB (z := d.z i) aa bb aa' bb'
      (cZ.1.add continuous_const) (cY.1.add continuous_const) hφ hχ
      (agree Z hZ.regular kZ b t₁ MZ lb tM' eZ) (agree Y hY.regular kY b' t MY lb' tM eY)
      αT αT' H
  have := hmax (inK u' v' ψ' (au.trans uu.le) u't (av.trans vv.le) v't hψ')
  change u' + v' ≤ u + v at this
  linarith

end IGBlueprint.PrintedIV
