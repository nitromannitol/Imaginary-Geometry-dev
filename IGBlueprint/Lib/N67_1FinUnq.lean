import IGBlueprint.Lib.N67_1FinLft

/-!
# Node 67.1: two simple lifts of one curve

`cover_pic`: the clock of the image of a simple curve of the cover. `lift_rel`: two simple curves of the cover, off `0` after the start, with the same image differ by a
deck translation. `lift_eq`: they are equal when they start at the same point off `0`. `lift_fin`: they are equal when they start at `0` and end at the same point.
`lift_tr`: two curves from `0` whose images are exchanged are translates of each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open IGBlueprint.Lib.N59_2Fin (wc ex exchange_eq continuousAt_wc coverDisk_ex continuousAt_coverOut)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne wp_inj wp_cont wp_zero)

variable {r r' : ℝ} {x y : Sph} {u : ℂ} {c c₁ c₂ : Curve}

/-- The clock of the image of a simple curve of the cover. -/
theorem cover_pic (hu : u ∈ H) (hc : c.Simple) (h0 : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0) (k : ContinuousOn (coverOut u) c.trace) :
    ∃ φ, Pic (coverOut u) c φ ∧ StrictMonoOn φ (Icc 0 1) := by
  have I1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (h0 1 I1)
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), c.run r ∈ O := nhdsWithin_le_nhds ((N17_2Window.continuous_run c).continuousAt hO)
  obtain ⟨r, hr, hr'⟩ := (h1.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨φ, hφ⟩ := exists_pic k (s := r) (t := 1) ⟨hr'.1.le, hr'.2.le⟩ ⟨zero_le_one, le_rfl⟩ fun e =>
    hr'.2.ne (hc ⟨hr'.1.le, hr'.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hi hr (mem_of_mem_nhds hO) e))
  exact ⟨φ, hφ, hφ.strict hu hc h0⟩

/-- An integer valued continuous function on an interval is constant. -/
theorem int_const {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ} (hf : ContinuousOn f S) (hi : ∀ x ∈ S, ∃ n : ℤ, f x = n) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ f a < f b := fun a ha b hb hab => by
    obtain ⟨n, hn⟩ := hi a ha
    obtain ⟨m, hm⟩ := hi b hb
    rw [hn, hm] at hab
    have h1 : n + 1 ≤ m := by exact_mod_cast hab
    have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h1
    obtain ⟨x, hx, h3⟩ := hS.intermediate_value ha hb hf (show (n : ℝ) + 1 / 2 ∈ Icc (f a) (f b) by rw [hn, hm]; constructor <;> linarith)
    obtain ⟨l, hl⟩ := hi x hx
    rw [hl] at h3
    have h4 : (2 * l : ℝ) = 2 * n + 1 := by linarith
    have h5 : 2 * l = 2 * n + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- **Two simple lifts of one curve differ by a deck translation.** -/
theorem lift_rel (hu : u ∈ H) (h1 : c₁.Simple) (h2 : c₂.Simple) (n1 : ∀ r ∈ Ioc (0 : ℝ) 1, c₁.run r ≠ pt 0)
    (n2 : ∀ r ∈ Ioc (0 : ℝ) 1, c₂.run r ≠ pt 0) (k1 : ContinuousOn (coverOut u) c₁.trace) (k2 : ContinuousOn (coverOut u) c₂.trace)
    (h : c₁.map (coverOut u) = c₂.map (coverOut u)) : ∃ (n : ℤ) (χ : ℝ → ℝ), ContinuousOn χ (Icc 0 1) ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, χ r ∈ Ioc (0 : ℝ) 1 ∧ c₁.run r = tr (2 * π * n) (c₂.run (χ r))) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∃ r ∈ Ioc (0 : ℝ) 1, χ r = s := by
  obtain ⟨φ₁, p1, m1⟩ := cover_pic hu h1 n1 k1
  obtain ⟨φ₂, p2, m2⟩ := cover_pic hu h2 n2 k2
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hex : ∀ s : unitInterval, ∃ r : unitInterval, φ₂ r = φ₁ s := fun s => by
    obtain ⟨r, hr, e⟩ := p2.surj le_rfl zero_le_one le_rfl (x := φ₁ s) (by rw [p2.zero, p2.one]; exact p1.mem s.2)
    exact ⟨⟨r, hr⟩, e⟩
  choose χ hχ using hex
  have hq : Topology.IsClosedEmbedding (fun r : unitInterval => φ₂ r) :=
    (p2.cts.domRestrict).isClosedEmbedding fun a b e => Subtype.ext (m2.injOn a.2 b.2 e)
  have hχc : Continuous χ := by
    rw [hq.isEmbedding.continuous_iff]
    exact (p1.cts.domRestrict).congr fun s => (hχ s).symm
  have hχ0 : χ ⟨0, I0⟩ = ⟨0, I0⟩ := Subtype.ext (m2.injOn (χ _).2 I0 (by rw [hχ, p2.zero]; exact p1.zero))
  have hχ1 : χ ⟨1, I1⟩ = ⟨1, I1⟩ := Subtype.ext (m2.injOn (χ _).2 I1 (by rw [hχ, p2.one]; exact p1.one))
  set X : ℝ → ℝ := fun r => χ (projIcc 0 1 zero_le_one r) with hX
  have eX : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), X r = χ ⟨r, hr⟩ := fun r hr => by simp only [hX, projIcc_of_mem zero_le_one hr]
  have hXc : Continuous X := continuous_subtype_val.comp (hχc.comp continuous_projIcc)
  have hX0 : X 0 = 0 := by rw [eX 0 I0, hχ0]
  have hX1 : X 1 = 1 := by rw [eX 1 I1, hχ1]
  have hXφ : ∀ r ∈ Icc (0 : ℝ) 1, X r ∈ Icc (0 : ℝ) 1 ∧ φ₂ (X r) = φ₁ r := fun r hr => by rw [eX r hr]; exact ⟨(χ _).2, hχ _⟩
  have hpos : ∀ r ∈ Ioc (0 : ℝ) 1, X r ∈ Ioc (0 : ℝ) 1 := fun r hr => by
    obtain ⟨g1, g2⟩ := hXφ r ⟨hr.1.le, hr.2⟩
    refine ⟨lt_of_le_of_ne g1.1 fun e => ?_, g1.2⟩
    rw [← e, p2.zero, ← p1.zero] at g2
    exact hr.1.ne (m1.injOn I0 ⟨hr.1.le, hr.2⟩ g2)
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, coverOut u (c₁.run r) = coverOut u (c₂.run (X r)) := fun r hr => by
    obtain ⟨g1, g2⟩ := hXφ r hr
    rw [← p1.run r hr, ← p2.run _ g1, g2, h]
  have hfib : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ n : ℤ, wc (c₁.run r) = wc (c₂.run (X r)) + 2 * π * n := fun r hr =>
    N65_2Fin.fibre hu (n1 r hr) (n2 _ (hpos r hr)) (hrun r ⟨hr.1.le, hr.2⟩)
  let f : ℝ → ℝ := fun r => (wc (c₁.run r) - wc (c₂.run (X r))).re / (2 * π)
  have hf : ∀ r (n : ℤ), wc (c₁.run r) = wc (c₂.run (X r)) + 2 * π * n → f r = n := fun r n e => by
    have : wc (c₁.run r) - wc (c₂.run (X r)) = ((2 * π * n : ℝ) : ℂ) := by rw [e]; push_cast; ring
    show (_ : ℂ).re / _ = _
    rw [this, Complex.ofReal_re]; field_simp
  have hfc : ContinuousOn f (Ioc 0 1) := fun r hr => by
    have g1 : ContinuousAt (fun r => wc (c₁.run r)) r := (continuousAt_wc (n1 r hr)).comp (N17_2Window.continuous_run c₁).continuousAt
    have g2 : ContinuousAt (fun r => wc (c₂.run (X r))) r :=
      ContinuousAt.comp (f := fun r => c₂.run (X r)) (continuousAt_wc (n2 _ (hpos r hr))) ((N17_2Window.continuous_run c₂).comp hXc).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp (g1.sub g2)).div_const _).continuousWithinAt
  obtain ⟨n, hn⟩ := hfib 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨n, X, hXc.continuousOn, hX0, hX1, fun r hr => ⟨hpos r hr, ?_⟩, fun s hs => ?_⟩
  · obtain ⟨m, hm⟩ := hfib r hr
    have e := int_const isPreconnected_Ioc hfc (fun x hx => (hfib x hx).imp fun n hn => hf x n hn) hr (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨zero_lt_one, le_rfl⟩)
    rw [hf r m hm, hf 1 n hn] at e
    refine wc_inj (n1 r hr) (tr_ne (n2 _ (hpos r hr))) ?_
    rw [wc_tr (n2 _ (hpos r hr)), hm]
    have : m = n := by exact_mod_cast e
    rw [this]; push_cast; ring
  · obtain ⟨r, hr, e⟩ := p1.surj le_rfl zero_le_one le_rfl (x := φ₂ s) (by rw [p1.zero, p1.one]; exact p2.mem ⟨hs.1.le, hs.2⟩)
    obtain ⟨g1, g2⟩ := hXφ r hr
    have e2 : X r = s := m2.injOn g1 ⟨hs.1.le, hs.2⟩ (g2.trans e)
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h0 => ?_, hr.2⟩, e2⟩
    rw [← h0, hX0] at e2; exact hs.1.ne e2

theorem map_ends {F : SphereMap} (hF : ContinuousOn F c.trace) : (c.map F).run 0 = F (c.run 0) ∧ (c.map F).run 1 = F (c.run 1) := by
  constructor
  · show (c.map F).start = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace c) subset_rfl hF, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact congrArg F (N17_2Chart.run_coe c 0).symm
  · show (c.map F).finish = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace c) subset_rfl hF, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
    exact congrArg F (N17_2Chart.run_coe c 1).symm

/-- **Two simple lifts of one curve**: the first is the image of the second under a deck translation. -/
theorem lift_map (hu : u ∈ H) (h1 : c₁.Simple) (h2 : c₂.Simple) (n1 : ∀ r ∈ Ioc (0 : ℝ) 1, c₁.run r ≠ pt 0)
    (n2 : ∀ r ∈ Ioc (0 : ℝ) 1, c₂.run r ≠ pt 0) (k1 : ContinuousOn (coverOut u) c₁.trace) (k2 : ContinuousOn (coverOut u) c₂.trace)
    (h : c₁.map (coverOut u) = c₂.map (coverOut u)) : ∃ n : ℤ, c₁ = c₂.map (tr (2 * π * n)) := by
  obtain ⟨n, χ, hc, h0, -, h3, h4⟩ := lift_rel hu h1 h2 n1 n2 k1 k2 h
  have ht := tr_cont (2 * π * n)
  have e0 : c₁.run 0 = tr (2 * π * n) (c₂.run 0) := by
    have g1 : Tendsto (fun r => c₁.run r) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (c₁.run 0)) := (N17_2Window.continuous_run c₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have g2 : Tendsto (fun r => tr (2 * π * n) (c₂.run (χ r))) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (tr (2 * π * n) (c₂.run (χ 0)))) :=
      (((ht.comp (N17_2Window.continuous_run c₂)).comp_continuousOn hc) 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
    have e : c₁.run 0 = tr (2 * π * n) (c₂.run (χ 0)) := tendsto_nhds_unique g1 (g2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr using (h3 r hr).2.symm))
    rwa [h0] at e
  refine ⟨n, N44_1Fin.BacAux.simple_same h1 (simple_map h2 ht (tr_inj _)) ?_ ?_⟩
  · rw [trace_map' ht.continuousOn]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with e | e
      · rw [← e, e0]; exact mem_image_of_mem _ (run_trace c₂ ⟨le_rfl, zero_le_one⟩)
      · obtain ⟨g1, g2⟩ := h3 r ⟨e, hr.2⟩
        rw [g2]; exact mem_image_of_mem _ (run_trace c₂ ⟨g1.1.le, g1.2⟩)
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rcases hs.1.eq_or_lt with e | e
      · rw [← e, ← e0]; exact run_trace c₁ ⟨le_rfl, zero_le_one⟩
      · obtain ⟨r, hr, e⟩ := h4 s ⟨e, hs.2⟩
        rw [← e, ← (h3 r hr).2]; exact run_trace c₁ ⟨hr.1.le, hr.2⟩
  · exact e0.trans (map_ends ht.continuousOn).1.symm

theorem map_id' (c : Curve) : c.map (tr 0) = c := by
  rw [show tr 0 = id from funext tr_id]
  have h1 : c.map id = Curve.ofFun fun t => id (c.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c]
    exact N62_7Fin.map_ofFun (N17_2Window.continuous_run c).continuousOn (N17_2Window.continuous_run c).continuousOn
  rw [h1]; exact N62_7Fin.ofFun_run c

theorem tr_fix {n : ℤ} (hx : x ≠ pt 0) (h : x = tr (2 * π * n) x) : (2 * π * n : ℝ) = 0 := by
  have h1 := congrArg wc h
  rw [wc_tr hx] at h1
  have h2 : ((2 * π * n : ℝ) : ℂ) = 0 := by linear_combination -h1
  exact_mod_cast h2

/-- **Two lifts with the same start off `0`** are equal. -/
theorem lift_eq (hu : u ∈ H) (h1 : c₁.Simple) (h2 : c₂.Simple) (n1 : ∀ r ∈ Icc (0 : ℝ) 1, c₁.run r ≠ pt 0)
    (n2 : ∀ r ∈ Icc (0 : ℝ) 1, c₂.run r ≠ pt 0) (k1 : ContinuousOn (coverOut u) c₁.trace) (k2 : ContinuousOn (coverOut u) c₂.trace)
    (h : c₁.map (coverOut u) = c₂.map (coverOut u)) (h0 : c₁.run 0 = c₂.run 0) : c₁ = c₂ := by
  obtain ⟨n, hn⟩ := lift_map hu h1 h2 (fun r hr => n1 r ⟨hr.1.le, hr.2⟩) (fun r hr => n2 r ⟨hr.1.le, hr.2⟩) k1 k2 h
  have e := congrArg (fun c : Curve => c.run 0) hn
  simp only [(map_ends (tr_cont _).continuousOn).1, h0] at e
  rw [hn, tr_fix (n2 0 ⟨le_rfl, zero_le_one⟩) e, map_id']

/-- **Two lifts from `0` with the same end** are equal. -/
theorem lift_fin (hu : u ∈ H) (h1 : c₁.Simple) (h2 : c₂.Simple) (n1 : ∀ r ∈ Ioc (0 : ℝ) 1, c₁.run r ≠ pt 0)
    (n2 : ∀ r ∈ Ioc (0 : ℝ) 1, c₂.run r ≠ pt 0) (k1 : ContinuousOn (coverOut u) c₁.trace) (k2 : ContinuousOn (coverOut u) c₂.trace)
    (h : c₁.map (coverOut u) = c₂.map (coverOut u)) (h0 : c₁.run 1 = c₂.run 1) : c₁ = c₂ := by
  obtain ⟨n, hn⟩ := lift_map hu h1 h2 n1 n2 k1 k2 h
  have e := congrArg (fun c : Curve => c.run 1) hn
  simp only [(map_ends (tr_cont _).continuousOn).2, h0] at e
  rw [hn, tr_fix (n2 1 ⟨zero_lt_one, le_rfl⟩) e, map_id']

/-- `cover_tr` also holds at the point zero. -/
theorem cover_tr' (hu : u ∈ H) (n : ℤ) (x : Sph) : coverOut (-u⁻¹) (tr (gap u n) x) = exchange (coverOut u x) := by
  by_cases hx : x = pt 0
  · rw [hx, tr_zero]
    show exchange (coverIn _ _) = exchange (exchange (coverIn _ _))
    rw [N56_9Fin.coverIn_zero, N56_9Fin.coverIn_zero, exchange_pt (h_ne (inv_uh hu)), exchange_pt (h_ne hu), N59_2Fin.exchange_of_ne (h_ne (inv_uh hu))]
  · exact cover_tr hu n hx

theorem cont_tr (hu : u ∈ H) (n : ℤ) (k : ContinuousOn (coverOut u) c.trace) : ContinuousOn (coverOut (-u⁻¹)) (c.map (tr (gap u n))).trace := by
  rw [trace_map' (tr_cont _).continuousOn]
  have e : ∀ x ∈ tr (gap u n) '' c.trace, coverOut (-u⁻¹) x = exchange (coverOut u (tr (-gap u n) x)) := by
    rintro _ ⟨x, -, rfl⟩
    rw [cover_tr' hu, tr_tr, add_neg_cancel, tr_id]
  refine ContinuousOn.congr ?_ e
  refine ex_cont.comp_continuousOn (k.comp (tr_cont _).continuousOn ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [tr_tr, add_neg_cancel, tr_id]; exact hx

/-- The image of the translated curve. -/
theorem map_gap (hu : u ∈ H) (n : ℤ) (k : ContinuousOn (coverOut u) c.trace) :
    (c.map (tr (gap u n))).map (coverOut (-u⁻¹)) = (c.map (coverOut u)).map exchange := by
  have k' := cont_tr hu n k
  rw [trace_map' (tr_cont _).continuousOn] at k'
  rw [map_map' (tr_cont _).continuousOn k', map_map' k ex_cont.continuousOn]
  refine map_congr' (ContinuousOn.congr (ex_cont.comp_continuousOn k) fun x _ => cover_tr' hu n x) fun x _ => cover_tr' hu n x

/-- **Two curves from `0` whose images are exchanged** are translates of each other. -/
theorem lift_tr (hu : u ∈ H) (h1 : c₁.Simple) (h2 : c₂.Simple) (n1 : ∀ r ∈ Ioc (0 : ℝ) 1, c₁.run r ≠ pt 0)
    (n2 : ∀ r ∈ Ioc (0 : ℝ) 1, c₂.run r ≠ pt 0) (k1 : ContinuousOn (coverOut u) c₁.trace) (k2 : ContinuousOn (coverOut (-u⁻¹)) c₂.trace)
    (h : c₂.map (coverOut (-u⁻¹)) = (c₁.map (coverOut u)).map exchange) : ∃ n : ℤ, c₂ = c₁.map (tr (gap u n)) := by
  have ht := tr_cont (gap u 0)
  have hs := simple_map h1 ht (tr_inj _)
  have hp : ∀ r ∈ Ioc (0 : ℝ) 1, (c₁.map (tr (gap u 0))).run r ≠ pt 0 := fun r hr e => by
    have e0 : (c₁.map (tr (gap u 0))).trace = _ := trace_map' ht.continuousOn
    have h3 := run_trace (c₁.map (tr (gap u 0))) ⟨hr.1.le, hr.2⟩
    rw [e, e0] at h3
    obtain ⟨_, ⟨s, hs', rfl⟩, e3⟩ := h3
    have h4 : c₁.run s = pt 0 := by by_contra h5; exact tr_ne h5 e3
    have h5 : s = 0 := by by_contra h6; exact n1 s ⟨lt_of_le_of_ne hs'.1 (Ne.symm h6), hs'.2⟩ h4
    have h6 : (c₁.map (tr (gap u 0))).run 0 = pt 0 := by rw [(map_ends ht.continuousOn).1, ← h5, h4, tr_zero]
    exact hr.1.ne (hs ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2⟩ (h6.trans e.symm))
  obtain ⟨n, hn⟩ := lift_map (inv_uh hu) h2 hs n2 hp k2 (cont_tr hu 0 k1) (h.trans (map_gap hu 0 k1).symm)
  refine ⟨n, ?_⟩
  rw [hn, map_map' ht.continuousOn (tr_cont _).continuousOn]
  congr 1
  funext x
  show tr _ (tr _ x) = _
  rw [tr_tr]; congr 1; unfold gap; push_cast; ring

end IGBlueprint.Lib.N67_1Fin
