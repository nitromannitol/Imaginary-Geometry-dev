import IGBlueprint.Lib.N78_LastCore
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N78_Determine

/-!
# Node 78.2: the two arcs built from a segment and a path, and curves recovered from a chart
-/

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_DetCurves

open IGBlueprint IGBlueprint.Lib
open Complex (I)

theorem simple_start {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (Curve.ofFun F).Simple ∧ (Curve.ofFun F).start = F 0 := by
  obtain ⟨φ, mono, surj, run⟩ := N5_2Fin.exists_clock hF
  refine ⟨fun a ha b hb e => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := surj ⟨a, ha⟩
    obtain ⟨t, ht⟩ := surj ⟨b, hb⟩
    have ra : (Curve.ofFun F).run a = F s := by
      have := run s
      rwa [hs] at this
    have rb : (Curve.ofFun F).run b = F t := by
      have := run t
      rwa [ht] at this
    have : s = t := Subtype.ext (hi s.2 t.2 (ra.symm.trans (e.trans rb)))
    rw [this, ht] at hs
    exact (congrArg Subtype.val hs).symm
  · have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨u, hu⟩ := surj ⟨0, zero⟩
    have φ0 : φ ⟨0, zero⟩ = ⟨0, zero⟩ :=
      le_antisymm ((mono (show (⟨0, zero⟩ : unitInterval) ≤ u from u.2.1)).trans_eq hu)
        (φ ⟨0, zero⟩).2.1
    have := run ⟨0, zero⟩
    rw [φ0] at this
    exact this

/-- The part of a simple curve after one of its points. -/
theorem between_end {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (t1 : t < 1) {p : Sph} (e : F t = p) :
    let C := Curve.ofFun F
    (C.between p C.finish).Simple ∧ (C.between p C.finish).start = p ∧
      (C.between p C.finish).trace = F '' Icc t 1 := by
  intro C
  have Cs : C.Simple := (simple_start hF hi).1
  obtain ⟨φ, mono, surj, run⟩ := N5_2Fin.exists_clock hF
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set τ : unitInterval := ⟨t, ht⟩ with hτ
  set e1 : unitInterval := ⟨1, one⟩ with he1
  have φ1 : φ e1 = e1 := by
    obtain ⟨u, hu⟩ := surj e1
    exact le_antisymm (φ e1).2.2 (hu.symm.trans_le (mono (show u ≤ e1 from u.2.2)))
  have r1 : C.run 1 = F 1 := by
    have := run e1
    rwa [φ1] at this
  have rt : C.run (φ τ : ℝ) = p := (run τ).trans e
  have φt1 : (φ τ : ℝ) < 1 := by
    refine lt_of_le_of_ne (φ τ).2.2 fun d => t1.ne (hi ht one ?_)
    rw [e, ← rt, d, r1]
  have f0 : C.firstTime {p} = (φ τ : ℝ) := N78_Determine.first_eq Cs (φ τ).2 rt
  have f1 : C.firstTime {C.finish} = 1 := N78_Determine.first_eq Cs one rfl
  have img : C.run '' Icc (φ τ : ℝ) 1 = F '' Icc t 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have si : s ∈ Icc (0 : ℝ) 1 := ⟨(φ τ).2.1.trans hs.1, hs.2⟩
      obtain ⟨u, hu⟩ := surj ⟨s, si⟩
      have ru : C.run s = F u := by
        have := run u
        rwa [hu] at this
      rcases le_or_gt τ u with c | c
      · exact ⟨u, ⟨c, u.2.2⟩, ru.symm⟩
      · have le : s ≤ (φ τ : ℝ) := by
          have := mono c.le
          rw [hu] at this
          exact this
        have : s = (φ τ : ℝ) := le_antisymm le hs.1
        exact ⟨t, left_mem_Icc.2 ht.2, by rw [e, this, rt]⟩
    · rintro _ ⟨u, hu, rfl⟩
      have ui : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2⟩
      exact ⟨φ ⟨u, ui⟩, ⟨mono (show τ ≤ ⟨u, ui⟩ from hu.1), (φ ⟨u, ui⟩).2.2⟩, run ⟨u, ui⟩⟩
  unfold Curve.between
  rw [f0, f1]
  refine ⟨N4_5B.simple_part Cs (φ τ).2.1 φt1 le_rfl, (N1_1J.part_start _ _ _).trans rt, ?_⟩
  rw [N15_1.trace_part C (φ τ).2.1 φt1.le le_rfl]
  exact img

/-- A simple curve on an arc, started at the start of the arc, meets the points in order. -/
theorem first_mono {c : Curve} (hc : c.Simple) {b : ℝ → ℂ} (bc : ContinuousOn b (Icc 0 1))
    (bi : InjOn b (Icc 0 1)) (tr : c.trace = pt '' (b '' Icc 0 1)) (start : c.start = pt (b 0))
    {q1 q2 : ℝ} (h1 : q1 ∈ Icc (0 : ℝ) 1) (h2 : q2 ∈ Icc (0 : ℝ) 1) (lt : q1 < q2) :
    c.firstTime {pt (b q1)} < c.firstTime {pt (b q2)} := by
  have time : ∀ q ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, c.run t = pt (b q) := by
    intro q hq
    have : pt (b q) ∈ c.trace := tr ▸ mem_image_of_mem _ (mem_image_of_mem _ hq)
    exact this
  have first : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : Sph, c.run t = p → c.firstTime {p} = t := by
    intro t ht p e
    have : insert (1 : ℝ) {s | s ∈ unitInterval ∧ c.run s ∈ ({p} : Set Sph)} = {1, t} := by
      ext s
      constructor
      · rintro (rfl | ⟨hs, es⟩)
        · exact Or.inl rfl
        · exact Or.inr (hc hs ht (es.trans e.symm))
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, e⟩
    unfold Curve.firstTime
    rw [this, csInf_pair]
    exact min_eq_right ht.2
  obtain ⟨t1, i1, e1⟩ := time q1 h1
  obtain ⟨t2, i2, e2⟩ := time q2 h2
  rw [first t1 i1 _ e1, first t2 i2 _ e2]
  let g : Icc (0 : ℝ) 1 → Sph := fun s => pt (b s)
  have gc : Continuous g := OnePoint.continuous_coe.comp bc.domRestrict
  have gi : Function.Injective g := fun s t e =>
    Subtype.ext (bi s.2 t.2 (OnePoint.coe_injective e))
  have emb := gc.isClosedEmbedding gi
  set K := c.run '' Icc 0 t2 with hK
  have Ksub : K ⊆ range g := by
    rintro _ ⟨t, ht, rfl⟩
    have : c.run t ∈ c.trace := ⟨t, ⟨ht.1, ht.2.trans i2.2⟩, rfl⟩
    rw [tr] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := this
    exact ⟨⟨s, hs⟩, e⟩
  have pre : IsPreconnected (g ⁻¹' K) := by
    rw [← emb.isInducing.isPreconnected_image, image_preimage_eq_of_subset Ksub]
    exact isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn
  have pre' := pre.image _ continuous_subtype_val.continuousOn
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m0 : (0 : ℝ) ∈ Subtype.val '' (g ⁻¹' K) :=
    ⟨⟨0, zero⟩, ⟨0, left_mem_Icc.2 i2.1, start⟩, rfl⟩
  have m2 : q2 ∈ Subtype.val '' (g ⁻¹' K) :=
    ⟨⟨q2, h2⟩, ⟨t2, right_mem_Icc.2 i2.1, e2⟩, rfl⟩
  obtain ⟨s, ⟨t, ht, et⟩, es⟩ := pre'.Icc_subset m0 m2 ⟨h1.1, lt.le⟩
  have : t = t1 := by
    refine hc ⟨ht.1, ht.2.trans i2.2⟩ i1 (et.trans ?_)
    rw [e1]
    show pt (b (s : ℝ)) = _
    rw [es]
  refine lt_of_le_of_ne (this ▸ ht.2) fun d => lt.ne (bi h1 h2 (OnePoint.coe_injective ?_))
  show pt (b q1) = pt (b q2)
  rw [← e1, ← e2, d]

/-- A segment of the imaginary axis followed by a simple curve which meets the segment only
at its start. -/
theorem segment_join {H y : ℝ} (ne : H ≠ y) {Q : Curve} (hQ : Q.start = pt ((y : ℂ) * I))
    (Qs : Q.Simple) (meet : ∀ t ∈ uIcc H y, pt ((t : ℂ) * I) ∈ Q.trace → t = y) :
    let J := ((linePiece H y).map (atInfinity (fun z => z * I))).join Q
    J.Simple ∧ J.start = pt ((H : ℂ) * I) := by
  intro J
  set g : ℝ → Sph := fun t => realPt (H + t * (y - H)) with hg
  have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have gi : InjOn g unitInterval := by
    intro s _ t _ e
    have : H + s * (y - H) = H + t * (y - H) := by
      exact_mod_cast OnePoint.coe_injective e
    exact mul_right_cancel₀ (sub_ne_zero.2 ne.symm) (add_left_cancel this)
  have rotc : Continuous (atInfinity (fun z => z * I)) :=
    (Homeomorph.mulRight₀ I Complex.I_ne_zero).onePointCongr.continuous
  have roti : Function.Injective (atInfinity (fun z => z * I)) :=
    (Homeomorph.mulRight₀ I Complex.I_ne_zero).onePointCongr.injective
  have S := simple_start gc.continuousOn gi
  have e : linePiece H y = Curve.ofFun g := rfl
  set F : ℝ → Sph := atInfinity (fun z => z * I) ∘ (Curve.ofFun g).run with hF
  have Fc : ContinuousOn F unitInterval := rotc.comp_continuousOn (N1_2.continuousOn_run _)
  have Fi : InjOn F unitInterval := fun s hs t ht e' => S.1 hs ht (roti e')
  have me : (linePiece H y).map (atInfinity (fun z => z * I)) = Curve.ofFun F := by rw [e]; rfl
  have A := simple_start Fc Fi
  have run0 : (Curve.ofFun g).run 0 = g 0 := S.2
  have st : F 0 = pt ((H : ℂ) * I) := by
    rw [hF, Function.comp_apply, run0]
    show atInfinity _ (pt (((H + 0 * (y - H) : ℝ) : ℂ))) = _
    rw [zero_mul, add_zero]
    rfl
  have fin : (Curve.ofFun F).finish = pt ((y : ℂ) * I) := by
    rw [N78_LastChamber.fin_ofFun Fc, hF, Function.comp_apply,
      show (Curve.ofFun g).run 1 = g 1 from N78_LastChamber.fin_ofFun gc.continuousOn]
    show atInfinity _ (pt (((H + 1 * (y - H) : ℝ) : ℂ))) = _
    rw [show H + 1 * (y - H) = y by ring]
    rfl
  have tr : (Curve.ofFun F).trace = pt '' ((fun t : ℝ => (t : ℂ) * I) '' uIcc H y) := by
    rw [N30_2Trace.trace_ofFun Fc, hF, image_comp,
      show (Curve.ofFun g).run '' unitInterval = g '' unitInterval from by
        rw [← N30_2Trace.trace_ofFun gc.continuousOn]
        rfl,
      ← segment_eq_uIcc, segment_eq_image']
    simp only [image_image]
    rfl
  have J' : J = (Curve.ofFun F).join Q := by rw [← me]
  refine ⟨?_, ?_⟩
  · rw [J']
    refine N7_3Fin.simple_join (fin.trans hQ.symm) A.1 Qs fun p hp hq => ?_
    rw [tr] at hp
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    rw [meet t ht hq, hQ]
  · have finm : ((linePiece H y).map (atInfinity (fun z => z * I))).finish = Q.start := by
      rw [me, fin, hQ]
    show J.run 0 = _
    have : J = N1_1J.joinC (Curve.ofFun F, Q) := by
      rw [J', N1_1J.joinC_eq_join (fin.trans hQ.symm)]
    rw [this]
    exact (N27_1.PrefixState.start_joinC (fin.trans hQ.symm)).trans (A.2.trans st)

section Recover

theorem inverse_at {f : SphereMap} {K : Set Sph} (inj : InjOn f K) {x : Sph} (hx : x ∈ K) :
    InverseOn f K (f x) = x := by
  have s : InverseOn f K (f x) ∈ K ∧ f (InverseOn f K (f x)) = f x :=
    Classical.epsilon_spec (p := fun z => z ∈ K ∧ f z = f x) ⟨x, hx, rfl⟩
  exact inj s.1 hx s.2

theorem inverse_continuous {f : SphereMap} {K : Set Sph} (hK : IsCompact K) (fc : ContinuousOn f K)
    (inj : InjOn f K) : ContinuousOn (InverseOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
    (fc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, inverse_at inj hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, xC⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    rw [mem_preimage, inverse_at inj hx]
    exact xC

/-- A curve in the image of a chart is recovered from its preimage. -/
theorem recover {f : SphereMap} (fc : ContinuousOn f (closure half)) (inj : InjOn f (closure half))
    {c : Curve} (hc : c.trace ⊆ f '' closure half) :
    N14_4.mapOnTrace (closure half) f (c.map (InverseOn f (closure half))) = c := by
  set g := InverseOn f (closure half) with hg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfK : IsCompact (f '' closure half) := hK.image_of_continuousOn fc
  have gc : ContinuousOn g (f '' closure half) := inverse_continuous hK fc inj
  have maps : MapsTo g (f '' closure half) (closure half) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hg, inverse_at inj hx]
    exact hx
  have inside : (c.map g).trace ⊆ closure half := by
    have cont : ContinuousOn (g ∘ c.run) unitInterval :=
      gc.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩
    unfold Curve.map
    rw [N30_2Trace.trace_ofFun cont]
    rintro _ ⟨t, ht, rfl⟩
    exact maps (hc ⟨t, ht, rfl⟩)
  rw [N14_4.mapOnTrace_apply inside, N7_3Base.curve_map_map hfK hK fc gc maps hc]
  have : c.map (f ∘ g) = c.map id := by
    refine N7_3Base.curve_map_congr_trace fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hc hz
    rw [Function.comp_apply, hg, inverse_at inj hx]
    rfl
  rw [this]
  unfold Curve.map
  exact N1_2.ofFun_run (Quot.inductionOn c fun p => N4_3Rep.hasRep_ofRaw p)

theorem closure_chart {f : SphereMap} {U : Set Sph} {x y : Sph} (hf : StripChart f U x y) :
    f '' closure half = closure U := by
  obtain ⟨⟨⟨⟨-, -, bij, -, -⟩, fc⟩, -, -⟩, -⟩ := hf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine Subset.antisymm ?_ ?_
  · rw [← bij.image_eq]
    exact fc.image_closure
  · rw [← bij.image_eq]
    exact closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn fc).isClosed

end Recover

section Stays

variable {m H h h' : ℝ} {b c : ℝ → ℂ} {B : Curve}

/-- The piece of a path between the legs that crosses a pocket stays in its closure. -/
theorem piece_in (hm : 0 < m) (b0 : N78_LastChamber.Path m H h b)
    (c0 : N78_LastChamber.Path m H h' c) (W : N78_Determine.Between m H b c B) {s q1 q2 r1 r2 : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (P : N78_Determine.Pocket b c s q1 q2 r1 r2) :
    (B.between (pt (N77_4.extPath b q1)) (pt (N77_4.extPath b q2))).trace ⊆
      pt '' closure (N78_Pockets.Lens.body (N77_4.extPath b) (N77_4.extPath c) q1 q2 r1 r2) := by
  obtain ⟨p0, ps, L⟩ := P
  have Lb := b0.toCross.properLine hm
  have Lc := c0.toCross.properLine hm
  have Lx := (W.held.cross hm).properLine hm
  have time : ∀ q r : ℝ, q ∈ Icc (0 : ℝ) 1 → N77_4.extPath b q = N77_4.extPath c r →
      ∃ t ∈ Icc (0 : ℝ) 1, N77_4.extPath (N77_4.uc B) t = N77_4.extPath b q := by
    intro q r hq e
    obtain ⟨t, et⟩ := N78_Determine.on_line Lb Lc Lx W.low W.high e
    have re := (N78_Determine.re_ext b0.toCross).2.1 q hq
    exact ⟨t, N78_Determine.param_mem hm (W.held.cross hm) (et ▸ re.1) (et ▸ re.2), et⟩
  have i1 : q1 ∈ Icc (0 : ℝ) 1 := ⟨p0, L.lt.le.trans (ps.trans hs.2)⟩
  have i2 : q2 ∈ Icc (0 : ℝ) 1 := ⟨p0.trans L.lt.le, ps.trans hs.2⟩
  obtain ⟨t1, j1, e1⟩ := time q1 r1 i1 L.fst
  obtain ⟨t2, j2, e2⟩ := time q2 r2 i2 L.snd
  have lt : t1 < t2 := (N78_Pockets.order_iff Lb Lx W.low e1.symm e2.symm).1 L.lt
  have run : ∀ q t : ℝ, t ∈ Icc (0 : ℝ) 1 → N77_4.extPath (N77_4.uc B) t = N77_4.extPath b q →
      B.firstTime {pt (N77_4.extPath b q)} = t := by
    intro q t ht e
    refine N78_Determine.first_eq W.held.simple ht ?_
    rw [W.held.run ht, ← N77_4.extPath_mid (N77_4.uc B) ht, e]
  unfold Curve.between
  rw [run q1 t1 j1 e1, run q2 t2 j2 e2, N15_1.trace_part B j1.1 lt.le j2.2]
  rintro _ ⟨t, ht, rfl⟩
  have i : t ∈ Icc (0 : ℝ) 1 := ⟨j1.1.trans ht.1, ht.2.trans j2.2⟩
  rw [W.held.run i, ← N77_4.extPath_mid (N77_4.uc B) i]
  exact mem_image_of_mem _ (L.stays Lx W.low W.high e1.symm e2.symm (mem_image_of_mem _ ht))

end Stays

end IGBlueprint.Lib.N78_DetCurves
