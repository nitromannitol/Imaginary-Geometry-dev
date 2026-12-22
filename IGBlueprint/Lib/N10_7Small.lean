import IGBlueprint.Lib.N10_7OutwardDefs
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.StrongMarkovConcat

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Small pieces of `outward107` (node 10.7). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

theorem ready_base107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall)
    (hd : 0 < e.displacement u) : (base107 k s e u).ready := by
  have havoid : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hb : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 hd.ne']
  have key : ∀ s' : Side, (Word.two (s'.select (-2 + |e.displacement u|) (avoid k))
      (s'.select (avoid k) (-2 + |e.displacement u|)) 0 0).ready := by
    intro s'
    have ha' : -2 < s'.select (-2 + |e.displacement u|) (avoid k) := by
      cases s'
      · exact hb
      · exact havoid
    have hb' : -2 < s'.select (avoid k) (-2 + |e.displacement u|) := by
      cases s'
      · exact havoid
      · exact hb
    have h0 : ∀ a b : ℝ, Word.two a b 0 0 = Word.adjacent a b := by
      intro a b; simp [Word.two, Word.adjacent]
    rw [h0]
    exact N37_3.adjacent_ready ha' hb'
  exact key _

/-! ### Words -/

theorem measurableSet_farSide (n : ℕ) (a : Marks) {P : ℝ × ℝ → Prop}
    (hP : MeasurableSet {x | P x}) :
    MeasurableSet {m : Marks | ∃ L : Marks, m = a ++ L ∧ L.length ≤ n ∧ ∀ x ∈ L, P x} := by
  have he : {m : Marks | ∃ L : Marks, m = a ++ L ∧ L.length ≤ n ∧ ∀ x ∈ L, P x} =
      (⋂ (i : ℕ) (_ : i < a.length), {m : Marks | m[i]? ∈ ({a[i]?} : Set (Option (ℝ × ℝ)))}) ∩
      {m : Marks | m[a.length + n]? ∈ ({none} : Set (Option (ℝ × ℝ)))} ∩
      ⋂ i : ℕ, {m : Marks | m[a.length + i]? ∈ ({none} ∪ some '' {x | P x})} := by
    ext m
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_singleton_iff]
    constructor
    · rintro ⟨L, rfl, hL, hLP⟩
      refine ⟨⟨fun i hi => List.getElem?_append_left hi, ?_⟩, fun i => ?_⟩
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact List.getElem?_eq_none hL
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rcases h : L[i]? with _ | x
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hLP x (List.mem_of_getElem? h), rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have htake : m.take a.length = a := by
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_take]
        split_ifs with hi
        · exact h1 i hi
        · exact (List.getElem?_eq_none (not_lt.1 hi)).symm
      refine ⟨m.drop a.length, ?_, ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop a.length m, htake]
      · have := List.getElem?_eq_none_iff.1 h2
        rw [List.length_drop]; omega
      · intro x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
        rw [List.getElem?_drop] at hi
        rcases h3 i with h | ⟨y, hy, he⟩
        · simp only [mem_singleton_iff] at h
          rw [h] at hi; exact absurd hi (by simp)
        · rw [hi] at he
          exact Option.some.inj he ▸ hy
  rw [he]
  have hm : ∀ (i : ℕ) (S : Set (Option (ℝ × ℝ))), MeasurableSet S →
      MeasurableSet {m : Marks | m[i]? ∈ S} := fun i S hS =>
    N25_1.measurable_list_getElem? i hS
  have hnone : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) := N25_1.measurableSet_option_none
  have hone : ∀ o : Option (ℝ × ℝ), MeasurableSet ({o} : Set (Option (ℝ × ℝ))) := by
    rintro (_ | x)
    · exact hnone
    · have := N25_1.measurableSet_option_some_image (MeasurableSet.singleton x)
      rwa [image_singleton] at this
  refine (MeasurableSet.inter (MeasurableSet.inter ?_ (hm _ _ hnone)) ?_)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm _ _ (hone _)
  · exact MeasurableSet.iInter fun i =>
      hm _ _ (hnone.union (N25_1.measurableSet_option_some_image hP))

theorem measurableSet_far107 (n : ℕ) (W : ℝ) (w0 : Word) :
    MeasurableSet {w : Word | w.ready ∧ FarExt n W w0 w} := by
  have hw : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  have hP (P : ℝ → Prop) (hP : MeasurableSet {x | P x}) :
      MeasurableSet {m : ℝ × ℝ | P m.1 ∧ |m.2| ≤ W} :=
    (measurable_fst hP).inter (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
      measurable_const)
  have hL := measurableSet_farSide n w0.left
    (hP (fun x => x ≤ -1) (measurableSet_Iic (a := (-1 : ℝ))))
  have hR := measurableSet_farSide n w0.right
    (hP (fun x => 1 ≤ x) (measurableSet_Ici (a := (1 : ℝ))))
  set SL : Set Marks := {m : Marks | ∃ L : Marks, m = w0.left ++ L ∧ L.length ≤ n ∧
    ∀ x ∈ L, x.1 ≤ -1 ∧ |x.2| ≤ W} with hSL
  set SR : Set Marks := {m : Marks | ∃ L : Marks, m = w0.right ++ L ∧ L.length ≤ n ∧
    ∀ x ∈ L, 1 ≤ x.1 ∧ |x.2| ≤ W} with hSR
  have he : {w : Word | w.ready ∧ FarExt n W w0 w} = {w : Word | w.ready} ∩
      ((fun w : Word => w.left) ⁻¹' SL ∩ (fun w : Word => w.right) ⁻¹' SR) := by
    refine Set.ext fun w => and_congr_right fun _ => ?_
    show FarExt n W w0 w ↔ w.left ∈ SL ∧ w.right ∈ SR
    constructor
    · rintro ⟨L, R, hl, hr, hLn, hRn, hLP, hRP⟩
      exact ⟨⟨L, hl, hLn, hLP⟩, ⟨R, hr, hRn, hRP⟩⟩
    · rintro ⟨⟨L, hl, hLn, hLP⟩, ⟨R, hr, hRn, hRP⟩⟩
      exact ⟨L, R, hl, hr, hLn, hRn, hLP, hRP⟩
  rw [he]
  exact N62_4.measurableSet_ready_word.inter
    (((measurable_fst.comp hw) hL).inter ((measurable_snd.comp hw) hR))

/-! ### The return event -/

/-- Curves which visit `F` and, not earlier, `K`. -/
theorem isClosed_visit {F K : Set Sph} (hF : IsClosed F) (hK : IsClosed K) :
    IsClosed {c : Curve | ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧
      c.run s ∈ F ∧ c.run t ∈ K} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  have happ : ∀ n : ℕ, ∃ b : Curve, (∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧
      b.run s ∈ F ∧ b.run t ∈ K) ∧ matchCost c.rep b.rep < 1/((n:ℝ)+1) := by
    intro n
    obtain ⟨b, hb, hcb⟩ := Metric.mem_closure_iff.1 hc (1/((n:ℝ)+1)) (by positivity)
    refine ⟨b, hb, ?_⟩
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    exact hcb
  choose b hb hm using happ
  choose s hs t ht hst hsF htK using hb
  choose g hg using fun n => CurveBorel.exists_mc_lt (hm n)
  let U : ℕ → unitInterval × unitInterval := fun n =>
    ((g n).symm ⟨s n, hs n⟩, (g n).symm ⟨t n, ht n⟩)
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_univ : IsCompact
    (univ : Set (unitInterval × unitInterval))).tendsto_subseq fun n => mem_univ (U n)
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hle : z.1 ≤ z.2 := by
    refine le_of_tendsto_of_tendsto' (continuous_fst.tendsto z |>.comp hz)
      (continuous_snd.tendsto z |>.comp hz) fun n => ?_
    exact (g (φ n)).symm.monotone (show (⟨s (φ n), hs (φ n)⟩ : unitInterval) ≤
      ⟨t (φ n), ht (φ n)⟩ from hst (φ n))
  have hlim : ∀ (E : Set Sph), IsClosed E → ∀ (v : unitInterval) (V W : ℕ → unitInterval),
      Tendsto (V ∘ φ) atTop (𝓝 v) → (∀ n, g n (V n) = W n) → (∀ n, (b n).rep (W n) ∈ E) →
      c.rep v ∈ E := by
    intro E hE v V W hV hgV hE'
    have h1 : Tendsto (fun n => c.rep (V (φ n))) atTop (𝓝 (c.rep v)) :=
      (c.rep.continuous.tendsto v).comp hV
    have h2 : Tendsto (fun n => (b (φ n)).rep (W (φ n))) atTop (𝓝 (c.rep v)) := by
      refine h1.congr_dist ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← hgV (φ n)]
      refine (CurveBorel.dist_le_sdist _ _).trans ?_
      refine (CurveBorel.le_mc _ _ (g (φ n)) _).trans ((hg (φ n)).le.trans ?_)
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ.id_le n) 1)
    exact hE.mem_of_tendsto h2 (Eventually.of_forall fun n => hE' (φ n))
  refine ⟨z.1, z.1.2, z.2, z.2.2, hle, ?_, ?_⟩
  · rw [show c.run z.1 = c.rep z.1 from N17_2Chart.run_coe c z.1]
    refine hlim F hF z.1 (fun n => (U n).1) (fun n => ⟨s n, hs n⟩)
      (continuous_fst.tendsto z |>.comp hz) (fun n => (g n).apply_symm_apply _) fun n => ?_
    rw [← N17_2Chart.run_coe]; exact hsF n
  · rw [show c.run z.2 = c.rep z.2 from N17_2Chart.run_coe c z.2]
    refine hlim K hK z.2 (fun n => (U n).2) (fun n => ⟨t n, ht n⟩)
      (continuous_snd.tendsto z |>.comp hz) (fun n => (g n).apply_symm_apply _) fun n => ?_
    rw [← N17_2Chart.run_coe]; exact htK n

theorem returns_meas107 (e : End) (d R : ℝ) : MeasurableSet {c : Curve | Exits107 R c} ∧
    ∃ M : Set (SphereMap × Curve), MeasurableSet M ∧ ∀ f c,
      ContinuousOn f (closure half) → c.trace ⊆ closure half →
        ((f,c) ∈ M ↔ Returns107 R f (e.near d) c) := by
  have hF : IsClosed (farSet107 R) := isClosed_farSet107 R
  constructor
  · have he : {c : Curve | Exits107 R c} = {c : Curve | ∃ s ∈ unitInterval, ∃ t ∈ unitInterval,
        s ≤ t ∧ c.run s ∈ farSet107 R ∧ c.run t ∈ univ} := by
      ext c
      constructor
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, t, ht, le_rfl, h, mem_univ _⟩
      · rintro ⟨t, ht, -, -, -, h, -⟩; exact ⟨t, ht, h⟩
    rw [he]
    exact (isClosed_visit hF isClosed_univ).measurableSet
  · letI : MetricSpace Sph := CurveBorel.sphMetric
    have hturn : Continuous e.turn := by
      unfold End.turn
      split_ifs
      exacts [continuous_id, N17_2Rev.continuous_exchange]
    set ρ : ℝ := Real.exp (-d) with hρ
    let O : ℕ → Set Sph := fun m => e.turn ⁻¹' (pt '' Metric.ball (0 : ℂ) (ρ - 1/((m:ℝ)+1)))
    let K : ℕ → Set Sph := fun m =>
      e.turn ⁻¹' (pt '' Metric.closedBall (0 : ℂ) (ρ - 1/((m:ℝ)+1)))
    have hOo : ∀ m, IsOpen (O m) := fun m =>
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage hturn
    have hKc : ∀ m, IsClosed (K m) := fun m =>
      (((isCompact_closedBall (0:ℂ) _).image OnePoint.continuous_coe).isClosed).preimage hturn
    have hOK : ∀ m, O m ⊆ K m := fun m =>
      preimage_mono (image_mono Metric.ball_subset_closedBall)
    have hnear : e.near d = e.turn ⁻¹' (pt '' Metric.ball (0 : ℂ) ρ) := by
      unfold End.near
      rw [hρ, ← N14_1.low_eq_disk]
      rfl
    have hKn : ∀ m, K m ⊆ e.near d := fun m => by
      rw [hnear]
      exact preimage_mono (image_mono (Metric.closedBall_subset_ball
        (sub_lt_self _ (by positivity))))
    have hnO : ∀ p ∈ e.near d, ∃ m, p ∈ O m := by
      intro p hp
      rw [hnear] at hp
      obtain ⟨z, hz, hzp⟩ := hp
      rw [mem_ball_zero_iff] at hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      exact ⟨m, z, mem_ball_zero_iff.2 (by linarith), hzp⟩
    obtain ⟨D, hDs, hDc, hDd⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (closure half)).exists_countable_dense_subset
    let M : Set (SphereMap × Curve) := ⋃ q ∈ D, ⋃ n : ℕ, ⋃ m : ℕ,
      {x | (∀ q' ∈ D ∩ Metric.ball q (1/((n:ℝ)+1)), x.1 q' ∈ K m) ∧
        ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧ x.2.run s ∈ farSet107 R ∧
          x.2.run t ∈ Metric.closedBall q (1/((n:ℝ)+1)/2)}
    refine ⟨M, ?_, fun f c hf hc => ?_⟩
    · refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_
      · have he : {x : SphereMap × Curve | ∀ q' ∈ D ∩ Metric.ball q (1/((n:ℝ)+1)), x.1 q' ∈ K m} =
            ⋂ q' ∈ D ∩ Metric.ball q (1/((n:ℝ)+1)), (fun x : SphereMap × Curve => x.1 q') ⁻¹' K m := by
          ext x; simp only [mem_setOf_eq, mem_iInter, mem_preimage]
        show MeasurableSet {x : SphereMap × Curve |
          ∀ q' ∈ D ∩ Metric.ball q (1/((n:ℝ)+1)), x.1 q' ∈ K m}
        rw [he]
        exact MeasurableSet.biInter (hDc.mono inter_subset_left) fun q' _ =>
          ((measurable_pi_apply q').comp measurable_fst) (hKc m).measurableSet
      · exact measurable_snd (isClosed_visit hF Metric.isClosed_closedBall).measurableSet
    · simp only [M, mem_iUnion, mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨q, -, n, m, hq, s, hs, t, ht, hst, hsF, htq⟩
        refine ⟨s, hs, t, ht, hst, hsF, hKn m ?_⟩
        have hmem : c.run t ∈ closure half := hc (N17_2Window.run_eq c t ▸ N17_2Chart.rep_mem_trace c _)
        have hball : c.run t ∈ Metric.ball q (1/((n:ℝ)+1)) :=
          Metric.closedBall_subset_ball (half_lt_self (by positivity)) htq
        have hcl : c.run t ∈ closure (D ∩ Metric.ball q (1/((n:ℝ)+1))) := by
          rw [inter_comm]
          exact Metric.isOpen_ball.inter_closure ⟨hball, hDd hmem⟩
        have hsub : D ∩ Metric.ball q (1/((n:ℝ)+1)) ⊆ closure half := inter_subset_left.trans hDs
        have := ((hf _ hmem).mono hsub).mem_closure_image hcl
        exact (closure_minimal (image_subset_iff.2 fun x hx => hq x hx :
          f '' (D ∩ Metric.ball q (1/((n:ℝ)+1))) ⊆ K m) (hKc m)) this
      · rintro ⟨s, hs, t, ht, hst, hsF, htN⟩
        have hmem : c.run t ∈ closure half := hc (N17_2Window.run_eq c t ▸ N17_2Chart.rep_mem_trace c _)
        obtain ⟨m, hm⟩ := hnO _ htN
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          ((hf _ hmem).preimage_mem_nhdsWithin ((hOo m).mem_nhds hm))
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
        have hpos : (0:ℝ) < 1/((n:ℝ)+1)/2 := by positivity
        obtain ⟨q, hqD, hq⟩ := Metric.mem_closure_iff.1 (hDd hmem) _ hpos
        refine ⟨q, hqD, n, m, fun q' hq' => ?_, s, hs, t, ht, hst, hsF,
          Metric.mem_closedBall.2 hq.le⟩
        refine hOK m (hball ⟨?_, hDs hq'.1⟩)
        have h1 := Metric.mem_ball.1 hq'.2
        have h2 : dist q (c.run t) < 1/((n:ℝ)+1)/2 := by rwa [dist_comm]
        rw [Metric.mem_ball]
        linarith [dist_triangle q' q (c.run t)]

/-! ### The same end -/

theorem firstTime_far {R : ℝ} {c : Curve} (he : Exits107 R c) :
    c.firstTime (farSet107 R) ∈ unitInterval ∧ c.run (c.firstTime (farSet107 R)) ∈ farSet107 R := by
  set S : Set ℝ := {t ∈ unitInterval | c.run t ∈ farSet107 R} with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter ((isClosed_farSet107 R).preimage (N17_2Window.continuous_run c)))
    fun t ht => ht.1
  have hne : S.Nonempty := he
  have hmem := hSc.sInf_mem hne
  have h1 : c.firstTime (farSet107 R) = sInf S := by
    show sInf (insert 1 S) = sInf S
    rw [csInf_insert hSc.bddBelow hne]
    exact inf_eq_right.2 ((csInf_le hSc.bddBelow hmem).trans hmem.1.2)
  rw [h1]
  exact hmem

theorem sameEnd107 (R : ℝ) (f : SphereMap) (N : Set Sph) (c c' : Curve)
    (hf : ContinuousOn f (closure half)) (hc : c.trace ⊆ closure half)
    (hc' : c'.trace ⊆ closure half)
    (he : Exits107 R c) (he' : Exits107 R c') (hs : stop107 R c = stop107 R c')
    (hr : ¬ Returns107 R f N c) (hr' : ¬ Returns107 R f N c') :
    SameEndVisits N (c.map f) (c'.map f) := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have main : ∀ d : Curve, d.trace ⊆ closure half → Exits107 R d → ¬ Returns107 R f N d →
      Curve.Prefix ((stop107 R d).map f) (d.map f) ∧
        Disjoint ((d.map f).after ((stop107 R d).map f)).trace N := by
    intro d hd hde hdr
    obtain ⟨hτ, hτF⟩ := firstTime_far hde
    set τ := d.firstTime (farSet107 R) with hτdef
    have hrun : ∀ v ∈ unitInterval, τ ≤ v → f (d.run v) ∉ N := fun v hv hτv hN =>
      hdr ⟨τ, hτ, v, hv, hτv, hτF, hN⟩
    set p := N17_2Chart.comp f d.rep hf fun u => hd (N17_2Chart.rep_mem_trace d u) with hp
    have hpv : ∀ x : unitInterval, p x = f (d.run x) := fun x => by
      rw [hp, N17_2Chart.comp_apply, N17_2Chart.run_coe]
    have hmap : d.map f = Curve.ofRaw p := N17_2Chart.map_eq hK hd hf
    have h1 : (stop107 R d).map f = Curve.ofRaw (N17_2Raw.piece p 0 τ) :=
      N17_2Raw.part_map hK hd hf 0 τ
    rcases eq_or_lt_of_le (N4_3Rep.clock_nonneg p 1) with h0 | hL
    · have hconst : ∀ x, p x = p 0 := fun x => N6_2.const_of_clock_one h0.symm x
      have hpiece : (stop107 R d).map f = d.map f := by
        rw [h1, hmap]
        congr 1
        refine ContinuousMap.ext fun x => ?_
        rw [N17_2Raw.piece_apply, hconst x, hconst]
      have htr : ∀ q ∈ (d.map f).trace, q ∉ N := by
        intro q hq
        rw [hmap, N15_3G1Cut.trace_ofRaw] at hq
        obtain ⟨x, rfl⟩ := hq
        rw [hconst x, ← hconst ⟨τ, hτ⟩, hpv]
        exact hrun τ hτ le_rfl
      rw [hpiece]
      refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _⟩, ?_⟩
      have hex : ∃ e, ∃ t ∈ unitInterval, (d.map f).part 0 t = d.map f ∧ (d.map f).part t 1 = e :=
        ⟨_, 1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _, rfl⟩
      obtain ⟨t, ht, -, h3⟩ := Classical.epsilon_spec hex
      refine Set.disjoint_left.2 fun q hq => htr q ?_
      unfold Curve.after at hq
      rw [← h3] at hq
      exact N30_1Subparts.trace_part_subset ht.1 ht.2 le_rfl hq
    · have hpre : (Curve.ofRaw p).part 0 (StrongMarkov.phr p τ) = (stop107 R d).map f := by
        have h2 := StrongMarkov.part_ofRaw hL (α := 0) (β := τ) ⟨le_rfl, zero_le_one⟩ hτ hτ.1
        rw [StrongMarkov.phr_zero hL] at h2
        rw [h2, h1]
        refine N1_2.ofFun_eq_ofRaw fun x => ?_
        rfl
      refine ⟨⟨_, StrongMarkov.phr_mem p τ, hmap ▸ hpre⟩, ?_⟩
      have htm := StrongMarkov.phr_mem p τ
      rw [← hpre, hmap, StrongMarkov.after_part (StrongMarkov.Lc_ofRaw_pos hL) htm,
        N15_1.trace_part _ htm.1 htm.2 le_rfl]
      refine Set.disjoint_left.2 ?_
      rintro q ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hvu⟩ : ∃ v ∈ Icc τ 1, StrongMarkov.phr p v = u := by
        have h1 : u ∈ Icc (StrongMarkov.phr p τ) (StrongMarkov.phr p 1) := by
          rw [StrongMarkov.phr_one hL]; exact hu
        exact intermediate_value_Icc hτ.2 (StrongMarkov.continuous_phr p).continuousOn h1
      have hvI : v ∈ unitInterval := ⟨hτ.1.trans hv.1, hv.2⟩
      rw [← hvu, StrongMarkov.run_phr hL, projIcc_of_mem zero_le_one hvI, hpv]
      exact hrun v hvI hv.1
  obtain ⟨h1, h2⟩ := main c hc he hr
  obtain ⟨-, h3⟩ := main c' hc' he' hr'
  obtain ⟨h4, -⟩ := main c' hc' he' hr'
  rw [← hs] at h3 h4
  exact ⟨_, h1, h4, h2, h3⟩

end IGBlueprint.Lib.N10_7
