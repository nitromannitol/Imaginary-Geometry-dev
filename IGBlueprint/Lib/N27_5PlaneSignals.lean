import IGBlueprint.Lib.N27_5PlaneTransfer
import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.N27_5SitesSeam
import IGBlueprint.Lib.N27_5_RestrictSheet
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N25_6TerminalLocalField
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.S22

/-! # The signals of node 27.5 in the plane

The plane sample is the aligned lift of an entrance record. Its marked fresh visits are clear
visits of the ray stopped on a large window of the exhaustion, where the exit light applies. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N29_1 LQGMetric InteractingSLE.GFF

/-- A fresh point of a traversal of the plane ray is a clear time of the ray. -/
theorem clearTime_of_fresh {e : PlaneRay} {a : Passage} {s T : ℝ} {z : ℂ}
    (hexp : ∀ t, Complex.exp (a.pos t) = e.η t) (hne : ∀ t, e.η t ≠ 0) (hcont : Continuous e.η)
    (hf : (a.project z).fresh s) (hI : a.I = univ) (hT : s < T) : ClearTime e s T := by
  have hv : ∀ t, (a.project z).pos t = e.η t + z := by
    intro t
    show Complex.exp (a.pos t) + z = _
    rw [hexp]
  have hvI : (a.project z).I = univ := hI
  obtain ⟨⟨d, hd, _, _, hinj, _⟩, _, hiso⟩ := hf
  have hinjη : InjOn e.η (Icc (s - d) (s + d)) := by
    intro u hu v hv' huv
    refine hinj hu hv' ?_
    rw [hv, hv, huv]
  set δ := min d ((T - s) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hd (by linarith)
  have hN : Ioo (s - δ) (s + δ) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have h1 := hiso _ hN
  set K := e.η '' Iic (s - δ) with hK
  have h2 : e.η s ∉ closure K := by
    intro hc
    apply h1
    have h3 : closure ((a.project z).pos '' (((a.project z).I ∩ Iic s) \ Ioo (s - δ) (s + δ)))
        ⊇ (fun w => w + z) '' closure K := by
      have h4 : (fun w => w + z) '' K ⊆
          (a.project z).pos '' (((a.project z).I ∩ Iic s) \ Ioo (s - δ) (s + δ)) := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, ⟨⟨by rw [hvI]; trivial, ?_⟩, ?_⟩, hv u⟩
        · show u ≤ s
          exact le_trans (show u ≤ s - δ from hu) (by linarith)
        · intro hm
          exact absurd hm.1 (not_lt.2 hu)
      exact (image_closure_subset_closure_image (by fun_prop)).trans (closure_mono h4)
    rw [hv]
    exact h3 ⟨_, hc, rfl⟩
  have h5 : e.η s ∉ insert (0 : ℂ) (closure K) := by
    rw [mem_insert_iff, not_or]
    exact ⟨hne s, h2⟩
  have hcl : IsClosed (insert (0 : ℂ) (closure K)) := by
    rw [insert_eq]
    exact isClosed_singleton.union isClosed_closure
  have h6 : (insert (0 : ℂ) (closure K))ᶜ ∈ 𝓝 (e.η s) :=
    hcl.isOpen_compl.mem_nhds h5
  have h7 := hcont.continuousAt.preimage_mem_nhds h6
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 h7
  set δ' := min (ε / 2) (δ / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'δ : δ' < δ := (min_le_right _ _).trans_lt (by linarith)
  have hδd : δ ≤ d := min_le_left _ _
  have hδT : δ ≤ (T - s) / 2 := min_le_right _ _
  refine ⟨s - δ', s + δ', by linarith, by linarith, by linarith,
    hinjη.mono (Icc_subset_Icc (by linarith) (by linarith)), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ htr
  have hu1 : u ∈ Metric.ball s ε := by
    have h8 : δ' ≤ ε / 2 := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu2 : e.η u ∉ insert (0 : ℂ) (closure K) := hεs hu1
  rcases htr with h0 | ⟨v, hv', hvu⟩
  · exact hu2 (Or.inl h0)
  · rcases le_or_gt v (s - δ) with hvs | hvs
    · exact hu2 (Or.inr (subset_closure ⟨v, hvs, hvu⟩))
    · have hv1 : v ∈ Icc (s - d) (s + d) :=
        ⟨by linarith, by
          have : v ≤ s - δ' := hv'
          linarith⟩
      have hu3 : u ∈ Icc (s - d) (s + d) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h9 := hinjη hv1 hu3 hvu
      have : v ≤ s - δ' := hv'
      linarith [hu.1]

/-- The exit light at one window of the exhaustion, carried to the absolute laws. -/
theorem exit_light_entrance {k : ℝ} {R : Test} (he : ExitLight k R) {p : Seed} (hp : p.good)
    (hq : p.q = k) (l : Sheet) (D : Window) (hD : Disk D) (ho : l.«over» D)
    (hz : l.z ∉ closure (points D))
    (J : Measure (PlaneRay × PlaneField)) (hJ : ExitTransfer p J) (n : ℕ)
    (hn : insideCompactly (around D l.z) (exhauster ⊤ n)) :
    ∀ᵐ x ∂J, ∀ (j : ℤ) (s : ℝ),
      let e := x.1.exitRay (exhauster ⊤ n)
      ClearTime e s (e.exitTime (exhauster ⊤ n)) → e.η s + l.z ∈ points D →
      l.log (e.η s + l.z) = deck j (e.tipLog s) →
      ∃ a b : ℚ, (a : ℝ) < s ∧ s < (b : ℝ) ∧ (b : ℝ) < e.exitTime (exhauster ⊤ n) ∧
        let v := fun t => e.η t + l.z
        MapsTo v (Icc (a : ℝ) (b : ℝ)) (points D) ∧ InjOn v (Icc (a : ℝ) (b : ℝ)) ∧
        AreaHit R (shift (moveField D (-l.z) 0 x.2 + regular D (l.insertion p)) ((j : ℝ)*p.r))
          (Curve.ofFun fun t => pt (v (a + ((b : ℝ)-a)*t))) := by
  set V := exhauster ⊤ n with hV
  have h0V : (0 : ℂ) ∈ points V := zero_mem_exhauster n
  have hVcpt : IsCompact (closure (points V)) := (isBounded_exhauster n).isCompact_closure
  obtain ⟨r, hr0, hr⟩ := (isBounded_exhauster n).closure.subset_ball_lt 0 (0 : ℂ)
  set U : Window := ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ with hU
  have hVU : exitWindow V U :=
    ⟨h0V, (exhauster_top.1 n).1.2.1, hVcpt, hr⟩
  have hUd : properData U (fun _ => 0) := disc_data hr0
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hP := N27_1.exitJoint_spec h22 hp hUd hVU
  obtain ⟨A, hAU, hVA, htr⟩ := hJ U V (fun _ => 0) hUd hVU _ hP
  have hDV : insideCompactly (around D l.z) V := hn
  have hDz : ∀ w ∈ points D, w - l.z ∈ points (around D l.z) := by
    intro w hw
    have : around D l.z = win {w | w + l.z ∈ points D} := by
      unfold around
      rw [if_neg]
      rintro rfl
      exact hz (subset_closure trivial)
    rw [this]
    have hopen : IsOpen {w : ℂ | w + l.z ∈ points D} :=
      D.isOpen.preimage (by fun_prop : Continuous fun w : ℂ => w + l.z)
    show w - l.z ∈ interior {w : ℂ | w + l.z ∈ points D}
    rw [hopen.interior_eq]
    show w - l.z + l.z ∈ points D
    rwa [sub_add_cancel]
  have hmaps : MapsTo (fun w => w + -l.z) (points D) (points A) := by
    intro w hw
    show w + -l.z ∈ points A
    rw [← sub_eq_add_neg]
    exact hVA (subset_closure (hDV.2 (subset_closure (hDz w hw))))
  have hfield : ∀ {W : Window}, A ≤ W → ∀ g : Fld W,
      moveField D (-l.z) 0 (restrictDist A g) = moveField D (-l.z) 0 g := by
    intro W hAW g
    rw [← N25_2.restrictField_eq hAW]
    exact N25_6.pullAdd_restrict_domain hAW
      (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h) hmaps
      continuousOn_const g
  have h1 := he p U V (fun _ => 0) hp hq hUd hVU l D hD hDV ho hz
  set Ψ : PlaneRay × Fld A → Prop := fun x => ∀ (j : ℤ) (s : ℝ),
    ClearTime x.1 s (x.1.exitTime V) → x.1.η s + l.z ∈ points D →
    l.log (x.1.η s + l.z) = deck j (x.1.tipLog s) →
    ∃ a b : ℚ, (a : ℝ) < s ∧ s < (b : ℝ) ∧ (b : ℝ) < x.1.exitTime V ∧
      let v := fun t => x.1.η t + l.z
      MapsTo v (Icc (a : ℝ) (b : ℝ)) (points D) ∧ InjOn v (Icc (a : ℝ) (b : ℝ)) ∧
      AreaHit R (shift (moveField D (-l.z) 0 x.2 + regular D (l.insertion p)) ((j : ℝ)*p.r))
        (Curve.ofFun fun t => pt (v (a + ((b : ℝ)-a)*t))) with hΨ
  have h2 : ∀ᵐ x ∂exitJoint p (fun _ => 0) V U, Ψ (x.1, restrictDist A x.2) := by
    filter_upwards [h1] with x hx j s h3 h4 h5
    dsimp only
    rw [hfield hAU]
    exact hx j s h3 h4 h5
  filter_upwards [htr Ψ h2] with x hx j s
  intro e h3 h4 h5
  have h6 := hx j s h3 h4 h5
  dsimp only at h6 ⊢
  rwa [hfield (show A ≤ (⊤ : Window) from le_top)] at h6

/-- A curve built from a function reads it only on the unit interval. -/
theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u : unitInterval, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 2
  funext q
  exact propext (forall_congr' fun u => by rw [h u])

/-- The exit ray keeps the ray up to the exit time. -/
theorem clearTime_exitRay {e : PlaneRay} {s T : ℝ} (h : ClearTime e s T) :
    ClearTime (e.absolute T) s T := by
  obtain ⟨a, b, ha, hb, hbT, hinj, hdis⟩ := h
  have hη : ∀ t ≤ T, (e.absolute T).η t = e.η t := fun t ht => by
    show e.η (min T t) = e.η t
    rw [min_eq_right ht]
  have haT : a ≤ T := by linarith
  refine ⟨a, b, ha, hb, hbT, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hη u (by linarith [hu.2]), hη v (by linarith [hv.2])] at huv
    exact hinj hu hv huv
  · have h1 : (e.absolute T).η '' Ioc a b = e.η '' Ioc a b :=
      image_congr fun u hu => hη u (by linarith [hu.2])
    have h2 : (e.absolute T).trace a = e.trace a := by
      show insert (0 : ℂ) ((e.absolute T).η '' Iic a) = insert 0 (e.η '' Iic a)
      rw [image_congr fun u (hu : u ∈ Iic a) => hη u (le_trans hu haT)]
    rwa [h1, h2]

/-- **Signals in the plane.** -/
theorem planeSignals {k : ℝ} {R : Test} {Ω : Type} [MeasurableSpace Ω] (hk : flowing k)
    (he : ExitLight k R) (P : Measure Ω) (hp : IsProbabilityMeasure P) (O : Window) (a : View Ω)
    (ha : a.valid P k O) (hu : a.b.U = ⊤) : Signals R P O a := by
  intro D hD hDO
  obtain ⟨hpg, hpq, _, _, hray, hOU, hover⟩ := ha
  obtain ⟨_, _, hray⟩ := hray
  dsimp only at hray
  rw [if_pos hu] at hray
  obtain ⟨e, hlawe, hal⟩ := hray
  have hDsub : points D ⊆ points O := subset_closure.trans hDO.2
  have hDleO : D ≤ O := hDsub
  have hoverD : a.l.«over» D :=
    ⟨hover.1.mono hDsub, fun w hw => hover.2 w (hDsub hw)⟩
  have hz : a.l.z ∉ closure (points D) := by
    intro hc
    have h1 := hover.2 _ (hDO.2 hc)
    rw [sub_self] at h1
    exact Complex.exp_ne_zero _ h1
  have hopen : IsOpen {w : ℂ | w + a.l.z ∈ points D} :=
    D.isOpen.preimage (by fun_prop : Continuous fun w : ℂ => w + a.l.z)
  have haD : points (around D a.l.z) = {w : ℂ | w + a.l.z ∈ points D} := by
    unfold around
    rw [if_neg]
    · show interior {w : ℂ | w + a.l.z ∈ points D} = _
      exact hopen.interior_eq
    · rintro rfl
      exact hz (subset_closure trivial)
  have hbdd : Bornology.IsBounded (points (around D a.l.z)) := by
    have hD' := hD
    obtain ⟨c, r, _, hb⟩ := hD'
    rw [haD]
    refine (Metric.isBounded_closedBall (x := c - a.l.z) (r := r)).subset fun w hw => ?_
    have h1 : w + a.l.z ∈ Metric.ball c r := by
      rw [← hb]
      exact hw
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub]
    exact h1.le
  obtain ⟨N0, hN0⟩ := exists_exhauster_of_isCompact hbdd.isCompact_closure
  have hin : ∀ n, N0 ≤ n → insideCompactly (around D a.l.z) (exhauster ⊤ n) := fun n hn =>
    ⟨hbdd.isCompact_closure, hN0.trans (exhauster_mono hn)⟩
  set Qx : PlaneRay × PlaneField → Prop := fun x => ∀ n, N0 ≤ n → ∀ (j : ℤ) (s : ℝ),
    let e := x.1.exitRay (exhauster ⊤ n)
    ClearTime e s (e.exitTime (exhauster ⊤ n)) → e.η s + a.l.z ∈ points D →
    a.l.log (e.η s + a.l.z) = deck j (e.tipLog s) →
    ∃ c d : ℚ, (c : ℝ) < s ∧ s < (d : ℝ) ∧ (d : ℝ) < e.exitTime (exhauster ⊤ n) ∧
      let v := fun t => e.η t + a.l.z
      MapsTo v (Icc (c : ℝ) (d : ℝ)) (points D) ∧ InjOn v (Icc (c : ℝ) (d : ℝ)) ∧
      AreaHit R (shift (moveField D (-a.l.z) 0 x.2 + regular D (a.l.insertion a.p))
          ((j : ℝ)*a.p.r))
        (Curve.ofFun fun t => pt (v (c + ((d : ℝ)-c)*t))) with hQx
  have h1 := plane_samples (p := a.p) hpg Qx (fun J _ hJ => by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : N0 ≤ n
    · filter_upwards [exit_light_entrance he hpg hpq a.l D hD hoverD hz J hJ n (hin n hn)]
        with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hn) hlawe
  have h2 : ∀ᵐ ω ∂P, LogProps (e ω) := by
    have hlog := ae_logProps hpg (by rw [hpq]; exact hk.2)
    have hent : ∀ᵐ q ∂entrance a.p, LogProps q.1 :=
      ae_of_ae_map measurable_fst.aemeasurable ((N24_5.isEntrance hpg).1.1.symm ▸ hlog)
    exact ae_of_ae_map hlawe.1 (hlawe.2.symm ▸ hent)
  filter_upwards [h1, h2, hal] with ω h1 hlog hal m s hfresh hpos hmark
  obtain ⟨i, hi, hγ⟩ := hal
  have hQ := h1.2.2 i hi
  set e' := (e ω).addIndex i with he'
  have htip : TipProps e' := tipProps_addIndex hlog.toTipProps i
  have hAr : around a.b.U a.l.z = ⊤ := by
    unfold around
    rw [if_pos hu]
  set w : Passage := Passage.logLine ⊤ e'.sequence a.p a.θ m with hw
  have hline : a.line ω m = w.project a.l.z := by
    unfold View.line Passage.fromRay
    rw [hAr, hγ]
  have hwI : w.I = univ := logLine_I hlog.toTipProps i m a.p a.θ
  have hwpos : ∀ t, w.pos t = deck m (e'.tipLog t) := by
    intro t
    have h3 := logLine_pos hlog.toTipProps i m ⊤ rfl a.p a.θ
    rw [hw, he', h3, tipLog_addIndex, deck_deck] <;> rfl
  have hexp : ∀ t, Complex.exp (w.pos t) = e'.η t := by
    intro t
    rw [hwpos, exp_deck, he', tipLog_addIndex, exp_deck, exp_tipLog (hlog.tip t) (hlog.ne t)]
      <;> rfl
  have hwv : ∀ t, (w.project a.l.z).pos t = e'.η t + a.l.z := by
    intro t
    show Complex.exp (w.pos t) + a.l.z = _
    rw [hexp]
  rw [hline] at hfresh hpos ⊢
  rw [hwv] at hpos
  have hmark' : a.l.log (e'.η s + a.l.z) = deck m (e'.tipLog s) := by
    have h3 : Ray.atPoint a.b.U a.l.z (a.γ ω) s = e'.η s + a.l.z := by
      have h4 : Ray.atPoint a.b.U a.l.z (a.γ ω) s = Ray.atPoint ⊤ 0 e'.sequence s + a.l.z := by
        unfold Ray.atPoint
        rw [hAr, around_top_zero, add_zero, hγ]
      rw [h4, he', atPoint_sequence hlog.toTipProps i s] <;> rfl
    have h5 : Ray.logPath (around a.b.U a.l.z) (a.γ ω) s = e'.tipLog s := by
      rw [hAr, hγ, he', logPath_sequence hlog.toTipProps, tipLog_addIndex]
    unfold Sheet.marked at hmark
    rwa [h3, h5] at hmark
  obtain ⟨n1, hn1⟩ := exists_lt_exitTime htip s
  set n := max n1 N0 with hn
  set T := e'.exitTime (exhauster ⊤ n) with hT
  have h0n := zero_mem_exhauster n
  have hbn := isBounded_exhauster n
  have hsT : s < T := by
    refine hn1.trans_le ?_
    by_contra hlt
    rw [not_le] at hlt
    exact (exitTime_spec htip h0n hbn).1
      (exhauster_mono (le_max_left n1 N0)
        ((exitTime_spec htip (zero_mem_exhauster n1) (isBounded_exhauster n1)).2 _ hlt))
  have hη : ∀ t ≤ T, (e'.absolute T).η t = e'.η t := fun t ht => by
    show e'.η (min T t) = e'.η t
    rw [min_eq_right ht]
  have hTex : (e'.absolute T).exitTime (exhauster ⊤ n) = T := exitTime_absolute htip h0n hbn
  have hcl : ClearTime e' s T :=
    clearTime_of_fresh hexp (fun t => hlog.ne t) htip.cont hfresh hwI hsT
  have hex : e'.exitRay (exhauster ⊤ n) = e'.absolute T := rfl
  have h6 := hQ n (le_max_right _ _) m s
  dsimp only at h6
  rw [hex, hTex, hη s hsT.le, tipLog_absolute hsT.le] at h6
  obtain ⟨c, d, hcs, hsd, hdT, hmaps, hinj, harea⟩ :=
    h6 (clearTime_exitRay hcl) hpos hmark'
  have hagree : ∀ t ∈ Icc (c : ℝ) (d : ℝ),
      (w.project a.l.z).pos t = (e'.absolute T).η t + a.l.z := by
    intro t ht
    rw [hwv, hη t (by linarith [ht.2])]
  refine ⟨c, d, hcs, hsd, ?_, ?_, ?_, ?_⟩
  · show Icc (c : ℝ) (d : ℝ) ⊆ w.I
    rw [hwI]
    exact subset_univ _
  · intro t ht
    rw [hagree t ht]
    exact hmaps ht
  · intro u hu' v hv huv
    rw [hagree u hu', hagree v hv] at huv
    exact hinj hu' hv huv
  have hDU : D ≤ a.b.U := hDleO.trans hOU
  have hread : restrictField D (a.read O ω)
      = restrictField D (a.h ω) + regular D (a.l.insertion a.p) := by
    unfold View.read
    rw [restrict_sheet a.l a.p hover hOU hDleO] <;> rfl
  have hmove : moveField D (-a.l.z) 0 (moveField ⊤ a.l.z (a.θ*a.p.σ) (a.h ω))
      = shift (restrictField D (a.h ω)) (a.θ*a.p.σ) := by
    have h7 := N4_6FieldCompose.pullAdd_comp (U := a.b.U) (V := ⊤) (W := D)
      (f := fun w => w + a.l.z) (g := fun w => w + -a.l.z)
      (a := fun _ => a.θ*a.p.σ) (b := fun _ => 0)
      (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h)
      (by intro x _; rw [hu]; trivial) continuousOn_const
      (differentiableOn_id.add_const _) (fun _ _ _ _ h => add_right_cancel h)
      (fun _ _ => trivial) continuousOn_const (a.h ω)
    have h8 : pullAdd D ((fun w => w + a.l.z) ∘ fun w => w + -a.l.z)
        (fun _ => a.θ*a.p.σ + 0) (a.h ω) = pullAdd D id (fun _ => a.θ*a.p.σ) (a.h ω) :=
      N27_1.Q025.Items.Transfer.pullAdd_congr (fun w _ => by simp)
        (fun w _ => by simp) _
    have h9 : pullAdd D id (fun _ => a.θ*a.p.σ) (a.h ω)
        = shift (restrictField D (a.h ω)) (a.θ*a.p.σ) := by
      rw [← N25_6.pullAdd_restrict_domain (A := D) hDU differentiableOn_id (injOn_id _)
        (mapsTo_id _) continuousOn_const, N27_1.Q025.Items.Transfer.pullAdd_shift]
    exact (h7.trans h8).trans h9
  have hfield : shift (restrictField D (a.read O ω)) (-(w.project a.l.z).offset)
      = shift (moveField D (-a.l.z) 0 (moveField ⊤ a.l.z (a.θ*a.p.σ) (a.h ω))
          + regular D (a.l.insertion a.p)) ((m : ℝ)*a.p.r) := by
    have hoff : -(w.project a.l.z).offset = a.θ*a.p.σ + (m : ℝ)*a.p.r := by
      show -(-a.θ*a.p.σ - (m : ℝ)*a.p.r) = _
      ring
    rw [hoff, hread, hmove, ← N25_2Pin.shift_shift]
    congr 1
    unfold shift
    exact add_right_comm _ _ _
  have hcurve : (w.project a.l.z).piece c d
      = Curve.ofFun fun t => pt ((e'.absolute T).η (c + ((d : ℝ)-c)*t) + a.l.z) := by
    refine ofFun_congr fun u => ?_
    have hmem : (c : ℝ) + ((d : ℝ)-c)*(u : ℝ) ∈ Icc (c : ℝ) (d : ℝ) := by
      have hcd : (0 : ℝ) ≤ (d : ℝ) - c := by linarith
      refine ⟨le_add_of_nonneg_right (mul_nonneg hcd u.2.1), ?_⟩
      have := mul_le_mul_of_nonneg_left u.2.2 hcd
      linarith
    exact congrArg pt (hagree _ hmem)
  rw [hfield, hcurve]
  exact harea

end IGBlueprint.Lib.N27_5
