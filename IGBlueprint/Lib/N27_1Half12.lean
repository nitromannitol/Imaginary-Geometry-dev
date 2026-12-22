import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N25_6ProperReadMeas
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Chart

/-! Piece 4.12 of the first half of node 27.1: a cap read from the proper ray and first hit by the
chordal path inside the landing prefix gives an ordered partial match of the two paths. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6
  N20_0 N22_1 N21_3

/-- A curve at matching cost zero from an injective curve, constant on no interval, is an
increasing reparametrization of it. -/
theorem exists_strictMono_of_matchCost {p q : RawCurve} (h : matchCost p q = 0)
    (hp : Function.Injective p)
    (hq : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Set.Icc a b, q t = q a) :
    ∃ g : unitInterval → unitInterval, StrictMono g ∧ Function.Surjective g ∧ g 0 = 0 ∧
      ∀ t, q t = p (g t) := by
  have he (n : ℕ) : ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (p u) (q (e u)) < 1 / ((n:ℝ)+1) :=
    N1_2.exists_match h (by positivity)
  choose e he using he
  have hemb : IsClosedEmbedding p := p.continuous.isClosedEmbedding hp
  have hlim (t : unitInterval) : Tendsto (fun n => p ((e n).symm t)) atTop (𝓝 (q t)) := by
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun a _ ha => ?_
    obtain ⟨F, hF, hFa⟩ := mapClusterPt_iff_ultrafilter.1 ha
    have h0 : Tendsto (fun n => sdist (p ((e n).symm t)) (q t)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      · exact IGBlueprint.Lib.sdist_nonneg _ _
      · have := he n ((e n).symm t)
        rw [(e n).apply_symm_apply] at this
        exact this.le
    have h1 : Tendsto (fun n => sdist (p ((e n).symm t)) (q t)) F (𝓝 (sdist a (q t))) :=
      Filter.Tendsto.comp (g := fun z : Sph × Sph => sdist z.1 z.2)
        (f := fun n => (p ((e n).symm t), q t))
        (CurveRepMeasurable.continuous_sdist.tendsto (a, q t))
        (hFa.prodMk_nhds tendsto_const_nhds)
    exact (N19_2.eq_of_sdist_eq_zero (p := q t) (p' := a)
      (tendsto_nhds_unique h1 (h0.mono_left hF))).symm
  have hr (t : unitInterval) : q t ∈ range p :=
    hemb.isClosed_range.mem_of_tendsto (hlim t) (Eventually.of_forall fun n => mem_range_self _)
  choose g hg using hr
  have hgl (t : unitInterval) : Tendsto (fun n => (e n).symm t) atTop (𝓝 (g t)) := by
    refine hemb.tendsto_nhds_iff.2 ?_
    rw [hg t]
    exact hlim t
  have h0 : g 0 = 0 := by
    refine tendsto_nhds_unique (hgl 0) ?_
    have : (fun n => (e n).symm 0) = fun _ => (0:unitInterval) :=
      funext fun n => (e n).symm.map_bot
    rw [this]
    exact tendsto_const_nhds
  have h1 : g 1 = 1 := by
    refine tendsto_nhds_unique (hgl 1) ?_
    have : (fun n => (e n).symm 1) = fun _ => (1:unitInterval) :=
      funext fun n => (e n).symm.map_top
    rw [this]
    exact tendsto_const_nhds
  have hmono : Monotone g := fun a b hab =>
    le_of_tendsto_of_tendsto' (hgl a) (hgl b) fun n => (e n).symm.monotone hab
  have hcont : Continuous g := by
    refine hemb.isInducing.continuous_iff.2 ?_
    have : p ∘ g = q := funext hg
    rw [this]
    exact q.continuous
  refine ⟨g, fun a b hab => (hmono hab.le).lt_of_ne fun hEq => ?_, fun y => ?_, h0,
    fun t => (hg t).symm⟩
  · refine hq a b hab fun t ht => ?_
    have : g t = g a := le_antisymm (hEq ▸ hmono ht.2) (hmono ht.1)
    rw [← hg t, ← hg a, this]
  · have hy : y ∈ Set.Icc (g 0) (g 1) := by
      rw [h0, h1]
      exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    exact intermediate_value_univ (0:unitInterval) 1 hcont hy

/-- Stopped coordinates of a consistent ray agree with every earlier one up to its exit. -/
theorem eta_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ)
    (hV : ∀ n, points (V n) ⊆ points (V (n+1))) {n m : ℕ} (hnm : n ≤ m) {z : ℝ}
    (hz : z ≤ (γ n).exitTime (V n)) : (γ m).η z = (γ n).η z := by
  have h : z ≤ (γ m).exitTime (V m) ∧ (γ m).η z = (γ n).η z := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hz, rfl⟩
    | succ m _ ih =>
      exact ⟨ih.1.trans (exitTime_mono_of_consistent hc hV m),
        ((step_of_consistent hc m).2 z ih.1).trans ih.2⟩
  exact h.2

variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window} {I J : Set ℝ}
    {x : WallSample} {c : Curve} {t x' : ℝ}

theorem onePrefix (hr : ReadyAt i s k e r y f a) (hw : Choice k d e r y f a m obs I J)
    (h : Starts k i s r x.1 c t) (hl : Landing obs J c t x') {b : Cap}
    (hb : b.ok k e i s r y f a obs) (hread : b.reads k i s x c)
    (ht : b.hit c ∈ Ioo 0 t) :
    ∃ v, PartialMatch s f x.1 c v (b.hit c) := by
  obtain ⟨hadm, hcon, -, hsup, hc0, hctr, hinj, -, hgood⟩ := h
  obtain ⟨hst, hsx, habs⟩ := hsup b.l
  obtain ⟨hoa, hus, -, hBv, -, -, hFit, hz', -⟩ := hb
  set n := i+b.l with hn
  set b0 := x.1 n with hb0
  set TV := b0.exitTime (exhauster WallU n) with hTV
  replace hsx : (s:ℝ) < TV := hsx
  have hz : 0 < b.o.z.im := by linarith [hus.1.2.1, hus.1.2.2.1]
  have hgeo : b0.geometricTo TV := (hadm n).1
  have hgen := hgeo.2.2.2 s hsx.le
  set rad := b0.inward s with hrad
  set S : ℝ≥0 := (TV - s).toNNReal with hSdef
  have hcap : (S:ℝ) = TV - s := Real.coe_toNNReal _ (sub_nonneg.2 hsx.le)
  have hTime (u : ℝ≥0) (hu : u ≤ S) : (s:ℝ) + (u:ℝ) ≤ TV := by
    linarith [NNReal.coe_le_coe.2 hu, hcap]
  have hcont : ContinuousOn rad.tip (Icc 0 S) := hgen.2.2.1.mono fun u hu => hTime u hu.2
  have hStep (u : ℝ≥0) (hu : u ≤ S) := hgen.2.2.2 u (hTime u hu)
  have hD (u : ℝ≥0) (hu : u ≤ S) : rad.tip u ∈ closure D := by
    have hg := (hStep u hu).1
    have hcis : cis (rad.W u) ∈ closure D := by
      rw [show D = ball (0:ℂ) 1 from rfl, closure_ball (0:ℂ) one_ne_zero,
        mem_closedBall_zero_iff]
      simp [cis, Complex.norm_exp_ofReal_mul_I]
    have h1 := hg.1.image_closure (mem_image_of_mem (radialInv rad.W u) hcis)
    refine closure_mono ?_ h1
    rw [hg.2.2.1.image_eq, hg.2.2.2.2.2]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h0 : rad.tip 0 = b.o.f 0 := by
    have hF0 : b.o.f 0 = cis b.o.a.w := by
      unfold Opening.f Opening.poleImage
      have hz0 : b.o.z ≠ 0 := fun he => by rw [he] at hz; simp at hz
      have hs : star b.o.z ≠ 0 := star_ne_zero.2 hz0
      field_simp [hz0, hs]
      ring
    have hU : b0.U s = r.2.U s := by
      have hh := congrArg (fun a : PlaneRay => a.U s) habs
      simpa [PlaneRay.absolute] using hh
    rw [show rad.tip 0 = radialTip rad.W 0 from rfl,
      N20_2.radialTip_time_zero (hStep 0 zero_le).1, hF0, hoa]
    have hW0 : rad.W 0 = b0.w s := by simp [hrad, PlaneRay.inward]
    rw [hW0]
    change cis (-fracTurn (b0.U s)) = cis (-r.2.U s)
    rw [N29_1.cis_neg_fracTurn, hU]
  have hInv : b0.inv s = r.2.inv s := by
    rw [← habs]
    exact (StopAgree.inv_absolute le_rfl).symm
  have hEscape : rad.tip S ∉ b.o.f '' closure (points b.N.inner.inside) := by
    rintro ⟨v, hv, hvEq⟩
    have hread := congrArg value (hStep S le_rfl).2.1
    change value (b0.inv s (pt (rad.tip S))) = value (pt (b0.η ((s:ℝ)+(S:ℝ)))) at hread
    rw [show (s:ℝ)+(S:ℝ) = TV by linarith [hcap], ← hvEq] at hread
    have h := hFit (closure_mono (N4_1.inner_subset_outer hus.2.1) hv)
    change value (r.2.inv s (pt (b.o.f v))) ∈ points (exhauster WallU n) at h
    rw [← hInv, hread] at h
    exact hst.1 h
  obtain ⟨T, hT, hTS, hHit, hPrev, hInside⟩ :=
    opening_first_hit_prefix b.o b.N hus.2.1 hz hus.2.2 rad S hcont hD h0 hEscape
  have hclock : b.o.exitClock b.N rad = T :=
    IsLeast.csInf_eq (s := {t | pt (b.o.inv (rad.tip t)) ∈ b.N.inner.edge.trace})
      ⟨hHit, fun u hu => le_of_not_gt fun hlt => hPrev u hlt hu⟩
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  -- the proper segment as a curve
  set F : ℝ → Sph := fun z => pt (b.o.inv (rad.tip ((T:ℝ)*z).toNNReal)) with hF
  have hwT (z : ℝ) (hz1 : z ∈ unitInterval) : ((T:ℝ)*z).toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right T.2 hz1.2
  have hspec := opening_closed_specs b.o hz
  have hback (w : ℝ≥0) (hwT : w ≤ T) : b.o.f (b.o.inv (rad.tip w)) = rad.tip w :=
    (hInside w hwT).2
  have hFc : ContinuousOn F unitInterval := by
    have htip : ContinuousOn (fun z : ℝ => rad.tip ((T:ℝ)*z).toNNReal) unitInterval :=
      hcont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
        fun z hz1 => ⟨zero_le, (hwT z hz1).trans hTS.le⟩
    refine OnePoint.continuous_coe.comp_continuousOn fun z hz1 => ?_
    set w := ((T:ℝ)*z).toNNReal with hw'
    have hmem := (hInside w (hwT z hz1)).1
    have hu := cap_closure_Hbar hus.2.1.1 hmem
    have hv : rad.tip w ≠ b.o.poleImage := by
      rw [← hback w (hwT z hz1)]
      exact (hspec.2.2.1 _ hu).1
    have hci := (hspec.2.2.2 _ (hD w ((hwT z hz1).trans hTS.le)) hv).1
    exact hci.tendsto.comp (htip z hz1)
  set Q0 : RawCurve := ⟨fun z => F z, hFc.restrict⟩ with hQ0
  have hofF : Curve.ofFun F = Curve.ofRaw Q0 := N17_2Chart.ofFun_eq fun _ => rfl
  set K : Set Sph := closure (onSphere b.N.outer.inside) with hK
  have hKc : IsCompact K := isClosed_closure.isCompact
  have hQK (z : unitInterval) : Q0 z ∈ K := by
    have hmem := (hInside _ (hwT z z.2)).1
    have h1 := closure_mono (N4_1.inner_subset_outer hus.2.1) hmem
    exact OnePoint.continuous_coe.continuousOn.image_closure
      (mem_image_of_mem _ h1)
  have hgc : ContinuousOn b.B.embed K := hBv.2.2.1
  have hgi : InjOn b.B.embed K := hBv.2.2.2.1
  -- the chordal prefix
  set u := b.hit c with hu
  have hu01 : u ∈ unitInterval := ⟨ht.1.le, (ht.2.le.trans hl.1.2)⟩
  have hmem (z : unitInterval) : u*(z:ℝ) ∈ unitInterval := unitInterval.mul_mem hu01 z.2
  have hPc : Continuous fun z : unitInterval => c.run (u*(z:ℝ)) := by
    have : (fun z : unitInterval => c.run (u*(z:ℝ))) = fun z : unitInterval => c.rep ⟨u*(z:ℝ), hmem z⟩ := by
      funext z
      simp [Curve.run, hmem z]
    rw [this]
    exact c.rep.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
  set P : RawCurve := ⟨fun z => c.run (u*(z:ℝ)), hPc⟩ with hP
  have hthrough : c.through (b.B.embed '' b.N.inner.edge.trace) = Curve.ofRaw P := by
    unfold Curve.through Curve.part
    refine N17_2Chart.ofFun_eq fun z => ?_
    show c.run (u*(z:ℝ)) = c.run (0 + (u-0)*(z:ℝ))
    rw [sub_zero, zero_add]
  have hmap : (Curve.ofRaw Q0).map b.B.embed = Curve.ofRaw P := by
    rw [← hofF, ← hthrough, ← N5_4.segment_map_embed hus.2.1 hBv hc0 hctr]
    congr 1
    have hr' : b.o.toEdge b.N rad = b.B.segment b.N c := hread
    rw [← hr']
    unfold Opening.toEdge
    rw [hclock]
  rw [N17_2Chart.map_ofRaw hKc hQK hgc] at hmap
  have hcost := matchCost_eq_zero_of_ofRaw_eq hmap.symm
  have hPi : Function.Injective P := by
    intro z w hzw
    have hle (z : unitInterval) : u*(z:ℝ) ∈ Icc 0 t :=
      ⟨(hmem z).1, (mul_le_of_le_one_right hu01.1 z.2.2).trans ht.2.le⟩
    have := hinj (hle z) (hle w) hzw
    exact Subtype.ext (mul_left_cancel₀ ht.1.ne' this)
  have htipEq (z : unitInterval) : b0.inv s (pt (rad.tip ((T:ℝ)*z).toNNReal)) =
      pt (b0.η ((s:ℝ)+(T:ℝ)*z)) := by
    have h := (hStep _ ((hwT z z.2).trans hTS.le)).2.1
    rwa [Real.coe_toNNReal _ (show (0:ℝ) ≤ (T:ℝ)*(z:ℝ) from mul_nonneg T.coe_nonneg z.2.1)] at h
  have hQn : ∀ a' b' : unitInterval, a' < b' → ¬ ∀ z ∈ Set.Icc a' b',
      N17_2Chart.comp b.B.embed Q0 hgc hQK z = N17_2Chart.comp b.B.embed Q0 hgc hQK a' := by
    intro a' b' hab hconst
    have hF' (z : unitInterval) (hz1 : z ∈ Set.Icc a' b') :
        rad.tip ((T:ℝ)*z).toNNReal = rad.tip ((T:ℝ)*a').toNNReal := by
      have h1 := hgi (hQK z) (hQK a') (hconst z hz1)
      have h2 := OnePoint.coe_injective h1
      rw [← hback _ (hwT z z.2), ← hback _ (hwT a' a'.2), h2]
    set τ1 : ℝ := (s:ℝ)+(T:ℝ)*a' with hτ1
    set τ2 : ℝ := (s:ℝ)+(T:ℝ)*b' with hτ2
    have hlt : τ1 < τ2 := by
      have : (a':ℝ) < b' := hab
      have := mul_lt_mul_of_pos_left this hT'
      linarith
    have hη : ∀ w ∈ Icc τ1 τ2, b0.η w = b0.η τ1 := by
      intro w hwm
      set z : ℝ := (w - (s:ℝ))/T with hzdef
      have hTz : (T:ℝ)*z = w - s := mul_div_cancel₀ _ hT'.ne'
      have hza : (a':ℝ) ≤ z := by
        rw [hzdef, le_div_iff₀ hT']
        linarith [hwm.1, mul_comm (a':ℝ) (T:ℝ)]
      have hzb : z ≤ (b':ℝ) := by
        rw [hzdef, div_le_iff₀ hT']
        linarith [hwm.2, mul_comm (b':ℝ) (T:ℝ)]
      have hzI : z ∈ unitInterval := ⟨a'.2.1.trans hza, hzb.trans b'.2.2⟩
      have h1 := htipEq ⟨z, hzI⟩
      have h2 := htipEq a'
      rw [hF' ⟨z, hzI⟩ ⟨hza, hzb⟩, h2] at h1
      change pt (b0.η τ1) = pt (b0.η ((s:ℝ)+(T:ℝ)*z)) at h1
      rw [hTz, add_sub_cancel] at h1
      exact (OnePoint.coe_injective h1).symm
    have htr : b0.trace τ2 = b0.trace τ1 := by
      unfold PlaneRay.trace
      congr 1
      refine subset_antisymm ?_ (image_mono (Iic_subset_Iic.2 hlt.le))
      rintro _ ⟨w, hwm, rfl⟩
      by_cases h1 : w ≤ τ1
      · exact mem_image_of_mem _ h1
      · exact ⟨τ1, mem_Iic.2 le_rfl, (hη w ⟨(not_le.1 h1).le, hwm⟩).symm⟩
    have hτ2le : τ2 ≤ TV := by
      have h1 : (T:ℝ)*b' ≤ T := mul_le_of_le_one_right T.2 b'.2.2
      have h2 : (T:ℝ) < S := by exact_mod_cast hTS
      linarith [hcap]
    have h1 := (hgeo.2.2.2 τ1 (hlt.le.trans hτ2le)).2.1.1
    have h2 := (hgeo.2.2.2 τ2 hτ2le).2.1.1
    rw [htr] at h2
    exact hlt.ne (capacity_eq_of_reciprocalDisk h1 h2 (mem_insert _ _))
  obtain ⟨g, hgm, hgs, hg0, hgq⟩ := exists_strictMono_of_matchCost hcost hPi hQn
  -- the matching of the two paths
  have hsT : (s:ℝ)+T < TV := by
    have h2 : (T:ℝ) < S := by exact_mod_cast hTS
    linarith [hcap]
  set pr : ℝ → unitInterval := fun z => projIcc (0:ℝ) 1 zero_le_one ((z-s)/T) with hpr
  have hprv (z : ℝ) (hz1 : z ∈ Ioc (s:ℝ) (s+T)) : (pr z : ℝ) = (z-s)/T := by
    have h : (z-s)/(T:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [hz1.1]) T.2, (div_le_one hT').2 (by linarith [hz1.2])⟩
    simp [hpr, projIcc_of_mem zero_le_one h]
  have hprlt (z : ℝ) (hz1 : z ∈ Ioc (s:ℝ) (s+T)) (w : ℝ) (hw1 : w ∈ Ioc (s:ℝ) (s+T))
      (hzw : z < w) : pr z < pr w := by
    show (pr z : ℝ) < (pr w : ℝ)
    rw [hprv z hz1, hprv w hw1]
    exact div_lt_div_of_pos_right (by linarith) hT'
  have hEx : Exhausts WallU (exhauster WallU) :=
    exhausts_exhauster n22_1 hgood (properData_aroundI 0)
  have hVm (j : ℕ) : points (exhauster WallU j) ⊆ points (exhauster WallU (j+1)) :=
    fun w hwm => (hEx.1 j).2.2 (subset_closure hwm)
  refine ⟨(s:ℝ)+T, lt_add_of_pos_right _ hT', ⟨n, hsT.le⟩, fun z => u*(g (pr z) : ℝ), ?_, ?_, ?_⟩
  · intro z hz1 w hw1 hzw
    exact mul_lt_mul_of_pos_left (hgm (hprlt z hz1 w hw1 hzw)) ht.1
  · refine ⟨fun z hz1 => ?_, fun z hz1 w hw1 hzw => ?_, fun v hv => ?_⟩
    · have h0p : (0:unitInterval) < pr z := by
        show (0:ℝ) < (pr z : ℝ)
        rw [hprv z hz1]
        exact div_pos (by linarith [hz1.1]) hT'
      have h1 := hgm h0p
      rw [hg0] at h1
      exact ⟨mul_pos ht.1 h1, mul_le_of_le_one_right hu01.1 (g (pr z)).2.2⟩
    · have hgpr : g (pr z) = g (pr w) := Subtype.ext (mul_left_cancel₀ ht.1.ne' hzw)
      have h1 := congrArg Subtype.val (hgm.injective hgpr)
      rw [hprv z hz1, hprv w hw1] at h1
      have h2 := (div_left_inj' hT'.ne').1 h1
      linarith
    · have hvI : v/u ∈ unitInterval :=
        ⟨div_nonneg hv.1.le hu01.1, (div_le_one ht.1).2 hv.2⟩
      obtain ⟨p, hp⟩ := hgs ⟨v/u, hvI⟩
      have hp0 : (0:ℝ) < (p:ℝ) := by
        refine lt_of_le_of_ne p.2.1 fun h => ?_
        have : p = 0 := Subtype.ext h.symm
        rw [this, hg0] at hp
        have h1 := congrArg Subtype.val hp
        exact (div_pos hv.1 ht.1).ne h1
      have hzm : (s:ℝ)+T*p ∈ Ioc (s:ℝ) (s+T) :=
        ⟨lt_add_of_pos_right _ (mul_pos hT' hp0),
          add_le_add le_rfl (mul_le_of_le_one_right T.2 p.2.2)⟩
      have hprp : pr ((s:ℝ)+T*p) = p := by
        apply Subtype.ext
        rw [hprv _ hzm, add_sub_cancel_left, mul_div_cancel_left₀ _ hT'.ne']
      refine ⟨(s:ℝ)+T*p, hzm, ?_⟩
      show u*(g (pr ((s:ℝ)+T*p)) : ℝ) = v
      rw [hprp, hp]
      exact mul_div_cancel₀ _ ht.1.ne'
  · intro z hz1
    have hzTV : z ≤ TV := hz1.2.trans hsT.le
    have hex : ∃ j, z ≤ Ray.endTime WallU x.1 j := ⟨n, hzTV⟩
    set j := sInf {j | z ≤ Ray.endTime WallU x.1 j} with hj
    have hjmem : z ≤ Ray.endTime WallU x.1 j := Nat.sInf_mem (s := {j | z ≤ Ray.endTime WallU x.1 j}) hex
    have hjn : j ≤ n := Nat.sInf_le (show n ∈ {j | z ≤ Ray.endTime WallU x.1 j} from hzTV)
    have hη : b0.η z = (x.1 j).η z := eta_of_consistent hcon hVm hjn hjmem
    have hat : Ray.atPoint hWin Complex.I x.1 z = b0.η z + Complex.I := by
      show ((x.1 j).absolute z).η z + Complex.I = b0.η z + Complex.I
      simp [PlaneRay.absolute, hη]
    set p := pr z with hp
    have hTp : (T:ℝ)*p = z - s := by
      rw [hprv z hz1]
      exact mul_div_cancel₀ _ hT'.ne'
    have hw := hwT p p.2
    have h1 := htipEq p
    rw [hTp, add_sub_cancel] at h1
    have h2 := hz' _ (hInside _ hw).1
    rw [hback _ hw, ← hInv] at h2
    have hQp : b.B.embed (pt (b.o.inv (rad.tip ((T:ℝ)*p).toNNReal))) = c.run (u*(g p : ℝ)) :=
      hgq p
    rw [hQp] at h2
    change value (b0.inv s (pt (rad.tip ((T:ℝ)*p).toNNReal))) = f (value (c.run (u*(g p : ℝ)))) at h2
    rw [hTp, h1] at h2
    have h3 : b0.η z = f (value (c.run (u*(g p : ℝ)))) := h2
    rw [hat, h3]

end IGBlueprint.Lib.N27_1.Q025.Half
