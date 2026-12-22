import IGBlueprint.Lib.N34_3Defs
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_2Mark

/-! The whole future side is one disk: its block is the whole boundary traversal,
and the traversal read in the strip chart has no holes (Node 34.3, pieces 07 and 09). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib

/-- The time of `p` that reaches the clock time `s` of the curve, chosen last. -/
private theorem phi_initial {p : RawCurve} (hL : 0 < Curve.clock p 1) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 ∧ (N4_3Rep.Phi p t : ℝ) = s ∧
      (Curve.ofRaw p).run '' Icc 0 s = p '' Icc 0 t := by
  set S : Set unitInterval := {t | (N4_3Rep.Phi p t : ℝ) ≤ s} with hS
  have hSc : IsClosed S :=
    isClosed_le (continuous_subtype_val.comp (N4_3Rep.Phi_continuous p)) continuous_const
  have h0S : (0 : unitInterval) ∈ S := by
    show (N4_3Rep.Phi p 0 : ℝ) ≤ s
    rw [N4_3Rep.Phi_zero p hL]
    exact hs.1.le
  obtain ⟨t, htS, htm⟩ := hSc.isCompact.exists_isGreatest ⟨0, h0S⟩
  have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨s, hsI⟩
  have huS : u ∈ S := by
    show (N4_3Rep.Phi p u : ℝ) ≤ s
    rw [hu]
  have htΦ : (N4_3Rep.Phi p t : ℝ) = s := by
    refine le_antisymm htS ?_
    have := N4_3Rep.Phi_mono p (htm huS)
    rw [hu] at this
    exact this
  have hrun : ∀ v : unitInterval,
      (Curve.ofRaw p).run (N4_3Rep.Phi p v) = p v := fun v =>
    (N1_2.run_eq_rep (Curve.ofRaw p) (N4_3Rep.Phi p v)).trans (by rw [N1_1.rep_ofRaw_Phi hL])
  refine ⟨t, ⟨?_, ?_⟩, htΦ, ?_⟩
  · rcases t.2.1.lt_or_eq with h | h
    · exact h
    · have : t = 0 := Subtype.ext h.symm
      rw [this, N4_3Rep.Phi_zero p hL] at htΦ
      exact absurd htΦ hs.1.ne
  · rcases t.2.2.lt_or_eq with h | h
    · exact h
    · have : t = 1 := Subtype.ext h
      rw [this, N4_3Rep.Phi_one p hL] at htΦ
      exact absurd htΦ hs.2.ne'
  · ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans hs.2.le⟩
      obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨r, hrI⟩
      have hvS : v ∈ S := by
        show (N4_3Rep.Phi p v : ℝ) ≤ s
        rw [hv]
        exact hr.2
      refine ⟨v, ⟨v.2.1, htm hvS⟩, ?_⟩
      have := hrun v
      rw [hv] at this
      exact this.symm
    · rintro ⟨v, hv, rfl⟩
      refine ⟨N4_3Rep.Phi p v, ⟨(N4_3Rep.Phi p v).2.1, ?_⟩, hrun v⟩
      have := N4_3Rep.Phi_mono p hv.2
      exact (Subtype.coe_le_coe.2 this).trans_eq htΦ

theorem wideBlock (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (hg : WideRoom k z d c)
    (hn : ∀ t : ℝ, c.through z < t →
      IsConnected (onSphere (c.openSide z .right) \ (pt '' c.interval (c.through z) t))) :
    c.singleDisk k d z := by
  obtain ⟨harea, hmark, -, hdense, hex, hall⟩ := hg
  refine ⟨hex, fun l hl => ?_⟩
  obtain ⟨hw, hchart⟩ := hall l hl
  refine ⟨hw, hchart, ?_⟩
  set V := c.openSide z .right with hV
  set a := c.side z .right with ha
  set t0 := c.through z with ht0
  -- the parametrisation of the boundary of the future
  set f : ℝ → Sph := fun u => if u < 1 then pt (c.η (t0 + u/(1-u))) else pole with hfdef
  have haf : a = Curve.ofFun f := by
    rw [ha]
    unfold Contour.side
    simp only [Side.select, reduceCtorEq, if_false]
    congr 1
    funext u
    simp only [hfdef, ht0, Side.sign, one_mul]
  have hηc : Continuous c.η := harea.1.1
  have htop : Tendsto (pt ∘ c.η) atTop (𝓝 pole) := harea.1.2.2
  have hη0 : c.η t0 = z := by
    have h : t0 ∈ c.η ⁻¹' ({z} : Set ℂ) := by
      rw [hmark]
      exact rfl
    exact h
  have hratio : Tendsto (fun u : ℝ => t0 + u/(1-u)) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_left _ _ N1_2.tendsto_ratio
  have hfc : ContinuousOn f unitInterval := by
    intro u hu
    rcases hu.2.lt_or_eq with h | h
    · have h1 : ContinuousAt (fun u => pt (c.η (t0 + u/(1-u)))) u := by
        refine OnePoint.continuous_coe.continuousAt.comp (hηc.continuousAt.comp ?_)
        exact continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (sub_pos.2 h).ne')
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [gt_mem_nhds h] with x hx
      exact (if_pos hx).symm
    · subst h
      have h1 : ContinuousWithinAt f (Iio 1) 1 := by
        have h2 : f 1 = pole := if_neg (lt_irrefl _)
        show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
        rw [h2]
        refine (htop.comp hratio).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (if_pos hx).symm
      refine (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun x hx => hx.2
  obtain ⟨p, hp⟩ : ∃ p : RawCurve, ∀ u : unitInterval, p u = f u :=
    ⟨⟨fun u => f u, hfc.comp_continuous continuous_subtype_val Subtype.prop⟩, fun _ => rfl⟩
  have hap : a = Curve.ofRaw p := haf.trans (N17_2Chart.ofFun_eq hp)
  have hf0 : f 0 = pt z := by
    have : f 0 = pt (c.η (t0 + 0/(1-0))) := if_pos zero_lt_one
    rw [this, zero_div, add_zero, hη0]
  have hf1 : f 1 = pole := if_neg (lt_irrefl _)
  have hp0 : p 0 = pt z := (hp 0).trans hf0
  have hp1 : p 1 = pole := (hp 1).trans hf1
  have hstart : a.start = pt z := by rw [hap, N4_3Rep.start_ofRaw, hp0]
  have hfin : a.finish = pole := by rw [hap, N4_3Rep.finish_ofRaw, hp1]
  have hL : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne (u := 1) (by
    rw [hp1, hp0]
    exact OnePoint.infty_ne_coe z)
  have htrace : a.trace = f '' unitInterval := by rw [haf, N30_2Trace.trace_ofFun hfc]
  -- the trace is the closure of the future side
  have hVsub : onSphere V ⊆ a.trace := by
    rintro _ ⟨w, hw', rfl⟩
    have : w ∈ interior a.finiteTrace := hw'
    exact interior_subset (s := a.finiteTrace) this
  have htc : IsClosed a.trace := by
    rw [htrace]
    exact (isCompact_Icc.image_of_continuousOn hfc).isClosed
  -- hits of the future side are dense among the times
  have hhit : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → ∃ u ∈ Ioo α β, f u ∈ onSphere V := by
    intro α β hα hαβ hβ
    set m := (α+β)/2 with hm
    have hαm : α < m := by rw [hm]; linarith
    have hmβ : m < β := by rw [hm]; linarith
    have hα1 : α < 1 := hαm.trans (hmβ.trans_le hβ)
    have hm1 : m < 1 := hmβ.trans_le hβ
    have hmono : ∀ x y : ℝ, x < y → y < 1 → x/(1-x) < y/(1-y) := by
      intro x y hxy hy
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h0 : 0 ≤ α/(1-α) := div_nonneg hα (by linarith)
    obtain ⟨t, ht, htV⟩ := hdense (t0 + α/(1-α)) (t0 + m/(1-m)) (by linarith)
      (by linarith [hmono α m hαm hm1])
    have hy : 0 < t - t0 := by linarith [ht.1]
    set u := (t-t0)/(1+(t-t0)) with hu
    have h1y : (0:ℝ) < 1+(t-t0) := by linarith
    have hu1 : u < 1 := by
      rw [hu, div_lt_one h1y]
      linarith
    have hinv : u/(1-u) = t - t0 := by
      have e : 1 - u = 1/(1+(t-t0)) := by
        rw [hu]
        field_simp
        ring
      rw [e, hu]
      field_simp
    have hcmp : ∀ x y : ℝ, x < 1 → y < 1 → x/(1-x) < y/(1-y) → x < y := by
      intro x y hx hy' h
      rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h
      nlinarith
    refine ⟨u, ⟨hcmp α u hα1 hu1 (by rw [hinv]; linarith [ht.1]),
      (hcmp u m hu1 hm1 (by rw [hinv]; linarith [ht.2])).trans hmβ⟩, ?_⟩
    have : f u = pt (c.η (t0 + u/(1-u))) := if_pos hu1
    rw [this, hinv, add_sub_cancel]
    exact ⟨c.η t, htV, rfl⟩
  have hclos : a.trace = closure (onSphere V) := by
    refine Subset.antisymm ?_ (closure_minimal hVsub htc)
    rw [htrace]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ closure (f ⁻¹' onSphere V ∩ unitInterval) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hab : max 0 (u - ε) < min 1 (u + ε) := by
        refine max_lt (lt_min zero_lt_one (by linarith [hu.1])) (lt_min ?_ (by linarith))
        linarith [hu.2]
      obtain ⟨v, hv, hvV⟩ := hhit _ _ (le_max_left _ _) hab (min_le_left _ _)
      have hv0 : 0 < v := (le_max_left _ _).trans_lt hv.1
      have hv1 : v < 1 := hv.2.trans_le (min_le_left _ _)
      refine ⟨v, ⟨hvV, hv0.le, hv1.le⟩, ?_⟩
      have h1 : u - ε < v := (le_max_right _ _).trans_lt hv.1
      have h2 : v < u + ε := hv.2.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h1 : ContinuousWithinAt f (f ⁻¹' onSphere V ∩ unitInterval) u :=
      (hfc u hu).mono inter_subset_right
    have h2 := h1.mem_closure_image hu'
    exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hv.1) h2
  -- the times at which the traversal is inside the future side
  have hrund : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → ∃ u ∈ Ioo α β, a.run u ∈ onSphere V := by
    intro α β hα hαβ hβ
    set m := (α+β)/2 with hm
    have hm0 : m ∈ unitInterval := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨m, hm0⟩
    have hΦc : Continuous fun v : unitInterval => (N4_3Rep.Phi p v : ℝ) :=
      continuous_subtype_val.comp (N4_3Rep.Phi_continuous p)
    have hms : (N4_3Rep.Phi p s : ℝ) = m := by rw [hs]
    have hopen : IsOpen ((fun v : unitInterval => (N4_3Rep.Phi p v : ℝ)) ⁻¹' Ioo α β) :=
      isOpen_Ioo.preimage hΦc
    have hsmem : s ∈ (fun v : unitInterval => (N4_3Rep.Phi p v : ℝ)) ⁻¹' Ioo α β := by
      show (N4_3Rep.Phi p s : ℝ) ∈ Ioo α β
      rw [hms, hm]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen s hsmem
    have hab : max 0 ((s:ℝ) - ε) < min 1 ((s:ℝ) + ε) := by
      refine max_lt (lt_min zero_lt_one (by linarith [s.2.1])) (lt_min ?_ (by linarith))
      linarith [s.2.2]
    obtain ⟨v, hv, hvV⟩ := hhit _ _ (le_max_left _ _) hab (min_le_left _ _)
    have hvI : v ∈ unitInterval :=
      ⟨((le_max_left _ _).trans_lt hv.1).le, (hv.2.trans_le (min_le_left _ _)).le⟩
    have hvb : (⟨v, hvI⟩ : unitInterval) ∈ ball s ε := by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (s:ℝ) - ε < v := (le_max_right _ _).trans_lt hv.1
      have h2 : v < (s:ℝ) + ε := hv.2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    refine ⟨N4_3Rep.Phi p ⟨v, hvI⟩, hball hvb, ?_⟩
    have e : a.run (N4_3Rep.Phi p ⟨v, hvI⟩) = p ⟨v, hvI⟩ := by
      rw [hap]
      exact (N1_2.run_eq_rep (Curve.ofRaw p) _).trans (by rw [N1_1.rep_ofRaw_Phi hL])
    rw [e, hp]
    exact hvV
  set H := l.hits z a with hH
  have hHsub : H ⊆ unitInterval := fun x hx => hx.1
  have hHmem : ∀ u ∈ unitInterval, a.run u ∈ onSphere V → u ∈ H := fun u hu h =>
    ⟨hu, by rw [hw]; exact h⟩
  have hclH : closure H = unitInterval := by
    refine Subset.antisymm (closure_minimal hHsub isClosed_Icc) fun u hu => ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hab : max 0 (u - ε) < min 1 (u + ε) := by
      refine max_lt (lt_min zero_lt_one (by linarith [hu.1])) (lt_min ?_ (by linarith))
      linarith [hu.2]
    obtain ⟨v, hv, hvV⟩ := hrund _ _ (le_max_left _ _) hab (min_le_left _ _)
    have hvI : v ∈ unitInterval :=
      ⟨((le_max_left _ _).trans_lt hv.1).le, (hv.2.trans_le (min_le_left _ _)).le⟩
    refine ⟨v, hHmem v hvI hvV, ?_⟩
    have h1 : u - ε < v := (le_max_right _ _).trans_lt hv.1
    have h2 : v < u + ε := hv.2.trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hHne : H.Nonempty := by
    obtain ⟨v, hv, hvV⟩ := hrund 0 1 le_rfl zero_lt_one le_rfl
    exact ⟨v, hHmem v (Ioo_subset_Icc_self hv) hvV⟩
  have hbdd : BddBelow H := ⟨0, fun x hx => (hHsub hx).1⟩
  have hbdd' : BddAbove H := ⟨1, fun x hx => (hHsub hx).2⟩
  have hinf : sInf H = 0 := by
    refine le_antisymm ?_ (le_csInf hHne fun x hx => (hHsub hx).1)
    have h0 : (0:ℝ) ∈ closure H := by
      rw [hclH]
      exact unitInterval.zero_mem
    exact (closure_minimal (fun x hx => csInf_le hbdd hx) isClosed_Ici h0 : (0:ℝ) ∈ Ici (sInf H))
  have hsup : sSup H = 1 := by
    refine le_antisymm (csSup_le hHne fun x hx => (hHsub hx).2) ?_
    have h1 : (1:ℝ) ∈ closure H := by
      rw [hclH]
      exact unitInterval.one_mem
    exact (closure_minimal (fun x hx => le_csSup hbdd' hx) isClosed_Iic h1 : (1:ℝ) ∈ Iic (sSup H))
  have hrep : N1_2.HasRep a := N4_3Rep.hasRep a
  have hblock : l.block z a = a := by
    show a.part (sInf H) (sSup H) = a
    rw [hinf, hsup]
    have e : (fun s => a.run (0 + (1-0)*s)) = a.run := by
      funext s
      rw [sub_zero, one_mul, zero_add]
    unfold Curve.part
    rw [e]
    exact N1_2.ofFun_run hrep
  -- the traversal in the strip chart
  set F := l.chartAt z with hF
  set G := InverseOn F (closure half) with hG
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hFc : ContinuousOn F (closure half) := hchart.1.1.2
  have hFi : InjOn F (closure half) := hchart.2
  have hF0 : F (pt 0) = pt z := hchart.1.2.1
  have hF1 : F pole = pole := hchart.1.2.2
  have hbij : BijOn F half (onSphere V) := hchart.1.1.1.2.2.1
  have himg : F '' closure half = closure (onSphere V) := by
    refine Subset.antisymm ?_ ?_
    · rw [← hbij.image_eq]
      exact hFc.image_closure
    · refine closure_minimal ?_ (hK.image_of_continuousOn hFc).isClosed
      rw [← hbij.image_eq]
      exact image_mono subset_closure
  have hGc : ContinuousOn G (closure (onSphere V)) := by
    rw [← himg]
    exact N14_1.continuousOn_inverseOn hK hFc hFi
  have hGF : ∀ x ∈ closure half, G (F x) = x := fun x hx => by
    have h := N14_1.inverseOn_spec (f := F) (K := closure half) (y := F x) ⟨x, hx, rfl⟩
    exact hFi h.1 hx h.2
  have hFG : ∀ y ∈ closure (onSphere V), F (G y) = y := fun y hy => by
    rw [← himg] at hy
    exact (N14_1.inverseOn_spec hy).2
  have hGmaps : MapsTo G (closure (onSphere V)) (closure half) := fun y hy => by
    rw [← himg] at hy
    exact (N14_1.inverseOn_spec hy).1
  have hGim : G '' closure (onSphere V) = closure half := by
    refine Subset.antisymm (image_subset_iff.2 hGmaps) fun x hx => ?_
    refine ⟨F x, ?_, hGF x hx⟩
    rw [← himg]
    exact mem_image_of_mem F hx
  have hVc : IsCompact (closure (onSphere V)) := isClosed_closure.isCompact
  have hrepmem : ∀ u : unitInterval, a.rep u ∈ closure (onSphere V) := fun u => by
    rw [← hclos, ← N17_2Chart.run_coe]
    exact ⟨u, u.2, rfl⟩
  set q : RawCurve := N17_2Chart.comp G a.rep hGc hrepmem with hq
  set b := a.map G with hb
  have hbq : b = Curve.ofRaw q := N17_2Chart.map_eq hVc hclos.subset hGc
  have hq_apply : ∀ u, q u = G (a.rep u) := fun _ => rfl
  have hrun0 : a.rep 0 = pt z := by
    rw [← N17_2Chart.run_coe]
    exact hstart
  have hrun1 : a.rep 1 = pole := by
    rw [← N17_2Chart.run_coe]
    exact hfin
  have h00 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have h11 : pole ∈ closure half := N17_2Chart.pole_mem
  have hq0 : q 0 = pt 0 := by
    rw [hq_apply, hrun0, ← hF0, hGF _ h00]
  have hq1 : q 1 = pole := by
    rw [hq_apply, hrun1]
    conv_lhs => rw [← hF1]
    exact hGF _ h11
  have hbstart : b.start = pt 0 := by rw [hbq, N4_3Rep.start_ofRaw, hq0]
  have hbfin : b.finish = pole := by rw [hbq, N4_3Rep.finish_ofRaw, hq1]
  have hbtrace : b.trace = closure half := by
    rw [hbq, N4_7Dim.trace_ofRaw]
    have e : range q = G '' a.trace := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨a.rep u, ⟨u, u.2, N17_2Chart.run_coe a u⟩, rfl⟩
      · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨⟨u, hu⟩, by rw [hq_apply, ← N17_2Chart.run_coe]⟩
    rw [e, hclos, hGim]
  have hmapself : ∀ g : SphereMap, (∀ y ∈ closure (onSphere V), g y = y) → a.map g = a := by
    intro g hg'
    refine N1_2.map_eq_self hrep fun u hu => hg' _ ?_
    rw [← hclos]
    exact ⟨u, hu, rfl⟩
  have hbmap : b.map F = a := by
    rw [hb, N17_2Chart.map_map hVc hK hclos.subset hGc hGmaps hFc]
    exact hmapself _ fun y hy => hFG y hy
  have hbco : l.inCoordinates z a b := ⟨hbstart, hbfin, hbtrace, by rw [hblock]; exact hbmap⟩
  have huniq : ∀ b', l.inCoordinates z a b' → b' = b := by
    intro b' hb'
    obtain ⟨-, -, ht', hm'⟩ := hb'
    rw [hblock] at hm'
    have h1 : (b'.map F).map G = b'.map (G ∘ F) :=
      N17_2Chart.map_map hK hVc ht'.subset hFc (fun x hx => by
        rw [← himg]
        exact mem_image_of_mem F hx) hGc
    have h2 : b'.map (G ∘ F) = b' := by
      refine N1_2.map_eq_self (N4_3Rep.hasRep b') fun u hu => hGF _ ?_
      rw [← ht']
      exact ⟨u, hu, rfl⟩
    rw [hm', h2] at h1
    exact h1.symm
  have htrav : l.traversalOf z a = b :=
    huniq _ (Classical.epsilon_spec (p := l.inCoordinates z a) ⟨b, hbco⟩)
  refine ⟨⟨hHne, ?_, ?_, b, hbco, huniq⟩, hblock, ?_⟩
  · show closure H = Icc (sInf H) (sSup H)
    rw [hclH, hinf, hsup]
  · rw [hblock, hw]
    exact hclos
  -- no holes
  rw [htrav]
  intro s hs
  have hqne : q 1 ≠ q 0 := by
    rw [hq1, hq0]
    exact OnePoint.infty_ne_coe 0
  have hLq : 0 < Curve.clock q 1 := N6_3.clock_pos_of_ne hqne
  have hbrunc : ContinuousOn (fun u : ℝ => b.run (0 + (s-0)*u)) unitInterval := by
    refine (N1_2.continuousOn_run b).comp (by fun_prop) fun u hu => ?_
    rw [sub_zero, zero_add]
    exact ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2.le hu.1 hu.2⟩
  have hpart : (b.part 0 s).trace = b.run '' Icc 0 s := by
    unfold Curve.part
    rw [N30_2Trace.trace_ofFun hbrunc]
    have e : (fun u : ℝ => (s-0)*u + 0) '' unitInterval = Icc 0 s := by
      show (fun u : ℝ => (s-0)*u + 0) '' Icc (0:ℝ) 1 = Icc 0 s
      have h := image_affine_Icc' (a := s-0) (b := 0) (c := 0) (d := 1)
      rcases hs.1.lt_or_eq with h0 | h0
      · rw [h (by linarith)]
        congr 1 <;> ring
      · rw [← h0]
        have : (fun u : ℝ => (0-0)*u + 0) = fun _ => (0:ℝ) := by
          funext u
          ring
        rw [this, Set.Nonempty.image_const (nonempty_Icc.2 zero_le_one), Icc_self]
    rw [← e, image_image]
    refine image_congr fun u _ => ?_
    congr 1
    ring
  rw [hpart]
  have hhalf : IsConnected half := by
    have h1 : IsConnected (QuantumZipper.H) := by
      refine (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, ?_⟩
      show (0:ℝ) < Complex.I.im
      simp
    exact h1.image pt OnePoint.continuous_coe.continuousOn
  rcases hs.1.lt_or_eq with hs0 | hs0
  swap
  · have h0 : half \ b.run '' Icc 0 s = half := by
      rw [← hs0, Icc_self, image_singleton]
      ext x
      refine ⟨fun h => h.1, fun hx => ⟨hx, fun h => ?_⟩⟩
      have h' : x = pt 0 := (mem_singleton_iff.1 h).trans hbstart
      rw [h', N17_2Chart.mem_half] at hx
      simp at hx
    rw [h0]
    exact hhalf
  have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨hs0, hs.2⟩
  obtain ⟨t1, ht1, -, hbim⟩ := phi_initial hLq hsI
  obtain ⟨v1, hv1, -, haim⟩ := phi_initial hL (s := (t1:ℝ)) ht1
  set t := t0 + (v1:ℝ)/(1-(v1:ℝ)) with htdef
  have hv1' : 0 < 1 - (v1:ℝ) := by linarith [hv1.2]
  have htt : t0 < t := by
    have : 0 < (v1:ℝ)/(1-(v1:ℝ)) := div_pos hv1.1 hv1'
    linarith
  have hfim : p '' Icc 0 v1 = pt '' c.interval t0 t := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 : (u:ℝ) < 1 := (Subtype.coe_le_coe.2 hu.2).trans_lt hv1.2
      have hu0 : 0 ≤ (u:ℝ) := u.2.1
      refine ⟨c.η (t0 + (u:ℝ)/(1-(u:ℝ))), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have : 0 ≤ (u:ℝ)/(1-(u:ℝ)) := div_nonneg hu0 (by linarith)
        linarith
      · have huv : (u:ℝ) ≤ v1 := Subtype.coe_le_coe.2 hu.2
        have : (u:ℝ)/(1-(u:ℝ)) ≤ (v1:ℝ)/(1-(v1:ℝ)) := by
          rw [div_le_div_iff₀ (by linarith) hv1']
          nlinarith
        linarith
      · rw [hp]
        exact (if_pos hu1).symm
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hy : 0 ≤ r - t0 := by linarith [hr.1]
      have h1y : (0:ℝ) < 1+(r-t0) := by linarith
      set u := (r-t0)/(1+(r-t0)) with hu
      have hu0 : 0 ≤ u := div_nonneg hy h1y.le
      have hu1 : u < 1 := by
        rw [hu, div_lt_one h1y]
        linarith
      have hinv : u/(1-u) = r - t0 := by
        have e : 1 - u = 1/(1+(r-t0)) := by
          rw [hu]
          field_simp
          ring
        rw [e, hu]
        field_simp
      have huv : u ≤ v1 := by
        have h1 : u/(1-u) ≤ (v1:ℝ)/(1-(v1:ℝ)) := by
          rw [hinv]
          have := hr.2
          rw [htdef] at this
          linarith
        rw [div_le_div_iff₀ (by linarith) hv1'] at h1
        nlinarith
      refine ⟨⟨u, hu0, hu1.le⟩, ⟨unitInterval.nonneg', Subtype.coe_le_coe.1 huv⟩, ?_⟩
      rw [hp]
      show f u = pt (c.η r)
      have : f u = pt (c.η (t0 + u/(1-u))) := if_pos hu1
      rw [this, hinv, add_sub_cancel]
  have hbG : b.run '' Icc 0 s = G '' (pt '' c.interval t0 t) := by
    have h1 : b.run '' Icc 0 s = q '' Icc 0 t1 := by rw [hbq]; exact hbim
    have h2 : q '' Icc 0 t1 = G '' (a.run '' Icc 0 (t1:ℝ)) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨a.rep u, ⟨u, ⟨u.2.1, Subtype.coe_le_coe.2 hu.2⟩, N17_2Chart.run_coe a u⟩, rfl⟩
      · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
        have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans t1.2.2⟩
        refine ⟨⟨u, huI⟩, ⟨unitInterval.nonneg', Subtype.coe_le_coe.1 hu.2⟩, ?_⟩
        rw [hq_apply, ← N17_2Chart.run_coe]
    have h3 : a.run '' Icc 0 (t1:ℝ) = p '' Icc 0 v1 := by
      rw [hap]
      exact haim
    rw [h1, h2, h3, hfim]
  have hint : pt '' c.interval t0 t ⊆ closure (onSphere V) := by
    rw [← hclos, htrace, ← show p '' Icc 0 v1 = pt '' c.interval t0 t from hfim]
    rintro _ ⟨u, -, rfl⟩
    exact ⟨u, u.2, (hp u).symm⟩
  have hdiff : half \ b.run '' Icc 0 s = G '' (onSphere V \ pt '' c.interval t0 t) := by
    rw [hbG]
    ext x
    constructor
    · rintro ⟨hx, hxn⟩
      have hxc : x ∈ closure half := subset_closure hx
      refine ⟨F x, ⟨hbij.mapsTo hx, fun h => hxn ⟨F x, h, hGF x hxc⟩⟩, hGF x hxc⟩
    · rintro ⟨y, ⟨hy, hyn⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      rw [hGF x (subset_closure hx)]
      refine ⟨hx, fun ⟨w, hw', hwx⟩ => hyn ?_⟩
      have h1 : F (G w) = w := hFG w (hint hw')
      rw [hwx] at h1
      rw [h1]
      exact hw'
  rw [hdiff]
  exact (hn t htt).image G (hGc.mono fun y hy => subset_closure hy.1)

end IGBlueprint.Lib.N34_3
