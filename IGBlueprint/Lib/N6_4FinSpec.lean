import IGBlueprint.Lib.N6_4FinTrans

/-!
# Node 6.4: the transition is an inclusion

`exists_trans`: the lens `L` and the transition `F` of the two special disks, both inclusions with
the same missing interval, with the same image in the sphere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE N6_6Region N5_3Fin

variable {σ : Side} {c d : Curve} {p q : Pocket} {a b u v α β α' β' : ℝ}

theorem pole_dom (hp : p.ofChord c) : pole ∉ onSphere p.dom := fun h =>
  N17_2Comp.pole_not_mem_half (dom_in hp h).1

theorem half_conn : IsPreconnected (half : Set Sph) :=
  ((convex_halfSpace_im_gt 0).isPreconnected).image pt OnePoint.continuous_coe.continuousOn

/-- The inverse chart after a holomorphic map into the disk is holomorphic. -/
theorem inverse_diff (hq : q.ofChord d) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H)
    (hm : ∀ z ∈ H, pt (g z) ∈ onSphere q.dom) :
    DifferentiableOn ℂ (fun z => value (InverseOn q.chart (closure half) (pt (g z)))) H := by
  have hc := N17_2Chart.conformal (pole_dom hq) hq.2.2.2.2.1
  have hi := isConformalBijection_invFunOn QuantumZipper.isOpen_H hc
  refine (hi.1.comp hg hm).congr fun z hz => ?_
  have hz' : g z ∈ localCoord q.chart '' H := hc.2.surjOn (hm z hz)
  have h1 := Function.invFunOn_mem hz'
  have h2 := Function.invFunOn_eq hz'
  have h3 := N17_2Chart.chart_pt (pole_dom hq) hq.2.2.2.2.1
    (z := Function.invFunOn (localCoord q.chart) H (g z)) h1
  rw [h2] at h3
  rw [← h3, N6_6Branch.inverse_at hq (subset_closure ⟨_, h1, rfl⟩)]
  rfl

theorem exists_trans (h : Cleft σ c d α β α' β') (m : Mid c d α β α' β' a b u v)
    (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β)
    (hq : q.ofChord d) (hqs : q.side = σ) (hf' : q.first = α') (hl' : q.last = β') :
    ∃ (L F : SphereMap) (a₁ q₁ : ℝ), Incl L a₁ q₁ ∧ Incl F a₁ q₁ ∧
      ∀ x ∈ closure half, q.chart (fl σ (F x)) = p.chart (fl σ (L x)) := by
  obtain ⟨L, a₁, q₁, IL, hM, hax⟩ := exists_lens h m hp hs hf hl
  set PL : SphereMap := fun x => p.chart (fl σ (L x)) with hPL
  have hPLc : ContinuousOn PL (closure half) := (chart_cont hp).comp
    ((fl_cont σ).comp_continuousOn IL.cont) fun x hx => fl_closed σ (IL.mapsCl hx)
  have hPLi : InjOn PL (closure half) := fun x hx y hy he =>
    IL.inj hx hy (fl_inj σ (chart_inj hp (fl_closed σ (IL.mapsCl hx))
      (fl_closed σ (IL.mapsCl hy)) he))
  have hPLh : ∀ x ∈ half, PL x ∈ half \ d.trace := fun x hx => by
    have h1 : PL x ∈ onSphere p.dom := by
      rw [← N9_8.image_half hp]
      exact ⟨_, fl_half σ (IL.maps hx), rfl⟩
    have h2 := dom_in hp h1
    exact ⟨h2.1, fun h3 => h2.2 (trace_off h m h3 (hM x (subset_closure hx)))⟩
  have hbase := special_base h hp hs hf hl hq hqs hf' hl'
  have hsub : PL '' half ⊆ onSphere q.dom := by
    have hcon : IsPreconnected (PL '' half) := half_conn.image _ (hPLc.mono subset_closure)
    have h1 : (-1 : ℝ) ∉ Icc a₁ q₁ := fun h' => by linarith [h'.1, IL.apos]
    have h2 : rl L (-1) < 0 := by
      rw [← rl_zero IL]
      exact rl_mono IL (show (-1 : ℝ) < a₁ by linarith [IL.apos]) IL.apos (by norm_num)
    have h3 : PL (realPt (-1)) ∈ q.base := by
      rw [← hbase]
      show p.chart (fl σ (L (realPt (-1)))) ∈ p.base
      rw [rl_spec IL h1, fl_real]
      exact ⟨_, ⟨_, fl_ray' hs h2, rfl⟩, rfl⟩
    obtain ⟨r, hr, he⟩ := hq.2.2.2.2.2.1 h3
    have h4 : realPt r ∉ d.trace := by
      rw [he]; exact disjoint_left.1 hq.2.2.2.2.2.2.1 h3
    obtain ⟨U, hU, hrU, hUD⟩ := half_near (dom_region hq).1 (dom_closed hq) h4
      (by rw [he]; exact base_closure hq h3) ((dom_in hq).trans sdiff_subset)
    have h5 : PL (realPt (-1)) ∈ closure (PL '' half) :=
      ((hPLc _ (realPt_mem _)).mono subset_closure).mem_closure_image (realPt_mem _)
    obtain ⟨y, hyU, hyP⟩ := mem_closure_iff.1 h5 U hU (by rw [← he]; exact hrU)
    have h6 : PL '' half ⊆ half \ d.trace := by
      rintro _ ⟨x, hx, rfl⟩
      exact hPLh x hx
    refine hcon.subset_of_closure_inter_subset (dom_region hq).1
      ⟨y, hyP, hUD ⟨hyU, (h6 hyP).1⟩⟩ ?_
    exact (inter_subset_inter_right _ h6).trans (dom_closed hq)
  have hcl : ∀ x ∈ closure half, PL x ∈ closure (onSphere q.dom) := fun x hx =>
    closure_mono hsub (((hPLc x hx).mono subset_closure).mem_closure_image hx)
  set Inv := InverseOn q.chart (closure half) with hInv
  have hI : ∀ x ∈ closure half, Inv (PL x) ∈ closure half ∧ q.chart (Inv (PL x)) = PL x :=
    fun x hx => inverse_mem hq (hcl x hx)
  set L' : SphereMap := fl σ ∘ L ∘ fl σ with hL'
  set G : SphereMap := Inv ∘ p.chart ∘ L' with hG
  set F : SphereMap := fl σ ∘ G ∘ fl σ with hF
  have hFx : ∀ x, F x = fl σ (Inv (PL x)) := fun x => by
    show fl σ (Inv (p.chart (fl σ (L (fl σ (fl σ x)))))) = _
    rw [fl_fl]
  have key : ∀ x ∈ closure half, q.chart (fl σ (F x)) = PL x := fun x hx => by
    rw [hFx, fl_fl]; exact (hI x hx).2
  have IF : Incl F a₁ q₁ := by
    refine ⟨IL.apos, IL.ab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContinuousOn.congr ?_ fun x _ => hFx x
      exact (fl_cont σ).comp_continuousOn ((N6_6Branch.inverse_continuous hq).comp hPLc hcl)
    · intro x hx y hy he
      refine hPLi hx hy ?_
      rw [← key x hx, ← key y hy, he]
    · intro x hx
      have h1 := hsub ⟨x, hx, rfl⟩
      rw [← N9_8.image_half hq] at h1
      obtain ⟨w, hw, he⟩ := h1
      rw [hFx, ← he, hInv, N6_6Branch.inverse_at hq (subset_closure hw)]
      exact fl_half σ hw
    · refine fl_diff σ ?_
      have hLd : DifferentiableOn ℂ (localCoord L') H := fl_diff σ IL.diff
      have hLm : MapsTo L' half half := fun x hx => fl_half σ (IL.maps (fl_half σ hx))
      have hLp : ∀ z ∈ H, L' (pt z) = pt (localCoord L' z) ∧ localCoord L' z ∈ H := by
        intro z hz
        obtain ⟨w, hw, he⟩ := hLm (show pt z ∈ half from ⟨z, hz, rfl⟩)
        have : localCoord L' z = w := by
          show value (L' (pt z)) = w
          rw [← he]; rfl
        rw [this]
        exact ⟨he.symm, hw⟩
      have hpc := N17_2Chart.conformal (pole_dom hp) hp.2.2.2.2.1
      have e1 : ∀ z ∈ H, p.chart (L' (pt z)) = pt (localCoord p.chart (localCoord L' z)) :=
        fun z hz => by
          rw [(hLp z hz).1]
          exact N17_2Chart.chart_pt (pole_dom hp) hp.2.2.2.2.1 (hLp z hz).2
      refine (inverse_diff hq (g := fun z => localCoord p.chart (localCoord L' z))
        (hpc.1.comp hLd fun z hz => (hLp z hz).2) fun z hz => ?_).congr fun z hz => ?_
      · rw [← e1 z hz]
        exact hsub ⟨fl σ (pt z), fl_half σ ⟨z, hz, rfl⟩, rfl⟩
      · show value (Inv (p.chart (L' (pt z)))) = _
        rw [e1 z hz]
    · have h1 : PL (pt 0) = q.chart (pt 0) := by
        show p.chart (fl σ (L (pt 0))) = _
        rw [IL.zero, fl_zero, chart_zero hp, chart_zero hq, hf, hf', h.eα]
      rw [hFx, h1, hInv, N6_6Branch.inverse_at hq N17_2Chart.pt_zero_mem, fl_zero]
    · have h1 : PL pole = q.chart pole := by
        show p.chart (fl σ (L pole)) = _
        rw [IL.top, fl_pole, chart_pole hp, chart_pole hq, hl, hl', h.eβ]
      rw [hFx, h1, hInv, N6_6Branch.inverse_at hq pole_mem, fl_pole]
    · intro x hx
      obtain ⟨h1, h2⟩ := hI _ (realPt_mem x)
      have h3 : Inv (PL (realPt x)) ≠ pole := fun h3 => by
        rw [h3] at h2
        have h4 : PL pole = q.chart pole := by
          show p.chart (fl σ (L pole)) = _
          rw [IL.top, fl_pole, chart_pole hp, chart_pole hq, hl, hl', h.eβ]
        exact OnePoint.coe_ne_infty _ (hPLi (realPt_mem x) pole_mem (h2.symm.trans h4.symm))
      have h4 : Inv (PL (realPt x)) ∉ half := fun h4 => by
        have h5 : PL (realPt x) ∈ onSphere q.dom := by
          rw [← N9_8.image_half hq, ← h2]
          exact ⟨_, h4, rfl⟩
        have h6 := dom_in hq h5
        rcases hax x hx with h7 | h7
        · obtain ⟨t, -, he⟩ := hp.2.2.2.2.2.1 h7
          refine (N4_5B.realPt_mem_frontier t).2 ?_
          rw [he]; exact h6.1
        · exact h6.2 h7
      obtain ⟨t, ht⟩ := N4_5B.frontier_real ⟨h1, h4⟩ h3
      exact ⟨_, by rw [hFx, ht, fl_real]⟩
    · have hu : u ∈ Ioo q.first q.last := by
        rw [hf', hl']
        exact ⟨m.hu, m.huv.trans_lt m.hv⟩
      obtain ⟨r, -, he, -⟩ := arc_real h.hd hq hu
      refine ⟨-σ.sign * r, ?_⟩
      rintro ⟨x, hx, hxe⟩
      have h1 := key x hx
      rw [hxe, ← fl_real, fl_fl, he] at h1
      exact hM x hx ⟨u, left_mem_Icc.2 m.huv, h1⟩
  exact ⟨L, F, a₁, q₁, IL, IF, key⟩

end IGBlueprint.Lib.N6_4Fin
