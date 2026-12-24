import IGBlueprint.Lib.N78_MylDpA

/-!
# Node 78.1: the trial does not see the enclosed chords, part 2

Taken over from the other group: `proposals/w1-decorlaw-root/DepthLocalJ.lean` (team/w1, commit 2a13ed71, by w1), text and names unchanged.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR measurable_decR measurable_encR decR_encR)

/-- A tail after a later time, read on the tail after an earlier one through its clock. -/
theorem tail_clock (c : Curve) (a b s0 : ℝ) (φ : ℝ → ℝ)
    (hφ : IGBlueprint.Lib.N62_7Fin.Clocked (fun s => c.run (a + (1 - a) * s)) φ)
    (hs0 : s0 ∈ Icc (0 : ℝ) 1) (hs0b : (1 - a) * s0 = b - a) :
    c.part b 1 = (c.part a 1).part (φ s0) 1 := by
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  change Curve.ofFun (fun r => c.run (b + (1 - b) * r)) =
    Curve.ofFun (fun r => T.run (φ s0 + (1 - φ s0) * r))
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s0 + (1 - s0) * r ∈ Icc (0 : ℝ) 1 ∧ s0 ≤ s0 + (1 - s0) * r := by
    intro r hr
    have h1 : 0 ≤ (1 - s0) * r := mul_nonneg (by linarith [hs0.2]) hr.1
    have h2 : (1 - s0) * r ≤ 1 - s0 := mul_le_of_le_one_right (by linarith [hs0.2]) hr.2
    exact ⟨⟨by linarith [hs0.1], by linarith⟩, by linarith⟩
  have harg : ∀ r : ℝ, G (s0 + (1 - s0) * r) = c.run (b + (1 - b) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 + (1 - s0) * r)) = _
    congr 1
    linear_combination (1 - r) * hs0b
  rcases (hφ.maps hs0).2.eq_or_lt with h1 | h1
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h2 : φ (s0 + (1 - s0) * r) = 1 := le_antisymm (hφ.maps (hm r hr).1).2
      (h1.symm.le.trans (hφ.mono hs0 (hm r hr).1 (hm r hr).2))
    rw [← harg r, ← hrun _ (hm r hr).1, h2, h1]
    simp
  have hD : 0 < 1 - φ s0 := by linarith
  have hmulc : ContinuousOn (fun r => φ (s0 + (1 - s0) * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) fun r hr => (hm r hr).1
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun r => T.run (φ s0 + (1 - φ s0) * r))
    (φ := fun r => (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))
    (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    refine div_le_div_of_nonneg_right (sub_le_sub_right (hφ.mono (hm r hr).1 (hm r' hr').1 ?_) _) hD.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrr (by linarith [hs0.2]))
  · intro r hr
    refine ⟨div_nonneg (sub_nonneg.2 (hφ.mono hs0 (hm r hr).1 (hm r hr).2)) hD.le, (div_le_one hD).2 ?_⟩
    exact sub_le_sub_right (hφ.maps (hm r hr).1).2 _
  · intro v hv
    have hv' : φ s0 + (1 - φ s0) * v ∈ Icc (φ (s0 + (1 - s0) * 0)) (φ (s0 + (1 - s0) * 1)) := by
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, hφ.toClk.one]
      have h2 : (1 - φ s0) * v ≤ 1 - φ s0 := mul_le_of_le_one_right hD.le hv.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hD.le hv.1), by linarith⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0) = v
    rw [show φ (s0 + (1 - s0) * r) = φ s0 + (1 - φ s0) * v from e, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hD.ne']
  · show T.run (φ s0 + (1 - φ s0) * ((φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))) =
      c.run (b + (1 - b) * r)
    rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel, hrun _ (hm r hr).1, harg]

/-- The tail after the first hit of a point which is not met before `a` is read on the tail after `a`. -/
theorem first_tail (c : Curve) (F : Sph) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (ha1 : a < 1)
    (hbefore : ∀ t ∈ Icc (0 : ℝ) a, c.run t ≠ F) :
    c.part (c.firstTime {F}) 1 = (c.part a 1).part ((c.part a 1).firstTime {F}) 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (c.part a 1).run t = F → a ≤ c.firstTime {F}) := by
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ ({F} : Set Sph)}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  set b := c.firstTime {F} with hb
  have hb1 : b ≤ 1 := csInf_le (hbdd c) (mem_insert _ _)
  have hab : a ≤ b := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hF⟩)
    · exact ha.2
    exact le_of_not_gt fun hlt => hbefore t ⟨ht.1, hlt.le⟩ hF
  refine ⟨?_, fun _ _ _ => hab⟩
  have hbm : b ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({F} : Set Sph)} := by
    have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ ({F} : Set Sph)}) := by
      rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c)))
    exact hcl.csInf_mem (insert_nonempty _ _) (hbdd c)
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hd : 0 < 1 - a := by linarith
  set s0 := (b - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
  have hτ : T.firstTime {F} = φ s0 := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
    · rcases hbm with h1 | ⟨-, hF⟩
      · have : s0 = 1 := by rw [hs0d, h1, div_self hd.ne']
        rw [this, hφ.toClk.one]
        exact csInf_le (hbdd T) (mem_insert _ _)
      · refine csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hφ.maps hs0, ?_⟩)
        rw [hrun s0 hs0]
        show c.run (a + (1 - a) * s0) ∈ ({F} : Set Sph)
        rw [hs0b, add_sub_cancel]
        exact hF
    · rintro t (rfl | ⟨ht, hF⟩)
      · exact (hφ.maps hs0).2
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hF
      have hm : a + (1 - a) * u ∈ unitInterval := ⟨by nlinarith [hu.1, ha.1], by nlinarith [hu.2]⟩
      have h1 : b ≤ a + (1 - a) * u := csInf_le (hbdd c) (mem_insert_of_mem _ ⟨hm, hF⟩)
      have h2 : s0 ≤ u := le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd
      exact hφ.mono hs0 hu h2
  rw [hτ]
  exact tail_clock c a b s0 φ hφ hs0 hs0b

/-- The trace of a tail. -/
theorem trace_tail (c : Curve) (a : ℝ) :
    (c.part a 1).trace = (fun s => c.run (a + (1 - a) * s)) '' unitInterval :=
  IGBlueprint.Lib.N30_2Trace.trace_ofFun
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn

/-- A curve is its run up to `a` and its tail after `a`. -/
theorem trace_split (c : Curve) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha1 : a < 1) {z : Sph} (hz : z ∈ c.trace) :
    z ∈ c.run '' Icc 0 a ∨ z ∈ (c.part a 1).trace := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases le_total t a with h | h
  · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
  have hd : 0 < 1 - a := by linarith
  refine Or.inr ?_
  rw [trace_tail]
  refine ⟨(t - a) / (1 - a), ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
  show c.run (a + (1 - a) * ((t - a) / (1 - a))) = c.run t
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem tail_subset (c : Curve) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : (c.part a 1).trace ⊆ c.trace := by
  rw [trace_tail]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, ⟨by nlinarith [hs.1, ha.1, ha.2], by nlinarith [hs.2, ha.2]⟩, rfl⟩

/-- **Named fact 3d** (the rays): the second auxiliary does not end in the filled stub. -/
theorem arrival_out (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∀ᵐ x ∂P, (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        (aux e x γ true).finish ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))) := by
  refine ae_of_all _ fun x _ => ae_of_all _ fun γ hb hd hin => ?_
  have hreg := hd.1 hin
  have hline : (aux e x γ true).finish ∈ (line e x γ true).trace := by
    obtain ⟨-, -, -, -, -, -, hj⟩ := hb
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, harc, -, hIn, -⟩ := hj.1 true
    obtain ⟨τ, hτ, h⟩ := harc
    exact ⟨τ, Ioo_subset_Icc_self (hIn (Ioo_subset_Icc_self hτ)), h⟩
  exact connectedComponentIn_subset _ _ hreg (Or.inr hline)

/-- **Named fact 3c** (geometry): the clauses of a successful observation which read the redrawn second path: its lifts
are ordered, line 2 is the same, the auxiliaries meet it as before, it stays in the region up to the arrival, and the
receiver arc is met as before. -/
theorem second_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x →
      (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      (∀ j l, lensProp e x j l ↔ lensProp e y j l) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        orderedLifts (liftA y) (liftB y) y ∧ line e y γ true = line e x γ true ∧
        (aux e x γ true).finish ∈ y.2.trace ∧
        (∀ j, Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) y.2.trace) ∧
        y.2.run '' Ico 0 (arrive e y γ true) ⊆
          connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) ∧
        (∀ τ ∈ unitInterval, y.2.run τ ∈ (line e x γ true).run '' e.arc true → ∀ i : Bool,
          (y.2.part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) := by
  refine ⟨{x | x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ orderedLifts (liftA x) (liftB x) x ∧
      (∀ k ≤ n,
        (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
        accessTime (u - (k : ℝ)) x < 1 ∧
        x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
        (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace ∧
        (orderedPrefix x.1 (u - (n : ℝ))).trace ⊆ (orderedPrefix x.1 (u - (k : ℝ))).trace) ∧
      ((∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
        ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
          (aux e x γ true).finish ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))))}, ?_, ?_⟩
  · filter_upwards [geometry_ae p P hp hP u hu, ordered_ae p P hp hP u hu, access_facts p P hp hP u hu n,
      arrival_out p P hp hP u hu δ D n e] with x h1 h2 h3 h4
    exact ⟨h1.1, h1.2.1, h2, h3, h4⟩
  rintro x ⟨-, gx, -, fx, rx⟩ y ⟨-, -, oy, fy, -⟩ h1 hst hseed hlens
  filter_upwards [rx hseed] with γ hout hb hd
  have hF := hout hb hd
  have hlp (j : Bool) : lensProp e y j = lensProp e x j := funext fun l => propext (hlens j l).symm
  have hlo (j : Bool) : lensOf e y j = lensOf e x j := by unfold lensOf; rw [hlp]
  have hcs (j : Bool) : chartSeed e y j = chartSeed e x j := by unfold chartSeed; rw [hlo]
  have haux (j : Bool) : aux e y γ j = aux e x γ j := by
    unfold aux auxPath
    rw [hcs, hlo]
  set A := orderedPrefix x.1 (u - (n : ℝ)) with hA
  set K := stubHull A with hK
  set a := accessTime (u - (n : ℝ)) x with haD
  set a' := accessTime (u - (n : ℝ)) y with haD'
  have hax : ∀ t ∈ Icc (0 : ℝ) a, x.2.run t ∈ K := (fx n le_rfl).1
  have hay : ∀ t ∈ Icc (0 : ℝ) a', y.2.run t ∈ K := by
    have h := (fy n le_rfl).1
    rw [h1] at h
    exact h
  have ha1 : a < 1 := (fx n le_rfl).2.1
  have ha1' : a' < 1 := (fy n le_rfl).2.1
  have hmem (s : ℝ) (z : DirectedPair) : accessTime s z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have ha : a ∈ Icc (0 : ℝ) 1 := hmem _ _
  have ha' : a' ∈ Icc (0 : ℝ) 1 := hmem _ _
  set T := x.2.part a 1 with hT
  have hTy : y.2.part a' 1 = T := congrArg Prod.snd hst
  -- the prefix lies on the first path
  have hgen : (coordinateRay x.1).generated := gx.2.1
  have hsub : A.trace ⊆ x.1.trace := by
    obtain ⟨-, -, -, hmono, -⟩ := gx
    set e1 := coordinateRay x.1 with he1
    have hpos : 0 < e1.capTime x.1 (u - (n : ℝ)) := by
      refine lt_of_le_of_lt ?_ (hmono (show u - (n : ℝ) - 1 < u - (n : ℝ) by linarith))
      exact Real.sInf_nonneg fun t ht => ht.1.1
    have hne : {t | t ∈ unitInterval ∧ x.1.part 0 t = e1.prefixTo (u - (n : ℝ))}.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      unfold PlaneRay.capTime at hpos
      rw [he, Real.sInf_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨t, ht, he⟩ := hne
    have he' : A = x.1.part 0 t := he.symm
    rw [he']
    have : (x.1.part 0 t).trace = (fun s => x.1.run (0 + (t - 0) * s)) '' unitInterval :=
      IGBlueprint.Lib.N30_2Trace.trace_ofFun
        ((IGBlueprint.Lib.N17_2Window.continuous_run x.1).comp (by fun_prop)).continuousOn
    rw [this]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [zero_add, sub_zero]
    exact unitInterval.mul_mem ht hs
  obtain ⟨b1, b2, -, -, -, -, b7⟩ := hb
  set U := connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) with hU
  have hKU : K ⊆ U := hd.1
  -- the auxiliaries stay outside the filled stub
  have hauxout (j : Bool) : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) K := by
    obtain ⟨-, -, -, hsimple, hstart, -, -, -, c9, -⟩ := b7.1 j
    set c := aux e x γ j with hc
    obtain ⟨σ, hσ, hinj, hdis⟩ := hsimple
    have honly : ∀ t ∈ unitInterval, c.run t = c.finish → t = 1 := by
      intro t ht he
      have h1m : (1 : ℝ) ∈ Icc σ 1 := ⟨hσ.2.le, le_rfl⟩
      rcases lt_or_ge t σ with h | h
      · exact (disjoint_left.1 hdis ⟨t, ⟨ht.1, h⟩, rfl⟩ ⟨1, h1m, he.symm⟩).elim
      · exact hinj ⟨h, ht.2⟩ h1m he
    have hin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∈ c.trace \ {c.finish} := fun t ht =>
      ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun he => ht.2.ne (honly t ⟨ht.1, ht.2.le⟩ he)⟩
    have hcon : IsPreconnected (c.run '' Ico 0 1) :=
      isPreconnected_Ico.image _ (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn
    have hsubc : c.run '' Ico 0 1 ⊆ A.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hz
      exact disjoint_left.1 c9 (hin t ht) (Or.inl (hsub hz))
    have h0 : c.run 0 = pt (e.seed j) := hstart
    have hseedU : pt (e.seed j) ∈ connectedComponentIn A.traceᶜ pole := by
      have := hseed j
      rwa [hK, stubHull, notMem_compl_iff] at this
    have hinU : c.run '' Ico 0 1 ⊆ connectedComponentIn A.traceᶜ pole := by
      rw [connectedComponentIn_eq hseedU]
      exact hcon.subset_connectedComponentIn ⟨0, ⟨le_rfl, one_pos⟩, h0⟩ hsubc
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩ hzK
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun he => hne (by rw [he]; rfl)
    exact hzK (hinU ⟨t, ⟨ht.1, ht1⟩, rfl⟩)
  have hdisj (j : Bool) : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) y.2.trace := by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := b7.1 j
    refine disjoint_left.2 fun z hz hzy => ?_
    rcases trace_split y.2 ha' ha1' hzy with ⟨t, ht, rfl⟩ | h
    · exact disjoint_left.1 (hauxout j) hz (hay t ht)
    rw [hTy] at h
    exact disjoint_left.1 c9 hz (Or.inr (tail_subset x.2 ha h))
  set F := (aux e x γ true).finish with hFd
  obtain ⟨-, -, -, -, -, -, -, c8, -, -, -, c12, -⟩ := b7.1 true
  have hFT : F ∈ T.trace := by
    rcases trace_split x.2 ha ha1 (show F ∈ x.2.trace from c8) with ⟨t, ht, he⟩ | h
    · exact (hF (he ▸ hax t ht)).elim
    exact h
  have hFy : F ∈ y.2.trace := tail_subset y.2 ha' (by rw [hTy]; exact hFT)
  have hbx : ∀ t ∈ Icc (0 : ℝ) a, x.2.run t ≠ F := fun t ht he => hF (he ▸ hax t ht)
  have hby : ∀ t ∈ Icc (0 : ℝ) a', y.2.run t ≠ F := fun t ht he => hF (he ▸ hay t ht)
  have ftx := (first_tail x.2 F a ha ha1 hbx).1
  have fty := (first_tail y.2 F a' ha' ha1' hby).1
  have hline : line e y γ true = line e x γ true := by
    unfold line arrive
    rw [haux]
    show (aux e x γ true).join (y.2.part (y.2.firstTime {F}) 1) =
      (aux e x γ true).join (x.2.part (x.2.firstTime {F}) 1)
    rw [fty, ftx, hTy]
  refine ⟨oy, hline, hFy, hdisj, ?_, ?_⟩
  swap
  · intro τ hτ _ i z hz
    by_contra hne
    have hzy : z ∈ y.2.trace := tail_subset y.2 hτ hz.1
    exact disjoint_left.1 (hdisj i) ⟨hz.2, hne⟩ hzy
  -- the redrawn path stays in the region up to its arrival
  have har : arrive e y γ true = y.2.firstTime {F} := by
    unfold arrive
    rw [haux]
    rfl
  rw [har]
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t a' with h | h
  · exact hKU (hay t ⟨ht.1, h⟩)
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ ({F} : Set Sph)}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  have hb1 : y.2.firstTime {F} ≤ 1 := csInf_le (hbdd _) (mem_insert _ _)
  have ht1 : t < 1 := ht.2.trans_le hb1
  have hne : y.2.run t ≠ F := fun he =>
    (not_le.2 ht.2) (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨⟨ht.1, ht1.le⟩, he⟩))
  have hd' : 0 < 1 - a' := by linarith
  -- the point on the common tail, before its first hit of the end of the auxiliary
  have hyT : ∃ v ∈ Icc (0 : ℝ) (T.firstTime {F}), T.run v = y.2.run t := by
    set G : ℝ → Sph := fun s => y.2.run (a' + (1 - a') * s) with hG
    have hGc : ContinuousOn G (Icc 0 1) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run y.2).comp (by fun_prop)).continuousOn
    obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
    have hTG : T = Curve.ofFun G := by rw [← hTy]; rfl
    have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
    set s := (t - a') / (1 - a') with hsd
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith)⟩
    have hGs : G s = y.2.run t := by
      show y.2.run (a' + (1 - a') * ((t - a') / (1 - a'))) = y.2.run t
      rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
    refine ⟨φ s, ⟨(hφ.maps hs).1, le_csInf (insert_nonempty _ _) ?_⟩, by rw [hrun s hs, hGs]⟩
    rintro v (rfl | ⟨hv, hvF⟩)
    · exact (hφ.maps hs).2
    obtain ⟨w, hw, rfl⟩ := hφ.surj hv
    rw [hrun w hw] at hvF
    have hmw : a' + (1 - a') * w ∈ unitInterval := ⟨by nlinarith [hw.1, ha'.1], by nlinarith [hw.2]⟩
    have h2 : y.2.firstTime {F} ≤ a' + (1 - a') * w := csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hmw, hvF⟩)
    have h3 : s ≤ w := by
      rw [hsd, div_le_iff₀ hd']
      linarith [ht.2]
    exact hφ.mono hs hw h3
  obtain ⟨v, hv, hvt⟩ := hyT
  have hvne : v ≠ T.firstTime {F} := by
    intro he
    have hmemF : T.firstTime {F} ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ T.run t ∈ ({F} : Set Sph)} := by
      have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ T.run t ∈ ({F} : Set Sph)}) := by
        rw [insert_eq]
        exact isClosed_singleton.union
          (isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run T)))
      exact hcl.csInf_mem (insert_nonempty _ _) (hbdd T)
    apply hne
    rw [← hvt, he]
    rcases hmemF with h1F | ⟨-, hTF⟩
    · rw [h1F]
      obtain ⟨w, hw, hwF⟩ := hFT
      have hle : T.firstTime {F} ≤ w := csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hw, hwF⟩)
      rw [h1F] at hle
      rw [le_antisymm hle hw.2]
      exact hwF
    · exact hTF
  have hvlt : v < T.firstTime {F} := lt_of_le_of_ne hv.2 hvne
  -- the same point on the old path, before the old arrival
  set G : ℝ → Sph := fun s => x.2.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run x.2).comp (by fun_prop)).continuousOn
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (ψ u) = G u := fun u hu => by rw [hTG]; exact hψ.run u hu
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hvlt.le.trans (csInf_le (hbdd T) (mem_insert _ _))⟩
  obtain ⟨w, hw, hwv⟩ := hψ.surj hv1
  have hd1 : 0 < 1 - a := by linarith
  have hmw : a + (1 - a) * w ∈ unitInterval := ⟨by nlinarith [hw.1, ha.1], by nlinarith [hw.2]⟩
  have hbm : x.2.firstTime {F} ∈ {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := by
    have hcl : IsClosed {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} :=
      isClosed_Icc.inter (isClosed_singleton.preimage (IGBlueprint.Lib.N17_2Window.continuous_run x.2))
    obtain ⟨q, hq, hqF⟩ := show F ∈ x.2.trace from c8
    have hne : {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)}.Nonempty := ⟨q, hq, hqF⟩
    have hbb : BddBelow {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := ⟨0, fun t ht => ht.1.1⟩
    have h := hcl.csInf_mem hne hbb
    have he : x.2.firstTime {F} = sInf {t | t ∈ unitInterval ∧ x.2.run t ∈ ({F} : Set Sph)} := by
      refine le_antisymm (le_csInf hne fun t ht => csInf_le (hbdd _) (mem_insert_of_mem _ ht))
        (le_csInf (insert_nonempty _ _) ?_)
      rintro t (rfl | ht)
      exacts [h.1.2, csInf_le hbb ht]
    rw [he]
    exact h
  have hlt : a + (1 - a) * w < x.2.firstTime {F} := by
    refine lt_of_not_ge fun hge => ?_
    obtain ⟨q, hq, hqF⟩ := hFT
    have hab : a ≤ x.2.firstTime {F} := (first_tail x.2 F a ha ha1 hbx).2 q hq hqF
    set b := x.2.firstTime {F} with hbd
    set s0 := (b - a) / (1 - a) with hs0d
    have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd1.le, (div_le_one hd1).2 (by linarith [hbm.1.2])⟩
    have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
    have h2 : s0 ≤ w := le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd1
    have h3 : T.run (ψ s0) = F := by
      rw [hrun s0 hs0]
      show x.2.run (a + (1 - a) * s0) = F
      rw [hs0b, add_sub_cancel]
      exact hbm.2
    have h4 : T.firstTime {F} ≤ ψ s0 :=
      csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hψ.maps hs0, h3⟩)
    have h5 := hψ.mono hs0 hw h2
    rw [hwv] at h5
    exact absurd (h4.trans h5) (not_le.2 hvlt)
  have : x.2.run (a + (1 - a) * w) = y.2.run t := by
    rw [← hvt, ← hwv, hrun w hw]
  rw [← this]
  exact c12 ⟨_, ⟨hmw.1, hlt⟩, rfl⟩

/-- A successful observation is carried over, from fact 3c. -/
theorem base_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ) (e : Exp) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x →
      (∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) →
      (∀ j l, lensProp e x j l ↔ lensProp e y j l) →
      ∀ᵐ γ ∂auxPair p e x, Base e x γ → DeepCut u D (obs e δ x γ) x n →
        Base e y γ ∧ ∀ j, line e y γ j = line e x γ j := by
  obtain ⟨G, hG, H⟩ := second_carries p P hp hP u hu δ D n e
  refine ⟨{x | x ∈ G ∧ x.2 ∈ properCurves}, ?_, ?_⟩
  · filter_upwards [hG, hP.2.1] with x h1 h2
    exact ⟨h1, h2.2⟩
  rintro x ⟨gx, -⟩ y ⟨gy, cy⟩ h1 hst hseed hlens
  filter_upwards [H x gx y gy h1 hst hseed hlens] with γ Hγ hb hd
  obtain ⟨ho, hline, hfin, hdis, hrun, harc⟩ := Hγ hb hd
  have hlp (j : Bool) : lensProp e y j = lensProp e x j := funext fun l => propext (hlens j l).symm
  have hlo (j : Bool) : lensOf e y j = lensOf e x j := by unfold lensOf; rw [hlp]
  have hcs (j : Bool) : chartSeed e y j = chartSeed e x j := by unfold chartSeed; rw [hlo]
  have haux (j : Bool) : aux e y γ j = aux e x γ j := by
    unfold aux auxPath
    rw [hcs, hlo]
  have hland (j : Bool) (γ' : Ray) (z : ℝ) : landsAt e y j γ' z ↔ landsAt e x j γ' z := by
    unfold landsAt
    rw [hcs]
  have hpr : pr y false = pr x false := h1
  have har : arrive e y γ false = arrive e x γ false := by
    unfold arrive
    rw [hpr, haux]
  have hlines (j : Bool) : line e y γ j = line e x γ j := by
    cases j
    · unfold line
      rw [haux, hpr, har]
    · exact hline
  refine ⟨?_, hlines⟩
  obtain ⟨b1, -, -, b4, b5, b6, b7, bg⟩ := hb
  refine ⟨by rw [h1]; exact b1, cy, ho, b4, by rw [haux, haux]; exact b5, b6, fun j => ?_,
    fun j z hz => by simp only [hcs]; exact bg j z ((hland j _ z).1 hz)⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ := b7 j
  have d8 : (aux e x γ j).finish ∈ (pr y j).trace := by
    cases j
    · rw [hpr]; exact c8
    · exact hfin
  have d9 : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (y.1.trace ∪ y.2.trace) := by
    rw [h1]
    exact disjoint_union_right.2 ⟨(disjoint_union_right.1 c9).1, hdis j⟩
  have d12 : (pr y j).run '' Ico 0 (arrive e y γ j) ⊆
      connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0) := by
    cases j
    · rw [hpr, har]; exact c12
    · exact hrun
  have d14 : ∀ τ ∈ unitInterval, (pr y j).run τ ∈ (line e x γ j).run '' e.arc j → ∀ i : Bool,
      ((pr y j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish} := by
    cases j
    · rw [hpr]; exact c14
    · exact harc
  simp only [hlp, hlo, haux, hland, hlines]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, d8, d9, c10, c11, d12, c13, d14, c15, c16, c17, c18⟩

/-- The tail after the last time in a larger set can be read on the tail after the last time in a smaller one. -/
theorem tail_last (c : Curve) (W V : Set Sph) (hVW : V ⊆ W) (a : ℝ)
    (ha : a = sSup {t | t ∈ unitInterval ∧ c.run t ∈ V}) (ha1 : a < 1) :
    c.part (sSup {t | t ∈ unitInterval ∧ c.run t ∈ W}) 1 =
      (c.part a 1).part (sSup {t | t ∈ unitInterval ∧ (c.part a 1).run t ∈ W}) 1 := by
  set A := {t | t ∈ unitInterval ∧ c.run t ∈ W} with hA
  have hAb : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  set b := sSup A with hb
  have ha0 : 0 ≤ a := ha ▸ Real.sSup_nonneg fun t ht => ht.1.1
  have hb1 : b ≤ 1 := Real.sSup_le (fun t ht => ht.1.2) zero_le_one
  have hab : a ≤ b := by
    rw [ha]
    refine Real.sSup_le (fun t ht => le_csSup hAb ⟨ht.1, hVW ht.2⟩) ?_
    exact Real.sSup_nonneg fun t ht => ht.1.1
  have hd : 0 < 1 - a := by linarith
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  set s0 := (b - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0b : (1 - a) * s0 = b - a := by rw [hs0d]; field_simp
  set S := {u | u ∈ Icc (0 : ℝ) 1 ∧ G u ∈ W} with hS
  have hSb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (1 - a) * u ∈ unitInterval := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hSs : sSup S = s0 := by
    have hup : ∀ u ∈ S, u ≤ s0 := by
      intro u hu
      have h1 : a + (1 - a) * u ≤ b := le_csSup hAb ⟨hmem u hu.1, hu.2⟩
      exact le_of_mul_le_mul_left (by rw [hs0b]; linarith) hd
    have h0 : 0 ≤ sSup S := Real.sSup_nonneg fun t ht => ht.1.1
    refine le_antisymm (Real.sSup_le hup hs0.1) (le_of_not_gt fun hlt => ?_)
    have h1 : a + (1 - a) * sSup S < b := by
      have := mul_lt_mul_of_pos_left hlt hd
      rw [hs0b] at this
      linarith
    have h2 : a ≤ a + (1 - a) * sSup S := le_add_of_nonneg_right (mul_nonneg hd.le h0)
    have hne : A.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [hb, he, Real.sSup_empty] at h1
      linarith
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_lt_csSup hne h1
    have htb : t ≤ b := le_csSup hAb ht
    have htS : (t - a) / (1 - a) ∈ S := by
      refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
      show c.run (a + (1 - a) * ((t - a) / (1 - a))) ∈ W
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      exact ht.2
    have h3 : (t - a) / (1 - a) ≤ sSup S := le_csSup hSb htS
    rw [div_le_iff₀ hd] at h3
    linarith
  have himg : {t | t ∈ unitInterval ∧ T.run t ∈ W} = φ '' S := by
    ext t
    constructor
    · rintro ⟨ht, hw⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hw
      exact ⟨u, ⟨hu, hw⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hw⟩, rfl⟩
      exact ⟨hφ.maps hu, by rw [hrun u hu]; exact hw⟩
  have hβ : sSup {t | t ∈ unitInterval ∧ T.run t ∈ W} = φ s0 := by
    rw [himg, ← hSs]
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, image_empty, Real.sSup_empty, hφ.toClk.zero]
    have hm : sSup S ∈ Icc (0 : ℝ) 1 := by rw [hSs]; exact hs0
    refine le_antisymm (Real.sSup_le ?_ (hφ.maps hm).1) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hφ.mono hu.1 hm (le_csSup hSb hu)
    have hcl : φ (sSup S) ∈ closure (φ '' S) :=
      ((hφ.toClk.cont _ hm).mono fun u hu => hu.1).mem_closure_image (csSup_mem_closure hne hSb)
    have hbi : BddAbove (φ '' S) := ⟨1, by
      rintro _ ⟨u, hu, rfl⟩
      exact (hφ.maps hu.1).2⟩
    exact closure_minimal (fun v hv => le_csSup hbi hv) isClosed_Iic hcl
  rw [hβ]
  change Curve.ofFun (fun r => c.run (b + (1 - b) * r)) =
    Curve.ofFun (fun r => T.run (φ s0 + (1 - φ s0) * r))
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s0 + (1 - s0) * r ∈ Icc (0 : ℝ) 1 ∧ s0 ≤ s0 + (1 - s0) * r := by
    intro r hr
    have h1 : 0 ≤ (1 - s0) * r := mul_nonneg (by linarith [hs0.2]) hr.1
    have h2 : (1 - s0) * r ≤ 1 - s0 := mul_le_of_le_one_right (by linarith [hs0.2]) hr.2
    exact ⟨⟨by linarith [hs0.1], by linarith⟩, by linarith⟩
  have harg : ∀ r : ℝ, G (s0 + (1 - s0) * r) = c.run (b + (1 - b) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 + (1 - s0) * r)) = _
    congr 1
    linear_combination (1 - r) * hs0b
  rcases (hφ.maps hs0).2.eq_or_lt with h1 | h1
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h2 : φ (s0 + (1 - s0) * r) = 1 := le_antisymm (hφ.maps (hm r hr).1).2
      (h1.symm.le.trans (hφ.mono hs0 (hm r hr).1 (hm r hr).2))
    rw [← harg r, ← hrun _ (hm r hr).1, h2, h1]
    simp
  have hD : 0 < 1 - φ s0 := by linarith
  have hmulc : ContinuousOn (fun r => φ (s0 + (1 - s0) * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) fun r hr => (hm r hr).1
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun r => T.run (φ s0 + (1 - φ s0) * r))
    (φ := fun r => (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))
    (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    refine div_le_div_of_nonneg_right (sub_le_sub_right (hφ.mono (hm r hr).1 (hm r' hr').1 ?_) _) hD.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrr (by linarith [hs0.2]))
  · intro r hr
    refine ⟨div_nonneg (sub_nonneg.2 (hφ.mono hs0 (hm r hr).1 (hm r hr).2)) hD.le, (div_le_one hD).2 ?_⟩
    exact sub_le_sub_right (hφ.maps (hm r hr).1).2 _
  · intro v hv
    have hv' : φ s0 + (1 - φ s0) * v ∈ Icc (φ (s0 + (1 - s0) * 0)) (φ (s0 + (1 - s0) * 1)) := by
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, hφ.toClk.one]
      have h2 : (1 - φ s0) * v ≤ 1 - φ s0 := mul_le_of_le_one_right hD.le hv.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hD.le hv.1), by linarith⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show (φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0) = v
    rw [show φ (s0 + (1 - s0) * r) = φ s0 + (1 - φ s0) * v from e, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hD.ne']
  · show T.run (φ s0 + (1 - φ s0) * ((φ (s0 + (1 - s0) * r) - φ s0) / (1 - φ s0))) =
      c.run (b + (1 - b) * r)
    rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel, hrun _ (hm r hr).1, harg]

/-- **Named fact 6** (geometry): the second path after the access time at depth `n` determines it after the access time at
every smaller depth. -/
theorem deeper_tail (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x → ∀ k ≤ n,
        stubOuter (u - (k : ℝ)) y = stubOuter (u - (k : ℝ)) x := by
  refine ⟨{x | ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      accessTime (u - (k : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace ∧
      (orderedPrefix x.1 (u - (n : ℝ))).trace ⊆ (orderedPrefix x.1 (u - (k : ℝ))).trace},
    access_facts p P hp hP u hu n, ?_⟩
  intro x hx y hy h1 hst k hk
  have h2 : y.2.part (accessTime (u - (n : ℝ)) y) 1 = x.2.part (accessTime (u - (n : ℝ)) x) 1 :=
    congrArg Prod.snd hst
  have hV : interior (stubHull (orderedPrefix x.1 (u - (n : ℝ)))) ⊆
      interior (stubHull (orderedPrefix x.1 (u - (k : ℝ)))) :=
    interior_mono (compl_subset_compl.2 (connectedComponentIn_mono pole
      (compl_subset_compl.2 (hx k hk).2.2.2.2)))
  have han : accessTime (u - (n : ℝ)) y =
      sSup {t | t ∈ unitInterval ∧ y.2.run t ∈ interior (stubHull (orderedPrefix x.1 (u - (n : ℝ))))} := by
    rw [← h1]; rfl
  have hky : accessTime (u - (k : ℝ)) y =
      sSup {t | t ∈ unitInterval ∧ y.2.run t ∈ interior (stubHull (orderedPrefix x.1 (u - (k : ℝ))))} := by
    rw [← h1]; rfl
  have ty := tail_last y.2 _ _ hV _ han (hy n le_rfl).2.1
  have tx := tail_last x.2 _ _ hV (accessTime (u - (n : ℝ)) x) rfl (hx n le_rfl).2.1
  refine Prod.ext (show orderedPrefix y.1 _ = orderedPrefix x.1 _ by rw [h1]) ?_
  show y.2.part (accessTime (u - (k : ℝ)) y) 1 = x.2.part (accessTime (u - (k : ℝ)) x) 1
  rw [hky, ty, h2]
  exact tx.symm

/-- Up to the first hit of a closed set, the piece after `a` is the tail after `a` up to its first hit of the set. -/
theorem through_tail (c : Curve) (F : Set Sph) (hF : IsClosed F) (a : ℝ) (ha : 0 ≤ a) (h : a ≤ c.firstTime F) :
    c.part a (c.firstTime F) = (c.part a 1).through F := by
  set q := c.firstTime F with hq
  have hbdd (d : Curve) : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ d.run t ∈ F}) :=
    ⟨0, by
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]⟩
  have hq1 : q ≤ 1 := csInf_le (hbdd c) (mem_insert _ _)
  have hqm : q ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ F} := by
    have hcl : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ F}) := by
      rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (hF.preimage (IGBlueprint.Lib.N17_2Window.continuous_run c)))
    exact hcl.csInf_mem (insert_nonempty _ _) (hbdd c)
  set G : ℝ → Sph := fun s => c.run (a + (1 - a) * s) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  set T : Curve := c.part a 1 with hT
  have hTG : T = Curve.ofFun G := rfl
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, T.run (φ u) = G u := fun u hu => by rw [hTG]; exact hφ.run u hu
  set τ := T.firstTime F with hτ
  change Curve.ofFun (fun s => c.run (a + (q - a) * s)) = Curve.ofFun (fun s => T.run (0 + (τ - 0) * s))
  have hTc : Continuous T.run := IGBlueprint.Lib.N17_2Window.continuous_run T
  rcases (h.trans hq1).eq_or_lt with ha1 | ha1
  · have hqa : q = 1 := le_antisymm hq1 (ha1 ▸ h)
    have hconst : ∀ t ∈ Icc (0 : ℝ) 1, T.run t = c.run 1 := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu]
      simp [hG, ha1]
    have hτm : τ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (hbdd T) (mem_insert _ _)⟩
      rintro t (rfl | ⟨ht, -⟩)
      exacts [zero_le_one, ht.1]
    refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have hm : 0 + (τ - 0) * r ∈ Icc (0 : ℝ) 1 := by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hτm hr
    rw [hconst _ hm, hqa, ha1]
    simp
  have hd : 0 < 1 - a := by linarith
  set s0 := (q - a) / (1 - a) with hs0d
  have hs0 : s0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0q : (1 - a) * s0 = q - a := by rw [hs0d]; field_simp
  have hτφ : τ = φ s0 := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
    · rcases hqm with h1 | ⟨-, hF'⟩
      · have : s0 = 1 := by rw [hs0d, h1, div_self hd.ne']
        rw [this, hφ.toClk.one]
        exact csInf_le (hbdd T) (mem_insert _ _)
      · refine csInf_le (hbdd T) (mem_insert_of_mem _ ⟨hφ.maps hs0, ?_⟩)
        rw [hrun s0 hs0]
        show c.run (a + (1 - a) * s0) ∈ F
        rw [hs0q, add_sub_cancel]
        exact hF'
    · rintro t (rfl | ⟨ht, hF'⟩)
      · exact (hφ.maps hs0).2
      obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      rw [hrun u hu] at hF'
      have hm : a + (1 - a) * u ∈ unitInterval :=
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have h1 : q ≤ a + (1 - a) * u := csInf_le (hbdd c) (mem_insert_of_mem _ ⟨hm, hF'⟩)
      have h2 : s0 ≤ u := le_of_mul_le_mul_left (by rw [hs0q]; linarith) hd
      exact hφ.mono hs0 hu h2
  have hsm : ∀ r ∈ Icc (0 : ℝ) 1, s0 * r ∈ Icc (0 : ℝ) 1 := fun r hr => unitInterval.mul_mem hs0 hr
  have hsle : ∀ r ∈ Icc (0 : ℝ) 1, s0 * r ≤ s0 := fun r hr => mul_le_of_le_one_right hs0.1 hr.2
  have harg : ∀ r : ℝ, G (s0 * r) = c.run (a + (q - a) * r) := fun r => by
    show c.run (a + (1 - a) * (s0 * r)) = _
    rw [← mul_assoc, hs0q]
  have hτ0 : 0 ≤ τ := by rw [hτφ]; exact (hφ.maps hs0).1
  rcases hτ0.eq_or_lt with h0 | h0
  · refine IGBlueprint.Lib.N62_7Fin.ofFun_congr (hTc.comp (by fun_prop)).continuousOn fun r hr => ?_
    have h1 : φ (s0 * r) = 0 := by
      refine le_antisymm ?_ (hφ.maps (hsm r hr)).1
      have := hφ.mono (hsm r hr) hs0 (hsle r hr)
      rwa [← hτφ, ← h0] at this
    rw [← harg r, ← hrun _ (hsm r hr), h1, ← h0]
    simp
  have hmulc : ContinuousOn (fun r => φ (s0 * r)) (Icc 0 1) :=
    hφ.toClk.cont.comp (by fun_prop) hsm
  refine IGBlueprint.Lib.N62_7Fin.ofFun_reparam (g := fun s => T.run (0 + (τ - 0) * s))
    (φ := fun r => φ (s0 * r) / τ) (hTc.comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun r hr => ?_
  · intro r hr r' hr' hrr
    exact div_le_div_of_nonneg_right
      (hφ.mono (hsm r hr) (hsm r' hr') (mul_le_mul_of_nonneg_left hrr hs0.1)) h0.le
  · intro r hr
    refine ⟨div_nonneg (hφ.maps (hsm r hr)).1 h0.le, (div_le_one h0).2 ?_⟩
    rw [hτφ]
    exact hφ.mono (hsm r hr) hs0 (hsle r hr)
  · intro v hv
    have hv' : τ * v ∈ Icc (φ (s0 * 0)) (φ (s0 * 1)) := by
      rw [mul_zero, mul_one, hφ.toClk.zero, ← hτφ]
      exact ⟨mul_nonneg h0.le hv.1, mul_le_of_le_one_right h0.le hv.2⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hmulc hv'
    refine ⟨r, hr, ?_⟩
    show φ (s0 * r) / τ = v
    rw [show φ (s0 * r) = τ * v from e, mul_div_cancel_left₀ _ h0.ne']
  · show T.run (0 + (τ - 0) * (φ (s0 * r) / τ)) = c.run (a + (q - a) * r)
    rw [zero_add, sub_zero, mul_div_cancel₀ _ h0.ne', hrun _ (hsm r hr), harg]

theorem cross_carry (s : ℝ) (x y : DirectedPair) (o : OuterObservation) (I : AnnularCut) (B : DirectedPair)
    (h1 : y.1 = x.1) (ht : stubOuter s y = stubOuter s x) (hsub : stubHull (orderedPrefix x.1 s) ⊆ o.region)
    (houter : I.outer = o) (cx : x.2 ∈ properCurves) (cy : y.2 ∈ properCurves)
    (inx : ∀ t ∈ Icc (0 : ℝ) (accessTime s x), x.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (iny : ∀ t ∈ Icc (0 : ℝ) (accessTime s y), y.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (lx : accessTime s x < 1) (fy : y.2.firstTime {y.2.run (accessTime s y)} = accessTime s y)
    (mx : x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime s x) (h : crossProp I x B) :
    crossProp I y B := by
  have nn (z : DirectedPair) : 0 ≤ accessTime s z := Real.sSup_nonneg fun t ht => ht.1.1
  have le1 (z : DirectedPair) : accessTime s z ≤ 1 := Real.sSup_le (fun t ht => ht.1.2) zero_le_one
  have T : y.2.part (accessTime s y) 1 = x.2.part (accessTime s x) 1 := congrArg Prod.snd ht
  have ab : x.2.run (accessTime s x) = y.2.run (accessTime s y) := by
    have := congrArg Curve.start T
    rw [IGBlueprint.Lib.N31_6.start_part, IGBlueprint.Lib.N31_6.start_part] at this
    exact this.symm
  have hM : x.2.run (accessTime s x) = I.logPoint (I.force * Complex.I) := by
    by_cases h0 : I.logPoint (I.force * Complex.I) ∈ x.2.trace
    · rw [← mx]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec h0).2
    · exfalso
      have h2 : {t | t ∈ unitInterval ∧ x.2.run t ∈ ({I.logPoint (I.force * Complex.I)} : Set Sph)} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => h0 ⟨t, ht.1, ?_⟩
        exact ht.2
      have h3 : x.2.firstTime {I.logPoint (I.force * Complex.I)} = 1 := by
        unfold Curve.firstTime
        rw [h2]
        simp
      rw [h3] at mx
      exact lx.ne' mx
  have my : y.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime s y := by
    rw [← hM, ab]; exact fy
  have hopen : IsOpen o.region := by
    have hc (c : Curve) : IsClosed c.trace :=
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed
    exact ((hc _).union (hc _)).isOpen_compl.connectedComponentIn
  have far (z : DirectedPair)
      (inz : ∀ t ∈ Icc (0 : ℝ) (accessTime s z), z.2.run t ∈ stubHull (orderedPrefix x.1 s)) :
      accessTime s z ≤ z.2.firstTime (frontier o.region) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, hF⟩)
    · exact le1 z
    · by_contra hlt
      have hm := hsub (inz t ⟨ht.1, (not_le.1 hlt).le⟩)
      rw [hopen.frontier_eq] at hF
      exact hF.2 hm
  have piece : y.2.part (accessTime s y) (y.2.firstTime (frontier o.region))
      = x.2.part (accessTime s x) (x.2.firstTime (frontier o.region)) := by
    rw [through_tail y.2 _ isClosed_frontier _ (nn y) (far y iny),
      through_tail x.2 _ isClosed_frontier _ (nn x) (far x inx), T]
  have after (z : DirectedPair) (cz : z.2 ∈ properCurves)
      (hf : z.2.firstTime {z.2.run (accessTime s z)} = accessTime s z) :
      z.2.after (z.2.through {z.2.run (accessTime s z)}) = z.2.part (accessTime s z) 1 := by
    have hne : z.2.start ≠ z.2.finish := by
      rw [cz.1, cz.2.1]
      exact OnePoint.coe_ne_infty _
    unfold Curve.through
    rw [hf, IGBlueprint.Lib.StrongMarkov.after_part (IGBlueprint.Lib.N1_1.Lc_pos_of_ne hne) ⟨nn z, le1 z⟩]
  have fx : x.2.firstTime {x.2.run (accessTime s x)} = accessTime s x := by rw [hM]; exact mx
  obtain ⟨c1, c2, c3, c4, c5, c7, c8⟩ := h
  have c5' : B.2.map (I.logPoint ∘ value)
      = x.2.part (x.2.firstTime {I.logPoint (I.force * Complex.I)}) (x.2.firstTime (frontier I.outer.region)) := c5.1
  have hst : (B.2.map (I.logPoint ∘ value)).start = x.2.run (accessTime s x) := by
    rw [c5', IGBlueprint.Lib.N31_6.start_part, mx]
  refine ⟨c1, c2, c3, by rw [h1]; exact c4, ⟨?_, c5.2⟩, by rw [h1]; exact c7, c8.trans ?_⟩
  · show B.2.map (I.logPoint ∘ value)
      = y.2.part (y.2.firstTime {I.logPoint (I.force * Complex.I)}) (y.2.firstTime (frontier I.outer.region))
    rw [c5', mx, my, houter, piece]
  · show x.2.after (x.2.through {(B.2.map (I.logPoint ∘ value)).start})
      = y.2.after (y.2.through {(B.2.map (I.logPoint ∘ value)).start})
    rw [hst, after x cx fx]
    rw [ab, after y cy fy, T]

/-- The cuts, the crossings and the tips are carried over, from facts 4 to 7. -/
theorem cut_carries (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, y.1 = x.1 →
      stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x → ∀ k ≤ n,
        ((orderedPrefix x.1 (u - (k : ℝ))).finish ∈ x.2.trace ↔
          (orderedPrefix x.1 (u - (k : ℝ))).finish ∈ y.2.trace) ∧
        ∀ o : OuterObservation, stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → ∀ I : AnnularCut,
          (cutProp o x (u - (k : ℝ)) I ↔ cutProp o y (u - (k : ℝ)) I) ∧
          (cutProp o x (u - (k : ℝ)) I → ∀ B, crossProp I x B ↔ crossProp I y B) := by
  obtain ⟨G, hG, H⟩ := deeper_tail p P hp hP u hu n
  have hm : ∀ᵐ x ∂P, ∀ k : ℕ, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → cutProp o x (u - (k : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (k : ℝ)) x :=
    ae_all_iff.2 fun k => mark_access p P hp hP u hu k
  refine ⟨{x | x ∈ G ∧ x.2 ∈ properCurves ∧
    (∀ k : ℕ, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region → cutProp o x (u - (k : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (k : ℝ)) x) ∧
    ∀ k ≤ n,
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (k : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (k : ℝ)))) ∧
      accessTime (u - (k : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (k : ℝ)) x)} = accessTime (u - (k : ℝ)) x ∧
      (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace}, ?_, ?_⟩
  · filter_upwards [hG, hP.2.1, hm, access_facts p P hp hP u hu n] with x h1 h2 h3 h4
    exact ⟨h1, h2.2, h3, fun k hk => ⟨(h4 k hk).1, (h4 k hk).2.1, (h4 k hk).2.2.1, (h4 k hk).2.2.2.1⟩⟩
  rintro x ⟨gx, cx, mx, fx⟩ y ⟨gy, cy, my, fy⟩ h1 hst k hk
  have tails := H x gx y gy h1 hst k hk
  refine ⟨iff_of_false (fx k hk).2.2.2 (by rw [← h1]; exact (fy k hk).2.2.2), fun o hsub I => ?_⟩
  have hsub' : stubHull (orderedPrefix y.1 (u - (k : ℝ))) ⊆ o.region := by rw [h1]; exact hsub
  have fwd (hc : cutProp o x (u - (k : ℝ)) I) (B : DirectedPair) (hB : crossProp I x B) : crossProp I y B :=
    cross_carry (u - (k : ℝ)) x y o I B h1 tails hsub hc.1 cx cy (fx k hk).1 (by rw [← h1]; exact (fy k hk).1)
      (fx k hk).2.1 (fy k hk).2.2.1 (mx k o I hsub hc) hB
  have bwd (hc : cutProp o y (u - (k : ℝ)) I) (B : DirectedPair) (hB : crossProp I y B) : crossProp I x B :=
    cross_carry (u - (k : ℝ)) y x o I B h1.symm tails.symm hsub' hc.1 cy cx (fy k hk).1
      (by rw [h1]; exact (fx k hk).1) (fy k hk).2.1 (fx k hk).2.2.1 (my k o I hsub' hc) hB
  have xy (hc : cutProp o x (u - (k : ℝ)) I) : cutProp o y (u - (k : ℝ)) I := by
    have hc0 := hc
    obtain ⟨c1, c2, c3, c4, c5, c6, B, hB⟩ := hc
    exact ⟨c1, by rw [h1]; exact c2, c3, c4, c5, c6, B, fwd hc0 B hB⟩
  have yx (hc : cutProp o y (u - (k : ℝ)) I) : cutProp o x (u - (k : ℝ)) I := by
    have hc0 := hc
    obtain ⟨c1, c2, c3, c4, c5, c6, B, hB⟩ := hc
    exact ⟨c1, by rw [← h1]; exact c2, c3, c4, c5, c6, B, bwd hc0 B hB⟩
  exact ⟨⟨xy, yx⟩, fun hc B => ⟨fwd hc B, bwd (xy hc) B⟩⟩

end IGBlueprint.E3
