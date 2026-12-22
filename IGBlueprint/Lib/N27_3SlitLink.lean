import IGBlueprint.Lib.N27_3SlitDefs
import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3_SlitRead
import IGBlueprint.Lib.N27_3_SlitCut
import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3_SlitCharts
import IGBlueprint.Lib.N27_3Calibrated
import IGBlueprint.Lib.N27_3_OwnTests
import IGBlueprint.Lib.N27_3_FirstRule

/-! Node 27.3, the link of the slit chart root: the continuation rule from the transition to the
listed coordinates and the transfer of the field reader. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- Assembly of the reading from the four pieces and clause one of `OwnTests`. -/
theorem slitChartNear {k : ℝ} (hk : flowing k) (ho : OwnTests k)
    (hstep : SlitTransition k) (hcopy : SlitTransfer k) : SlitChartNear k := by
  obtain ⟨Φ, hΦ, hΦm⟩ := slitCharts
  obtain ⟨α, hα, hflank⟩ := calibrated hk Φ hΦ
  obtain ⟨L, htr⟩ := hstep
  refine ⟨fun c D => ⟨Word.bare, Φ c D.1, α c D⟩, fun c a r u τ σ hc => ?_,
    fun d P z θ h γ hF N hN c hcl => ?_⟩
  · obtain ⟨α0, h0⟩ := hΦ c a r u τ σ hc
    exact ⟨h0.holo, h0.bij, h0.cont, h0.zero, h0.fin, h0.tipOnly, hα c a r u τ σ hc⟩
  choose G hG huniv hrat using fun m => ho (N m) (hN m)
  refine ⟨fun m D x => G m (coordField (N m).middle.inside (localCoord (Φ c D.1)) (α c D)
    (chi k) x), ?_⟩
  have hread := fun m => hcopy L Φ hΦm d P z θ h γ hF (N m) (hN m) (G m) (hG m)
    (huniv m) c hcl
  filter_upwards [hflank d P z θ h γ hF c hcl, htr d P z θ h γ hF c hcl,
    ae_all_iff.2 hread] with x hfl ht hr
  intro i r u τ σ a hc
  obtain ⟨n, hn, hf⟩ := hfl i r u τ σ hc
  obtain ⟨α0, h0⟩ := hΦ c a r u τ σ hc
  have hchart : SlitChartOf c ⟨Word.bare, Φ c (a.piece u τ), α c (datum k a u τ)⟩ a u τ :=
    ⟨h0.holo, h0.bij, h0.cont, h0.zero, h0.fin, h0.tipOnly, hα c a r u τ σ hc⟩
  obtain ⟨n', hn', _, ρ, hρ, hreach⟩ := ht i r u τ σ n _ _ hc hn hchart hf
  exact ⟨ρ, hρ, fun m hm => hr m i r u τ σ n' _ hc hn' (hreach (N m) (hN m) hm)⟩

/-- `segRead` with nests near the tip only. -/
theorem segRead_near (k : ℝ) :
    ∃ N : ℕ → Nest, (∀ n, (N n).valid) ∧
      ∀ (U : Set ℂ) (a b : Passage) (c : SlitCode) (r r' : ℚ) (u τ σ u' τ' σ' : ℝ)
        (A : Launch) (ρ : ℝ), 0 < ρ → Arc U a → Arc U b → Cut a c r u τ σ → Cut b c r' u' τ' σ' →
        datum k a u τ = datum k b u' τ' →
        SlitChartOf c A a u τ → SlitChartOf c A b u' τ' →
        (∀ n, (N n).outer.flat ⊆ Ioo (-ρ) ρ → Adapted (N n) A a u τ → Adapted (N n) A b u' τ' →
          slitSegment A (N n) (a.piece τ σ) = slitSegment A (N n) (b.piece τ' σ')) →
        a.piece τ σ = b.piece τ' σ' := by
  refine ⟨fun n => arcNest n.unpair.1 n.unpair.2, fun n => arcNest_valid _ _, ?_⟩
  intro U a b c r r' u τ σ u' τ' σ' A ρ hρ _ _ ha hb _ hAa hAb hseg
  obtain ⟨ρa, hρa, hada⟩ := adapted_small ha hAa
  obtain ⟨ρb, hρb, hadb⟩ := adapted_small hb hAb
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min (lt_min hρa hρb) hρ)
  set ρ3 : ℝ := 1 / ((i : ℝ) + 1) with hρ3
  have had : ∀ x : ℝ, |x| ≤ ρ3 → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ) :=
    fun x hx => hada x (hx.trans (hi.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hbd : ∀ x : ℝ, |x| ≤ ρ3 → A.embed (realPt x) ∈ pt '' (b.pos '' Ioc u' τ') :=
    fun x hx => hadb x (hx.trans (hi.le.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ10 : 0 < ρ3 / 3 := by positivity
  have hρ13 : ρ3 / 3 ≤ ρ3 := by
    have : (0 : ℝ) ≤ ρ3 := by positivity
    linarith
  have hexa : ∀ m : ℕ, ∃ T, Exit A a τ σ (ρ3 / 3) m T := fun m =>
    exists_exit ha hAa hρ10 (fun x hx => had x (hx.trans hρ13)) m
  have hexb : ∀ m : ℕ, ∃ T, Exit A b τ' σ' (ρ3 / 3) m T := fun m =>
    exists_exit hb hAb hρ10 (fun x hx => hbd x (hx.trans hρ13)) m
  choose Ta hTa using hexa
  choose Tb hTb using hexb
  have hac : ContinuousOn a.pos (Icc τ σ) := ha.cont.mono (Icc_subset_Icc_left ha.uτ.le)
  have hbc : ContinuousOn b.pos (Icc τ' σ') := hb.cont.mono (Icc_subset_Icc_left hb.uτ.le)
  have hsub : ∀ {x y : ℝ}, x < y → Icc τ x ⊆ Icc τ y := fun h => Icc_subset_Icc_right h.le
  set pa := arcRaw a τ σ ha.τσ.le hac with hpa
  set pb := arcRaw b τ' σ' hb.τσ.le hbc with hpb
  set qa : ℕ → RawCurve := fun m => arcRaw a τ (Ta m) (hTa m).lt.le
    (hac.mono (Icc_subset_Icc_right (hTa m).ltσ.le)) with hqa
  set qb : ℕ → RawCurve := fun m => arcRaw b τ' (Tb m) (hTb m).lt.le
    (hbc.mono (Icc_subset_Icc_right (hTb m).ltσ.le)) with hqb
  have hmid : ∀ m, matchCost (qa m) (qb m) = 0 := by
    intro m
    have h := hseg (Nat.pair i m)
    simp only [Nat.unpair_pair] at h
    have hflat : (arcNest i m).outer.flat ⊆ Ioo (-ρ) ρ := by
      have hlt : ρ3 < ρ := hi.trans_le (min_le_right _ _)
      intro x hx
      have hx' : x ∈ Icc (-ρ3) ρ3 := hx
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have h' := h hflat (fun x hx => had x (abs_le.2 hx)) (fun x hx => hbd x (abs_le.2 hx))
    rw [slitSegment_eq ha hAa had (hTa m), slitSegment_eq hb hAb hbd (hTb m)] at h'
    have h0 := matchCost_eq_zero_of_ofRaw_eq h'
    have h1 := N17_2Chart.matchCost_comp_eq_zero isClosed_closure.isCompact hAa.cont
      (p := readRaw ha hAa (Ta m) (hTa m).lt.le (hTa m).ltσ)
      (q := readRaw hb hAb (Tb m) (hTb m).lt.le (hTb m).ltσ)
      (fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).1)
      (fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).1) h0
    have ea : N17_2Chart.comp A.embed (readRaw ha hAa (Ta m) (hTa m).lt.le (hTa m).ltσ) hAa.cont
        (fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
          lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).1) = qa m :=
      ContinuousMap.ext fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).2
    have eb : N17_2Chart.comp A.embed (readRaw hb hAb (Tb m) (hTb m).lt.le (hTb m).ltσ) hAa.cont
        (fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
          lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).1) = qb m :=
      ContinuousMap.ext fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).2
    rw [ea, eb] at h1
    exact h1
  have hzero : matchCost pa pb = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg' _ _)
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δa, hδa, hsa⟩ := short_cost ha.τσ hac hε3
    obtain ⟨δb, hδb, hsb⟩ := short_cost hb.τσ hbc hε3
    obtain ⟨m, hma, hmb⟩ := ((exit_late ha hAa hρ10 hδa).and (exit_late hb hAb hρ10 hδb)).exists
    have h1 : matchCost pa (qa m) ≤ ε / 3 :=
      hsa (Ta m) (hTa m).lt.le (hTa m).ltσ.le (hma _ (hTa m))
    have h2 : matchCost pb (qb m) ≤ ε / 3 :=
      hsb (Tb m) (hTb m).lt.le (hTb m).ltσ.le (hmb _ (hTb m))
    have h3 := matchCost_triangle pa (qa m) pb
    have h4 := matchCost_triangle (qa m) (qb m) pb
    rw [hmid] at h4
    rw [matchCost_comm pb] at h2
    linarith
  have ea : a.piece τ σ = Curve.ofRaw pa := N17_2Chart.ofFun_eq fun _ => rfl
  have eb : b.piece τ' σ' = Curve.ofRaw pb := N17_2Chart.ofFun_eq fun _ => rfl
  rw [ea, eb]
  exact Quot.sound hzero

/-- The reading near the tip is enough for equal continuations. -/
theorem sameCont_of_near {k : ℝ} (hread : SlitChartNear k) : SameCont k := by
  obtain ⟨Φ, hΦ, h⟩ := hread
  obtain ⟨N, hN, hseg⟩ := segRead_near k
  intro Ω _ d P z θ h' γ hF
  have hG : ∀ c : SlitCode, ∃ G : ℕ → Datum → Fld d.U → Curve,
      c.clear (points d.U) z → ∀ᵐ x ∂P, ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ),
        let a := Passage.ray d.U (z i) (γ x i) k (θ i)
        Cut a c r u τ σ → ∃ ρ > 0, ∀ m, (N m).outer.flat ⊆ Ioo (-ρ) ρ →
          G m (datum k a u τ) (h' x) =
            slitSegment (Φ c (datum k a u τ)) (N m) (a.piece τ σ) := by
    intro c
    by_cases hcl : c.clear (points d.U) z
    · obtain ⟨G, hG⟩ := h d P z θ h' γ hF N hN c hcl
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ _ _ => Curve.ofFun (fun _ => pt 0), fun h' => absurd h' hcl⟩
  choose G hG using hG
  have hall : ∀ᵐ x ∂P, ∀ c : SlitCode, c.clear (points d.U) z →
      ∀ (i : Fin 2) (r : ℚ) (u τ σ : ℝ),
        let a := Passage.ray d.U (z i) (γ x i) k (θ i)
        Cut a c r u τ σ → ∃ ρ > 0, ∀ m, (N m).outer.flat ⊆ Ioo (-ρ) ρ →
          G c m (datum k a u τ) (h' x) =
            slitSegment (Φ c (datum k a u τ)) (N m) (a.piece τ σ) := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hcl : c.clear (points d.U) z
    · filter_upwards [hG c hcl] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h' => absurd h' hcl
  filter_upwards [hall, ae_pair_arc hF] with x hx harc
  intro a c hcl r r' u τ σ u' τ' σ' h0 h1 he
  have hA0 := hΦ c (a 0) r u τ σ h0
  have hA1 := hΦ c (a 1) r' u' τ' σ' h1
  rw [← he] at hA1
  obtain ⟨ρ0, hρ0, e0⟩ := hx c hcl 0 r u τ σ h0
  obtain ⟨ρ1, hρ1, e1⟩ := hx c hcl 1 r' u' τ' σ' h1
  refine hseg (points d.U) (a 0) (a 1) c r r' u τ σ u' τ' σ' (Φ c (datum k (a 0) u τ))
    (min ρ0 ρ1) (lt_min hρ0 hρ1) (harc 0) (harc 1) h0 h1 he hA0 hA1 fun n hflat _ _ => ?_
  have hsub : ∀ {ρ : ℝ}, min ρ0 ρ1 ≤ ρ → (N n).outer.flat ⊆ Ioo (-ρ) ρ :=
    fun h => hflat.trans (Ioo_subset_Ioo (neg_le_neg h) h)
  have e0' := e0 n (hsub (min_le_left _ _))
  have e1' := e1 n (hsub (min_le_right _ _))
  change G c n (datum k (a 0) u τ) (h' x) = _ at e0'
  change G c n (datum k (a 1) u' τ') (h' x) = _ at e1'
  rw [← he] at e1'
  exact e0'.symm.trans e1'

theorem ray_ne_seed (U : Window) (z : ℂ) (γ : Ray) (k θ x : ℝ) :
    (Passage.ray U z γ k θ).pos x ≠ z := by
  intro h
  have : Complex.exp ((Passage.logLine (around U z) γ (.flow k 0 0) θ 0).pos x) + z = z := h
  exact Complex.exp_ne_zero _ (add_eq_right.1 this)

/-- The continuation rule, from the two remaining pieces of the slit chart root. -/
theorem slit_of {k : ℝ} (hk : flowing k) (hstep : SlitTransition k) (hcopy : SlitTransfer k) :
    ContinueAt k := by
  intro Ω _ d P z θ h γ hF
  filter_upwards [sameCont_of_near (slitChartNear hk (ownTests hk) hstep hcopy) d P z θ h γ hF, ae_pair_arc hF] with x hx harc
  intro a s t hf hm
  have hz : ∀ i, (a 0).pos s ≠ z i := by
    intro i
    fin_cases i
    · exact ray_ne_seed d.U (z 0) (γ x 0) k (θ 0) s
    · have he : (a 0).pos s = (a 1).pos t := hf.2.2
      intro h'
      exact ray_ne_seed d.U (z 1) (γ x 1) k (θ 1) t (he.symm.trans h')
  obtain ⟨c, r, r', u, τ, σ, u', τ', σ', hcl, h0, h1, hd, hs, hs', ht, ht'⟩ :=
    slitCut d.U.isOpen (harc 0) (harc 1) hf hm hz
  -- `Lib` `slitMatch` needs no `hd`: it is the released statement with one hypothesis less.
  exact slitMatch (harc 0) (harc 1) hf hm h0 h1 hs hs' ht ht'
    (hx c hcl r r' u τ σ u' τ' σ' h0 h1 hd)

end IGBlueprint.Lib.N27_3
