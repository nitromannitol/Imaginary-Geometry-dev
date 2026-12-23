import IGBlueprint.Lib.N30_4FinOwMb

/-!
# Node 30.4, `OwnMean`, in the plane

`plane_stop`: an own stop, cut off at the exit of the stage `k`, is a record stop of the plane ray without its integer.
`plane_mean`: the mean is the individual mean of the ray, as in `smp_mean`, at every record stop before the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_2Fin LQGMetric
open IGBlueprint.Lib.N30_2FinB2 IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint.Lib.N21_3Fin (r_pos)
open IGBlueprint.Lib.N25_1Fin (Full align_idx exists_turn_rep)
open IGBlueprint.Lib.N27_3K8 (pres)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {z : ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
  {e : Ω → PlaneRay} {I : Ω → ℤ} {T : Ω → ℝ}

/-- The law of the plane ray of a sample. -/
theorem smp_ray (S : Smp P p z c h γ e I) : AEMeasurable e P ∧ P.map e = (entrance p).map Prod.fst := by
  refine ⟨measurable_fst.comp_aemeasurable S.law.1, ?_⟩
  have h1 := congrArg (fun Q => Q.map Prod.fst) S.law.2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable S.law.1] at h1
  exact h1

/-- The exit time of a stage. -/
theorem end_eq (S : Smp P p z c h γ e I) (k : ℕ) : ∀ᵐ x ∂P, Ray.endTime ⊤ (γ x) k = lv k (e x) :=
  S.time_eq (N29_1.exhauster_top.1 k).1 subset_rfl none

/-- **An own stop is a record stop of the plane ray**, after the cut at the exit. -/
theorem plane_stop (S : Smp P p z c h γ e I)
    (hT : ∀ t, Known P (observed fun x => Ray.history ⊤ (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    ∃ f : PlaneRay → ℝ, Measurable f ∧ (∀ᵐ x ∂P, min (T x) (Ray.endTime ⊤ (γ x) k) = f (e x)) ∧
      (∀ᵐ x ∂P, f (e x) ≤ lv k (e x)) ∧ RecordStop ((entrance p).map Prod.fst) PlaneRay.past f := by
  have hp := S.good
  obtain ⟨hae, hle⟩ := smp_ray S
  have hle' : P.map e = p.rayLaw := hle.trans (N24_5.Closed.map_fst_entrance hp)
  have hE := end_eq S k
  choose D hD hDe using fun t => N21_2FinK.known_iff.1 (hT t)
  choose g hg hgE using hist_read hp
  choose C hC hCe using fun t => N21_2FinK.known_iff.1 ((Smp.stop_lv hp k).2 t)
  obtain ⟨f, hf, hfe, hfk⟩ := stop_factor (P := P) hae (past := fun t (a : PlaneRay) => a.past t) measurable_past
    (S := fun x => min (T x) (Ray.endTime ⊤ (γ x) k)) fun t => by
      refine N21_2FinK.known_iff.2 ⟨g t ⁻¹' D t ∪ C t, (hg t (hD t)).union (hC t), ?_⟩
      have h1 := hgE t
      rw [← hle'] at h1
      have h2 := hCe t
      rw [← hle] at h2
      filter_upwards [hDe t, ae_of_ae_map hae h1, ae_of_ae_map hae h2, hE, S.full, S.seq] with x x1 x2 x3 x4 x5 x6
      have h3 : Ray.history ⊤ (γ x) t = Hh t (e x) := by
        funext m
        rw [x6, hist_seq x5]; rfl
      show min _ _ ≤ t ↔ _
      rw [min_le_iff, x4, mem_union, mem_preimage, x2, ← h3]
      exact or_congr x1 x3
  refine ⟨f, hf, hfe, ?_, hf.aemeasurable, fun t => hle ▸ hfk t⟩
  filter_upwards [hfe, hE] with x h1 h2
  rw [← h1, ← h2]; exact min_le_right _ _

/-- **`OwnMean` for one ray of the plane.** -/
theorem plane_mean (S : Smp P p z c h γ e I)
    (hT : ∀ t, Known P (observed fun x => Ray.history ⊤ (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    MeanAt P p ⊤ z c h (fun x => γ x k) fun x => min (T x) (Ray.endTime ⊤ (γ x) k) := by
  obtain ⟨f, hf, hfe, hflv, hτ⟩ := plane_stop S hT k
  have hp := S.good
  have hprob := S.prob
  have hJ := pres hp
  have := hJ.1
  have hr := r_pos hp
  obtain ⟨hae, hle⟩ := smp_ray S
  have hW := (N29_1.exhauster_top.1 k).1
  obtain ⟨B, hB⟩ := stp_bdd hW none
  have hB' : ∀ᵐ y ∂entrance p, f y.1 ≤ max B 0 := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun a => a ∈ {a | f a ≤ max B 0}) ?_
    rw [← hle]
    refine (ae_map_iff hae (hf measurableSet_Iic)).2 ?_
    filter_upwards [hflv, S.full] with x h1 h2
    exact h1.trans ((hB _ h2).trans (le_max_left _ _))
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData hJ hτ
  obtain ⟨M', h'⟩ := relift hp hJ h₁ 0 hB' 0
  obtain ⟨M₀, n₀, h₀⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) 0)
  obtain ⟨M₂, n₂, h₂⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) (max B 0))
  have hidx : ∀ᵐ y ∂entrance p, ∀ i m : ℤ, (y.1.addIndex i).aligned p (shift y.2.rep (m * p.r)) →
      m + ni p M' y = i + turn (y.1.U (min 0 (f y.1))) := by
    filter_upwards [align_idx hp hJ h₀, idx_const hp hJ h₀ h₂ (ae_of_all _ fun _ => le_max_right _ _),
      idx_const hp hJ h' h₂ hB'] with y y1 y2 y3 i m him
    have h1 := y1 i m him
    have h2 : idx M' (fun x => 0 - turn (x.1.U (min 0 (f x.1)))) y =
        ni p M' y + (0 - turn (y.1.U (min 0 (f y.1)))) := rfl
    rw [y2, ← y3, h2] at h1
    omega
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hne : Nonempty PlaneField := ⟨0⟩
  let Φ : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ z c (h x)))
  have hΦ : AEMeasurable Φ P := S.law.1
  have hR : AEMeasurable (fun x => tb z 0 (rsd p M' (Φ x))) P := by
    have h1 := aem_rsd hp h'
    rw [← S.law.2] at h1
    exact (measurable_tb z 0).comp_aemeasurable (h1.comp_aemeasurable hΦ)
  choose m hm using fun x => exists_turn_rep hr (moveField ⊤ z c (h x))
  have hMx : ∀ x, h x - tb z 0 (rsd p M' (Φ x)) =
      tb z (c - ((m x + ni p M' (Φ x) : ℤ) : ℝ) * p.r) (M' (Φ x)) := fun x => by
    refine N25_2.fld_ext fun φ => ?_
    have h1 := congrArg (fun g : PlaneField => g (sh z φ)) (hm x)
    beta_reduce at h1
    rw [N25_2Pin.shift_apply, seen_apply, mass_sh] at h1
    show h x φ - tb z 0 _ φ = _
    rw [tb_apply, tb_apply, rsd_apply, mass_sh]
    have h2 : h x φ = (Φ x).2.rep (sh z φ) + m x * p.r * mass φ - c * mass φ := by
      rw [← h1]; ring
    rw [h2]
    push_cast
    ring
  set M : Ω → PlaneField := fun x => h x - tb z 0 (rsd p M' (Φ x)) with hMd
  -- the ray of the stage and the plane ray
  have hsame : ∀ᵐ x ∂P, SamePast ((e x).addIndex (I x)) (γ x k) (f (e x)) ∧
      (γ x k).absolute (f (e x)) = ((e x).absolute (f (e x))).addIndex (I x) ∧ γ x k ∈ Good := by
    filter_upwards [S.seq, hflv, S.full] with x x1 x2 x3
    have hgk : γ x k = ((e x).addIndex (I x)).absolute (lv k (e x)) := by rw [x1]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hgk]; exact (SamePast.absolute _ (lv k (e x))).mono x2
    · rw [hgk, absolute_absolute _ x2]; rfl
    · rw [hgk]; exact good_absolute (N26_1Fin.good_addIndex x3.st.1 _) _
  have hgeo : ∀ᵐ x ∂P, (e x).geometricTo (f (e x)) := S.full.mono fun x hx => (hx.can.2 _).1
  have hA : ∀ᵐ x ∂P, points (offPast ⊤ z (γ x k) (min (T x) (Ray.endTime ⊤ (γ x) k))) =
      ((· + z) '' (e x).trace (f (e x)))ᶜ := by
    filter_upwards [hsame, hfe, hgeo] with x a b d
    rw [b, points_off (a.1.geometricTo (N26_1Fin.geometricTo_addIndex _ _ d)), ← a.1.trace le_rfl, compl_eq_univ_sdiff]
    rfl
  -- the observation
  have hG' : ∀ᵐ a ∂(entrance p).map Prod.fst, a ∈ Good := ae_good_fst hJ
  have hprob' : IsProbabilityMeasure ((entrance p).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨g, hg, hgE⟩ := read_lift hG' hτ.1 0 0
  rw [← hle] at hgE
  have hF : AEMeasurable (fun x => hist (p := p) f (Φ x)) P := by
    have h1 := aem_hist hp hJ hτ
    rw [← S.law.2] at h1
    exact h1.comp_aemeasurable hΦ
  refine meanAt_of (F₀ := fun x => hist (p := p) f (Φ x)) (rd₀ := fun y => (y.1, g (y.1, y.2.1))) (M := M) hF
    (measurable_fst.prodMk (hg.comp (measurable_fst.prodMk measurable_snd.fst))) (measurable_dfld.comp_aemeasurable (S.mh.prodMk hR))
    ?_ ?_ ?_ ?_
  · filter_upwards [ae_of_ae_map hae hgE, hsame, hfe] with x x1 x2 x3
    refine ⟨0 - turn ((e x).U (min 0 (f (e x)))) - I x, ?_⟩
    rw [x3, x2.2.1]
    refine Prod.ext rfl ?_
    show g (f (e x), (e x).past (f (e x))) = _
    rw [← x1, N25_1Fin.addIndex_addIndex]
    show ((e x).absolute (f (e x))).addIndex _ = _
    congr 1
    ring
  · filter_upwards [hsame, hfe, hgeo, hA] with x a b d a'
    have hK := N24_3Fin.hull_trace d le_rfl
    have hKc : IsClosed ((· + z) '' (e x).trace (f (e x))) := (Homeomorph.addRight z).isClosedMap _ hK.comp.isClosed
    have hKn : IsConnected ((· + z) '' (e x).trace (f (e x))) := hK.conn.image _ (continuous_id.add continuous_const).continuousOn
    obtain ⟨v, hv, hv0⟩ := hK.nontriv.exists_ne 0
    refine ⟨N25_1Fin.adm_of_anch ((N25_1Fin.anch_compl_at hKc hKn (w := z) ⟨0, hK.zero, zero_add z⟩
      ⟨v + z, ⟨v, hv, rfl⟩, fun h => hv0 (by simpa using h)⟩).mono fun w hw => ?_), ?_,
      by rw [b]; exact a.1.geometricTo (N26_1Fin.geometricTo_addIndex _ _ d), a.2.2⟩
    · have : w ∈ points (offPast ⊤ z (γ x k) (min (T x) (Ray.endTime ⊤ (γ x) k))) := hw
      rw [a'] at this; exact this
    · rw [a']
      have hKb : IsCompact ((· + z) '' (e x).trace (f (e x))) := hK.comp.image (continuous_id.add continuous_const)
      exact Set.nonempty_compl.2 hKb.ne_univ
  · have h1 := green_seed hp hJ h' hΦ S.law.2 z
    have h2 : (fun x => h x - M x) = fun x => tb z 0 (rsd p M' (Φ x)) := funext fun x => sub_sub_cancel _ _
    rw [h2]
    exact N26_1Fin.greenGiven_congr h1 (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)
  · filter_upwards [S.full, hsame, hfe, S.pull h'.rep, S.pull hidx, S.ali, hA] with x x1 x2 x3 x4 x5 x6 x7
    rw [hm x] at x6
    have h1 := x5 (I x) (m x) x6
    rw [x7, x3]
    have hMx' : M x = tb z (c - ((m x + ni p M' (Φ x) : ℤ) : ℝ) * p.r) (M' (Φ x)) := hMx x
    set T' := f (e x)
    have hcl : IsClosed ((e x).trace T') := (N21_3.isCompact_trace_of_admissible (full_adm x1) T').isClosed
    have h0 : Tendsto ((e x).addIndex (I x)).η atBot (𝓝 0) :=
      show Tendsto (e x).η atBot (𝓝 0) from Starts.tendsto x1.st
    have hco : ContinuousOn ((e x).addIndex (I x)).η (Iic T') := x1.st.1.2.1.continuousOn
    have hbk := N26_1Fin.hasBanks_addIndex (e x) (I x) p hp.1 x4.1 hcl.isOpen_compl
    refine ⟨?_, x2.1.hasBanks h0 hco le_rfl p hbk, fun F R hR hd hi hT' hb y hy => ?_⟩
    · rw [hMx']
      exact harm_tb z _ ⟨_, fun w hw => (x4.1.1 w hw).add (InnerProductSpace.harmonicAt_const _), x4.2⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with v hv
      have hw := hT' hv
      set w := F v
      have hwK : w - z ∈ (e x).outside T' := fun hK => hw ⟨w - z, hK, sub_add_cancel w z⟩
      have hw0 : w - z ≠ 0 := ne_zero_of_outside hwK
      symm
      rw [hMx', hvalue_tb hcl z _ (u := fun v => (e x).mean p T' v + ((0 - turn ((e x).U (min 0 T')) : ℤ) : ℝ) * p.r) (fun w hw => (x4.1.1 w hw).add (InnerProductSpace.harmonicAt_const _)) x4.2 hw,
        ← x2.1.mean h0 le_rfl p hw0, N26_1Fin.mean_addIndex (e x) (I x) p hp.1 x4.1 hwK, h1]
      push_cast
      ring

end IGBlueprint.Lib.N30_4FinOwM
