import IGBlueprint.Lib.N11_4TchInv
import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N11_4TrimRoot

/-! # Node 11.4, the measurable choice (3): the stopped chord and its confinement, for a partition which depends on a parameter -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tch

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- A chart `χ`, three gates `γ`, a second chart `ψ` and a dilation, which depend measurably on a parameter. -/
structure Fam (χ ψ : α → Sph → Sph) (γ : α → Fin 3 → ℂ → Sph) (E : α → ℝ) : Prop where
  mχ : Measurable fun p : α × Sph => χ p.1 p.2
  cχ : ∀ a, ContinuousOn (χ a) (closure half)
  iχ : ∀ a, InjOn (χ a) (closure half)
  mψ : Measurable fun p : α × Sph => ψ p.1 p.2
  cψ : ∀ a, ContinuousOn (ψ a) (closure half)
  mγ : ∀ i, Measurable fun p : α × ℂ => γ p.1 i p.2
  cγ : ∀ a i, ContinuousOn (γ a i) withRails
  mE : Measurable E

/-- The walls. -/
def wl (γ : Fin 3 → ℂ → Sph) : Set Sph := ⋃ i, γ i '' transverse

/-- The gates with their rails. -/
def ex (γ : Fin 3 → ℂ → Sph) : Set Sph := ⋃ i, γ i '' withRails

/-- The set at which the chord is stopped. -/
def sp (ψ : Sph → Sph) (E : ℝ) (v : Set Sph) : Set Sph := closure (closure half ∩ ψ ⁻¹' (dilation (Real.exp E) ⁻¹' v))

/-- The stopped chord. -/
def rd (χ ψ : Sph → Sph) (γ : Fin 3 → ℂ → Sph) (E : ℝ) (v : Set Sph) (c : Curve) : Curve :=
  ((c.through (wl γ)).map (InverseOn χ (closure half))).through (sp ψ E v)

/-- The chord stays off the gates until it is stopped. -/
def cf (χ ψ : Sph → Sph) (γ : Fin 3 → ℂ → Sph) (E : ℝ) (v : Set Sph) (c : Curve) : Prop :=
  ((rd χ ψ γ E v c).map χ).Prefix c ∧ Disjoint ((rd χ ψ γ E v c).map χ).trace (ex γ)

variable {χ ψ : α → Sph → Sph} {γ : α → Fin 3 → ℂ → Sph} {E : α → ℝ} {v : Set Sph} {c : α → Curve}

theorem Fam.comp (F : Fam χ ψ γ E) {f : β → α} (hf : Measurable f) :
    Fam (fun b => χ (f b)) (fun b => ψ (f b)) (fun b => γ (f b)) fun b => E (f b) where
  mχ := F.mχ.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  cχ _ := F.cχ _
  iχ _ := F.iχ _
  mψ := F.mψ.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  cψ _ := F.cψ _
  mγ i := (F.mγ i).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  cγ _ := F.cγ _
  mE := F.mE.comp hf

/-- The distance to a closed set, also if it is empty. -/
def dst (v : Set Sph) (p : Sph) : ℝ := by classical exact if v.Nonempty then Metric.infDist p v else 1

theorem dst_nonneg (v : Set Sph) (p : Sph) : 0 ≤ dst v p := by
  unfold dst
  split_ifs
  exacts [Metric.infDist_nonneg, zero_le_one]

theorem dst_cont (v : Set Sph) : Continuous (dst v) := by
  unfold dst
  split_ifs
  exacts [Metric.continuous_infDist_pt v, continuous_const]

theorem dst_zero {v : Set Sph} (hv : IsClosed v) {p : Sph} : dst v p = 0 ↔ p ∈ v := by
  unfold dst
  split_ifs with h
  · exact (hv.mem_iff_infDist_zero h).symm
  · exact ⟨fun h => absurd h one_ne_zero, fun hp => absurd ⟨p, hp⟩ h⟩

theorem Fam.meas_wall (F : Fam χ ψ γ E) (hc : Measurable c) : Measurable fun a => (c a).through (wl (γ a)) := by
  have : CompactSpace transverse := isCompact_iff_compactSpace.1 isCompact_transverse
  refine meas_through (K := Fin 3 × transverse) (g := fun a k => γ a k.1 k.2) (h := fun _ _ => 0)
    (fun k => (F.mγ k.1).comp (measurable_id.prodMk measurable_const)) (fun a => ?_) (fun _ _ => le_rfl) (fun _ => measurable_const)
    (fun _ => continuous_const) hc fun a => ?_
  · exact continuous_prod_of_discrete_left.2 fun i => (F.cγ a i).comp_continuous continuous_subtype_val fun k => k.2.1
  · ext p
    simp only [wl, mem_iUnion, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨i, w, hw, e⟩ => ⟨(i, ⟨w, hw⟩), e, trivial⟩, fun ⟨k, e, _⟩ => ⟨k.1, k.2, k.2.2, e⟩⟩

theorem Fam.meas_stop (F : Fam χ ψ γ E) (hv : IsClosed v) (hc : Measurable c) : Measurable fun a => (c a).through (sp (ψ a) (E a) v) := by
  refine meas_through (K := (closure half : Set Sph)) (g := fun _ k => k) (h := fun a k => dst v (dilation (Real.exp (E a)) (ψ a k)))
    (fun _ => measurable_const) (fun a => continuous_subtype_val) (fun _ _ => dst_nonneg _ _) (fun k => ?_) (fun a => ?_) hc fun a => ?_
  · have h1 : Measurable fun p : ℝ × Sph => dilation (Real.exp p.1) p.2 := continuous_dilation_exp.measurable
    exact (dst_cont v).measurable.comp (h1.comp (F.mE.prodMk (F.mψ.comp (measurable_id.prodMk measurable_const))))
  · exact (dst_cont v).comp ((N14_2.dilationHomeo (Real.exp_pos _)).continuous.comp
      ((F.cψ a).comp_continuous continuous_subtype_val fun k => k.2))
  · have h1 : IsClosed (dilation (Real.exp (E a)) ⁻¹' v) := hv.preimage (N14_2.dilationHomeo (Real.exp_pos _)).continuous
    unfold sp
    rw [((F.cψ a).preimage_isClosed_of_isClosed isClosed_closure h1).closure_eq]
    ext p
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨p, h2⟩, rfl, (dst_zero hv).2 h3⟩
    · rintro ⟨k, rfl, h3⟩
      exact ⟨k.2, (dst_zero hv).1 h3⟩

/-- **The stopped chord is measurable.** -/
theorem Fam.meas_rd (F : Fam χ ψ γ E) (hv : IsClosed v) (hc : Measurable c) : Measurable fun a => rd (χ a) (ψ a) (γ a) (E a) v (c a) :=
  F.meas_stop hv (meas_lift F.mχ F.cχ F.iχ (F.meas_wall hc))

/-- The rails, cut at `|re| ≤ 4 - 1/(n+1)`. -/
def rl (n : ℕ) : Set ℂ := {z | |z.re| ≤ 4 - 1 / ((n : ℝ) + 1)} ∩ {z | z.im ∈ Icc 0 1}

theorem rl_cpt (n : ℕ) : IsCompact (rl n) := by
  refine (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (s := Icc (-4 : ℝ) 4)).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter (isClosed_Icc.preimage Complex.continuous_im)) fun z hz => ?_
  have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h2 : |z.re| ≤ 4 - 1 / ((n : ℝ) + 1) := hz.1
  exact ⟨abs_le.1 (h2.trans (by linarith)), hz.2⟩

theorem rl_sub (n : ℕ) : rl n ⊆ withRails := fun z hz => by
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : |z.re| ≤ 4 - 1 / ((n : ℝ) + 1) := hz.1
  exact ⟨by linarith, hz.2⟩

theorem mem_rl {z : ℂ} (hz : z ∈ withRails) : ∃ n, z ∈ rl n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz.1)
  exact ⟨n, by show |z.re| ≤ _; linarith, hz.2⟩

/-- To be off the gates is a measurable event. -/
theorem Fam.meas_ex (F : Fam χ ψ γ E) (hc : Measurable c) : MeasurableSet {a | Disjoint (c a).trace (ex (γ a))} := by
  have h : ∀ n, MeasurableSet {a | ∃ (t : I) (k : Fin 3 × rl n), γ a k.1 k.2 = (c a).rep t ∧ (0 : ℝ) = 0} := fun n => by
    have : CompactSpace (rl n) := isCompact_iff_compactSpace.1 (rl_cpt n)
    exact meas_meet (L := I) (K := Fin 3 × rl n) (q := fun a t => (c a).rep t) (g := fun a k => γ a k.1 k.2) (h := fun _ _ => 0)
      (fun t => (ContinuousMap.measurable_eval t).comp (CurveRepMeasurable.measurable_rep.comp hc)) (fun a => (c a).rep.continuous)
      (fun k => (F.mγ k.1).comp (measurable_id.prodMk measurable_const))
      (fun a => continuous_prod_of_discrete_left.2 fun i => (F.cγ a i).comp_continuous continuous_subtype_val fun k => rl_sub n k.2)
      (fun _ _ => le_rfl) (fun _ => measurable_const) fun _ => continuous_const
  convert (MeasurableSet.iUnion h).compl using 1
  ext a
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
  constructor
  · rintro hd n t k ⟨e, -⟩
    exact disjoint_left.1 hd ⟨t, t.2, N17_2Chart.run_coe _ t⟩ (mem_iUnion.2 ⟨k.1, k.2, rl_sub n k.2.2, e⟩)
  · intro h1
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h2
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h2
    obtain ⟨n, hn⟩ := mem_rl hw
    exact h1 n ⟨t, ht⟩ (i, ⟨w, hn⟩) ⟨e.trans (N17_2Chart.run_coe (c a) ⟨t, ht⟩), trivial⟩

theorem meas_inHalf (hc : Measurable c) : MeasurableSet {a | (c a).trace ⊆ closure half} :=
  (N42_2.measurableSet_trace_closed isClosed_closure).preimage hc

/-- **That the stopped chord is a confined curve of the closed half plane is a measurable event.** -/
theorem Fam.meas_cf (F : Fam χ ψ γ E) (hv : IsClosed v) (hc : Measurable c) :
    MeasurableSet {a | (rd (χ a) (ψ a) (γ a) (E a) v (c a)).trace ⊆ closure half ∧ cf (χ a) (ψ a) (γ a) (E a) v (c a)} := by
  have hr := F.meas_rd hv hc
  set S : Set α := {a | (rd (χ a) (ψ a) (γ a) (E a) v (c a)).trace ⊆ closure half} with hS
  have hSm : MeasurableSet S := meas_inHalf hr
  have hj : Measurable fun a : S => (a : α) := measurable_subtype_coe
  have F' := F.comp hj
  have h1 : Measurable fun a : S => (rd (χ a) (ψ a) (γ a) (E a) v (c a)).map (χ a) :=
    meas_map F'.mχ F'.cχ (hr.comp hj) fun a => a.2
  have h2 : MeasurableSet {a : S | cf (χ a) (ψ a) (γ a) (E a) v (c a)} :=
    (N11_4Strokes.measurableSet_prefix.preimage (h1.prodMk (hc.comp hj))).inter (F'.meas_ex h1)
  convert hSm.subtype_image h2 using 1
  ext a
  exact ⟨fun h => ⟨⟨a, h.1⟩, h.2, rfl⟩, by rintro ⟨a, h, rfl⟩; exact ⟨a.2, h⟩⟩

/-! ## One fixed partition -/

/-- A chart of the closed half plane, made measurable outside of it. -/
def fix (χ : Sph → Sph) : Sph → Sph := by classical exact fun p => if p ∈ closure half then χ p else pole

/-- A gate, made measurable outside of its rails. -/
def fixG (g : ℂ → Sph) : ℂ → Sph := by classical exact fun w => if w ∈ withRails then g w else pole

theorem fix_eq {χ : Sph → Sph} : EqOn (fix χ) χ (closure half) := fun p hp => by
  unfold fix; exact ite_eq_left hp

theorem fixG_eq {g : ℂ → Sph} : EqOn (fixG g) g withRails := fun p hp => by
  unfold fixG; exact ite_eq_left hp

theorem fix_meas {χ : Sph → Sph} (h : ContinuousOn χ (closure half)) : Measurable (fix χ) := by
  classical
  exact h.measurable_piecewise continuousOn_const isClosed_closure.measurableSet

theorem rails_meas : MeasurableSet withRails :=
  (measurableSet_lt Complex.measurable_re.abs measurable_const).inter (measurableSet_Icc.preimage Complex.measurable_im)

theorem fixG_meas {g : ℂ → Sph} (h : ContinuousOn g withRails) : Measurable (fixG g) := by
  classical
  exact h.measurable_piecewise continuousOn_const rails_meas

theorem rd_congr {χ χ' ψ ψ' : Sph → Sph} {γ γ' : Fin 3 → ℂ → Sph} {E : ℝ} (h1 : EqOn χ χ' (closure half)) (h2 : EqOn ψ ψ' (closure half))
    (h3 : ∀ i, EqOn (γ i) (γ' i) withRails) : rd χ ψ γ E v = rd χ' ψ' γ' E v := by
  have e1 : wl γ = wl γ' := iUnion_congr fun i => ((h3 i).mono fun _ hw => hw.1).image_eq
  have e2 : InverseOn χ (closure half) = InverseOn χ' (closure half) := funext fun y => by
    unfold InverseOn
    congr 1
    funext x
    exact propext (and_congr_right fun hx => by rw [h1 hx])
  have e3 : sp ψ E v = sp ψ' E v := by
    unfold sp
    congr 1
    ext p
    refine and_congr_right fun hp => ?_
    show dilation _ (ψ p) ∈ v ↔ dilation _ (ψ' p) ∈ v
    rw [h2 hp]
  funext c
  unfold rd
  rw [e1, e2, e3]

theorem fam_fix {χ ψ : Sph → Sph} {γ : Fin 3 → ℂ → Sph} {E : ℝ} (cχ : ContinuousOn χ (closure half)) (iχ : InjOn χ (closure half))
    (cψ : ContinuousOn ψ (closure half)) (cγ : ∀ i, ContinuousOn (γ i) withRails) :
    Fam (α := Curve) (fun _ => fix χ) (fun _ => fix ψ) (fun _ i => fixG (γ i)) fun _ => E where
  mχ := (fix_meas cχ).comp measurable_snd
  cχ _ := cχ.congr fix_eq
  iχ _ := iχ.congr fix_eq.symm
  mψ := (fix_meas cψ).comp measurable_snd
  cψ _ := cψ.congr fix_eq
  mγ i := (fixG_meas (cγ i)).comp measurable_snd
  cγ _ i := (cγ i).congr fixG_eq
  mE := measurable_const

theorem meas_rd_one {χ ψ : Sph → Sph} {γ : Fin 3 → ℂ → Sph} {E : ℝ} (cχ : ContinuousOn χ (closure half)) (iχ : InjOn χ (closure half))
    (cψ : ContinuousOn ψ (closure half)) (cγ : ∀ i, ContinuousOn (γ i) withRails) (hv : IsClosed v) : Measurable (rd χ ψ γ E v) := by
  rw [← rd_congr (v := v) (E := E) fix_eq fix_eq fun i => fixG_eq (g := γ i)]
  exact (fam_fix cχ iχ cψ cγ).meas_rd hv measurable_id

/-- For one fixed partition the confined chords are a measurable set, also where the stopped chord is not a curve of the closed half plane. -/
theorem meas_cf_one {χ ψ : Sph → Sph} {γ : Fin 3 → ℂ → Sph} {E : ℝ} (cχ : ContinuousOn χ (closure half)) (iχ : InjOn χ (closure half))
    (cψ : ContinuousOn ψ (closure half)) (cγ : ∀ i, ContinuousOn (γ i) withRails) (hv : IsClosed v) :
    MeasurableSet {c | cf χ ψ γ E v c} := by
  have hr : Measurable (rd χ ψ γ E v) := meas_rd_one cχ iχ cψ cγ hv
  have one : ∀ y : Curve, MeasurableSet {c | rd χ ψ γ E v c = y ∧ (y.map χ).Prefix c ∧ Disjoint (y.map χ).trace (ex γ)} := fun y =>
    (measurableSet_midCurveEq hr measurable_const).inter
      ((N11_4Strokes.measurableSet_prefix.preimage (measurable_const.prodMk measurable_id)).inter (.const _))
  have two : {c | (rd χ ψ γ E v c).trace ⊆ closure half ∧ cf χ ψ γ E v c} =
      {c | (rd (fix χ) (fix ψ) (fun i => fixG (γ i)) E v c).trace ⊆ closure half ∧ cf (fix χ) (fix ψ) (fun i => fixG (γ i)) E v c} := by
    have e1 : rd (fix χ) (fix ψ) (fun i => fixG (γ i)) E v = rd χ ψ γ E v := rd_congr fix_eq fix_eq fun i => fixG_eq
    have e2 : ex (fun i => fixG (γ i)) = ex γ := iUnion_congr fun i => fixG_eq.image_eq
    ext c
    simp only [mem_ofPred_eq, cf, e1, e2]
    refine and_congr_right fun h => ?_
    rw [N17_2Chart.map_congr h (fix_eq (χ := χ))]
  have h2 := (fam_fix (E := E) cχ iχ cψ cγ).meas_cf hv measurable_id
  convert (two ▸ h2 : MeasurableSet {c | (rd χ ψ γ E v c).trace ⊆ closure half ∧ cf χ ψ γ E v c}).union
    ((one (bad.through (sp ψ E v))).union (one ((Curve.const off).through (sp ψ E v)))) using 1
  ext c
  constructor
  · intro h
    rcases lift_cases iχ (c.through (wl γ)) with h1 | h1 | h1
    · exact Or.inl ⟨(N2_3.trace_prefix ⟨_, N4_1.firstTime_mem _ _, rfl⟩).trans h1, h⟩
    · have e : rd χ ψ γ E v c = bad.through (sp ψ E v) := congrArg (fun d : Curve => d.through (sp ψ E v)) h1
      exact Or.inr (Or.inl ⟨e, e ▸ h.1, e ▸ h.2⟩)
    · have e : rd χ ψ γ E v c = (Curve.const off).through (sp ψ E v) := congrArg (fun d : Curve => d.through (sp ψ E v)) h1
      exact Or.inr (Or.inr ⟨e, e ▸ h.1, e ▸ h.2⟩)
  · rintro (h | ⟨e, h⟩ | ⟨e, h⟩)
    · exact h.2
    · show _ ∧ _
      rw [e]; exact h
    · show _ ∧ _
      rw [e]; exact h

end IGBlueprint.Lib.N11_4Tch
