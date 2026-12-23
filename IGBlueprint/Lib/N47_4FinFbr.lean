import IGBlueprint.Lib.N47_4FinCnd

/-!
# Node 47.4: one fibre

`fibre`: given the slit, an event which is read from the walks, and on which the support of `v` lies in the cells, is known by the remainder of the
outward field after the projection on `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Stp Gx tipB wks Far)
open IGBlueprint.Lib.N47_2Fin (tipPlan slitField)
open IGBlueprint.Lib.N47_2Fin.Pie (root)
open IGBlueprint.Lib.N42_1Fin (Skel SSt Same)

variable {F : ℂ → ℂ}

/-- The support of the test carried back. -/
theorem Back.supp (h : Uni F) {v v₀ : HTest} (hb : Back F v v₀) {z : ℂ} (hz : z ∈ tsupport (v₀ : ℂ → ℝ)) : z ∈ H ∧ F z ∈ tsupport (v : ℂ → ℝ) := by
  have hzH := v₀.tsupport_subset hz
  refine ⟨hzH, ?_⟩
  have hc : ContinuousAt F z := (h.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)).continuousAt
  by_contra hn
  have h1 : ∀ᶠ y in 𝓝 z, F y ∈ (tsupport (v : ℂ → ℝ))ᶜ := hc.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
  have h2 : ∀ᶠ y in 𝓝 z, (v₀ : ℂ → ℝ) y = 0 := by
    filter_upwards [h1, QuantumZipper.isOpen_H.mem_nhds hzH] with y h3 h4
    rw [hb.eq y h4]; exact image_eq_zero_of_notMem_tsupport h3
  exact (notMem_tsupport_iff_eventuallyEq.2 h2) hz

theorem uni_tr (r : ℝ) : Uni fun z => z + (r : ℂ) :=
  ⟨(differentiable_id.add_const _).differentiableOn, fun _ _ _ _ e => add_right_cancel e, fun z hz => by
    show 0 < (z + (r : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz⟩

theorem tr_image (r : ℝ) : (fun z => z + (r : ℂ)) '' H = H := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => (uni_tr r).map hz) fun z hz => ⟨z - r, ?_, sub_add_cancel _ _⟩
  show 0 < (z - (r : ℂ)).im
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz

theorem far_uni {l : ℂ → ℝ} (h : Far F l) : Uni F := ⟨h.hol, h.inj, fun _ hz => h.up hz⟩

theorem meas_pull (h : Uni F) {β : ℂ → ℝ} (hβ : ContinuousOn β H) : Measurable (pullAdd hWin F β : HField → HField) := by
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  obtain ⟨φ, hp, -⟩ := h.push ψ
  have e : (fun T : HField => pullAdd hWin F β T ψ) = fun T : HField => T φ + ∫ z, β z * ψ z := funext fun T => h.apply hp hβ T
  rw [e]
  exact (LQGMetric.measurable_distOn_apply φ).add_const _

theorem meas_sub_const (T₀ : HField) : Measurable fun T : HField => T - T₀ := by
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  exact (LQGMetric.measurable_distOn_apply ψ).sub_const _

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate}

/-- The outward field and its remainder. -/
abbrev RO (K : ℝ) (w : Word) (v : HTest) (g : HField) : HField := Rm v (w.outerSteps K).mean (centeredOut (dual K)) g

/-- **The remainder of the field of the slit.** -/
theorem slit_rm (hK : 0 < K) (hd : d.valid K w) {v : HTest} (hv : OrthonormalTests (one v)) :
    ∃ v' : HTest, OrthonormalTests (one v') ∧ Back (fun z => z + ((root d : ℝ) : ℂ)) v v' ∧ ∃ Θ : HField → HField, Measurable Θ ∧
      ∀ g, remainder (one v') ((d.profile K w).moved d.x).mean (slitField d K g) = Θ (RO K w v g) := by
  have hU := uni_tr (root d)
  obtain ⟨v', hb⟩ := hU.back (v := v) (by rw [tr_image]; exact v.tsupport_subset)
  have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) H := continuousOn_const
  obtain ⟨a, ha⟩ := Rm_pull hU hb h0 (mean_harm (N47_2Fin.outerSteps_valid K w)).2
    (mean_harm (N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x)).2
  refine ⟨v', hb.unit hU hv, hb, fun T => pullAdd hWin (fun z => z + ((root d : ℝ) : ℂ)) (fun _ => 0) T - a • regular hWin v',
    (meas_sub_const _).comp (meas_pull hU h0), fun g => ?_⟩
  rw [N47_2Fin.Pie.slit_move hK hd.1 hd.2.1 g]
  exact ha _

/-- **One fibre.** -/
theorem fibre [StandardBorelSpace HField] [Nonempty HField] [IsProbabilityMeasure (w.field K)] (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w)
    {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {X : HField → C} {Φ : C → Skel} {γ : WordLog → C}
    {W : HField → Curve × Curve} {p : C → Word × ℝ} (hD : Dat K w d X Φ γ W p)
    (hlaw : ∀ᵐ g ∂w.field K, (Φ (X g)).done = false →
      (condDistrib id X (w.field K) (X g)).map (fun g' => (Φ (X g)).fld (slitField d K g')) = (tipB K (p (X g))).law)
    (hc : ∀ᵐ g ∂w.field K, d.available K w g → (d.slit K w g).state.done = false ∧ Cnd K w u d g)
    {v : HTest} (hv : OrthonormalTests (one v)) {E : Set HField} (hEn : NullMeasurableSet E (w.field K))
    (hE : ∀ᵐ g ∂w.field K, g ∈ E → d.available K w g ∧ tsupport (v : ℂ → ℝ) ⊆ Ot u (d.banks K w u g))
    {J : C → Set (Curve × Curve)} (hJ : ∀ᵐ g ∂w.field K, g ∈ E ↔ W g ∈ J (X g)) :
    ∀ᵐ g ∂w.field K, Known (condDistrib id X (w.field K) (X g)) (observed (RO K w v)) E := by
  classical
  have hK0 : 0 < K := by linarith
  obtain ⟨E', hE', hEE⟩ := hEn
  obtain ⟨v', hv', hb', Θ₀, hΘ₀, hr₀⟩ := slit_rm hK0 hd hv
  have hall := hD.same.and (hD.sst.and (hc.and (hE.and (hJ.and hEE.mem_iff))))
  filter_upwards [N47_2FinLaw.fix_ae (P := w.field K) hD.mX hall, hlaw] with g₀ f1 f2
  set κ := condDistrib id X (w.field K) (X g₀) with hκ
  have empty : (∀ᵐ g ∂κ, g ∉ E) → Known κ (observed (RO K w v)) E := fun h => ⟨∅, MeasurableSpace.measurableSet_empty _, h.mono fun g hg => iff_of_false hg fun h => h⟩
  by_cases hne : ∀ᵐ g ∂κ, g ∉ E
  · exact empty hne
  obtain ⟨g₁, ⟨⟨⟨s1, s2, s3, s4⟩, hsst, c1, c2, -, -⟩, hX1⟩, h1⟩ := (Filter.Eventually.and_frequently f1 (Filter.not_eventually.1 hne)).exists
  rw [not_not] at h1
  rw [hX1] at s1 s3 hsst
  obtain ⟨live, cnd⟩ := c1 (c2 h1).1
  have hdone : (Φ (X g₀)).done = false := s1.done.symm.trans live
  have hf : (d.slit K w g₁).state.chart = (Φ (X g₀)).f := s1.f
  have UF : Uni (localCoord (Φ (X g₀)).f) := by
    obtain ⟨l, hl⟩ := cnd.stp
    rw [← hf]; exact far_uni hl.far
  have hsupp : ∀ (g : HField), Cnd K w u d g → (d.slit K w g).state.chart = (Φ (X g₀)).f → tsupport (v : ℂ → ℝ) ⊆ Ot u (d.banks K w u g) →
      ∀ z ∈ tsupport (v' : ℂ → ℝ), ∃ z' ∈ H, z = localCoord (Φ (X g₀)).f z' ∧ ∀ s, pt z' ∉ (d.walks K w g s).trace := fun g hg hfg hs z hz => by
    obtain ⟨z', hz', e, h3⟩ := hg.ot_sub (hs (hb'.supp (uni_tr _) hz).2)
    rw [hfg] at e
    exact ⟨z', hz', add_right_cancel e, h3⟩
  obtain ⟨v₀, hb₀⟩ := UF.back (v := v') fun z hz => by
    obtain ⟨z', hz', e, -⟩ := hsupp g₁ cnd hf (c2 h1).2 z hz
    exact ⟨z', hz', e.symm⟩
  have hv₀ := hb₀.unit UF hv'
  have hperm : (tipB K (p (X g₀))).permits (dual K) tipPlan := by rw [s3]; exact (s4 live).2
  obtain ⟨a, ha⟩ := Rm_pull UF hb₀ hsst.cont (mean_harm (N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x)).2
    (mean_harm (N47_2Fin.tipSteps_valid (p (X g₀)).1 (p (X g₀)).2 (k := dual K))).2
  set Θ : HField → HField := fun T => (Φ (X g₀)).fld (Θ₀ T) - a • regular hWin v₀ with hΘ
  have mS : Measurable (Φ (X g₀)).fld := meas_pull UF hsst.cont
  have mΘ : Measurable Θ := (meas_sub_const _).comp (mS.comp hΘ₀)
  have eΘ : ∀ g, remainder (one v₀) (tipB K (p (X g₀))).mean ((Φ (X g₀)).fld (slitField d K g)) = Θ (RO K w v g) := fun g => by
    rw [hΘ]
    show _ = (Φ (X g₀)).fld (Θ₀ (RO K w v g)) - a • regular hWin v₀
    rw [← hr₀ g]
    exact ha _
  have mslit : Measurable (slitField d K) := (N47_2Fin.slit_law hK0 hw.1.1 d hd.1 hd.2.1).1
  have pull : ∀ {q : HField → Prop}, (∀ᵐ h ∂(tipB K (p (X g₀))).law, q h) → ∀ᵐ g ∂κ, q ((Φ (X g₀)).fld (slitField d K g)) := fun {q} h => by
    rw [← f2 hdone] at h
    exact ae_of_ae_map (mS.comp mslit).aemeasurable h
  obtain ⟨NL, rL, hL⟩ := walk_rec hK hperm hv₀ .left
  obtain ⟨NR, rR, hR⟩ := walk_rec hK hperm hv₀ .right
  have hm' : Measurable fun g => decide (g ∈ E') := measurable_to_bool (by simpa [preimage] using hE')
  obtain ⟨j, hj, -, hj'⟩ := AeFactor.ae_factor (P := κ) hD.mW hm' (ψ := fun c => decide (c ∈ J (X g₀))) (by
    filter_upwards [f1] with g e
    have e1 := e.1.2.2.2.2.1
    rw [e.2] at e1
    exact decide_eq_decide.2 (e.1.2.2.2.2.2.symm.trans e1))
  have mB : MeasurableSet {T : HField | Θ T ∈ NL ∧ Θ T ∈ NR ∧ j (rL (Θ T), rR (Θ T)) = true} :=
    (mΘ hL.mN).inter ((mΘ hR.mN).inter ((hj.comp ((hL.mrd.comp mΘ).prodMk (hR.mrd.comp mΘ))) (measurableSet_singleton true)))
  refine known_iff.2 ⟨_, mB, ?_⟩
  filter_upwards [f1, hj', pull hL.ev, pull hL.val, pull hR.ev, pull hR.val] with g e1 e2 a1 a2 a3 a4
  rw [eΘ] at a1 a2 a3 a4
  obtain ⟨⟨⟨t1, t2, t3, t4⟩, -, t5, t6, -, t7⟩, hXg⟩ := e1
  rw [hXg] at t1 t3
  have hlive : (d.slit K w g).state.done = false := t1.done.trans hdone
  have hh : (d.slit K w g).state.h = (Φ (X g₀)).fld (slitField d K g) := t1.h hlive
  have hW : W g = (N47_2Fin.Wal.wk (dual K) (tipB K (p (X g₀))) .left ((Φ (X g₀)).fld (slitField d K g)),
      N47_2Fin.Wal.wk (dual K) (tipB K (p (X g₀))) .right ((Φ (X g₀)).fld (slitField d K g))) := by
    rw [(t4 hlive).1, hh, t3]; rfl
  have hWs : ∀ s, d.walks K w g s = N47_2Fin.Wal.wk (dual K) (tipB K (p (X g₀))) s ((Φ (X g₀)).fld (slitField d K g)) := fun s => by
    rw [← hh, t3]; rfl
  have hin : g ∈ E ↔ j (W g) = true := by
    rw [t7, ← e2, decide_eq_true_iff]
  constructor
  · intro hg
    have hsafe : ∀ s, tsupport (v₀ : ℂ → ℝ) ⊆ H \ (N47_2Fin.Wal.wk (dual K) (tipB K (p (X g₀))) s ((Φ (X g₀)).fld (slitField d K g))).finiteTrace :=
      fun s z hz => by
        obtain ⟨b1, b2⟩ := hb₀.supp UF hz
        obtain ⟨z', hz', e, h3⟩ := hsupp g (t5 (t6 hg).1).2 t1.f (t6 hg).2 _ b2
        have : z = z' := UF.inj b1 hz' e
        refine ⟨b1, fun hh' => h3 s ?_⟩
        rw [hWs s, ← this]; exact hh'
    refine ⟨a1.2 (hsafe .left), a3.2 (hsafe .right), ?_⟩
    rw [← a2 (hsafe .left), ← a4 (hsafe .right), ← hW]
    exact hin.1 hg
  · rintro ⟨b1, b2, b3⟩
    rw [← a2 (a1.1 b1), ← a4 (a3.1 b2), ← hW] at b3
    exact hin.2 b3

end IGBlueprint.Lib.N47_4Fin
