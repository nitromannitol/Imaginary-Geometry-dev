import IGBlueprint.Lib.N64_2FinSlK

/-!
# Node 64.2: **`cellStep : CellStep`**

`Sel.picks`: the chart `dz` has the properties of `Picks`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The field in the chart where there is no cell. -/
theorem jk_field (g : HField) : (TargetFrame.mk K w e g).gapField jk = signedIn (dual K) (outF K e g) := by
  show signedIn (dual K) (coordField hWin (localCoord (jk.chart Complex.I)) jk.arg (chi (dual K)) (outF K e g)) = _
  congr 1
  refine Eq.trans ?_ (N47_2FinTip.pull_zero _)
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
  · show value (exchange (diskToHalf Complex.I (roundIn Complex.I (exchange (pt z))))) = z + ((0 : ℝ) : ℂ)
    rw [(dth_roundIn I_mem (N17_2Raw.mapsTo_exchange (subset_closure ⟨z, hz, rfl⟩))).2, N3_2.exchange_exchange, Complex.ofReal_zero, add_zero]; rfl
  · show -chi (dual K) * limUnder (𝓝[≠] z) (fun _ => (0 : ℝ)) = 0
    rw [(tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[≠] z)).limUnder_eq, mul_zero]

namespace Sel

variable [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] {V : HField → Curve × Curve} {G : Curve × Curve → Pk}
  {A : Set (Curve × Curve)} (S : Sel K w e u τ V G A)
include S

theorem mAV : MeasurableSet {g | V g ∈ A} := S.mA.preimage S.mV

omit [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] S in
theorem dz_in (h : V g ∈ A) : dz K w e V G A g = cel (G (V g)) (bz K (wordAt K w e) (G (V g))) := by unfold dz; rw [ite_eq_left h]
omit [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] S in
theorem dz_out (h : V g ∉ A) : dz K w e V G A g = jk := by unfold dz; rw [ite_eq_right h]

/-- **The cell with its data.** -/
theorem celled : ∀ᵐ g ∂w.field K, ∀ C, (TargetFrame.mk K w e g).surrounds C u → Celled (TargetFrame.mk K w e g) C (dz K w e V G A g) := by
  filter_upwards [S.ae, S.cel_ae, S.draw_ae] with g ⟨_, _, _, a4, _, a6⟩ a7 a8 C hC
  have hA := a4.2 ⟨C, hC⟩
  have h := a7 hA
  obtain ⟨b1, b2, b3⟩ := (a8 hA).out (rho_pos _)
  rw [dz_in hA, h.chamber hC]
  refine ⟨h.valid, h.fill, fun hr => h.critical S.hK (a6 hr), h.drawn b1 ?_ ?_ S.hK.2⟩
  · rw [h.fldR, h.word]; exact b2
  · rw [h.fldR, h.word]; exact b3

theorem word' : AEMeasurable (fun g => (dz K w e V G A g).b.innerWord K) (w.field K) := by
  refine ⟨fun g => if V g ∈ A then wz K (G (V g)) else jk.b.innerWord K,
    Measurable.ite S.mAV ((meas_wz S.hK.1).comp (S.mG.comp S.mV)) measurable_const, ?_⟩
  filter_upwards [S.cel_ae] with g h
  by_cases hA : V g ∈ A
  · rw [dz_in hA, ite_eq_left hA]; exact (h hA).word
  · rw [dz_out hA, ite_eq_right hA]

theorem place' : AEMeasurable (fun g => (TargetFrame.mk K w e g).relative (dz K w e V G A g) u) (w.field K) := by
  have m1 : Measurable fun g => G (V g) := S.mG.comp S.mV
  refine ⟨fun g => if V g ∈ A then -((rho (G (V g)) : ℂ) / (G (V g)).2.2.2) else (TargetFrame.mk K w e 0).relative jk u,
    Measurable.ite S.mAV (((Complex.measurable_ofReal.comp (meas_rho.comp m1)).div m1.snd.snd.snd).neg) measurable_const, ?_⟩
  filter_upwards [S.cel_ae] with g h
  by_cases hA : V g ∈ A
  · rw [dz_in hA, ite_eq_left hA]; exact (h hA).rel.1
  · rw [dz_out hA, ite_eq_right hA]; rfl

theorem fld' : AEMeasurable (fun g => (TargetFrame.mk K w e g).gapField (dz K w e V G A g)) (w.field K) := by
  have hK0 : 0 < K := by linarith [S.hK.1]
  have mO := (out_law (e := e) hK0 S.hw.1.1 S.he S.h0).1
  have m1 := (meas_actR (K := K) (Ω := {g // V g ∈ A}) (S.fam.snd.fst) (meas_rho.comp S.fam) (fun ω => rho_pos _) fun ω => (S.hit _ ω.2).rel).comp
    (measurable_id.prodMk (mO.comp measurable_subtype_coe))
  have m2 : Measurable fun ω : ({g | V g ∈ A}ᶜ : Set HField) => signedIn (dual K) (outF K e ω.1) := ((meas_signed (dual K)).comp mO).comp measurable_subtype_coe
  refine ⟨_, Measurable.dite (s := {g | V g ∈ A}) m1 m2 S.mAV, ?_⟩
  filter_upwards [S.cel_ae] with g h
  by_cases hA : V g ∈ A
  · rw [dz_in hA, dite_eq_left hA]; exact (h hA).fldR
  · rw [dz_out hA, dite_eq_right hA]; exact jk_field g

theorem chart' {x : Sph} (hx : x ∈ closure half) : AEMeasurable (fun g => (TargetFrame.mk K w e g).toCell (dz K w e V G A g) x) (w.field K) := by
  have m1 : Measurable fun g => G (V g) := S.mG.comp S.mV
  have hcomp : ContinuousOn ((TargetFrame.mk K w e 0).toParent ∘ roundOut Complex.I) (closure half) :=
    (par_cont S.he S.h0).comp_continuousOn out_strip.1.1.2
  -- the value inside, as a point of the closed half-plane
  obtain ⟨X, hX, hXc, hXe⟩ : ∃ X : HField → Sph, Measurable X ∧ (∀ g, X g ∈ closure half) ∧ ∀ᵐ g ∂w.field K, V g ∈ A →
      (TargetFrame.mk K w e g).toCell (cel (G (V g)) (bz K (wordAt K w e) (G (V g)))) x = ((TargetFrame.mk K w e 0).toParent ∘ roundOut Complex.I) (X g) := by
    have hx' := N17_2Raw.mapsTo_exchange hx
    have hxx : x = exchange (exchange x) := (N3_2.exchange_exchange x).symm
    generalize hxe : exchange x = x' at hx' hxx
    subst hxx
    induction x' using OnePoint.rec with
    | infty =>
      refine ⟨fun g => if V g ∈ A then (G (V g)).2.1.sp pole else pole, Measurable.ite S.mAV (meas_csp m1.snd.fst _) measurable_const, fun g => ?_, ?_⟩
      · show (if V g ∈ A then _ else _) ∈ _
        split_ifs with h
        · have h1 := (S.hit _ h).rel
          have h2 : (G (V g)).2.1.sp pole ∈ closure (G (V g)).2.1.cham.U := by
            show _ ∈ closure (pt '' ((G (V g)).2.1.f '' H))
            rw [(N38_1Fin.frontier_strip h1.geom.strip).2.1]; exact mem_image_of_mem _ N1_1.pole_mem_closure_half
          refine closure_mono ?_ h2
          rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨_, h1.up z hz, rfl⟩
        · exact N1_1.pole_mem_closure_half
      · filter_upwards [S.cel_ae] with g h hA
        have e1 : exchange (OnePoint.infty : Sph) = pt 0 := N59_2Fin.exchange_pole
        rw [e1, Cel.cell_pole']
        show _ = (TargetFrame.mk K w e 0).toParent (roundOut Complex.I (if V g ∈ A then _ else _))
        rw [ite_eq_left hA]; rfl
    | coe z =>
      have hz : z ∈ closure H := cl_of_pt hx'
      refine ⟨fun g => if V g ∈ A then pt ((G (V g)).2.1.1.2 (ret (rho (G (V g)) * z))) else pole, Measurable.ite S.mAV
        (OnePoint.continuous_coe.measurable.comp (meas_ev m1.snd.fst ((Complex.measurable_ofReal.comp (meas_rho.comp m1)).mul_const z)))
        measurable_const, fun g => ?_, ?_⟩
      · show (if V g ∈ A then _ else _) ∈ _
        split_ifs with h
        · rw [← cf_ret (dil_mem (rho_pos _) hz)]
          exact pt_cl (cl_iff.2 ((S.hit _ h).rel.geom.gim (dil_mem (rho_pos _) hz)))
        · exact N1_1.pole_mem_closure_half
      · filter_upwards [S.cel_ae] with g h hA
        refine ((h hA).cell_val hz).trans ?_
        show _ = (TargetFrame.mk K w e 0).toParent (roundOut Complex.I (if V g ∈ A then _ else _))
        rw [cf_ret (dil_mem (rho_pos _) hz), ite_eq_left hA]; rfl
  have h1 := N42_1Fin.aemeasurable_at (F := fun _ : HField => (TargetFrame.mk K w e 0).toParent ∘ roundOut Complex.I) (P := w.field K)
    isClosed_closure.measurableSet (ae_of_all _ fun _ => hcomp) (fun _ _ => aemeasurable_const) hX.aemeasurable (ae_of_all _ hXc)
  refine ⟨fun g => if V g ∈ A then h1.mk _ g else (TargetFrame.mk K w e 0).toCell jk x, Measurable.ite S.mAV h1.measurable_mk measurable_const, ?_⟩
  filter_upwards [hXe, h1.ae_eq_mk] with g h h'
  by_cases hA : V g ∈ A
  · rw [dz_in hA, ite_eq_left hA, ← h']; exact h hA
  · rw [dz_out hA, ite_eq_right hA]; rfl

theorem occ' : {g | ∃ C, (TargetFrame.mk K w e g).surrounds C u} =ᵐ[w.field K] {g | V g ∈ A} :=
  S.ae.mono fun _ h => propext h.2.2.2.1.symm

theorem cond' (R : Word → ℂ → HField → Prop) (T : Set HField) (hR : ∀ b q, b.filling K → q ∈ H → ∀ᵐ h ∂b.field K, R b q h)
    (hT : NullMeasurableSet T (w.field K)) (h : ∀ᵐ g ∂w.field K, let d := TargetFrame.mk K w e g
      (∃ C, d.surrounds C u) → R ((dz K w e V G A g).b.innerWord K) (d.relative (dz K w e V G A g) u) (d.gapField (dz K w e V G A g)) → g ∈ T) :
    ∀ᵐ g ∂w.field K, (∃ C, (TargetFrame.mk K w e g).surrounds C u) → g ∈ T := by
  have h1 : NullMeasurableSet ({g | V g ∈ A}ᶜ ∪ T) (w.field K) := S.mAV.compl.nullMeasurableSet.union hT
  have key : ∀ᵐ g ∂w.field K, g ∈ {g | V g ∈ A}ᶜ ∪ T := by
    refine through_law S.mV h1 ?_
    filter_upwards [S.fibre, S.cel_ae, fix_ae S.mV ((h.and S.cel_ae).and S.ae)] with g₀ a1 a2 a3
    by_cases hA : V g₀ ∈ A
    · obtain ⟨b1, b2, -⟩ := a1 hA
      have b3 := hR _ _ b1 (a2 hA).rel.2
      rw [← b2.2] at b3
      filter_upwards [ae_of_ae_map b2.1 b3, a3] with g c1 ⟨⟨⟨c2, c3⟩, c4⟩, c5⟩
      have c6 : V g ∈ A := c5 ▸ hA
      have c7 := c3 c6
      refine Or.inr (c2 (c4.2.2.2.1.1 c6) ?_)
      rw [dz_in c6, c7.rel.1, c7.fldR, show (cel (G (V g)) (bz K (wordAt K w e) (G (V g)))).b.innerWord K = wz K (G (V g)) from c7.word, c5]
      exact c1
    · filter_upwards [a3] with g ⟨_, c5⟩
      exact Or.inl fun h2 => hA (c5 ▸ h2)
  filter_upwards [key, S.ae] with g a1 a2 hC
  exact a1.resolve_left fun h2 => h2 (a2.2.2.2.1.2 hC)

theorem picks : Picks K w e u (dz K w e V G A) :=
  ⟨S.celled, S.word', S.place', S.fld', fun _ hx => S.chart' hx, S.mAV.nullMeasurableSet.congr S.occ'.symm, S.cond'⟩

end Sel

/-- **The cell of the target and its field, given the two walks.** -/
theorem cellStep : CellStep := by
  intro K w e u hK hw he h0 hu hf
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨τ, V, G, A, S⟩ := exists_sel (e := e) hK hw he h0 hu hf
  exact ⟨_, S.picks⟩

end IGBlueprint.Lib.N64_2Fin
