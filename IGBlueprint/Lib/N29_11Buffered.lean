import IGBlueprint.S22
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N29_2FamilyFromIndex
import IGBlueprint.Lib.N34_3_PlaneShift
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N29_11ExitReader
import IGBlueprint.Lib.N29_11ProperAC
import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N27_3_CandRep
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1ExitPassive
import IGBlueprint.Lib.N28_4Graph
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.CurveBorel
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.CurveBorel
import LQGMetric.Field.StandardBorelRange

/-!
# Node 29.11, the line in a buffered domain

Two rays of a proper field cross at most once as an ordered pair. The
compact exits of the two rays are read measurably from one view of the
field. The law of that view is dominated by the law of the same view of
the plane field, where the bound is already known.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open IGBlueprint IGBlueprint.Lib N29_1 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N28_4 (Tame)

/-- A crossing uses the two passages only near the two times. -/
theorem crossesAt_transfer {a b a' b' : Passage} {s t : ℝ} {e : Side}
    (ha : a'.pos =ᶠ[𝓝 s] a.pos) (hb : b'.pos =ᶠ[𝓝 t] b.pos)
    (la : a'.localArc s) (lb : b'.localArc t) (h : a.crossesAt b s t e) :
    a'.crossesAt b' s t e := by
  obtain ⟨⟨-, -, hpos⟩, f, ⟨hPL, h0, N, hN, hmono, him⟩, hsw1, hsw2⟩ := h
  refine ⟨⟨la, lb, ha.eq_of_nhds.trans (hpos.trans hb.eq_of_nhds.symm)⟩, f,
    ⟨hPL, by rw [ha.eq_of_nhds]; exact h0, N ∩ {u | a'.pos u = a.pos u}, inter_mem hN ha,
      ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    have ex : a'.pos x = a.pos x := hx.2
    have ey : a'.pos y = a.pos y := hy.2
    show (f.F (a'.pos x)).re < (f.F (a'.pos y)).re
    rw [ex, ey]
    exact hmono hx.1 hy.1 hxy
  · intro u hu
    have eu : a'.pos u = a.pos u := hu.2
    rw [eu]
    exact him u hu.1
  · refine hsw1.mp ((hb.filter_mono nhdsWithin_le_nhds).mono fun u hu h => ?_)
    simpa only [Flattening.height, hu] using h
  · refine hsw2.mp ((hb.filter_mono nhdsWithin_le_nhds).mono fun u hu h => ?_)
    simpa only [Flattening.height, hu] using h

/-- A shifted view, restricted to a smaller window, is read from any
window of the field which contains the image. -/
theorem restrict_moveField_view {U X V A : Window} {z : ℂ} {c : ℝ} (hVU : V ≤ U)
    (hAX : A ≤ X) (hXU : MapsTo (fun w => w + z) (points X) (points U))
    (hAV : MapsTo (fun w => w + z) (points A) (points V)) (h : Fld U) :
    restrictDist A (moveField X z c h)
      = pullAdd (U := V) A (fun w => w + z) (fun _ => c) (restrictDist V h) := by
  have hd : ∀ W : Window, DifferentiableOn ℂ (fun w : ℂ => w + z) (points W) := fun W =>
    (differentiable_id.add_const z).differentiableOn
  have hi : ∀ W : Window, InjOn (fun w : ℂ => w + z) (points W) := fun W _ _ _ _ e =>
    add_right_cancel e
  rw [← N25_2.restrictField_eq hAX, ← N25_2.restrictField_eq hVU,
    ← N21_2.pullAdd_id_restrict hAX, ← N21_2.pullAdd_id_restrict hVU]
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (hd X) (hi X) hXU continuousOn_const differentiableOn_id
      (injOn_id _) (fun _ hw => hAX hw) continuousOn_const,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun _ hw => hVU hw)
      continuousOn_const (hd A) (hi A) hAV continuousOn_const]
  simp [Function.comp_def]

theorem points_around {U : Window} (hU : U ≠ ⊤) (z : ℂ) :
    points (around U z) = {w : ℂ | w + z ∈ points U} := by
  unfold around
  rw [if_neg hU]
  exact (U.isOpen.preimage
    (continuous_id.add continuous_const : Continuous fun w : ℂ => w + z)).interior_eq

/-- A sample of the plane field about any point, whose ray is a lift of
the entrance ray of the field seen from that point. -/
theorem plane_view_sample {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (z : ℂ) (α : ℝ) :
    ∃ Y : PlaneField → Ray, RaySample (.plane p.r) p (Background.plane p.r).law z α id Y ∧
      ∃ e : PlaneField → PlaneRay,
        HasLawOn (Background.plane p.r).law
          (fun H : PlaneField => (e H, reduceField p.r (moveField ⊤ z (α * p.σ) H)))
          (entrance p) ∧
        ∀ᵐ H ∂(Background.plane p.r).law, ∃ i : ℤ, Y H = ((e H).addIndex i).sequence := by
  have hr := N21_2.seed_r_pos hp
  have hμ : (Background.plane p.r).law = (wpField p.r).map ModField.rep :=
    N28_3.plane_background_law hp
  obtain ⟨μ, hμdef⟩ : ∃ μ : Measure PlaneField, μ = (Background.plane p.r).law := ⟨_, rfl⟩
  rw [← hμdef]
  obtain ⟨T, hT⟩ : ∃ T : PlaneField → PlaneField, T = fun H => moveField ⊤ z 0 H := ⟨_, rfl⟩
  have hTm : Measurable T := by
    rw [hT]
    exact N25_1.measurable_moveField (U := ⊤) (V := ⊤) z 0 fun _ _ => trivial
  obtain ⟨ν, hν⟩ : ∃ ν : Measure PlaneField, ν = μ.map T := ⟨_, rfl⟩
  have hTν : HasLawOn μ T ν := ⟨hTm.aemeasurable, hν.symm⟩
  have hshift : ∀ (c : ℝ) (H : PlaneField), moveField ⊤ z c H = shift (T H) c := by
    intro c H
    have h1 := PlaneTurn.moveField_add z 0 c H
    rw [zero_add] at h1
    rw [hT]
    exact h1
  have hmod : ∀ θ : ℝ, ν.map (fun g => reduceField p.r (shift g (θ * p.σ))) =
      (entrance p).map Prod.snd := by
    intro θ
    have hm : Measurable fun g : PlaneField => reduceField p.r (shift g (θ * p.σ)) :=
      (N21_2.measurable_reduce p.r).comp (N25_2.measurable_add_fld _)
    have hrep : Measurable fun q : WPField p.r => q.rep := N21_2.measurable_rep hr
    rw [hν, Measure.map_map hm hTm, hμdef, hμ, Measure.map_map (hm.comp hTm) hrep,
      N24_5.map_snd_entrance hp]
    refine Eq.trans (congrArg (fun f => (wpField p.r).map f) (funext fun q => ?_))
      (N34_3.map_reduce_shift_move hp z (θ * p.σ))
    change reduceField p.r (shift (T q.rep) (θ * p.σ)) = _
    rw [hT]
  have hentrance : ∀ᵐ y ∂entrance p,
      y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep := by
    have h1 : ∀ᵐ a ∂((entrance p).map Prod.fst), a.generated ∧ Continuous a.X := by
      rw [N24_5.map_fst_entrance hp]
      exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, N28_3.ae_entrance_aligned hp]
      with y hy hal
    exact ⟨hy.1, hy.2, hal⟩
  obtain ⟨S, -, hSs⟩ := N29_2.exists_plane_samples_of_entrance_index hp hF ν hmod hentrance
  have hs := raySample_comp (g := id) (S := S α) hTν (hSs α)
  obtain ⟨-, hγ, hrest⟩ := hs
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true, id_eq] at hrest
  obtain ⟨e, h1, h2⟩ := hrest
  have hm : ∀ H, moveField ⊤ 0 (α * p.σ) (T H) = moveField ⊤ z (α * p.σ) H := by
    intro H
    rw [N34_3.moveField_zero_eq_shift]
    exact (hshift _ H).symm
  have hlaw : HasLawOn μ
      (fun H : PlaneField => (e H, reduceField p.r (moveField ⊤ z (α * p.σ) H)))
      (entrance p) := by
    have hfun : (fun H => (e H, reduceField p.r (moveField ⊤ 0 (α * p.σ) (T H)))) =
        fun H : PlaneField => (e H, reduceField p.r (moveField ⊤ z (α * p.σ) H)) :=
      funext fun H => Prod.ext rfl (congrArg (reduceField p.r) (hm H))
    rw [← hfun]; exact h1
  have hae : ∀ᵐ H ∂μ, (∃ i : ℤ, (e H |>.addIndex i).aligned p
        (moveField ⊤ z (α * p.σ) H) ∧ S α (T H) = ((e H).addIndex i).sequence) :=
    h2.mono fun H hH => by
      obtain ⟨i, hi, hγi⟩ := hH
      exact ⟨i, by rw [← hm H]; exact hi, hγi⟩
  refine ⟨fun H => S α (T H), ?_, e, hlaw, hae.mono fun H hH => ?_⟩
  · refine ⟨trivial, hγ, ?_⟩
    simp only [hU, ite_true, id_eq]
    exact ⟨e, hlaw, hae⟩
  · obtain ⟨i, -, hi⟩ := hH
    exact ⟨i, hi⟩

/-- **29.11 in a buffered domain.** -/
theorem buffered {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω} {k : ℝ}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hp : PlaneBound k) (hf : SameField b k P z θ h γ) (hu : b.U ≠ ⊤) :
    ∀ᵐ x ∂P, (Pairs b.U k z θ (γ x)).encard ≤ 1 := by
  obtain ⟨hk, hfit, hP, hh, hS⟩ := hf
  haveI := hP
  obtain ⟨p, hpdef⟩ : ∃ p : Seed, Seed.flow k 0 0 = p := ⟨_, rfl⟩
  have hpg : p.good := hpdef ▸ PlaneTurn.flow_good hk
  have hk4 : p.q < 4 := hpdef ▸ hk.2
  have hr : 0 < p.r := N21_2.seed_r_pos hpg
  have hGraph : PlaneGraph p := by rw [← hpdef]; exact (N28_4.flow_graph hk).2.1
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hfitp : b.fits p := by rw [← hpdef]; exact hfit
  have hSp : ∀ i, RaySample b p P (z i) (θ i) h (fun x => γ x i) := fun i => by
    rw [← hpdef]; exact hS i
  have htip : ∀ᵐ x ∂P, ∀ i, ∀ s, Ray.live (around b.U (z i)) (γ x i) s →
      Complex.exp (Ray.logPath (around b.U (z i)) (γ x i) s) + z i
        = Ray.atPoint b.U (z i) (γ x i) s :=
    ae_all_iff.2 fun i => N27_5.sample_tip hk hfit hu (hS i)
  obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ℝ, c = fun i => θ i * p.σ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Fin 2 → Window, V = fun i => around b.U (z i) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 2 → ℂ → ℝ, m = fun i w => b.m (w + z i) + c i := ⟨_, rfl⟩
  have hVpts : ∀ i, points (V i) = {w : ℂ | w + z i ∈ points b.U} := fun i => by
    rw [hV]; exact points_around hu (z i)
  have hUi : ∀ i, properData (V i) (m i) := fun i => by
    rw [hV, hm]
    exact N25_1.properData_around hfit.1 hfit.2.1 hu (hSp i).1 (c i)
  have hExh : ∀ i, Exhausts (V i) (exhauster (V i)) ∧
      ∀ᵐ x ∂P, N27_5.RayReg (V i) (γ x i) := fun i => by
    rw [hV]; exact N27_5.ae_rayReg hpg hk4 hfitp (hSp i)
  obtain ⟨W, hW⟩ : ∃ W : Fin 2 → ℕ → Window, W = fun i n => exhauster (V i) n := ⟨_, rfl⟩
  have hWx : ∀ i n, exitWindow (W i n) (V i) ∧ insideCompactly (W i n) (W i (n + 1)) :=
    fun i n => by rw [hW]; exact (hExh i).1.1 n
  have hreader : ∀ (i : Fin 2) (n : ℕ), ∃ A : Window, A ≤ W i (n + 1) ∧
      (points A).Nonempty ∧ ∃ rd : ModField A p.r → Curve, Measurable rd ∧
        (∀ J : Measure (ExitPair (V i)), ExitPrescription p (m i) (W i n) J →
          ∀ᵐ x ∂J, rd (reduceField p.r (restrictDist A x.2)) = x.1.exitPath (W i n)) ∧
        (∀ᵐ y ∂entrance p, rd (y.2.part A) = y.1.exitPath (W i n)) := fun i n =>
    exit_reader_two_sided p hpg (hUi i) (hWx i n).1 (hWx i (n + 1)).1 (hWx i n).2 hGraph
  choose A hAW hAne rd hrd hdom hpl using hreader
  have hAV : ∀ i n, A i n ≤ V i := fun i n w hw =>
    (hWx i (n + 1)).1.2.2.2 (subset_closure (hAW i n hw))
  -- the exit laws of the domain rays
  have hQ : ∀ᵐ x ∂P, ∀ (i : Fin 2) (n : ℕ),
      rd i n (reduceField p.r (restrictDist (A i n) (moveField (V i) (z i) (c i) (h x))))
          = (γ x i n).exitPath (W i n) ∧
        (γ x i n).canonicalTo ((γ x i n).exitTime (W i n)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    have h3 := (hSp i).2.2
    dsimp only at h3
    rw [if_neg hu] at h3
    have hlaw : HasLawOn P (fun x => (γ x i, moveField (V i) (z i) (c i) (h x)))
        (maximal p (V i) (m i)) := by
      rw [hV, hm, hc]; exact h3
    have hM := N27_1.maximal_spec h22 hpg (hUi i)
    have hco := hM.2.2 n
    rw [show exhauster (V i) n = W i n by rw [hW]] at hco
    have h0 : ∀ᵐ y ∂exitJoint p (m i) (W i n) (V i),
        rd i n (reduceField p.r (restrictDist (A i n) y.2)) = y.1.exitPath (W i n) ∧
          y.1.canonicalTo (y.1.exitTime (W i n)) := by
      filter_upwards [hdom i n _ (N27_1.exitJoint_spec h22 hpg (hUi i) (hWx i n).1),
        N27_1.ExitPassive.ae_canonical_exitJoint hpg (hWx i n).1
          (N27_3.candidateRep_exit hpg (hUi i) (hWx i n).1)] with y hy1 hy2
      exact ⟨hy1, hy2.2⟩
    have h1 := ae_of_ae_map hco.1 (hco.2.symm ▸ h0)
    exact ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ h1)
  -- the plane field
  have hμ : (Background.plane p.r).law = (wpField p.r).map ModField.rep :=
    N28_3.plane_background_law hpg
  obtain ⟨μ, hμdef⟩ : ∃ μ : Measure PlaneField, μ = (Background.plane p.r).law := ⟨_, rfl⟩
  have hμP : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (entrance p) := N24_5.isProb_entrance hpg
    haveI : IsProbabilityMeasure (wpField p.r) := by
      rw [← N24_5.map_snd_entrance hpg]
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    rw [hμdef, hμ]
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2
      inferInstance
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := by
    have h28 := n28_3 k 0 0 hk (by have := N28_4.chi_pos28 hk; linarith)
    exact hpdef ▸ h28.2.2.2.1
  have hsample := fun i => plane_view_sample hpg hF (z i) (θ i)
  choose Y hY e hlaw hseq using hsample
  rw [← hμdef] at hlaw hseq
  have hfitμ : (Background.plane p.r).fits (.flow k 0 0) := by
    rw [hpdef]
    exact ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩
  have hid : HasLawOn μ (fun H : PlaneField => H) (Background.plane p.r).law :=
    ⟨aemeasurable_id, by rw [← hμdef]; exact Measure.map_id⟩
  have hYμ : ∀ i, RaySample (.plane p.r) (.flow k 0 0) μ (z i) (θ i) id (Y i) := fun i => by
    rw [hpdef, hμdef]; exact hY i
  have hbound : ∀ᵐ H ∂μ, (Pairs ⊤ k z θ (fun i => Y i H)).encard ≤ 1 :=
    hp (b := Background.plane p.r) (P := μ) (z := z) (θ := θ) (h := fun H => H)
      (γ := fun H i => Y i H) ⟨hk, hfitμ, hμP, hid, hYμ⟩ rfl
  have htame : ∀ᵐ H ∂μ, ∀ i, Tame (Passage.ray ⊤ (z i) (Y i H) k (θ i)) :=
    ae_all_iff.2 fun i => ae_tame (b := Background.plane p.r) (P := μ) hk hfitμ rfl hμP
      (h := fun H => H) hid (hYμ i)
  have hray : ∀ᵐ H ∂μ, ∀ i, LogProps (e i H) ∧ (e i H).canonical ∧ Continuous (e i H).X := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ᵐ a ∂p.rayLaw, LogProps a ∧ a.canonical ∧ Continuous a.X := by
      filter_upwards [ae_logProps hpg hk4, N21_2.rayLaw_canonical p hpg,
        (N24_5.planeLaw_rayLaw hpg).2.1] with a ha1 ha2 ha3
      exact ⟨ha1, ha2, ha3.2.1⟩
    rw [← N24_5.map_fst_entrance hpg] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    exact ae_of_ae_map (hlaw i).1 ((hlaw i).2.symm ▸ h2)
  -- at each level, the two exits are read from one view of the field
  have hlevel : ∀ n : ℕ, ∀ᵐ x ∂P, ∃ H : PlaneField,
      (Pairs ⊤ k z θ (fun i => Y i H)).encard ≤ 1 ∧
      (∀ i, Tame (Passage.ray ⊤ (z i) (Y i H) k (θ i))) ∧
      (∀ i, LogProps (e i H) ∧ (e i H).canonical ∧ Continuous (e i H).X) ∧
      (∀ i, ∃ j : ℤ, Y i H = ((e i H).addIndex j).sequence) ∧
      (∀ i, (e i H).exitPath (W i n) = (γ x i n).exitPath (W i n)) := by
    intro n
    obtain ⟨K, hK⟩ : ∃ K : Set ℂ,
        K = ⋃ i : Fin 2, (fun w => w + z i) '' closure (points (W i (n + 1))) := ⟨_, rfl⟩
    have hKc : IsCompact K := by
      rw [hK]
      exact isCompact_iUnion fun i =>
        (hWx i (n + 1)).1.2.2.1.image
          (continuous_id.add continuous_const : Continuous fun w : ℂ => w + z i)
    have hKU : K ⊆ points b.U := by
      rw [hK]
      refine iUnion_subset fun i => ?_
      rintro _ ⟨w, hw, rfl⟩
      have := (hWx i (n + 1)).1.2.2.2 hw
      rw [hVpts] at this
      exact this
    obtain ⟨R0, hR0o, hKR, hRU, hRc⟩ :=
      exists_open_between_and_isCompact_closure hKc b.U.isOpen hKU
    obtain ⟨W0, hW0o, hRW, hWU, hWc⟩ :=
      exists_open_between_and_isCompact_closure hRc b.U.isOpen hRU
    obtain ⟨R, hR⟩ : ∃ R : Window, R = ⟨R0, hR0o⟩ := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ W' : Window, W' = ⟨W0, hW0o⟩ := ⟨_, rfl⟩
    have hRp : points R = R0 := by rw [hR]; rfl
    have hW'p : points W' = W0 := by rw [hW']; rfl
    have hRbU : R ≤ b.U := fun w hw => by
      have : w ∈ R0 := by rw [← hRp]; exact hw
      exact hRU (subset_closure this)
    have hKmem : ∀ i, ∀ w ∈ points (W i (n + 1)), w + z i ∈ K := fun i w hw => by
      rw [hK]
      exact mem_iUnion.2 ⟨i, w, subset_closure hw, rfl⟩
    have hARm : ∀ i, MapsTo (fun w => w + z i) (points (A i n)) (points R) := fun i w hw => by
      rw [hRp]; exact hKR (hKmem i w (hAW i n hw))
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fld R → Fin 2 → Curve, Φ = fun g i =>
        rd i n (reduceField p.r
          (pullAdd (U := R) (A i n) (fun w => w + z i) (fun _ => c i) g)) := ⟨_, rfl⟩
    have hd : ∀ (i : Fin 2) (X : Window),
        DifferentiableOn ℂ (fun w : ℂ => w + z i) (points X) := fun i X =>
      (differentiable_id.add_const (z i)).differentiableOn
    have hinj : ∀ (i : Fin 2) (X : Window), InjOn (fun w : ℂ => w + z i) (points X) :=
      fun i X _ _ _ _ e => add_right_cancel e
    have hΦm : Measurable Φ := by
      rw [hΦ]
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable (pullAdd (U := R) (A i n) (fun w => w + z i) (fun _ => c i)) :=
        N25_6.measurable_pullAdd_window (hd i (A i n)) (hinj i (A i n)) (hARm i)
          continuousOn_const
      have h2 : Measurable fun g : Fld R => reduceField p.r
          (pullAdd (U := R) (A i n) (fun w => w + z i) (fun _ => c i) g) :=
        Measurable.comp (g := reduceField (U := A i n) p.r)
          (show Measurable (reduceField (U := A i n) p.r) from fun _ hs => hs) h1
      exact Measurable.comp (g := rd i n) (hrd i n) h2
    have hΦinv : ∀ (g : Fld R) (j : ℤ), Φ (shift g ((j : ℝ) * p.r)) = Φ g := by
      intro g j
      rw [hΦ]
      funext i
      dsimp only
      rw [N21_2.pullAdd_shift_window (hd i (A i n)) (hinj i (A i n)) (hARm i) continuousOn_const]
      exact congrArg (rd i n) (Quot.sound (r := fieldCongr p.r) ⟨j, rfl⟩).symm
    have hRm : Measurable (restrictDist R : Fld ⊤ → Fld R) := measurable_restrictDist R
    have hview : ∀ (i : Fin 2) (H : PlaneField),
        Φ (restrictDist R H) i = rd i n
          ((reduceField p.r (moveField ⊤ (z i) (c i) H)).part (A i n)) := by
      intro i H
      rw [hΦ]
      dsimp only
      have h1 := restrict_moveField_view (U := ⊤) (X := ⊤) (V := R) (A := A i n)
        (z := z i) (c := c i) le_top le_top (fun _ _ => trivial) (hARm i) H
      rw [← h1, N21_2.part_reduce hr le_top (φ := unitTest ⊤) N21_2.mass_unitTest,
        N25_2.restrictField_eq (le_top : A i n ≤ ⊤)]
    have hplane : ∀ᵐ H ∂μ, ∀ i, Φ (restrictDist R H) i = (e i H).exitPath (W i n) := by
      refine ae_all_iff.2 fun i => ?_
      have h1 := ae_of_ae_map (hlaw i).1 ((hlaw i).2.symm ▸ hpl i n)
      refine h1.mono fun H hH => ?_
      refine (hview i H).trans ?_
      rw [hc]
      exact hH
    obtain ⟨G, hG⟩ : ∃ G : Set PlaneField, G = {H |
        (Pairs ⊤ k z θ (fun i => Y i H)).encard ≤ 1 ∧
        (∀ i, Tame (Passage.ray ⊤ (z i) (Y i H) k (θ i))) ∧
        (∀ i, LogProps (e i H) ∧ (e i H).canonical ∧ Continuous (e i H).X) ∧
        (∀ i, ∃ j : ℤ, Y i H = ((e i H).addIndex j).sequence) ∧
        (∀ i, Φ (restrictDist R H) i = (e i H).exitPath (W i n))} := ⟨_, rfl⟩
    have hGae : ∀ᵐ H ∂μ, H ∈ G := by
      filter_upwards [hbound, htame, hray, ae_all_iff.2 hseq, hplane] with H h1 h2 h3 h4 h5
      rw [hG]
      exact ⟨h1, h2, h3, h4, h5⟩
    have hΨ : Measurable fun H : PlaneField => Φ (restrictDist R H) := hΦm.comp hRm
    have hnull : (μ.map fun H => Φ (restrictDist R H))
        ((fun H => Φ (restrictDist R H)) '' G)ᶜ = 0 :=
      image_null μ hΨ (hGae.mono fun H hH => not_not.2 (mem_image_of_mem _ hH))
    obtain ⟨B, hsub, hBm, hB0⟩ := exists_measurable_superset_of_null hnull
    have hS0 : ((wpField p.r).map ModField.rep).map (restrictDist R) (Φ ⁻¹' B) = 0 := by
      rw [← hμ, ← hμdef, Measure.map_apply hRm (hΦm hBm)]
      rw [Measure.map_apply hΨ hBm] at hB0
      exact hB0
    have hlawU : b.law = gffLaw b.U b.m := by
      unfold Background.law
      rw [if_neg hu]
    have hbg : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute :=
      hfit.1.resolve_right fun h => hu h.1
    have hW'ne : (points W').Nonempty := by
      obtain ⟨w, hw⟩ := (hWx 0 (n + 1)).1.1 |> fun h0 => (⟨0, h0⟩ : (points (W 0 (n+1))).Nonempty)
      rw [hW'p]
      exact ⟨w + z 0, hRW (subset_closure (hKR (hKmem 0 w hw)))⟩
    have hproper : (gffLaw b.U b.m).map (restrictDist R) (Φ ⁻¹' B) = 0 := by
      refine proper_read_ac hr (W := W') hbg.1.2 hbg.2.2.1 ?_ ?_ hW'ne ?_ (hΦm hBm) ?_ hS0
      · intro w hw
        have : w ∈ W0 := by rw [← hW'p]; exact hw
        exact hWU (subset_closure this)
      · rw [hW'p]
        exact hWc.isBounded.subset subset_closure
      · refine ⟨by rw [hRp]; exact hRc, ?_⟩
        rw [hRp, hW'p]
        exact hRW
      · intro g j
        show Φ (shift g ((j : ℝ) * p.r)) ∈ B ↔ Φ g ∈ B
        rw [hΦinv]
    have hRb : Measurable (restrictDist R : Fld b.U → Fld R) := measurable_restrictDist R
    have hmem : ∀ᵐ x ∂P, Φ (restrictDist R (h x)) ∉ B := by
      have h1 : ∀ᵐ g ∂(gffLaw b.U b.m), Φ (restrictDist R g) ∉ B := by
        rw [Measure.map_apply hRb (hΦm hBm)] at hproper
        exact measure_eq_zero_iff_ae_notMem.1 hproper
      rw [← hlawU, ← hh.2] at h1
      exact ae_of_ae_map hh.1 h1
    filter_upwards [hmem, hQ] with x hx hxQ
    have himg : Φ (restrictDist R (h x)) ∈ (fun H => Φ (restrictDist R H)) '' G := by
      by_contra hcon
      exact hx (hsub hcon)
    obtain ⟨H, hHG, hHx⟩ := himg
    rw [hG] at hHG
    obtain ⟨h1, h2, h3, h4, h5⟩ := hHG
    refine ⟨H, h1, h2, h3, h4, fun i => ?_⟩
    rw [← h5 i, show Φ (restrictDist R H) = Φ (restrictDist R (h x)) from hHx, ← (hxQ i n).1,
      hΦ]
    dsimp only
    have hXU : MapsTo (fun w => w + z i) (points (V i)) (points b.U) := fun w hw => by
      rw [hVpts] at hw
      exact hw
    rw [restrict_moveField_view (U := b.U) (X := V i) (V := R) (A := A i n)
      (z := z i) (c := c i) hRbU (hAV i n) hXU (hARm i) (h x)]
  -- transport of the two crossings to the plane
  filter_upwards [ae_all_iff.2 hlevel, hQ, ae_all_iff.2 fun i => (hExh i).2, htip]
    with x hxL hxQ hxR hxT
  refine Set.encard_le_one_iff.2 fun q1 q2 hq1 hq2 => ?_
  have hlive : ∀ (i : Fin 2) (s : ℝ),
      (Passage.ray b.U (z i) (γ x i) k (θ i)).localArc s →
        ∀ᶠ n in atTop, s < Ray.endTime (V i) (γ x i) n := by
    intro i s hs
    obtain ⟨d, hd0, hsub, -⟩ := hs
    have h1 : s + d ∈ (Passage.ray b.U (z i) (γ x i) k (θ i)).I :=
      hsub ⟨by linarith, le_rfl⟩
    have h2 : Ray.live (V i) (γ x i) (s + d) := by
      rw [hV]; exact h1
    obtain ⟨n0, hn0⟩ := h2
    refine eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
    have h3 : Ray.endTime (V i) (γ x i) n0 ≤ Ray.endTime (V i) (γ x i) n :=
      (N25_1.consistent_endTime_le_and_eta (hxR i).cons hn).1
    exact lt_of_lt_of_le (by linarith : s < s + d) (le_trans hn0 h3)
  obtain ⟨e1, hc1⟩ := hq1
  obtain ⟨e2, hc2⟩ := hq2
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n,
      q1.1 < Ray.endTime (V 0) (γ x 0) n ∧ q1.2 < Ray.endTime (V 1) (γ x 1) n ∧
      q2.1 < Ray.endTime (V 0) (γ x 0) n ∧ q2.2 < Ray.endTime (V 1) (γ x 1) n :=
    ((hlive 0 _ hc1.1.1).and ((hlive 1 _ hc1.1.2.1).and
      ((hlive 0 _ hc2.1.1).and (hlive 1 _ hc2.1.2.1)))).exists
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hxL n
  have hnear : ∀ (i : Fin 2) (s : ℝ), s < Ray.endTime (V i) (γ x i) n →
      (Passage.ray ⊤ (z i) (Y i H) k (θ i)).pos
        =ᶠ[𝓝 s] (Passage.ray b.U (z i) (γ x i) k (θ i)).pos := by
    intro i s hs
    have hT : (γ x i n).exitTime (W i n) = Ray.endTime (V i) (γ x i) n := by
      rw [hW]; rfl
    have hcan : (γ x i n).canonicalTo ((γ x i n).exitTime (W i n)) := (hxQ i n).2
    have hec := (h3 i).2.1
    have hcont : (e i H) ∈ N20_0.planeCont := by
      have hU : Continuous (e i H).U := continuous_iff_continuousAt.2 fun t =>
        ((hec.2 (t + 1)).1.2.1).continuousAt (Iic_mem_nhds (lt_add_one t))
      have hη : Continuous (e i H).η := continuous_iff_continuousAt.2 fun t =>
        ((hec.2 (t + 1)).1.2.2.1).continuousAt (Iic_mem_nhds (lt_add_one t))
      exact ⟨⟨hU, hη⟩, (h3 i).2.2⟩
    have hpre : (γ x i n).prefixTo ((γ x i n).exitTime (W i n))
        = (e i H).prefixTo ((e i H).exitTime (W i n)) := (h5 i).symm
    obtain ⟨hTe, hno⟩ := N26_1.prefixTo_inj_noLift ((hxR i).cont n).1 hcont hcan.1
      (hec.2 _).1 hcan.2 (hec.2 _).2 hpre
    have heta : ∀ u ≤ (γ x i n).exitTime (W i n), (γ x i n).η u = (e i H).η u := by
      intro u hu'
      have := congrFun (congrArg PlaneRay.η hno) u
      change (γ x i n).η (min ((γ x i n).exitTime (W i n)) u)
        = (e i H).η (min ((e i H).exitTime (W i n)) u) at this
      rwa [← hTe, min_eq_right hu'] at this
    obtain ⟨j, hj⟩ := h4 i
    filter_upwards [Iio_mem_nhds hs] with u hu'
    have hu1 : u ≤ Ray.endTime (V i) (γ x i) n := le_of_lt hu'
    have hplane : (Passage.ray ⊤ (z i) (Y i H) k (θ i)).pos u = (e i H).η u + z i := by
      change Complex.exp (deck 0 (Ray.logPath (around ⊤ (z i)) (Y i H) u)) + z i = _
      rw [N29_1.exp_deck, show around ⊤ (z i) = ⊤ by simp [around], hj,
        logPath_sequence (h3 i).1.toTipProps, N29_1.exp_deck,
        exp_tipLog ((h3 i).1.tip u) ((h3 i).1.ne u)]
    have hdomain : (Passage.ray b.U (z i) (γ x i) k (θ i)).pos u = (γ x i n).η u + z i := by
      change Complex.exp (deck 0 (Ray.logPath (around b.U (z i)) (γ x i) u)) + z i = _
      have hlv : Ray.live (around b.U (z i)) (γ x i) u := by
        refine ⟨n, ?_⟩
        rw [hV] at hu1; exact hu1
      rw [N29_1.exp_deck, hxT i u hlv]
      change (Ray.atClock (around b.U (z i)) (γ x i) u).η u + z i = _
      have hVi : around b.U (z i) = V i := by rw [hV]
      rw [hVi]
      have hlvV : ∃ n, u ≤ Ray.endTime (V i) (γ x i) n := ⟨n, hu1⟩
      have hn0 : sInf {n | u ≤ Ray.endTime (V i) (γ x i) n} ≤ n := Nat.sInf_le hu1
      have hmem : u ≤ Ray.endTime (V i) (γ x i)
          (sInf {n | u ≤ Ray.endTime (V i) (γ x i) n}) := Nat.sInf_mem hlvV
      have h6 := N25_1.eta_eq_of_consistent (hxR i).cons hn0 hmem
      change (γ x i (sInf {n | u ≤ Ray.endTime (V i) (γ x i) n})).η (min u u) + z i = _
      rw [min_self, h6]
    rw [hplane, hdomain, heta u (hT ▸ hu1)]
  have htr : ∀ (q : ℝ × ℝ) (f : Side),
      (Passage.ray b.U (z 0) (γ x 0) k (θ 0)).crossesAt
        (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) q.1 q.2 f →
      q.1 < Ray.endTime (V 0) (γ x 0) n → q.2 < Ray.endTime (V 1) (γ x 1) n →
      q ∈ Pairs ⊤ k z θ (fun i => Y i H) := fun q f hq ha hb =>
    ⟨f, crossesAt_transfer (hnear 0 _ ha) (hnear 1 _ hb) ((h2 0).arcs _) ((h2 1).arcs _) hq⟩
  exact Set.encard_le_one_iff.1 h1 q1 q2 (htr q1 e1 hc1 hn1 hn2) (htr q2 e2 hc2 hn3 hn4)

end IGBlueprint.Lib.N29_11
