import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N22_1EntranceAbsolute
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N28_4PathLimit
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical NNReal

/-! Node 29.7, terminal field: the measurable ground ray and its cuts. -/
namespace IGBlueprint.Lib.N29_7.Setup
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric InteractingSLE.GFF

/-- Plane rays with continuous paths. -/
abbrev Cont := {a : PlaneRay // a ∈ N20_0.planeCont}

/-- The cut of a continuous ray at the integer time `n`. -/
def cut (n : ℕ) (a : Cont) : Cont :=
  ⟨a.1.absolute n,
    ⟨⟨a.2.1.1.comp (continuous_const.min continuous_id),
      a.2.1.2.comp (continuous_const.min continuous_id)⟩,
      a.2.2.comp (continuous_const.min continuous_id)⟩⟩

theorem measurable_cut (n : ℕ) : Measurable (cut n) :=
  (N22_1.measurable_absolute_cont measurable_subtype_coe (fun a : Cont => a.2)
    measurable_const).subtype_mk

theorem cut_cut {m n : ℕ} (h : m ≤ n) (a : Cont) : cut m (cut n a) = cut m a := by
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  refine Subtype.ext ?_
  change (a.1.absolute n).absolute m = a.1.absolute m
  unfold PlaneRay.absolute
  congr 1
  all_goals
    funext u
    simp only [Function.comp_apply]
    rw [min_eq_right ((min_le_left (m : ℝ) u).trans h')]

theorem comap_le_iSup_cut {Ω : Type} (G : Ω → Cont) :
    MeasurableSpace.comap G inferInstance
      ≤ ⨆ n, MeasurableSpace.comap (cut n ∘ G) inferInstance := by
  have key : @Measurable Ω Cont (⨆ n, MeasurableSpace.comap (cut n ∘ G) inferInstance) _ G := by
    letI : MeasurableSpace Ω := ⨆ n, MeasurableSpace.comap (cut n ∘ G) inferInstance
    have hn (n : ℕ) : Measurable fun x => (cut n (G x)).1 :=
      measurable_subtype_coe.comp (Measurable.of_comap_le (le_iSup
        (fun k => MeasurableSpace.comap (cut k ∘ G) inferInstance) n))
    have hobs : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
        decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
      comap_measurable _
    have hU (u : ℝ) : Measurable fun x => (G x).1.U u := by
      have e : (fun x => (G x).1.U u) = fun x => (cut ⌈u⌉₊ (G x)).1.U u := by
        funext x
        change _ = (G x).1.U (min (⌈u⌉₊ : ℝ) u)
        rw [min_eq_right (Nat.le_ceil u)]
      rw [e]
      exact (measurable_pi_apply u).comp ((measurable_fst.comp hobs).comp (hn _))
    have hX (u : ℝ) : Measurable fun x => (G x).1.X u := by
      have e : (fun x => (G x).1.X u) = fun x => (cut ⌈u⌉₊ (G x)).1.X u := by
        funext x
        change _ = (G x).1.X (min (⌈u⌉₊ : ℝ) u)
        rw [min_eq_right (Nat.le_ceil u)]
      rw [e]
      exact (measurable_pi_apply u).comp
        ((measurable_fst.comp (measurable_snd.comp hobs)).comp (hn _))
    have hη (u : ℝ) : Measurable fun x => (G x).1.η u := by
      have e : (fun x => (G x).1.η u) = fun x => (cut ⌈u⌉₊ (G x)).1.η u := by
        funext x
        change _ = (G x).1.η (min (⌈u⌉₊ : ℝ) u)
        rw [min_eq_right (Nat.le_ceil u)]
      rw [e]
      exact (measurable_pi_apply u).comp
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs))).comp (hn _))
    refine measurable_comap_iff.2 (measurable_comap_iff.2 ?_)
    have h1 : (fun x => decide (Continuous (G x).1.U ∧ Continuous (G x).1.η))
        = fun _ => true := funext fun x => decide_eq_true (G x).2.1
    have h2 : (fun x => decide (Continuous (G x).1.X)) = fun _ => true :=
      funext fun x => decide_eq_true (G x).2.2
    have h1m : Measurable fun x => decide (Continuous (G x).1.U ∧ Continuous (G x).1.η) := by
      rw [h1]; exact measurable_const
    have h2m : Measurable fun x => decide (Continuous (G x).1.X) := by
      rw [h2]; exact measurable_const
    exact (measurable_pi_iff.2 hU).prodMk ((measurable_pi_iff.2 hX).prodMk
      ((measurable_pi_iff.2 hη).prodMk (h1m.prodMk h2m)))
  exact key.comap_le

/-- Recover a ray from its sequence of exit prefixes. -/
def recover (y : Ray) : PlaneRay :=
  decodePlane (encodeRealPath (fun u => limUnder atTop fun n => (y n).U u),
    encodeRealPath (fun u => limUnder atTop fun n => (y n).X u),
    encodeRealPath (fun u => limUnder atTop fun n => ((y n).η u).re),
    encodeRealPath (fun u => limUnder atTop fun n => ((y n).η u).im))

theorem recover_mem (y : Ray) : recover y ∈ N20_0.planeCont := decodePlane_cont _

theorem measurable_recover : Measurable recover := by
  have hobs : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
      decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  have hlim (f : ℝ → ℕ → Ray → ℝ) (hf : ∀ u n, Measurable (f u n)) :
      Measurable fun y => encodeRealPath (fun u => limUnder atTop fun n => f u n y) :=
    measurable_encodeRealPath.comp (measurable_pi_iff.2 fun u =>
      (StronglyMeasurable.limUnder (l := atTop) fun n => (hf u n).stronglyMeasurable).measurable)
  have hU (u : ℝ) (n : ℕ) : Measurable fun y : Ray => (y n).U u :=
    ((measurable_pi_apply u).comp (measurable_fst.comp hobs)).comp (measurable_pi_apply n)
  have hX (u : ℝ) (n : ℕ) : Measurable fun y : Ray => (y n).X u :=
    ((measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp hobs))).comp
      (measurable_pi_apply n)
  have hη (u : ℝ) (n : ℕ) : Measurable fun y : Ray => (y n).η u :=
    ((measurable_pi_apply u).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs)))).comp
      (measurable_pi_apply n)
  exact measurable_decodePlane.comp ((hlim (fun u n y => (y n).U u) hU).prodMk
    ((hlim (fun u n y => (y n).X u) hX).prodMk
      ((hlim (fun u n y => ((y n).η u).re) fun u n => Complex.measurable_re.comp (hη u n)).prodMk
        (hlim (fun u n y => ((y n).η u).im) fun u n => Complex.measurable_im.comp (hη u n)))))

theorem recover_sequence {e : PlaneRay} (he : e.generated) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (j : ℤ) (hm : e.addIndex j ∈ N20_0.planeCont) :
    recover (e.addIndex j).sequence = e.addIndex j := by
  have hT := N28_4.tendsto_exitTime he hc h0
  set a := e.addIndex j with ha
  have hev (u : ℝ) : ∀ᶠ n in atTop, u ≤ e.exitTime (exhauster ⊤ n) := hT.eventually_ge_atTop u
  have hseq (n : ℕ) : a.sequence n = a.absolute (e.exitTime (exhauster ⊤ n)) := rfl
  have hl {β : Type} [TopologicalSpace β] [T2Space β] [Nonempty β]
      (f : PlaneRay → ℝ → β) (g : ℝ → β)
      (h : ∀ u T, u ≤ T → f (a.absolute T) u = g u) :
      (fun u => limUnder atTop fun n => f (a.sequence n) u) = g := by
    funext u
    refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [hev u] with n hn
    rw [hseq]
    exact h u _ hn
  have h1 := hl (fun b u => b.U u) a.U fun u T h => by
    change a.U (min T u) = a.U u
    rw [min_eq_right h]
  have h2 := hl (fun b u => b.X u) a.X fun u T h => by
    change a.X (min T u) = a.X u
    rw [min_eq_right h]
  have h3 := hl (fun b u => (b.η u).re) (fun u => (a.η u).re) fun u T h => by
    change (a.η (min T u)).re = (a.η u).re
    rw [min_eq_right h]
  have h4 := hl (fun b u => (b.η u).im) (fun u => (a.η u).im) fun u T h => by
    change (a.η (min T u)).im = (a.η u).im
    rw [min_eq_right h]
  unfold recover
  rw [h1, h2, h3, h4]
  exact decodePlane_encode hm

/-- The sampled rays have their banks at every time. -/
theorem ae_hasBanks (p : Seed) (hp : p.good) : ∀ᵐ a ∂p.rayLaw, ∀ t, a.hasBanks p t := by
  have hsrc : ∀ᵐ a ∂p.rayLaw, a ∈ N20_0.planeCont :=
    (N21_3.rayLaw_planeLaw p hp).2.1.mono fun a ha =>
      ⟨N20_0.continuous_of_generated ha.1, ha.2.1⟩
  obtain ⟨Q, hQ, F, -, hJoin, -, -, -, hbanks, -⟩ := N22_1.exists_absolute_entrance_data p hp
  have hfm : Measurable fun x : EntranceSample => (entranceJoin p x).1 :=
    measurable_fst.comp (measurable_entranceJoin p)
  have hAE : ∀ᵐ x ∂Q, (entranceJoin p x).1 ∈ N20_0.planeCont :=
    ae_of_ae_map hfm.aemeasurable (hJoin.symm ▸ hsrc)
  let f := fun x : EntranceSample => encodePlane (entranceJoin p x).1
  have hf : Measurable f := measurable_encodePlane.comp hfm
  have h1 : ∀ᵐ x ∂Q, ∀ t, (decodePlane (f x)).hasBanks p t := by
    filter_upwards [hbanks, hAE] with x hx hc
    change ∀ t, (decodePlane (encodePlane _)).hasBanks p t
    rwa [decodePlane_encode hc]
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _ => PlaneCode × DiskField) (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  have h2 := ae_map_pred_standard (P := Q) (p := fun c => ∀ t, (decodePlane c).hasBanks p t) hf h1
  have h3 : Q.map f = p.rayLaw.map encodePlane := by
    rw [← hJoin, Measure.map_map measurable_encodePlane hfm]
    rfl
  rw [h3] at h2
  filter_upwards [ae_of_ae_map measurable_encodePlane.aemeasurable h2, hsrc] with a ha hc
  rwa [decodePlane_encode hc] at ha

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- The measurable ground ray of a conic pair. -/
theorem cut_data (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∃ G : Ω → Cont, Measurable G ∧ ∀ᵐ x ∂P,
      (∃ e : PlaneRay, e.generated ∧ N29_1.LogProps e ∧ ∃ j : ℤ, (G x).1 = e.addIndex j) ∧
      (∀ t, (G x).1.hasBanks p t) ∧
      (γ x 0).ground = (G x).1.sequence ∧
      recover (γ x 0).ground = (G x).1 ∧
      (recover (γ x 0)).index 0 = -((γ x 0).groundIndex) ∧
      ∀ t : ℝ, 0 ≤ t →
        (-((Ray.atClock ⊤ (γ x 0) t).index 0) = (γ x 0).groundIndex) ∧
        (Ray.atClock ⊤ (γ x 0) t).addIndex ((γ x 0).groundIndex) = (G x).1.absolute t := by
  have : IsProbabilityMeasure P := hg.2.1
  have hS := hg.2.2.2.1 0
  simp only [RaySample, Background.plane, ↓reduceIte,
    N34_3.moveField_zero_eq_shift] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  have hem : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
  have hmap : P.map e = p.rayLaw := by
    have h1 : (P.map fun x => (e x, reduceField p.r (shift (h x) (θ 0 * p.σ)))).map Prod.fst
        = P.map e := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
      rfl
    rw [← h1, hlaw.2, N24_5.map_fst_entrance hp]
  have hlaw1 : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X :=
    (N21_3.rayLaw_planeLaw p hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
  have hsrc : ∀ᵐ x ∂P, (e x).generated ∧ Continuous (e x).X :=
    ae_of_ae_map hem (hmap.symm ▸ hlaw1)
  have hlog : ∀ᵐ x ∂P, N29_1.LogProps (e x) :=
    ae_of_ae_map hem (hmap.symm ▸ N29_1.ae_logProps hp hk)
  have hbk : ∀ᵐ x ∂P, ∀ t, (e x).hasBanks p t :=
    ae_of_ae_map hem (hmap.symm ▸ ae_hasBanks p hp)
  -- the measurable representative
  set em := hem.mk e with hemdef
  have hemm : Measurable em := hem.measurable_mk
  have hi : Measurable fun x => -(em x).index 0 :=
    ((N27_5.measurable_planeIndex 0).comp hemm).neg
  have hb : Measurable fun x => (em x).addIndex (-(em x).index 0) :=
    N26_1.measurable_addIndex.comp (hemm.prodMk hi)
  let G : Ω → Cont := fun x =>
    ⟨decodePlane (encodePlane ((em x).addIndex (-(em x).index 0))), decodePlane_cont _⟩
  have hGm : Measurable G :=
    (measurable_decodePlane.comp (measurable_encodePlane.comp hb)).subtype_mk
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hsrc, hlog, hbk, hseq, hem.ae_eq_mk] with x hx hl hbx hs hm
  set a := e x with ha
  obtain ⟨i, -, hγ⟩ := hs
  set j : ℤ := -a.index 0 with hj
  have hcont := N20_0.continuous_of_generated hx.1
  have hmem : a.addIndex j ∈ N20_0.planeCont :=
    ⟨⟨hcont.1.add continuous_const, hcont.2⟩, hx.2⟩
  have hG : (G x).1 = a.addIndex j := by
    change decodePlane (encodePlane ((em x).addIndex (-(em x).index 0))) = _
    rw [show em x = a from hm.symm]
    exact decodePlane_encode hmem
  have hclock (t : ℝ) : Ray.atClock ⊤ (γ x 0) t = (a.addIndex i).absolute t := by
    rw [hγ]
    exact Cuts.atClock_sequence hl.toTipProps i t
  have hidx (t : ℝ) (ht : 0 ≤ t) :
      (Ray.atClock ⊤ (γ x 0) t).index 0 = a.index 0 + i := by
    rw [hclock, Cuts.index_absolute _ ht, N26_1.index_addIndex]
  have hgi : (γ x 0).groundIndex = -(a.index 0 + i) := by
    change -((Ray.atClock ⊤ (γ x 0) 0).index 0) = _
    rw [hidx 0 le_rfl]
  have hground : (γ x 0).ground = (a.addIndex j).sequence := by
    change Ray.addIndex (γ x 0) (γ x 0).groundIndex = _
    rw [hgi, hγ, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    congr 2
    omega
  have hmemi : a.addIndex i ∈ N20_0.planeCont :=
    ⟨⟨hcont.1.add continuous_const, hcont.2⟩, hx.2⟩
  have hfull : recover (γ x 0) = a.addIndex i := by
    rw [hγ]
    exact recover_sequence hx.1 hl.toTipProps.cont hl.toTipProps.zero i hmemi
  refine ⟨⟨a, hx.1, hl, j, hG⟩, fun t => ?_, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [hG]
    have h0 := (hx.1 t).1
    have h1 := (hx.1 t).2.2.1
    exact (N26_1.addIndex_hasBanks_and_mean hp j (N21_3.isClosed_trace a t h0 h1) (hbx t)).1
  · rw [hG]; exact hground
  · rw [hG, hground]
    exact recover_sequence hx.1 hl.toTipProps.cont hl.toTipProps.zero j hmem
  · rw [hfull, N26_1.index_addIndex, hgi]
    omega
  · rw [hidx t ht, hgi]
  · rw [hG, hclock, hgi]
    unfold PlaneRay.addIndex PlaneRay.absolute
    congr 1
    funext u
    simp only [Function.comp_apply, hj]
    push_cast
    ring

end IGBlueprint.Lib.N29_7.Setup
