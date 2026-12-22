import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.OnGood
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1RouteReader
import Mathlib.Probability.Kernel.CompProdEqIff
import LQGMetric.Field.StandardBorelRange

/-!
# 27.1, piece 12c in the plane case

For the plane background the label kernel, read at the first exit from a window, is the seam kernel
evaluated on the moved field. The identity of laws is read off the unpinned whole-plane sampler
restricted to one period of the field, and the regularity of the rays is proved on the entrance
sample space, which is standard Borel, and carried to the kernel through plane codes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2 N21_2

namespace Items

namespace Transfer

local instance planeCodeSeqSpace : MeasurableSpace (ℕ → N21_2.PlaneCode) :=
  @MeasurableSpace.pi ℕ (fun _ => N21_2.PlaneCode) (fun _ => inferInstance)

/-! ## Rays -/

private theorem planeContinuous_of_mem {e : PlaneRay} (he : e ∈ N20_0.planeCont) :
    N20_0.planeContinuous e = e := by
  unfold N20_0.planeContinuous
  rw [if_pos he]

private theorem absolute_mem {a : PlaneRay} (ha : a ∈ N20_0.planeCont) (s : ℝ) :
    a.absolute s ∈ N20_0.planeCont := by
  have h1 : Continuous a.U := ha.1.1
  have h2 : Continuous a.η := ha.1.2
  have h3 : Continuous a.X := ha.2
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> unfold PlaneRay.absolute <;> dsimp only <;> fun_prop

private theorem absolute_tendsto {a : PlaneRay} (h0 : Tendsto a.η atBot (𝓝 0)) (s : ℝ) :
    Tendsto (a.absolute s).η atBot (𝓝 0) := by
  refine h0.congr' ?_
  filter_upwards [eventually_le_atBot s] with t ht
  simp [PlaneRay.absolute, min_eq_left ht, min_eq_right ht]

private theorem first_hit {f : PlaneRay} {B : Window} (hc : Continuous f.η)
    (h0 : Tendsto f.η atBot (𝓝 0)) (h0B : (0:ℂ) ∈ points B) (hex : ∃ t, f.η t ∉ points B) :
    f.η (f.exitTime B) ∉ points B ∧ ∀ u < f.exitTime B, f.η u ∈ points B := by
  have hS : IsClosed {s | f.η s ∉ points B} := (B.isOpen.preimage hc).isClosed_compl
  have hb : BddBelow {s | f.η s ∉ points B} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (B.isOpen.mem_nhds h0B))
    exact ⟨a, fun s hs => le_of_not_ge fun h => hs (ha s h)⟩
  have hmem := hS.csInf_mem hex hb
  refine ⟨hmem, fun u hu => ?_⟩
  by_contra h
  exact (not_lt.2 (csInf_le hb h)) hu

/-- Leaving a larger window first and then a smaller one changes nothing. -/
private theorem exit_exit {f : PlaneRay} {B E : Window} (hc : Continuous f.η)
    (h0 : Tendsto f.η atBot (𝓝 0)) (h0B : (0:ℂ) ∈ points B) (hBE : points B ⊆ points E)
    (hE : ∃ t, f.η t ∉ points E) : (f.exitRay E).exitRay B = f.exitRay B := by
  obtain ⟨t, ht⟩ := hE
  have hB := first_hit hc h0 h0B ⟨t, fun h => ht (hBE h)⟩
  have hEh := first_hit hc h0 (hBE h0B) ⟨t, ht⟩
  have hle : f.exitTime B ≤ f.exitTime E := by
    by_contra! hn
    exact hEh.1 (hBE (hB.2 _ hn))
  have htime : (f.exitRay E).exitTime B = f.exitTime B :=
    exitTime_absolute_of_first hle hB.1 hB.2
  change (f.exitRay E).absolute ((f.exitRay E).exitTime B) = f.exitRay B
  rw [htime]
  simp only [PlaneRay.exitRay, absolute_absolute, min_eq_right hle, min_eq_left hle]

private theorem lift_facts {e : PlaneRay} (he : e.generated) (hec : e ∈ N20_0.planeCont) (j : ℤ) :
    e.addIndex j ∈ N20_0.planeCont ∧ Tendsto (e.addIndex j).η atBot (𝓝 0) ∧
      (∀ n, ∃ t, (e.addIndex j).η t ∉ points (exhauster ⊤ n)) ∧
      ∀ t, (e.addIndex j).atTip t := by
  have hE := N29_1.exhauster_top
  refine ⟨liftRay_cont hec j, (he 0).1, fun n => ?_, fun t => ?_⟩
  · show ∃ t, e.η t ∉ points (exhauster ⊤ n)
    exact generated_has_exit he (hE.1 n).1.1 ((hE.1 n).1.2.2.1.isBounded.subset subset_closure)
  · have h := N24_5Ray.atTip_of_generated he t
    have hw : (e.addIndex j).w t = e.w t := by
      unfold PlaneRay.w
      rw [show fracTurn ((e.addIndex j).U t) = fracTurn (e.U t) from liftRay_frac e j t]
    refine ⟨h.1, ?_⟩
    show e.inv t (cpt ((e.addIndex j).w t)) = pt (e.η t)
    rw [hw]
    exact h.2

private theorem window_in_exhauster {B : Window} (hBc : IsCompact (closure (points B))) :
    {j | closure (points B) ⊆ points (exhauster ⊤ j)}.Nonempty := by
  have hE := N29_1.exhauster_top
  have hmono : Monotone fun n => points (exhauster ⊤ n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hE.1 n).2.2
  refine hBc.elim_directed_cover (fun n => points (exhauster ⊤ n))
    (fun n => (exhauster ⊤ n).isOpen) ?_ hmono.directed_le
  rw [hE.2]
  exact fun x _ => mem_univ x

private theorem read_sequence (z : ℂ) {B : Window} (h0B : (0:ℂ) ∈ points B)
    (hBc : IsCompact (closure (points B))) {f : PlaneRay} (hc : Continuous f.η)
    (h0 : Tendsto f.η atBot (𝓝 0)) (hex : ∀ n, ∃ t, f.η t ∉ points (exhauster ⊤ n)) :
    exitRead ⊤ z B f.sequence = f.exitRay B := by
  have hA : around ⊤ z = ⊤ := by simp [around]
  have hne := window_in_exhauster hBc
  unfold exitRead
  simp only [hA]
  exact exit_exit hc h0 h0B (subset_closure.trans (Nat.sInf_mem hne)) (hex _)

private theorem regular_sequence (z : ℂ) {e : PlaneRay} (he : e.generated)
    (hec : e ∈ N20_0.planeCont) (hlog : N29_1.LogProps e ∧ Continuous e.tipLog) (j : ℤ) :
    regular ⊤ z (e.addIndex j).sequence ∧ ∀ n, (e.addIndex j).sequence n ∈ N20_0.planeCont := by
  have hE := N29_1.exhauster_top
  obtain ⟨hfc, hf0, hex, htip⟩ := lift_facts he hec j
  have hfη : Continuous (e.addIndex j).η := hfc.1.2
  have h0E (n : ℕ) : (0:ℂ) ∈ points (exhauster ⊤ n) := (hE.1 n).1.1
  have hstop (n : ℕ) := exitRay_stopped_of_hit (h0E n) hfη hf0 (hex n)
  have hmem (n : ℕ) : (e.addIndex j).sequence n ∈ N20_0.planeCont := absolute_mem hfc _
  have htend (n : ℕ) : Tendsto ((e.addIndex j).sequence n).η atBot (𝓝 0) := absolute_tendsto hf0 _
  have hcons : Ray.consistent (exhauster ⊤) (e.addIndex j).sequence := fun n =>
    ⟨(hstop n).2,
      exit_exit hfη hf0 (h0E n) (subset_closure.trans (hE.1 n).2.2) (hex (n+1))⟩
  have hr (n : ℕ) : (e.addIndex j).sequence n ∈ N20_0.planeCont ∧
      Tendsto ((e.addIndex j).sequence n).η atBot (𝓝 0) := ⟨hmem n, htend n⟩
  have hA : around ⊤ z = ⊤ := by simp [around]
  refine ⟨?_, hmem⟩
  unfold regular
  simp only [hA]
  refine ⟨hE, hcons, hr, fun t ht => ?_, ?_⟩
  · have ht0 : t ≤ Ray.endTime ⊤ (e.addIndex j).sequence
        (sInf {n | t ≤ Ray.endTime ⊤ (e.addIndex j).sequence n}) := Nat.sInf_mem ht
    set n0 := sInf {n | t ≤ Ray.endTime ⊤ (e.addIndex j).sequence n} with hn0
    have htime : Ray.endTime ⊤ (e.addIndex j).sequence n0
        = (e.addIndex j).exitTime (exhauster ⊤ n0) := (hstop n0).1
    have htn : t ≤ (e.addIndex j).exitTime (exhauster ⊤ n0) := htime ▸ ht0
    have hclk : Ray.atClock ⊤ (e.addIndex j).sequence t = (e.addIndex j).absolute t := by
      change ((e.addIndex j).absolute ((e.addIndex j).exitTime (exhauster ⊤ n0))).absolute t
        = (e.addIndex j).absolute t
      simp only [absolute_absolute, min_eq_right htn, min_eq_left htn]
    rw [hclk]
    have htr : ((e.addIndex j).absolute t).trace t = (e.addIndex j).trace t := by
      rw [trace_absolute, min_self]
    have hinv : ((e.addIndex j).absolute t).inv t = (e.addIndex j).inv t := by
      unfold PlaneRay.inv
      rw [htr]
    have hw : ((e.addIndex j).absolute t).w t = (e.addIndex j).w t := by
      unfold PlaneRay.w
      simp [PlaneRay.absolute]
    have hη : ((e.addIndex j).absolute t).η t = (e.addIndex j).η t := by
      simp [PlaneRay.absolute]
    refine ⟨?_, ?_⟩
    · rw [htr, hinv]
      exact (htip t).1
    · rw [hinv, hw, hη]
      exact (htip t).2
  · exact ClockLog (fun n => StageOrder hE hcons hr n) hE
      (fun n => ⟨e, j, hlog.1, hlog.2, rfl⟩)

private theorem ae_entrance_good (p : Seed) (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont ∧
      (N29_1.LogProps q.1 ∧ Continuous q.1.tipLog) := by
  have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
    ae_of_ae_map measurable_fst.aemeasurable
      (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono fun _ h => h.2.1)
  have hL : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
    ae_of_ae_map (p := fun a => N29_1.LogProps a ∧ Continuous a.tipLog)
      measurable_fst.aemeasurable (by
        rw [N24_5.map_fst_entrance hp]
        exact (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq))
  filter_upwards [(N24_5.isEntrance hp).2.2.1, hX, hL] with q hq' hXq hLq
  have hgen : q.1.generated := fun t => (hq'.2 t).1
  exact ⟨hgen,
    ⟨⟨N24_5.continuous_U_of_generated hgen, N24_5.continuous_η_of_generated hgen⟩, hXq⟩, hLq⟩

/-! ## Fields and kernels -/

private theorem move_move (z : ℂ) (c : ℝ) (g : PlaneField) :
    moveField ⊤ (-z) (-c) (moveField ⊤ z c g) = g := by
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun w => w + z) (g := fun w => w + -z)
    (a := fun _ => c) (b := fun _ => -c)
    (differentiable_id.add_const z).differentiableOn (add_left_injective z).injOn
    (fun _ _ => mem_univ _) continuousOn_const
    (differentiable_id.add_const (-z)).differentiableOn (add_left_injective (-z)).injOn
    (fun _ _ => mem_univ _) continuousOn_const]
  have e1 : (fun w : ℂ => w + z) ∘ (fun w : ℂ => w + -z) = id := by
    funext w
    simp
  have e2 : (fun w : ℂ => (fun _ : ℂ => c) ((fun w : ℂ => w + -z) w) + (fun _ : ℂ => -c) w)
      = fun _ => 0 := by
    funext w
    simp
  rw [e1, e2, pullAdd_id_restrict le_rfl, restrictField_self]

private theorem given_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {γ : Ω → ℕ → Ray} {K : Kernel PlaneField (ℕ → Ray)} (hK : Given P h γ K)
    {S : Set (ℕ → Ray)} (hS : MeasurableSet S) (hγ : ∀ᵐ x ∂P, γ x ∈ S) :
    ∀ᵐ g ∂P.map h, ∀ᵐ w ∂K g, w ∈ S := by
  have h0 : P {x | h x ∈ (univ : Set PlaneField) ∧ γ x ∈ Sᶜ} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hγ.mono fun x hx => ?_)
    exact fun h => h.2 hx
  rw [hK.2.2.2.2 univ Sᶜ MeasurableSet.univ hS.compl, preimage_univ, Measure.restrict_univ,
    lintegral_eq_zero_iff' (f := fun x => K (h x) Sᶜ)
      ((Kernel.measurable_coe K hS.compl).comp_aemeasurable hK.1)] at h0
  have hm : MeasurableSet {g : PlaneField | K g Sᶜ = 0} :=
    measurableSet_eq_fun (Kernel.measurable_coe K hS.compl) measurable_const
  have h1 : ∀ᵐ g ∂P.map h, K g Sᶜ = 0 := (ae_map_iff hK.1 hm).2 h0
  exact h1.mono fun g hg => mem_ae_iff.2 hg

/-! ## The plane case -/

private theorem core {k : ℝ} (hk : flowing k) (ten : I10) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {zl : ℂ} {c : ℝ}
    {h : Ω → PlaneField} {γ : Ω → ℕ → Ray} (l : ℕ) (hh : AEMeasurable h P)
    (hunit : ∀ᵐ x ∂P, h x (unitTest ⊤) ∈ Ico 0 (Seed.flow k 0 0).r)
    {e : Ω → PlaneRay}
    (heLaw : HasLawOn P
      (fun x => (e x, reduceField (Seed.flow k 0 0).r (moveField ⊤ zl c (h x))))
      (entrance (Seed.flow k 0 0)))
    (hseq : ∀ᵐ x ∂P, ∃ i : ℤ,
      ((e x).addIndex i).aligned (Seed.flow k 0 0) (moveField ⊤ zl c (h x)) ∧
      γ x l = ((e x).addIndex i).sequence)
    (K : Kernel PlaneField (ℕ → Ray)) [IsMarkovKernel K] (hK : Given P h γ K)
    {B O : Window} (hB : exitWindow B O) (hO : IsCompact (closure (points O))) :
    ∃ K' : Kernel (Fld O) PlaneRay, seam k B O K' ∧
      ∀ᵐ g ∂P.map h,
        linked ⊤ zl ((K g).map (fun v => v l)) B (K' (moveField O zl c g)) := by
  set p0 : Seed := Seed.flow k 0 0 with hp0def
  have hp0 : p0.good := N27_1.flow_good' hk
  have hq : p0.q < 4 := by simpa [hp0def, Seed.flow] using hk.2
  have hr : 0 < p0.r := N21_2.seed_r_pos hp0
  have h0B : (0:ℂ) ∈ points B := hB.1
  have hBc : IsCompact (closure (points B)) := hB.2.2.1
  -- the unpinned sampler and its seam kernel
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  have hh_norm : IsNormalizedWPGFF (GermSplit.gsRec h₀) P₀ := GermSplit.isNormalized_gsRec hh₀
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, hMarg, -, hCan, hGiven⟩ :=
    N22_1.exists_absolute_law_with_lift p0 hp0 hh_norm.1
  have hAl := N25_1.entrance_aligned_of_absolute_law p0 hp0 Q F hF hJoin hRed hGiven
  have hlawJ := N22_1.absolute_exit_from_law p0 hp0 hB hh_norm.1 Q F hF hMarg hCan hGiven
  set S0 : Measure (N21_2.EntranceSample × ℤ) :=
    ENNReal.ofReal p0.r • (Q.prod (Measure.count : Measure ℤ)) with hS0def
  set g0 : N21_2.EntranceSample × ℤ → PlaneRay × PlaneField := fun x =>
    ((absoluteSampler p0 F x).1.exitRay B, (absoluteSampler p0 F x).2) with hg0def
  set J : Measure (PlaneRay × PlaneField) := S0.map g0 with hJdef
  have hI : Measurable (absoluteSampler p0 F) := measurable_absoluteSampler p0 hF
  have hcont (x : N21_2.EntranceSample × ℤ) : (absoluteSampler p0 F x).1 ∈ N20_0.planeCont :=
    liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _
  have hg0 : Measurable g0 := by
    have hex : Measurable (fun x => (absoluteSampler p0 F x).1.exitRay B) := by
      have h1 : Measurable
          (fun x => (N20_0.planeContinuous (absoluteSampler p0 F x).1).exitRay B) :=
        (N22_1.measurable_exitRay_version B).comp (measurable_fst.comp hI)
      have heq : (fun x => (absoluteSampler p0 F x).1.exitRay B)
          = fun x => (N20_0.planeContinuous (absoluteSampler p0 F x).1).exitRay B :=
        funext fun x => by rw [planeContinuous_of_mem (hcont x)]
      rw [heq]
      exact h1
    exact hex.prodMk (measurable_snd.comp hI)
  obtain ⟨K', hK'm, hK'J, hK'seam⟩ := ten hh_norm hp0 hB hO hlawJ.1 hlawJ.2
  refine ⟨K', ⟨hK'm, hK'seam⟩, ?_⟩
  have := hK'm
  -- the lift of the entrance law with the aligned index, normalised to one period
  obtain ⟨G, hGm, hGae, hG⟩ := OnGood.exists_good (ae_entrance_good p0 hp0 hq)
  obtain ⟨Jx, hJxm, hJx⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp0
  have hrep : Measurable fun x : WPField p0.r => x.rep := N21_2.measurable_rep hr
  let s : G → ℤ := fun q => Jx (⟨q.1.1, (hG q.1 q.2).1⟩, q.1.2.rep)
  have hsm : Measurable s :=
    hJxm.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
  set N : PlaneField → PlaneField := moveField ⊤ (-zl) (-c) with hNdef
  have hNm : Measurable N := N25_1.measurable_moveField _ _ (fun _ _ => mem_univ _)
  have hNM (g : PlaneField) : N (moveField ⊤ zl c g) = g := move_move zl c g
  have hev : Measurable (fun g : PlaneField => g (unitTest ⊤)) :=
    (measurable_distOn_iff.1 measurable_id) _
  let mm : PlanePair p0 → ℤ := fun q => -⌊(N q.2.rep) (unitTest ⊤) / p0.r⌋
  have hmm : Measurable mm :=
    (Int.measurable_floor.comp
      ((hev.comp (hNm.comp (hrep.comp measurable_snd))).div_const p0.r)).neg
  have hmmr : Measurable fun q : PlanePair p0 => (mm q : ℝ) * p0.r :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hmm).mul_const p0.r
  have hlift (W : Window) :
      Measurable (fun q : G => (q.1.1.addIndex (s q + mm q.1)).exitRay W) := by
    have hidx : Measurable (fun q : G => s q + mm q.1) :=
      hsm.add (hmm.comp measurable_subtype_coe)
    have hadd : Measurable (fun q : G => q.1.1.addIndex (s q + mm q.1)) := by
      have heq : (fun q : G => q.1.1.addIndex (s q + mm q.1))
          = fun q : G => liftRay q.1.1 (s q + mm q.1) := rfl
      rw [heq]
      exact measurable_liftRay (measurable_fst.comp measurable_subtype_coe)
        (fun q => (hG q.1 q.2).2.1) hidx
    have h1 : Measurable
        (fun q : G => (N20_0.planeContinuous (q.1.1.addIndex (s q + mm q.1))).exitRay W) :=
      (N22_1.measurable_exitRay_version W).comp hadd
    have heq : (fun q : G => (q.1.1.addIndex (s q + mm q.1)).exitRay W) =
        fun q : G => (N20_0.planeContinuous (q.1.1.addIndex (s q + mm q.1))).exitRay W :=
      funext fun q => by
        rw [planeContinuous_of_mem (e := q.1.1.addIndex (s q + mm q.1))
          (liftRay_cont (hG q.1 q.2).2.1 _)]
    rw [heq]
    exact h1
  let Φ : PlanePair p0 → PlaneRay × PlaneField := fun q =>
    if hx : q ∈ G then
      ((q.1.addIndex (s ⟨q, hx⟩ + mm q)).exitRay B, shift q.2.rep ((mm q : ℝ) * p0.r))
    else (default, 0)
  have hΦm : Measurable Φ := by
    have hsh : Measurable (fun q : G => shift q.1.2.rep ((mm q.1 : ℝ) * p0.r)) :=
      (N21_2.measurable_shift_eval (U := ⊤)).comp
        ((hmmr.comp measurable_subtype_coe).prodMk
          (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
    exact ((hlift B).prodMk hsh).dite measurable_const hGm
  have hkey (q : PlanePair p0) (hx : q ∈ G) (H : PlaneField) (i : ℤ)
      (hred : reduceField p0.r H = reduceField p0.r q.2.rep)
      (hal : (q.1.addIndex i).aligned p0 H) :
      s ⟨q, hx⟩ + mm q = i - ⌊(N H) (unitTest ⊤) / p0.r⌋ ∧
        shift q.2.rep ((mm q : ℝ) * p0.r)
          = shift H (((-⌊(N H) (unitTest ⊤) / p0.r⌋ : ℤ) : ℝ) * p0.r) := by
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hred
    have hgen := (hG q hx).1
    have hf0 := (N24_5Ray.atTip_of_generated hgen 0).1
    have halm := N29_1.aligned_add_int (e := q.1) hf0 hal m
    rw [← hm] at halm
    have hs : s ⟨q, hx⟩ = i + m := hJx (⟨q.1, hgen⟩, _) (i + m) halm
    have hNrep : N q.2.rep = shift (N H) ((m : ℝ) * p0.r) := by
      rw [hm, hNdef]
      unfold moveField
      exact pullAdd_shift_window (differentiable_id.add_const (-zl)).differentiableOn
        (add_left_injective (-zl)).injOn (fun _ _ => mem_univ _) continuousOn_const _ _
    have hval : (N q.2.rep) (unitTest ⊤) = (N H) (unitTest ⊤) + (m : ℝ) * p0.r := by
      rw [hNrep, N25_2Pin.shift_apply,
        N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one]
    have hmmq : mm q = -(⌊(N H) (unitTest ⊤) / p0.r⌋ + m) := by
      show -⌊(N q.2.rep) (unitTest ⊤) / p0.r⌋ = _
      rw [hval, add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
    refine ⟨by rw [hs, hmmq]; ring, ?_⟩
    rw [hmmq, hm, N25_2Pin.shift_shift]
    congr 1
    push_cast
    ring
  -- the sampler of the labels
  have hPG : ∀ᵐ x ∂P, (e x, reduceField p0.r (moveField ⊤ zl c (h x))) ∈ G := by
    have h1 := hGae
    rw [← heLaw.2] at h1
    exact ae_of_ae_map heLaw.1 h1
  set X : Ω → PlaneRay := fun x => exitRead ⊤ zl B (γ x l) with hXdef
  have hPx : ∀ᵐ x ∂P,
      Φ (e x, reduceField p0.r (moveField ⊤ zl c (h x))) = (X x, moveField ⊤ zl c (h x)) ∧
      (∀ n, γ x l n ∈ N20_0.planeCont) ∧
      (∀ hx : (e x, reduceField p0.r (moveField ⊤ zl c (h x))) ∈ G, ∀ n,
        ((e x).addIndex (s ⟨_, hx⟩ + mm (e x, reduceField p0.r (moveField ⊤ zl c (h x))))).exitRay
          (exhauster ⊤ n) = γ x l n) := by
    filter_upwards [hPG, hseq, hunit] with x hx hi hu
    obtain ⟨i, hal, hγ⟩ := hi
    set q : PlanePair p0 := (e x, reduceField p0.r (moveField ⊤ zl c (h x))) with hqdef
    have hred : reduceField p0.r (moveField ⊤ zl c (h x)) = reduceField p0.r q.2.rep :=
      ((N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr q.2).1).symm
    obtain ⟨h1, h2⟩ := hkey q hx _ i hred hal
    have hfl : ⌊(h x) (unitTest ⊤) / p0.r⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg hu.1 hr.le, (div_lt_one hr).2 hu.2⟩
    rw [hNM, hfl, sub_zero] at h1
    rw [hNM, hfl, neg_zero, Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h2
    have hgood := hG q hx
    obtain ⟨hfc, hf0, hex, -⟩ := lift_facts hgood.1 hgood.2.1 i
    have hrs := regular_sequence zl hgood.1 hgood.2.1 hgood.2.2 i
    have hXx : X x = ((e x).addIndex i).exitRay B := by
      show exitRead ⊤ zl B (γ x l) = _
      rw [hγ]
      exact read_sequence zl h0B hBc hfc.1.2 hf0 hex
    refine ⟨?_, fun n => ?_, fun hx' n => ?_⟩
    · have hΦ : Φ q = ((q.1.addIndex (s ⟨q, hx⟩ + mm q)).exitRay B,
          shift q.2.rep ((mm q : ℝ) * p0.r)) := dif_pos hx
      rw [hΦ, h1, h2, hXx]
    · rw [hγ]
      exact hrs.2 n
    · rw [h1, hγ]
      rfl
  have hΦP : AEMeasurable
      (fun x => Φ (e x, reduceField p0.r (moveField ⊤ zl c (h x)))) P :=
    hΦm.comp_aemeasurable heLaw.1
  set W : Ω → PlaneRay × PlaneField := fun x => (X x, moveField ⊤ zl c (h x)) with hWdef
  have hW : AEMeasurable W P := hΦP.congr (hPx.mono fun x hx => hx.1)
  set ν : Measure (PlaneRay × PlaneField) := (entrance p0).map Φ with hνdef
  have hν1 : P.map W = ν := by
    rw [hνdef, ← heLaw.2, AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable heLaw.1]
    exact Measure.map_congr (hPx.mono fun x hx => hx.1.symm)
  -- the same law read on the sampler
  have hGQ : ∀ᵐ y ∂Q, N21_2.entranceJoin p0 y ∈ G := by
    have h1 := hGae
    rw [← hJoin] at h1
    exact ae_of_ae_map (N21_2.measurable_entranceJoin p0).aemeasurable h1
  set n0 : N21_2.EntranceSample → ℤ := fun y => -⌊(N (F y)) (unitTest ⊤) / p0.r⌋ with hn0def
  have hQy : ∀ᵐ y ∂Q, Φ (N21_2.entranceJoin p0 y) = g0 (y, n0 y) := by
    filter_upwards [hGQ, hAl, hRed] with y hy hal hred
    have hred' : reduceField p0.r (F y)
        = reduceField p0.r (N21_2.entranceJoin p0 y).2.rep := by
      rw [(N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (N21_2.entranceJoin p0 y).2).1]
      exact hred
    have hal0 : ((N21_2.entranceJoin p0 y).1.addIndex 0).aligned p0 (F y) := by
      rw [N27_1.planeRay_addIndex_zero]
      exact hal
    obtain ⟨h1, h2⟩ := hkey _ hy (F y) 0 hred' hal0
    rw [zero_sub] at h1
    have hΦ : Φ (N21_2.entranceJoin p0 y)
        = (((N21_2.entranceJoin p0 y).1.addIndex
              (s ⟨_, hy⟩ + mm (N21_2.entranceJoin p0 y))).exitRay B,
            shift (N21_2.entranceJoin p0 y).2.rep
              ((mm (N21_2.entranceJoin p0 y) : ℝ) * p0.r)) := dif_pos hy
    rw [hΦ, h1, h2]
    rfl
  set Strip : Set PlaneField := {H | (N H) (unitTest ⊤) ∈ Ico 0 p0.r} with hStripdef
  have hStrip : MeasurableSet Strip := (hev.comp hNm) measurableSet_Ico
  have hstrip (H : PlaneField) (n : ℤ) :
      shift H ((n : ℝ) * p0.r) ∈ Strip ↔ n = -⌊(N H) (unitTest ⊤) / p0.r⌋ := by
    have hsh : N (shift H ((n : ℝ) * p0.r)) = shift (N H) ((n : ℝ) * p0.r) := by
      rw [hNdef]
      unfold moveField
      exact pullAdd_shift_window (differentiable_id.add_const (-zl)).differentiableOn
        (add_left_injective (-zl)).injOn (fun _ _ => mem_univ _) continuousOn_const _ _
    have hval : (N (shift H ((n : ℝ) * p0.r))) (unitTest ⊤)
        = (N H) (unitTest ⊤) + (n : ℝ) * p0.r := by
      rw [hsh, N25_2Pin.shift_apply,
        N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one]
    have hfl : ⌊((N H) (unitTest ⊤) + (n : ℝ) * p0.r) / p0.r⌋
        = ⌊(N H) (unitTest ⊤) / p0.r⌋ + n := by
      rw [add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
    have hiff (a : ℝ) : a ∈ Ico 0 p0.r ↔ ⌊a / p0.r⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      constructor
      · exact fun ha => ⟨div_nonneg ha.1 hr.le, (div_lt_one hr).2 ha.2⟩
      · intro ha
        refine ⟨?_, (div_lt_one hr).1 ha.2⟩
        have := mul_nonneg ha.1 hr.le
        rwa [div_mul_cancel₀ _ hr.ne'] at this
    show (N (shift H ((n : ℝ) * p0.r))) (unitTest ⊤) ∈ Ico 0 p0.r ↔ _
    rw [hval, hiff, hfl]
    omega
  have hJν : J.restrict (Prod.snd ⁻¹' Strip) = ENNReal.ofReal p0.r • ν := by
    refine Measure.ext fun D hD => ?_
    have hT : MeasurableSet (g0 ⁻¹' (D ∩ Prod.snd ⁻¹' Strip)) :=
      hg0 (hD.inter (hStrip.preimage measurable_snd))
    have hE : MeasurableSet (N21_2.entranceJoin p0 ⁻¹' (Φ ⁻¹' D)) :=
      (N21_2.measurable_entranceJoin p0) (hΦm hD)
    have hνD : ν D = Q (N21_2.entranceJoin p0 ⁻¹' (Φ ⁻¹' D)) := by
      rw [hνdef, ← hJoin, Measure.map_map hΦm (N21_2.measurable_entranceJoin p0),
        Measure.map_apply (hΦm.comp (N21_2.measurable_entranceJoin p0)) hD]
      rfl
    rw [Measure.restrict_apply hD, Measure.smul_apply, hJdef,
      Measure.map_apply hg0 (hD.inter (hStrip.preimage measurable_snd)), hS0def,
      Measure.smul_apply, Measure.prod_apply hT, hνD]
    simp only [smul_eq_mul]
    congr 1
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr_ae (hQy.mono fun y hy => ?_)
    have hsec : Prod.mk y ⁻¹' (g0 ⁻¹' (D ∩ Prod.snd ⁻¹' Strip))
        = if Φ (N21_2.entranceJoin p0 y) ∈ D then {n0 y} else ∅ := by
      ext n
      have hfield : (g0 (y, n)).2 ∈ Strip ↔ n = n0 y := hstrip (F y) n
      split_ifs with hd
      · simp only [mem_preimage, mem_inter_iff, mem_singleton_iff]
        constructor
        · exact fun h => hfield.1 h.2
        · intro hn
          refine ⟨?_, hfield.2 hn⟩
          rw [hn, ← hy]
          exact hd
      · simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        apply hd
        rw [hy, ← hfield.1 h2]
        exact h1
    show Measure.count (Prod.mk y ⁻¹' (g0 ⁻¹' (D ∩ Prod.snd ⁻¹' Strip)))
      = (N21_2.entranceJoin p0 ⁻¹' (Φ ⁻¹' D)).indicator 1 y
    rw [hsec]
    by_cases hd : Φ (N21_2.entranceJoin p0 y) ∈ D
    · rw [if_pos hd, indicator_of_mem (show y ∈ N21_2.entranceJoin p0 ⁻¹' (Φ ⁻¹' D) from hd),
        Measure.count_singleton]
      rfl
    · rw [if_neg hd,
        indicator_of_notMem (show y ∉ N21_2.entranceJoin p0 ⁻¹' (Φ ⁻¹' D) from hd),
        measure_empty]
  -- the seam kernel disintegrates the sampled law
  have hres : Measurable (restrictField (U := ⊤) O) := N25_2.measurable_restrictField le_top
  have hκ (C : Set PlaneRay) (hC : MeasurableSet C) :
      Measurable fun H : PlaneField => K' (restrictField O H) C :=
    (Kernel.measurable_coe K' hC).comp hres
  have hν2 (A : Set PlaneField) (C : Set PlaneRay) (hA : MeasurableSet A) (hC : MeasurableSet C) :
      ν {ω | ω.2 ∈ A ∧ ω.1 ∈ C}
        = ∫⁻ ω in Prod.snd ⁻¹' A, K' (restrictField O ω.2) C ∂ν := by
    have h1 := hK'J.2.2.2.2 (A ∩ Strip) C (hA.inter hStrip) hC
    have hS : MeasurableSet {ω : PlaneRay × PlaneField | ω.2 ∈ A ∧ ω.1 ∈ C} :=
      (measurable_snd hA).inter (measurable_fst hC)
    have e1 : {ω : PlaneRay × PlaneField | ω.2 ∈ A ∩ Strip ∧ ω.1 ∈ C}
        = {ω | ω.2 ∈ A ∧ ω.1 ∈ C} ∩ Prod.snd ⁻¹' Strip := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
      tauto
    have e3 : J.restrict (Prod.snd ⁻¹' (A ∩ Strip))
        = (J.restrict (Prod.snd ⁻¹' Strip)).restrict (Prod.snd ⁻¹' A) := by
      rw [Measure.restrict_restrict (hA.preimage measurable_snd), preimage_inter]
    rw [e1, ← Measure.restrict_apply hS, e3, hJν, Measure.smul_apply, Measure.restrict_smul,
      lintegral_smul_measure] at h1
    simp only [smul_eq_mul] at h1
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top).1 h1
  have hP3 (A' : Set PlaneField) (C : Set PlaneRay) (hA' : MeasurableSet A')
      (hC : MeasurableSet C) :
      P {x | h x ∈ A' ∧ X x ∈ C}
        = ∫⁻ x in h ⁻¹' A', K' (restrictField O (moveField ⊤ zl c (h x))) C ∂P := by
    have hA : MeasurableSet (N ⁻¹' A') := hNm hA'
    have h1 := hν2 (N ⁻¹' A') C hA hC
    have hS : MeasurableSet {ω : PlaneRay × PlaneField | ω.2 ∈ N ⁻¹' A' ∧ ω.1 ∈ C} :=
      (measurable_snd hA).inter (measurable_fst hC)
    have hFm : Measurable ((Prod.snd ⁻¹' (N ⁻¹' A')).indicator
        (fun ω : PlaneRay × PlaneField => K' (restrictField O ω.2) C)) :=
      ((hκ C hC).comp measurable_snd).indicator (hA.preimage measurable_snd)
    rw [← hν1, Measure.map_apply_of_aemeasurable hW hS,
      ← lintegral_indicator (hA.preimage measurable_snd),
      lintegral_map' hFm.aemeasurable hW] at h1
    have eL : W ⁻¹' {ω | ω.2 ∈ N ⁻¹' A' ∧ ω.1 ∈ C} = {x | h x ∈ A' ∧ X x ∈ C} := by
      ext x
      simp only [hWdef, mem_preimage, mem_setOf_eq, hNM]
    rw [eL] at h1
    rw [h1, ← lintegral_indicator₀ (hh.nullMeasurableSet_preimage hA')]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, hWdef, mem_preimage, hNM]
  -- reading through the label kernel
  have hA : around ⊤ zl = ⊤ := by simp [around]
  set m0 : ℕ := sInf {j | closure (points B) ⊆ points (exhauster ⊤ j)} with hm0
  have hread (v : Ray) (hv : ∀ n, v n ∈ N20_0.planeCont) :
      exitRead ⊤ zl B v = (N20_0.planeContinuous (v m0)).exitRay B := by
    rw [planeContinuous_of_mem (hv _)]
    unfold exitRead
    simp only [hA]
    rfl
  set Xr : Ray → PlaneRay := fun v => (N20_0.planeContinuous (v m0)).exitRay B with hXrdef
  have hXrm : Measurable Xr :=
    (N22_1.measurable_exitRay_version B).comp (measurable_pi_apply m0)
  have hXrc (v : Ray) : Xr v ∈ N20_0.planeCont :=
    absolute_mem (N20_0.planeContinuous_cont _) _
  have hel : Measurable fun w : ℕ → Ray => w l := measurable_pi_apply l
  have hXk : Measurable fun w : ℕ → Ray => Xr (w l) := hXrm.comp hel
  have hMO : Measurable (moveField (U := ⊤) O zl c) :=
    N25_1.measurable_moveField _ _ (fun _ _ => mem_univ _)
  have hMres (g : PlaneField) :
      restrictField O (moveField ⊤ zl c g) = moveField O zl c g := by
    unfold moveField
    exact restrictField_pullAdd (U := ⊤) (V := ⊤) le_top
      (differentiable_id.add_const zl).differentiableOn (add_left_injective zl).injOn
      (fun _ _ => mem_univ _) continuousOn_const g
  have hlaw_eq (A' : Set PlaneField) (C : Set PlaneRay) (hA' : MeasurableSet A')
      (hC : MeasurableSet C) :
      P {x | h x ∈ A' ∧ Xr (γ x l) ∈ C}
        = ∫⁻ x in h ⁻¹' A', K' (moveField O zl c (h x)) C ∂P := by
    have e1 : P {x | h x ∈ A' ∧ Xr (γ x l) ∈ C} = P {x | h x ∈ A' ∧ X x ∈ C} := by
      refine measure_congr (Filter.eventuallyEq_set.2 (hPx.mono fun x hx => ?_))
      have : X x = Xr (γ x l) := hread _ hx.2.1
      simp only [mem_setOf_eq, this]
    rw [e1, hP3 A' C hA' hC]
    exact lintegral_congr fun x => by rw [hMres]
  have hKlaw (A' : Set PlaneField) (C : Set PlaneRay) (hA' : MeasurableSet A')
      (hC : MeasurableSet C) :
      P {x | h x ∈ A' ∧ Xr (γ x l) ∈ C}
        = ∫⁻ x in h ⁻¹' A', K (h x) ((fun w => Xr (w l)) ⁻¹' C) ∂P :=
    hK.2.2.2.2 A' _ hA' (hXk hC)
  have hconc : ∀ᵐ g ∂P.map h, ∀ᵐ a ∂K' (moveField O zl c g), a ∈ N20_0.planeCont := by
    have hC := N20_0.measurableSet_planeCont.compl
    have h1 := hlaw_eq univ _ MeasurableSet.univ hC
    have h0 : P {x | h x ∈ (univ : Set PlaneField) ∧ Xr (γ x l) ∈ N20_0.planeContᶜ} = 0 := by
      refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := P))
      exact absurd (hXrc _) hx.2
    rw [h0, preimage_univ, Measure.restrict_univ] at h1
    have hm : Measurable fun g : PlaneField => K' (moveField O zl c g) N20_0.planeContᶜ :=
      (Kernel.measurable_coe K' hC).comp hMO
    have h2 := (lintegral_eq_zero_iff'
      (f := fun x => K' (moveField O zl c (h x)) N20_0.planeContᶜ)
      (hm.comp_aemeasurable hh)).1 h1.symm
    have h3 : ∀ᵐ g ∂P.map h, K' (moveField O zl c g) N20_0.planeContᶜ = 0 :=
      (ae_map_iff hh (measurableSet_eq_fun hm measurable_const)).2 h2
    exact h3.mono fun g hg => mem_ae_iff.2 hg
  set μ : Measure PlaneField := P.map h with hμdef
  have : IsProbabilityMeasure μ := by
    rw [hμdef]
    infer_instance
  have hcode : Measurable fun w : ℕ → Ray => N21_2.encodePlane (Xr (w l)) :=
    N21_2.measurable_encodePlane.comp hXk
  set κ1 : Kernel PlaneField N21_2.PlaneCode :=
    K.map (fun w => N21_2.encodePlane (Xr (w l))) with hκ1def
  set κ2 : Kernel PlaneField N21_2.PlaneCode :=
    (K'.comap (moveField O zl c) hMO).map N21_2.encodePlane with hκ2def
  have : IsMarkovKernel κ1 := Kernel.IsMarkovKernel.map _ hcode
  have : IsMarkovKernel κ2 := Kernel.IsMarkovKernel.map _ N21_2.measurable_encodePlane
  have hcp : μ ⊗ₘ κ1 = μ ⊗ₘ κ2 := by
    refine Measure.ext_prod fun {A' T} hA' hT => ?_
    rw [Measure.compProd_apply_prod hA' hT, Measure.compProd_apply_prod hA' hT]
    have hC : MeasurableSet (N21_2.encodePlane ⁻¹' T) := N21_2.measurable_encodePlane hT
    have e1 : ∫⁻ g in A', κ1 g T ∂μ = P {x | h x ∈ A' ∧ Xr (γ x l) ∈ N21_2.encodePlane ⁻¹' T} := by
      rw [hμdef, Measure.restrict_map_of_aemeasurable hh hA',
        lintegral_map' (Kernel.measurable_coe κ1 hT).aemeasurable hh.restrict,
        hKlaw A' _ hA' hC]
      refine lintegral_congr fun x => ?_
      rw [hκ1def, Kernel.map_apply' K hcode _ hT]
      rfl
    have e2 : ∫⁻ g in A', κ2 g T ∂μ = P {x | h x ∈ A' ∧ Xr (γ x l) ∈ N21_2.encodePlane ⁻¹' T} := by
      rw [hμdef, Measure.restrict_map_of_aemeasurable hh hA',
        lintegral_map' (Kernel.measurable_coe κ2 hT).aemeasurable hh.restrict,
        hlaw_eq A' _ hA' hC]
      refine lintegral_congr fun x => ?_
      rw [hκ2def, Kernel.map_apply' _ N21_2.measurable_encodePlane _ hT, Kernel.comap_apply']
    rw [e1, e2]
  have hae := Kernel.ae_eq_of_compProd_eq hcp
  have hKc : ∀ᵐ g ∂μ, ∀ᵐ w ∂K g, ∀ n, w l n ∈ N20_0.planeCont := by
    have hS : MeasurableSet {w : ℕ → Ray | ∀ n, w l n ∈ N20_0.planeCont} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun n =>
        ((measurable_pi_apply n).comp hel) N20_0.measurableSet_planeCont
    exact given_ae hK hS (hPx.mono fun x hx => hx.2.1)
  -- regularity, proved on the entrance sample and carried over by codes
  let Ψ : PlanePair p0 → PlaneField × (ℕ → N21_2.PlaneCode) := fun q =>
    (N (Φ q).2, fun n => N21_2.encodePlane (if hx : q ∈ G then
      (q.1.addIndex (s ⟨q, hx⟩ + mm q)).exitRay (exhauster ⊤ n) else default))
  have hΨm : Measurable Ψ := by
    refine (hNm.comp (measurable_snd.comp hΦm)).prodMk (Measurable.of_eval fun n => ?_)
    exact N21_2.measurable_encodePlane.comp ((hlift (exhauster ⊤ n)).dite measurable_const hGm)
  set R : PlaneField × (ℕ → N21_2.PlaneCode) → Prop :=
    fun t => regular ⊤ zl (fun n => N21_2.decodePlane (t.2 n)) with hRdef
  have hRQ : ∀ᵐ y ∂Q, R (Ψ (N21_2.entranceJoin p0 y)) := by
    refine hGQ.mono fun y hy => ?_
    have hgood := hG _ hy
    have hrs := regular_sequence zl hgood.1 hgood.2.1 hgood.2.2
      (s ⟨_, hy⟩ + mm (N21_2.entranceJoin p0 y))
    have : (fun n => N21_2.decodePlane ((Ψ (N21_2.entranceJoin p0 y)).2 n))
        = ((N21_2.entranceJoin p0 y).1.addIndex
            (s ⟨_, hy⟩ + mm (N21_2.entranceJoin p0 y))).sequence := by
      funext n
      simp only [Ψ, dif_pos hy]
      exact N21_2.decodePlane_encode (hrs.2 n)
    show regular ⊤ zl _
    rw [this]
    exact hrs.1
  have hRQ' : ∀ᵐ t ∂Q.map (Ψ ∘ N21_2.entranceJoin p0), R t := by
    letI : StandardBorelSpace (N21_2.PlaneCode × DiskField) := StandardBorelSpace.prod
    letI : ∀ n : ℕ, MeasurableSpace (N21_2.PlaneCode × DiskField) := fun _ => inferInstance
    letI : ∀ n : ℕ, StandardBorelSpace (N21_2.PlaneCode × DiskField) :=
      fun _ => inferInstance
    letI : StandardBorelSpace N21_2.EntranceSequence :=
      @StandardBorelSpace.pi_countable ℕ inferInstance
        (fun _ => N21_2.PlaneCode × DiskField) (fun _ => inferInstance)
        (fun _ => StandardBorelSpace.prod)
    letI : Nonempty N21_2.EntranceSequence := ⟨fun _ => (default, 0)⟩
    haveI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
    haveI : Nonempty N21_2.EntranceSample := ⟨(Classical.arbitrary _, 0)⟩
    letI : StandardBorelSpace (ℕ → N21_2.PlaneCode) := @StandardBorelSpace.pi_countable ℕ
      inferInstance (fun _ => N21_2.PlaneCode) (fun _ => inferInstance) (fun _ => inferInstance)
    haveI : StandardBorelSpace (PlaneField × (ℕ → N21_2.PlaneCode)) := StandardBorelSpace.prod
    haveI : MeasurableEq (PlaneField × (ℕ → N21_2.PlaneCode)) :=
      N27_1.RouteReader.measurableEq_of_standardBorel _
    exact N21_2.ae_map_pred_standard (P := Q) (p := R)
      (hΨm.comp (N21_2.measurable_entranceJoin p0)) hRQ
  set S : (ℕ → Ray) → (ℕ → N21_2.PlaneCode) := fun w n => N21_2.encodePlane (w l n) with hSdef
  have hSm : Measurable S := Measurable.of_eval fun n =>
    N21_2.measurable_encodePlane.comp ((measurable_pi_apply n).comp hel)
  set W2 : Ω → PlaneField × (ℕ → N21_2.PlaneCode) := fun x => (h x, S (γ x)) with hW2def
  have hW2 : AEMeasurable W2 P := hh.prodMk (hSm.comp_aemeasurable hK.2.1)
  have hΨP : ∀ᵐ x ∂P, Ψ (e x, reduceField p0.r (moveField ⊤ zl c (h x))) = W2 x := by
    filter_upwards [hPx, hPG] with x hx hxG
    refine Prod.ext ?_ (funext fun n => ?_)
    · show N (Φ _).2 = h x
      rw [hx.1]
      exact hNM _
    · show N21_2.encodePlane _ = N21_2.encodePlane (γ x l n)
      rw [dif_pos hxG, hx.2.2 hxG n]
  have hν' : P.map W2 = Q.map (Ψ ∘ N21_2.entranceJoin p0) := by
    rw [← Measure.map_map hΨm (N21_2.measurable_entranceJoin p0), hJoin, ← heLaw.2,
      AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable heLaw.1]
    exact Measure.map_congr (hΨP.mono fun x hx => hx.symm)
  have : IsProbabilityMeasure (P.map W2) := by infer_instance
  have hcp2 : P.map W2 = μ ⊗ₘ (K.map S) := by
    have : IsMarkovKernel (K.map S) := Kernel.IsMarkovKernel.map _ hSm
    refine Measure.ext_prod fun {A' T} hA' hT => ?_
    rw [Measure.compProd_apply_prod hA' hT, Measure.map_apply_of_aemeasurable hW2 (hA'.prod hT),
      hμdef, Measure.restrict_map_of_aemeasurable hh hA',
      lintegral_map' (Kernel.measurable_coe (K.map S) hT).aemeasurable hh.restrict]
    have e1 : W2 ⁻¹' (A' ×ˢ T) = {x | h x ∈ A' ∧ γ x ∈ S ⁻¹' T} := rfl
    rw [e1, hK.2.2.2.2 A' _ hA' (hSm hT)]
    exact lintegral_congr fun x => by rw [Kernel.map_apply' K hSm _ hT]
  set N0 := toMeasurable (P.map W2) {t | ¬ R t} with hN0def
  have hN0 : ∀ᵐ t ∂P.map W2, t ∉ N0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hN0def, measure_toMeasurable]
    rw [← hν'] at hRQ'
    exact ae_iff.1 hRQ'
  have hreg : ∀ᵐ g ∂μ, ∀ᵐ w ∂K g, (g, S w) ∉ N0 := by
    have h1 : ∀ᵐ t ∂μ ⊗ₘ (K.map S), t ∉ N0 := hcp2 ▸ hN0
    have : IsMarkovKernel (K.map S) := Kernel.IsMarkovKernel.map _ hSm
    refine (Measure.ae_ae_of_ae_compProd h1).mono fun g hg => ?_
    rw [Kernel.map_apply K hSm] at hg
    exact ae_of_ae_map hSm.aemeasurable hg
  filter_upwards [hae, hconc, hKc, hreg] with g hg hc hkc hrg
  have hmap : (K g).map (fun w => Xr (w l)) = K' (moveField O zl c g) := by
    have h1 : (K g).map (fun w => N21_2.encodePlane (Xr (w l)))
        = (K' (moveField O zl c g)).map N21_2.encodePlane := by
      rw [hκ1def, hκ2def, Kernel.map_apply _ hcode,
        Kernel.map_apply _ N21_2.measurable_encodePlane, Kernel.comap_apply] at hg
      exact hg
    have h2 := congrArg (Measure.map N21_2.decodePlane) h1
    rw [Measure.map_map N21_2.measurable_decodePlane hcode,
      Measure.map_map N21_2.measurable_decodePlane N21_2.measurable_encodePlane] at h2
    have e3 : N21_2.decodePlane ∘ (fun w : ℕ → Ray => N21_2.encodePlane (Xr (w l)))
        = fun w => Xr (w l) := funext fun w => N21_2.decodePlane_encode (hXrc _)
    have e4 : (K' (moveField O zl c g)).map (N21_2.decodePlane ∘ N21_2.encodePlane)
        = K' (moveField O zl c g) := by
      have e5 : (N21_2.decodePlane ∘ N21_2.encodePlane)
          =ᵐ[K' (moveField O zl c g)] id :=
        hc.mono fun a ha => N21_2.decodePlane_encode ha
      exact (Measure.map_congr e5).trans Measure.map_id
    rw [e3, e4] at h2
    exact h2
  set Sreg : Set Ray := {v | (∀ n, v n ∈ N20_0.planeCont) ∧
    (g, fun n => N21_2.encodePlane (v n)) ∉ N0} with hSregdef
  have hSreg : MeasurableSet Sreg := by
    have h1 : MeasurableSet {v : Ray | ∀ n, v n ∈ N20_0.planeCont} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun n =>
        (measurable_pi_apply n) N20_0.measurableSet_planeCont
    have h2 : Measurable fun v : Ray => (g, fun n => N21_2.encodePlane (v n)) :=
      measurable_const.prodMk (Measurable.of_eval fun n =>
        N21_2.measurable_encodePlane.comp (measurable_pi_apply n))
    exact h1.inter (h2 (measurableSet_toMeasurable _ _).compl)
  have hv : ∀ᵐ v ∂(K g).map (fun w => w l), v ∈ Sreg := by
    refine (ae_map_iff hel.aemeasurable hSreg).2 ?_
    filter_upwards [hkc, hrg] with w h1 h2
    exact ⟨h1, h2⟩
  have hex : exitRead ⊤ zl B =ᵐ[(K g).map (fun w => w l)] Xr :=
    hv.mono fun v hv => hread v hv.1
  refine ⟨by infer_instance, hv.mono fun v hv => ?_,
    hXrm.aemeasurable.congr hex.symm, ?_⟩
  · have hR : R (g, fun n => N21_2.encodePlane (v n)) := by
      by_contra hn
      exact hv.2 (subset_toMeasurable _ _ hn)
    have e : (fun n => N21_2.decodePlane (N21_2.encodePlane (v n))) = v :=
      funext fun n => N21_2.decodePlane_encode (hv.1 n)
    rw [← e]
    exact hR
  · rw [Measure.map_congr hex, Measure.map_map hXrm hel]
    exact hmap

private theorem turns_plane_law (m : ℂ → ℝ) (r : ℝ) :
    (Background.mk ⊤ m (.turns r)).law
      = (wpField r).map (fun x => (Gauge.turns r).pin (x.rep : PlaneField)) := by
  rw [show (Background.mk ⊤ m (.turns r)).law = (Gauge.turns r).planeLaw ⊤ from if_pos rfl]
  show (wpField r).map (fun x => (Gauge.turns r).localize ⊤ (x.rep : PlaneField)) = _
  congr 1
  funext x
  show (Gauge.turns r).pin (restrictField ⊤ (x.rep : PlaneField)) = _
  rw [N21_2.restrictField_self]

set_option maxHeartbeats 1000000 in
private theorem family_plane {k θ : ℝ} (hk : flowing k) (ten : I10) (b : Background)
    (hU : b.U = ⊤) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℂ}
    {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (K : Kernel (Fld b.U) (ℕ → Ray))
    [IsMarkovKernel K] (hK : Given P h γ K) (l : ℕ) {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (around b.U (z l))) :
    ∃ K' : Kernel (Fld O) PlaneRay, seam k B O K' ∧
      ∀ᵐ H ∂P.map h, linked b.U (z l) ((K H).map (fun v => v l)) B
        (K' (moveField O (z l) (θ * (Seed.flow k 0 0).σ) H)) := by
  obtain ⟨U, m, g⟩ := b
  obtain rfl : U = ⊤ := hU
  have := hf.2.2.1
  have hlaw := hf.2.2.2.1
  have hg : g = .turns (Seed.flow k 0 0).r := hf.2.1.2.2 rfl
  subst hg
  have hs := hf.2.2.2.2.1 l
  simp only [RaySample, ↓reduceIte] at hs
  obtain ⟨-, -, e, heLaw, hseq⟩ := hs
  have hr : 0 < (Seed.flow k 0 0).r := N21_2.seed_r_pos (N27_1.flow_good' hk)
  refine core hk ten l hlaw.1 ?_ heLaw hseq K hK hB hO.1
  have hm : Measurable (fun x : WPField (Seed.flow k 0 0).r =>
      (Gauge.turns (Seed.flow k 0 0).r).pin (x.rep : PlaneField)) :=
    (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr).comp (N21_2.measurable_rep hr)
  have hae : ∀ᵐ H ∂P.map h,
      (H : PlaneField) (unitTest ⊤) ∈ Ico 0 (Seed.flow k 0 0).r := by
    rw [hlaw.2, turns_plane_law, ae_map_iff hm.aemeasurable
      (show MeasurableSet {H : PlaneField | H (unitTest ⊤) ∈ Ico 0 (Seed.flow k 0 0).r} from
        (measurable_distOn_iff.1 measurable_id _) measurableSet_Ico)]
    refine ae_of_all _ fun x => ?_
    rw [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
    exact N25_2Pin.canon_mem (V := ⊤) Set.univ_nonempty hr _
  exact ae_of_ae_map hlaw.1 hae

/-- **27.1, piece 12c, plane background.** -/
theorem labelLink_plane {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}
    (hk : flowing k) (ten : I10) (hv : d.valid k) (hp : d.prepared k j p)
    (hu : d.b.U = ⊤) (l : ℕ) {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (around d.b.U (d.z l))) :
    ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
      ∀ᵐ H ∂d.P.map d.h, linked d.b.U (d.z l) ((p.K H).map (fun v => v l)) B
        (K (moveField O (d.z l) (d.θ * (Seed.flow k 0 0).σ) H)) := by
  have := hp.1
  exact family_plane hk ten d.b hu hv.1 p.K hp.2.1 l hB hO

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
