import IGBlueprint.S24Window
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.RadTransfer

/-! Node 34.2, card 36: the joint law of the ray and the reduced punctured chart at time `s`,
from the radial kernel of card 32. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib

/-- Two disintegrations with one kernel and one law of the condition have one joint law. -/
private theorem joint_law_of_given {Ω₁ Ω₂ A C : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace A] [MeasurableSpace C] {P : Measure Ω₁} {J : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure J] {F : Ω₁ → A} {G : Ω₁ → C}
    {F' : Ω₂ → A} {G' : Ω₂ → C} {K : A → Measure C} (h : Given P F G K) (h' : Given J F' G' K)
    (he : P.map F = J.map F') :
    P.map (fun x => (F x, G x)) = J.map (fun x => (F' x, G' x)) := by
  have hm : AEMeasurable (fun x => (F x, G x)) P := h.1.prodMk h.2.1
  have hm' : AEMeasurable (fun x => (F' x, G' x)) J := h'.1.prodMk h'.2.1
  haveI := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff hm').2 inferInstance
  refine Measure.ext_prod fun {S} {T} hS hT => ?_
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {f : Ω → A} {g : Ω → C},
      Given Q f g K → AEMeasurable (fun x => (f x, g x)) Q →
      Q.map (fun x => (f x, g x)) (S ×ˢ T) = ∫⁻ z in S, K z T ∂Q.map f := by
    intro Ω _ Q f g hG hfg
    rw [Measure.map_apply_of_aemeasurable hfg (hS.prod hT)]
    change Q {ω | f ω ∈ S ∧ g ω ∈ T} = _
    rw [hG.2.2.2.2 S T hS hT, Measure.restrict_map_of_aemeasurable hG.1 hS,
      lintegral_map' ?_ (hG.1.mono_measure Measure.restrict_le_self)]
    rw [← Measure.restrict_map_of_aemeasurable hG.1 hS]
    exact ((Measure.measurable_coe hT).comp_aemeasurable hG.2.2.1).restrict
  rw [key h hm, key h' hm', he]

/-- The continuous lift at `u` of a circle path, with the principal argument at zero. -/
private def liftAt (c : ℝ → ℂ) (u : ℝ) : ℝ :=
  (c 0).arg + if 0 ≤ u then N21_3.liftInc c 0 u else -N21_3.liftInc c u (-u)

private theorem liftAt_eq {U : ℝ → ℝ} (hU : Continuous U) (h0 : U 0 = fracTurn (U 0)) (u : ℝ) :
    liftAt (fun s => cis (U s)) u = U u := by
  have h1 : (cis (U 0)).arg = U 0 := h0.symm
  unfold liftAt
  rw [h1]
  split_ifs with hu
  · rw [N21_3.liftInc_eq hU 0 hu, zero_add]
    ring
  · rw [N21_3.liftInc_eq hU u (by linarith [not_le.1 hu]), add_neg_cancel]
    ring

private theorem measurable_liftAt {Z : Type} [MeasurableSpace Z] {c : Z → ℝ → ℂ}
    (hc : Measurable c) (u : ℝ) : Measurable fun z => liftAt (c z) u := by
  have hp : Measurable fun z => fun s : ℝ => (c z s, (0 : ℂ)) :=
    Measurable.of_eval fun s => ((measurable_pi_apply s).comp hc).prodMk measurable_const
  have hl : ∀ a b : ℝ, Measurable fun z => N21_3.liftInc (c z) a b := by
    intro a b
    have h : (fun z => N21_3.liftInc (c z) a b) =
        (fun y : ℝ → ℂ × ℂ => N21_3.liftInc (fun s => (y s).1) a b) ∘
          fun z => fun s : ℝ => (c z s, (0 : ℂ)) := rfl
    rw [h]
    exact (N21_3.measurable_liftInc a b).comp hp
  have h0 : Measurable fun z => (c z 0).arg :=
    Complex.measurable_arg.comp ((measurable_pi_apply 0).comp hc)
  by_cases hu : 0 ≤ u
  · simp only [liftAt, if_pos hu]
    exact h0.add (hl 0 u)
  · simp only [liftAt, if_neg hu]
    exact h0.add (hl u (-u)).neg

/-- The history of a phase and gap pair up to time `s`. -/
private def clipHist (s : ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ → ℂ × ℝ :=
  fun u => (cis (g.1 (min u s)), g.2 (min u s))

private theorem measurable_cis' : Measurable cis := by
  unfold cis
  fun_prop

private theorem measurable_clipHist (s : ℝ) : Measurable (clipHist s) :=
  Measurable.of_eval fun u =>
    (measurable_cis'.comp ((measurable_pi_apply (min u s)).comp measurable_fst)).prodMk
      ((measurable_pi_apply (min u s)).comp measurable_snd)

/-- The phase circle path recovered from the history and the radial continuation. -/
private def recC (s : ℝ) (h : ℝ → ℂ × ℝ) (r : Radial) (u : ℝ) : ℂ :=
  if u ≤ s then (h u).1 else (h s).1 * cis (-(r.W (u - s).toNNReal - r.W 0))

private def recX (s : ℝ) (h : ℝ → ℂ × ℝ) (r : Radial) (u : ℝ) : ℝ :=
  if u ≤ s then (h u).2 else (h s).2 +
    ((r.W (u - s).toNNReal - r.W 0) - (r.V 0 (u - s).toNNReal - r.V 0 0))

private def recPair (s : ℝ) (z : (ℝ → ℂ × ℝ) × Radial) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun u => liftAt (recC s z.1 z.2) u, recX s z.1 z.2)

private theorem measurable_recPair (s : ℝ) : Measurable (recPair s) := by
  have hW : ∀ t : ℝ≥0, Measurable fun z : (ℝ → ℂ × ℝ) × Radial => z.2.W t := fun t =>
    (RadTransfer.measurable_W t).comp measurable_snd
  have hV : ∀ t : ℝ≥0, Measurable fun z : (ℝ → ℂ × ℝ) × Radial => z.2.V 0 t := fun t =>
    (RadTransfer.measurable_V 0 t).comp measurable_snd
  have hh : ∀ u : ℝ, Measurable fun z : (ℝ → ℂ × ℝ) × Radial => z.1 u := fun u =>
    (measurable_pi_apply u).comp measurable_fst
  have hC : Measurable fun z : (ℝ → ℂ × ℝ) × Radial => recC s z.1 z.2 := by
    refine Measurable.of_eval fun u => ?_
    unfold recC
    split_ifs with hu
    · exact (hh u).fst
    · exact (hh s).fst.mul (measurable_cis'.comp (((hW _).sub (hW 0)).neg))
  refine (Measurable.of_eval fun u => measurable_liftAt hC u).prodMk
    (Measurable.of_eval fun u => ?_)
  unfold recX
  split_ifs with hu
  · exact (hh u).snd
  · exact (hh s).snd.add (((hW _).sub (hW 0)).sub ((hV _).sub (hV 0)))

private theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem recPair_eq {U X : ℝ → ℝ} (hU : Continuous U) (h0 : U 0 = fracTurn (U 0))
    (s : ℝ) {r : Radial}
    (hr : ∀ t : ℝ≥0, r.W t - r.W 0 = -(U (s + t) - U s) ∧
      r.V 0 t - r.V 0 0 = -(U (s + t) - U s) - (X (s + t) - X s)) :
    recPair s (clipHist s (U, X), r) = (U, X) := by
  have hst : ∀ u : ℝ, ¬u ≤ s → s + ((u - s).toNNReal : ℝ) = u := by
    intro u hu
    rw [Real.coe_toNNReal _ (by linarith [not_le.1 hu])]
    ring
  have hC : recC s (clipHist s (U, X)) r = fun u => cis (U u) := by
    funext u
    unfold recC clipHist
    split_ifs with hu
    · simp only [min_eq_left hu]
    · simp only [min_self]
      rw [(hr _).1, neg_neg, hst u hu, ← cis_add']
      congr 1
      ring
  have hX : recX s (clipHist s (U, X)) r = X := by
    funext u
    unfold recX clipHist
    split_ifs with hu
    · simp only [min_eq_left hu]
    · simp only [min_self]
      rw [(hr _).1, (hr _).2, hst u hu]
      ring
  unfold recPair
  simp only [hC, hX]
  exact Prod.ext (funext fun u => liftAt_eq hU h0 u) rfl

/-- The ray read from its phase and gap. -/
private def rayRead (g : (ℝ → ℝ) × (ℝ → ℝ)) : PlaneRay :=
  N21_2.decodePlane
    (N21_2.encodeRealPath g.1, N21_2.encodeRealPath g.2,
     N21_2.encodeRealPath (fun t => (N20_0.exteriorTipM g.1 t).re),
     N21_2.encodeRealPath (fun t => (N20_0.exteriorTipM g.1 t).im))

private theorem measurable_rayRead : Measurable rayRead := by
  have htip : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => N20_0.exteriorTipM g.1 t) :=
    Measurable.of_eval fun t => (N20_0.measurable_exteriorTipM t).comp measurable_fst
  have hre : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => (N20_0.exteriorTipM g.1 t).re) :=
    Measurable.of_eval fun t =>
      Complex.measurable_re.comp ((measurable_pi_apply t).comp htip)
  have him : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => (N20_0.exteriorTipM g.1 t).im) :=
    Measurable.of_eval fun t =>
      Complex.measurable_im.comp ((measurable_pi_apply t).comp htip)
  exact N21_2.measurable_decodePlane.comp
    ((N21_2.measurable_encodeRealPath.comp measurable_fst).prodMk
      ((N21_2.measurable_encodeRealPath.comp measurable_snd).prodMk
        ((N21_2.measurable_encodeRealPath.comp hre).prodMk
          (N21_2.measurable_encodeRealPath.comp him))))

private theorem rayRead_eq {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X) :
    rayRead (e.U, e.X) = e := by
  have hc := N20_0.continuous_of_generated hg
  have htip : N20_0.exteriorTipM e.U = e.η := N20_0.exteriorTipM_eq_generated hg
  have hpc : e ∈ N20_0.planeCont := ⟨⟨hc.1, hc.2⟩, hX⟩
  refine Eq.trans ?_ (N21_2.decodePlane_encode hpc)
  simp only [rayRead, N21_2.encodePlane, htip]

/-- Card 36 from the conclusion of card 32. -/
theorem chart_law_of_fixed {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (hp : p.good) (hK : 4 < p.q) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P)
    (hF : ∀ s : ℝ, Given P
      (fun x u => (cis (-(d.e x).w (min u s)), (d.e x).w (min u s) - (d.e x).v (min u s)))
      (fun x => diskReduction p.r
        (⟨fun t => (d.e x).w (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s),
          fun i t => if i = 0 then (d.e x).v (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)
            else 0,⊤⟩,
          shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))
      (fun z => (diskK p.q p.b p.C (CircleWord.reciprocal (-(z s).1.arg)
        (-(z s).1.arg - (z s).2) p.ρ)).map (diskReduction p.r)))
    (X : Ω → PlaneRay) (hx : HasLawOn P X p.rayLaw)
    (ha : ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x) (s : ℝ) :
    HasLawOn P (fun x => (X x, reduceField p.r (restrictField punctured
        (shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))))
      ((entrance p).map (fun x => (x.1,x.1.rechart p s x.2))) := by
  have hq : 0 < p.q := lt_trans (by norm_num) hK
  have hc : ∀ᵐ x ∂P, (d.e x).chain := hd.2.1.mono fun _ h => h.1
  have hA := angles_of_fixed p hp hK p.C P d.h hd.1 d.e hc
    (fun s => ⟨_, fun x => ⟨-fracTurn (-(d.e x).w s) - (d.e x).w s, rfl⟩, hF s⟩)
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  haveI : IsProbabilityMeasure (entrance p) := hE.2.1.1
  haveI : IsProbabilityMeasure (wpField p.r) := by
    rw [← hE.1.2]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hE.2.1.1
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hd.1.1).1 (by rw [hd.1.2]; infer_instance)
  have hrayE : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hE.1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
  set F : Ω → (ℝ → ℝ) × (ℝ → ℝ) := fun x =>
    (fun s => -(d.e x).w s + (fracTurn (-(d.e x).w 0)+(d.e x).w 0),
      fun s => (d.e x).w s-(d.e x).v s) with hFdef
  change HasLawOn P F ((entrance p).map (fun x => (x.1.U,x.1.X))) at hA
  set G : Ω → Radial × ModField punctured p.r := fun x => diskReduction p.r
    (⟨fun t => (d.e x).w (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s),
      fun i t => if i = 0 then (d.e x).v (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)
        else 0,⊤⟩,
      shift ((d.e x).diskField p s (d.h x).rep) (-p.P)) with hG
  set H : Ω → ℝ → ℂ × ℝ := fun x => clipHist s (F x) with hH
  set K : (ℝ → ℂ × ℝ) → Measure (Radial × ModField punctured p.r) := fun z =>
    (diskK p.q p.b p.C (CircleWord.reciprocal (-(z s).1.arg)
      (-(z s).1.arg - (z s).2) p.ρ)).map (diskReduction p.r) with hKdef
  have hcis : ∀ (x : Ω) (u : ℝ), cis ((F x).1 u) = cis (-(d.e x).w u) := by
    intro x u
    have h1 : cis (fracTurn (-(d.e x).w 0) + (d.e x).w 0) = 1 := by
      have h2 : cis (fracTurn (-(d.e x).w 0)) = cis (-(d.e x).w 0) := N21_3.cis_fracTurn' _
      rw [cis_add', h2, ← cis_add', neg_add_cancel]
      simp [cis]
    change cis (-(d.e x).w u + (fracTurn (-(d.e x).w 0) + (d.e x).w 0)) = _
    rw [cis_add', h1, mul_one]
  -- the survey disintegration on the normalised history
  have hS : Given P H G K := by
    have he : H = fun x u =>
        (cis (-(d.e x).w (min u s)), (d.e x).w (min u s) - (d.e x).v (min u s)) := by
      funext x u
      refine Prod.ext (hcis x _) ?_
      rfl
    rw [he]
    exact hF s
  -- the entrance disintegration on the same history
  set H' : PlanePair p → ℝ → ℂ × ℝ := fun x => clipHist s (x.1.U, x.1.X) with hH'
  set G' : PlanePair p → Radial × ModField punctured p.r := fun x =>
    (x.1.inward s, x.1.rechart p s x.2) with hG'
  have hmapH : P.map H = (entrance p).map H' := by
    have hUX : Measurable (fun r : PlanePair p => (r.1.U, r.1.X)) :=
      (N20_0.measurable_planeU.comp measurable_fst).prodMk
        (N20_0.measurable_planeX.comp measurable_fst)
    have h1 : P.map H = (P.map F).map (clipHist s) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_clipHist s).aemeasurable hA.1).symm
    rw [h1, hA.2, Measure.map_map (measurable_clipHist s) hUX]
    rfl
  have hR : Given (entrance p) H' G' K := by
    obtain ⟨L, hL, hres⟩ := hE.2.2.2
    have hG1 := hres (fun _ => s) (N21_3.recordStop_const (entrance p) s)
    let pr : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ → ℂ × ℝ :=
      fun z u => ((z.2.1 u).1, (z.2.1 u).2.1)
    have hpr : Measurable pr := by
      refine Measurable.of_eval fun u => ?_
      have h1 : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => z.2.1 u :=
        (measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)
      exact (measurable_fst.comp h1).prodMk
        (measurable_fst.comp (measurable_snd.comp h1))
    obtain ⟨⟨L0, hL0, hL0e⟩, -⟩ := (Classical.epsilon_spec
      (N21_1Pair.exists_diskKernels_all p.q p.b p.C hq)).1
    let word : (ℝ → ℂ × ℝ) → CircleWord := fun z =>
      CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg - (z s).2) p.ρ
    have hθm : Measurable fun z : ℝ → ℂ × ℝ => -(z s).1.arg :=
      (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply s))).neg
    have hword : Measurable word := (N21_3.measurable_reciprocal p.ρ).comp
      (hθm.prodMk (hθm.sub (measurable_snd.comp (measurable_pi_apply s))))
    let K0 : (ℝ → ℂ × ℝ) → Measure (Radial × ModField punctured p.r) := fun z =>
      (L0 (word z)).map (diskReduction p.r)
    have hd' : Measurable (diskReduction p.r) := N21_2.measurable_diskReduction p
    have hK0 : Measurable K0 := (Measure.measurable_map _ hd').comp (hL0.comp hword)
    let S : Set (ℝ → ℂ × ℝ) := {z | (z s).2 ∈ Icc (0 : ℝ) (2 * π)}
    have hSm : MeasurableSet S :=
      (measurable_snd.comp (measurable_pi_apply s)) measurableSet_Icc
    have hlegal : ∀ z ∈ S, (word z).legal := by
      intro z hz
      refine ⟨ordered_recip hz, fun y _ => ?_⟩
      change -2 < (∑ i : Fin 1, if (word z).gap i ≤ y then p.ρ else 0) ∧
        -2 < (∑ i : Fin 1, if y ≤ (word z).gap i then p.ρ else 0)
      simp only [Fin.sum_univ_one]
      constructor <;> split_ifs <;> first | exact hp.2 | norm_num
    have hKD := Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all p.q p.b p.C hq)
    have hKS : ∀ z ∈ S, K z = K0 z ∧ (L (word z)).map (diskReduction p.r) = K0 z ∧
        IsProbabilityMeasure (K0 z) := by
      intro z hz
      have hlg := hlegal z hz
      have hLa : L (word z) = diskK p.q p.b p.C (word z) :=
        (n24_2 p.q p.b p.C (word z) hq hlg _
          (N24_1.diskSurvival_of_diskKernels hq hL hlg)).2
      have h0 : L0 (word z) = diskK p.q p.b p.C (word z) := hL0e hlg.1
      have h1 : K z = K0 z := by
        show (diskK p.q p.b p.C (word z)).map (diskReduction p.r) = _
        rw [← h0]
      refine ⟨h1, by rw [hLa, ← h0], ?_⟩
      haveI : IsProbabilityMeasure (diskK p.q p.b p.C (word z)) := hKD.1.2 _ hlg.1
      rw [← h1]
      exact (Measure.isProbabilityMeasure_map_iff hd'.aemeasurable).2 inferInstance
    have hrec : ∀ᵐ x ∂entrance p, pr (x.1.record p.ρ s) = H' x ∧ H' x ∈ S ∧
        x.1.initial p.ρ s = word (H' x) := by
      filter_upwards [hrayE] with x hx1
      refine ⟨rfl, ?_, ?_⟩
      · change x.1.X (min s s) ∈ Icc (0 : ℝ) (2 * π)
        rw [min_self]
        exact ((hx1.1 s).2.2.2 s le_rfl).1
      · change x.1.initial p.ρ s = CircleWord.reciprocal (-(cis (x.1.U (min s s))).arg)
          (-(cis (x.1.U (min s s))).arg - x.1.X (min s s)) p.ρ
        rw [min_self]
        rfl
    have hH'm : AEMeasurable H' (entrance p) :=
      (hpr.comp_aemeasurable hG1.1).congr (hrec.mono fun _ h => h.1)
    have hmem : ∀ᵐ z ∂(entrance p).map H', z ∈ S :=
      (ae_map_iff hH'm hSm).2 (hrec.mono fun _ h => h.2.1)
    have h0 : Given (entrance p) H' G' K0 := by
      refine ⟨hH'm, hG1.2.1, hK0.aemeasurable, hmem.mono fun z hz => (hKS z hz).2.2,
        fun A B hA hB => ?_⟩
      have h1 := hG1.2.2.2.2 (pr ⁻¹' A) B (hpr hA) hB
      have hset : (entrance p) {x | H' x ∈ A ∧ G' x ∈ B} =
          (entrance p) {x | x.1.record p.ρ s ∈ pr ⁻¹' A ∧ G' x ∈ B} := by
        refine measure_congr (Filter.eventuallyEqSet_iff.2 (hrec.mono fun x hx => ?_))
        change H' x ∈ A ∧ _ ↔ pr (x.1.record p.ρ s) ∈ A ∧ _
        rw [hx.1]
      rw [hset]
      refine h1.trans ?_
      have hae : (fun x : PlanePair p => x.1.record p.ρ s) ⁻¹' (pr ⁻¹' A) =ᵐ[entrance p]
          H' ⁻¹' A := by
        refine Filter.eventuallyEqSet_iff.2 (hrec.mono fun x hx => ?_)
        change pr (x.1.record p.ρ s) ∈ A ↔ H' x ∈ A
        rw [hx.1]
      rw [Measure.restrict_congr_set hae]
      refine lintegral_congr_ae (ae_restrict_of_ae (hrec.mono fun x hx => ?_))
      change (L (x.1.initial p.ρ s)).map (diskReduction p.r) B = K0 (H' x) B
      rw [hx.2.2, (hKS _ hx.2.1).2.1]
    exact N20_0.given_kernel_congr h0 (hmem.mono fun z hz => (hKS z hz).1.symm)
  have hjoint := joint_law_of_given hS hR hmapH
  -- recovery of the ray from the history and the continuation
  set Rec : (ℝ → ℂ × ℝ) × (Radial × ModField punctured p.r) →
      PlaneRay × ModField punctured p.r := fun z =>
    (rayRead (recPair s (z.1, z.2.1)), z.2.2) with hRec
  have hRecm : Measurable Rec :=
    (measurable_rayRead.comp ((measurable_recPair s).comp
      (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd.snd
  have hsur : ∀ᵐ x ∂P, Rec (H x, G x) = (X x, reduceField p.r (restrictField punctured
      (shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))) := by
    filter_upwards [ha, hc] with x hxa hch
    have hw : Continuous (d.e x).w := continuousOn_univ.1 hch.2.1.1
    have hv : Continuous (d.e x).v := continuousOn_univ.1 hch.2.1.2.1
    have hU : Continuous (F x).1 := hw.neg.add continuous_const
    have hXc : Continuous (F x).2 := hw.sub hv
    have h0 : (F x).1 0 = fracTurn ((F x).1 0) := by
      have h1 : (F x).1 0 = fracTurn (-(d.e x).w 0) := by
        change -(d.e x).w 0 + (fracTurn (-(d.e x).w 0) + (d.e x).w 0) = _
        ring
      have h2 : fracTurn ((F x).1 0) = fracTurn (-(d.e x).w 0) :=
        congrArg Complex.arg (hcis x 0)
      rw [h2, h1]
    have hrec : recPair s (H x, (G x).1) = F x := by
      refine recPair_eq hU h0 s fun t => ?_
      change ((d.e x).w (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)) -
          ((d.e x).w (s+(0:ℝ≥0)) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)) = _ ∧
        ((d.e x).v (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)) -
          ((d.e x).v (s+(0:ℝ≥0)) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)) = _
      simp only [hFdef, NNReal.coe_zero, add_zero]
      exact ⟨by ring, by ring⟩
    have hXx : ((X x).U, (X x).X) = F x := hxa.2
    have hXc' : Continuous (X x).X := by
      rw [show (X x).X = (F x).2 from congrArg Prod.snd hXx]
      exact hXc
    refine Prod.ext ?_ rfl
    change rayRead (recPair s (H x, (G x).1)) = X x
    rw [hrec, ← hXx]
    exact rayRead_eq hxa.1 hXc'
  have hent : ∀ᵐ x ∂entrance p, Rec (H' x, G' x) = (x.1, x.1.rechart p s x.2) := by
    filter_upwards [hrayE] with x hx1
    have hc1 := N20_0.continuous_of_generated hx1.1
    have hrec : recPair s (H' x, (G' x).1) = (x.1.U, x.1.X) := by
      refine recPair_eq hc1.1 hx1.2.2 s fun t => ?_
      change (x.1.w s - (x.1.U (s + t) - x.1.U s)) - (x.1.w s - (x.1.U (s + (0 : ℝ≥0)) - x.1.U s))
          = _ ∧ (x.1.w s - (x.1.U (s + t) - x.1.U s) - x.1.X (s + t)) -
        (x.1.w s - (x.1.U (s + (0 : ℝ≥0)) - x.1.U s) - x.1.X (s + (0 : ℝ≥0))) = _
      simp only [NNReal.coe_zero, add_zero]
      exact ⟨by ring, by ring⟩
    refine Prod.ext ?_ rfl
    change rayRead (recPair s (H' x, (G' x).1)) = x.1
    rw [hrec]
    exact rayRead_eq hx1.1 hx1.2.1
  have hmS : AEMeasurable (fun x => (H x, G x)) P := hS.1.prodMk hS.2.1
  have hmR : AEMeasurable (fun x => (H' x, G' x)) (entrance p) := hR.1.prodMk hR.2.1
  have h1 := congrArg (Measure.map Rec) hjoint
  rw [AEMeasurable.map_map_of_aemeasurable hRecm.aemeasurable hmS,
    AEMeasurable.map_map_of_aemeasurable hRecm.aemeasurable hmR,
    Measure.map_congr (show Rec ∘ (fun x => (H x, G x)) =ᵐ[P] _ from hsur),
    Measure.map_congr (show Rec ∘ (fun x => (H' x, G' x)) =ᵐ[entrance p] _ from hent)] at h1
  exact ⟨(hRecm.comp_aemeasurable hmS).congr hsur, h1⟩

end IGBlueprint.Lib.N34_2
