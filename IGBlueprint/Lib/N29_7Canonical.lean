import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.OnGood

/-! Node 29.7: the ground ray and its field have one law for all samples, and a
sample of it lives on a standard Borel space. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical NNReal

namespace IGBlueprint.Lib.N29_7.Canonical
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric InteractingSLE.GFF

variable {p : Seed}

theorem ae_good (hp : p.good) :
    ∀ᵐ q ∂entrance p, q.1.generated ∧ Continuous q.1.X := by
  have hgen : ∀ᵐ z ∂entrance p, z.1.generated :=
    (N24_5.isEntrance hp).2.2.1.mono fun z hz t => (hz.2 t).1
  have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
    ae_of_ae_map measurable_fst.aemeasurable
      (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
        fun _ h => h.2.1)
  exact hgen.and hX

theorem addIndex_mem_good {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X) (j : ℤ) :
    e.addIndex j ∈ N24_5.Good := by
  have hc := N20_0.continuous_of_generated hg
  exact ⟨hc.1.add continuous_const, hc.2, hX⟩

theorem planeRay_addIndex_zero (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  simp [PlaneRay.addIndex]

theorem measurable_reduce (r : ℝ) : Measurable (fun y : PlaneField => reduceField r y) :=
  measurable_quot_mk

theorem rep_reduce {r : ℝ} (hr : 0 < r) (z : WPField r) : reduceField r z.rep = z :=
  (N25_2Pin.rep_spec (V := (⊤ : Window)) ⟨0, trivial⟩ hr z).1

theorem reduce_shift_int (r : ℝ) (y : PlaneField) (m : ℤ) :
    reduceField r (shift y ((m : ℝ) * r)) = reduceField r y :=
  (N25_2Pin.reduce_eq_iff.2 ⟨m, rfl⟩ :
    reduceField r y = reduceField r (shift y ((m : ℝ) * r))).symm

/-- **The pair (ground ray, ground field) has one law for all one-ray samples.** -/
theorem exists_pair_law (hp : p.good) (hk : p.q < 4) (t : ℝ) :
    ∃ μ₀ : Measure (Ray × PlaneField), ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {h : Ω → PlaneField} {g : Ω → Ray}, OneRay p P t h g →
      AEMeasurable (fun x => ((g x).ground, (g x).groundField p (h x))) P ∧
      P.map (fun x => ((g x).ground, (g x).groundField p (h x))) = μ₀ := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G, hGm, hGae, hG⟩ := OnGood.exists_good (ae_good hp)
  obtain ⟨Jx, hJxm, hJx⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  have hrep : Measurable fun x : WPField p.r => x.rep := N21_2.measurable_rep hr
  let j : G → ℤ := fun q => Jx (⟨q.1.1, (hG q.1 q.2).1⟩, q.1.2.rep)
  have hjm : Measurable j :=
    hJxm.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
  have hn : Measurable fun q : G => q.1.1.index 0 :=
    (N27_5.measurable_planeIndex 0).comp (measurable_fst.comp measurable_subtype_coe)
  let Φ : PlanePair p → Ray × PlaneField := fun q =>
    if hx : q ∈ G then
      ((q.1.addIndex (-(q.1.index 0))).sequence,
        shift q.2.rep (-((q.1.index 0 : ℝ) + (j ⟨q, hx⟩ : ℝ)) * p.r - t * p.σ))
    else (default, 0)
  have hΦm : Measurable Φ := by
    have hadd : Measurable fun q : G => q.1.1.addIndex (-(q.1.1.index 0)) :=
      N26_1.measurable_addIndex.comp
        ((measurable_fst.comp measurable_subtype_coe).prodMk hn.neg)
    have hseq : Measurable fun q : G => (q.1.1.addIndex (-(q.1.1.index 0))).sequence :=
      N29_2Seq.measurable_sequence.comp (hadd.subtype_mk
        (h := fun q => addIndex_mem_good (hG q.1 q.2).1 (hG q.1 q.2).2 _))
    have hcast : Measurable fun n : ℤ => (n : ℝ) := measurable_from_top
    have hc : Measurable fun q : G =>
        -((q.1.1.index 0 : ℝ) + (j q : ℝ)) * p.r - t * p.σ :=
      ((((hcast.comp hn).add (hcast.comp hjm)).neg).mul_const p.r).sub_const _
    have hsh : Measurable fun q : G =>
        shift q.1.2.rep (-((q.1.1.index 0 : ℝ) + (j q : ℝ)) * p.r - t * p.σ) :=
      (N21_2.measurable_shift_eval (U := ⊤)).comp
        (hc.prodMk (hrep.comp (measurable_snd.comp measurable_subtype_coe)))
    exact (hseq.prodMk hsh).dite measurable_const hGm
  refine ⟨(entrance p).map Φ, ?_⟩
  intro Ω _ P h g hs
  have hS := hs.sample
  simp only [RaySample, Background.plane, ↓reduceIte,
    N34_3.moveField_zero_eq_shift] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  set H : Ω → PlaneField := fun x => shift (h x) (t * p.σ) with hHdef
  change HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p) at hlaw
  change ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
    g x = ((e x).addIndex i).sequence at hseq
  have hae : ∀ᵐ x ∂P, (e x, reduceField p.r (H x)) ∈ G :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hGae)
  have hlog : ∀ᵐ x ∂P, N29_1.TipProps (e x) := by
    have h0 : ∀ᵐ z ∂entrance p, N29_1.LogProps z.1 :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a)
        measurable_fst.aemeasurable (by
          rw [N24_5.map_fst_entrance hp]; exact N29_1.ae_logProps hp hk)
    have h1 : ∀ᵐ x ∂P, N29_1.LogProps (e x) :=
      ae_of_ae_map (p := fun z : PlanePair p => N29_1.LogProps z.1)
        hlaw.1 (hlaw.2.symm ▸ h0)
    exact h1.mono fun x hx => hx.toTipProps
  have key : (fun x => ((g x).ground, (g x).groundField p (h x))) =ᵐ[P]
      fun x => Φ (e x, reduceField p.r (H x)) := by
    filter_upwards [hae, hseq, hlog] with x hx hsq htp
    obtain ⟨i, hal, hγ⟩ := hsq
    set a := e x with ha
    have hgen : a.generated := (hG _ hx).1
    have hclock (s : ℝ) : Ray.atClock ⊤ (g x) s = (a.addIndex i).absolute s := by
      rw [hγ]
      exact Cuts.atClock_sequence htp i s
    have hgi : (g x).groundIndex = -(a.index 0 + i) := by
      change -((Ray.atClock ⊤ (g x) 0).index 0) = _
      rw [hclock, Cuts.index_absolute _ le_rfl, N26_1.index_addIndex]
    have hground : (g x).ground = (a.addIndex (-(a.index 0))).sequence := by
      change Ray.addIndex (g x) (g x).groundIndex = _
      rw [hgi, hγ, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
      congr 2
      omega
    -- the canonical representative of the reduced field
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1
      (rep_reduce hr (reduceField p.r (H x))).symm
    have hf0 := (N24_5Ray.atTip_of_generated hgen 0).1
    have halm := N29_1.aligned_add_int (e := a) hf0 hal m
    rw [← hm] at halm
    have hj : j ⟨_, hx⟩ = i + m := hJx (⟨a, hgen⟩, _) (i + m) halm
    have hfield : (g x).groundField p (h x) =
        shift (reduceField p.r (H x)).rep
          (-((a.index 0 : ℝ) + (j ⟨_, hx⟩ : ℝ)) * p.r - t * p.σ) := by
      change shift (h x) (((g x).groundIndex : ℝ) * p.r) = _
      rw [hj, hgi, hm, hHdef, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
      congr 1
      push_cast
      ring
    have hΦ : Φ (a, reduceField p.r (H x)) =
        ((a.addIndex (-(a.index 0))).sequence,
          shift (reduceField p.r (H x)).rep
            (-((a.index 0 : ℝ) + (j ⟨_, hx⟩ : ℝ)) * p.r - t * p.σ)) := by
      simp only [Φ, dif_pos hx]
    rw [hΦ, ← hfield, ← hground]
  have hΦX : AEMeasurable (fun x => Φ (e x, reduceField p.r (H x))) P :=
    hΦm.comp_aemeasurable hlaw.1
  refine ⟨hΦX.congr key.symm, ?_⟩
  rw [Measure.map_congr key, ← hlaw.2,
    AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hlaw.1]
  rfl

/-- **A one-ray sample on the standard Borel space of entrance samples.** -/
theorem exists_standard {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ}
    {h : Ω → PlaneField} {g : Ω → Ray} (hp : p.good) (hs : OneRay p P t h g) :
    ∃ Q : Measure EntranceSample, ∃ h' : EntranceSample → PlaneField, Measurable h' ∧
      ∃ g' : EntranceSample → Ray, OneRay p Q t h' g' := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have : IsProbabilityMeasure P := hs.prob
  obtain ⟨Ω₀, _, P₀, _, h₀, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, -, -, -, hGiven⟩ :=
    N22_1.exists_absolute_law_with_lift p hp hh.1
  have hAl := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hrep : Measurable fun x : WPField p.r => x.rep := N21_2.measurable_rep hr
  set c : ℝ := t * p.σ with hcdef
  let Ψ : WPField p.r → PlaneField := fun z => (reduceField p.r (shift z.rep (-c))).rep
  have hΨ : Measurable Ψ :=
    hrep.comp ((measurable_reduce p.r).comp
      ((N21_2.measurable_shift_eval (U := ⊤)).comp ((measurable_const (a := -c)).prodMk hrep)))
  let h' : EntranceSample → PlaneField := fun w => Ψ (reduceField p.r w.2)
  have hh' : Measurable h' := hΨ.comp ((measurable_reduce p.r).comp measurable_snd)
  let H' : EntranceSample → PlaneField := fun w => shift (h' w) c
  have hred' (w : EntranceSample) : reduceField p.r (H' w) = reduceField p.r w.2 := by
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1
      (rep_reduce hr (reduceField p.r (shift (reduceField p.r w.2).rep (-c)))).symm
    have hH : H' w = shift (reduceField p.r w.2).rep ((m : ℝ) * p.r) := by
      change shift (Ψ (reduceField p.r w.2)) c = _
      rw [show Ψ (reduceField p.r w.2) = _ from hm, N25_2Pin.shift_shift,
        N25_2Pin.shift_shift]
      congr 1
      ring
    rw [hH, reduce_shift_int, rep_reduce hr]
  -- the law of the field
  have hlawh : HasLawOn Q h' (Background.plane p.r).law := by
    refine ⟨hh'.aemeasurable, ?_⟩
    have hS := hs.sample
    simp only [RaySample, Background.plane, ↓reduceIte,
      N34_3.moveField_zero_eq_shift] at hS
    obtain ⟨-, -, e, hlaw, -⟩ := hS
    set H : Ω → PlaneField := fun x => shift (h x) c with hHdef
    change HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p) at hlaw
    let Λ : WPField p.r → PlaneField := fun x =>
      (reduceField p.r (restrictField ⊤ x.rep)).rep
    have hΛ : Measurable Λ :=
      hrep.comp ((measurable_reduce p.r).comp ((N2_3R.measurable_restrictField (le_refl (⊤ : Window))).comp hrep))
    have e0 : (Background.plane p.r).law = (wpField p.r).map Λ := by
      rw [Background.law, if_pos (show (Background.plane p.r).U = ⊤ from rfl)]
      rfl
    let Ψ₀ : PlaneField → PlaneField := fun y => (reduceField p.r y).rep
    have hΨ₀ : Measurable Ψ₀ := hrep.comp (measurable_reduce p.r)
    have hpt (x : Ω) : Ψ (reduceField p.r (H x)) = Ψ₀ (h x) := by
      obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1
        (rep_reduce hr (reduceField p.r (H x))).symm
      change (reduceField p.r (shift (reduceField p.r (H x)).rep (-c))).rep = _
      have : shift (reduceField p.r (H x)).rep (-c) = shift (h x) ((m : ℝ) * p.r) := by
        rw [hm, hHdef, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
        congr 1
        ring
      rw [this, reduce_shift_int]
    have hRX : AEMeasurable (fun x => reduceField p.r (H x)) P :=
      measurable_snd.comp_aemeasurable hlaw.1
    have h1 : Q.map h' = P.map (fun x => Ψ (reduceField p.r (H x))) := by
      have hq : Q.map (fun w : EntranceSample => reduceField p.r w.2)
          = (entrance p).map Prod.snd := by
        rw [← hJoin, Measure.map_map measurable_snd (measurable_entranceJoin p)]
        rfl
      have hP : P.map (fun x => reduceField p.r (H x)) = (entrance p).map Prod.snd := by
        rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable
          measurable_snd.aemeasurable hlaw.1]
        rfl
      change Q.map (Ψ ∘ fun w : EntranceSample => reduceField p.r w.2)
        = P.map (Ψ ∘ fun x => reduceField p.r (H x))
      rw [← Measure.map_map (g := Ψ) hΨ
          (f := fun w : EntranceSample => reduceField p.r w.2)
          ((measurable_reduce p.r).comp measurable_snd),
        ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hRX, hq, hP]
    refine h1.trans ?_
    rw [funext hpt]
    change P.map (Ψ₀ ∘ h) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hΨ₀.aemeasurable hs.law.1]
    refine (congrArg (Measure.map Ψ₀) hs.law.2).trans ?_
    rw [e0, Measure.map_map hΨ₀ hΛ]
    congr 1
    funext x
    change (reduceField p.r (Λ x)).rep = Λ x
    rw [show reduceField p.r (Λ x) = _ from rep_reduce hr _]
  -- the ray
  let e' : EntranceSample → PlaneRay := fun w => (entranceJoin p w).1
  have he' : Measurable e' := measurable_fst.comp (measurable_entranceJoin p)
  have hev : Measurable (fun y : PlaneField => y (unitTest ⊤)) :=
    (measurable_distOn_iff.1 measurable_id) _
  let k : EntranceSample → ℤ := fun w =>
    ⌊((H' w) (unitTest ⊤) - (F w) (unitTest ⊤)) / p.r⌋
  have hH' : Measurable H' :=
    (N21_2.measurable_shift_eval (U := ⊤)).comp ((measurable_const (a := c)).prodMk hh')
  have hk : Measurable k :=
    Int.measurable_floor.comp (((hev.comp hH').sub (hev.comp hF)).div_const p.r)
  have hf : Measurable fun w => (e' w).addIndex (k w) :=
    N26_1.measurable_addIndex.comp (he'.prodMk hk)
  have hgood : ∀ᵐ w ∂Q, (e' w).generated ∧ Continuous (e' w).X :=
    ae_of_ae_map (p := fun z : PlanePair p => z.1.generated ∧ Continuous z.1.X)
      (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ ae_good hp)
  have hmem : ∀ᵐ a ∂Q.map (fun w => (e' w).addIndex (k w)), a ∈ N24_5.Good :=
    (ae_map_iff hf.aemeasurable N24_5.measurableSet_good).2
      (hgood.mono fun w hw => addIndex_mem_good hw.1 hw.2 _)
  have hg'm : AEMeasurable (fun w => ((e' w).addIndex (k w)).sequence) Q :=
    (N29_2Seq.aemeasurable_sequence hmem).comp_aemeasurable hf.aemeasurable
  refine ⟨Q, h', hh', fun w => ((e' w).addIndex (k w)).sequence, hQ, hlawh, ?_⟩
  refine ⟨(show (0 : ℂ) ∈ points (⊤ : Window) from trivial), hg'm, ?_⟩
  simp only [Background.plane, ↓reduceIte, N34_3.moveField_zero_eq_shift]
  refine ⟨e', ?_, ?_⟩
  · have : (fun w => (e' w, reduceField p.r (H' w))) = entranceJoin p := by
      funext w
      rw [hred']
      rfl
    change HasLawOn Q (fun w => (e' w, reduceField p.r (H' w))) (entrance p)
    rw [this]
    exact ⟨(measurable_entranceJoin p).aemeasurable, hJoin⟩
  · change ∀ᵐ w ∂Q, ∃ i : ℤ, ((e' w).addIndex i).aligned p (H' w) ∧
      ((e' w).addIndex (k w)).sequence = ((e' w).addIndex i).sequence
    filter_upwards [hAl, hRed, hgood] with w hal hred hw
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 (hred.trans (hred' w).symm)
    have hkm : k w = m := by
      change ⌊((H' w) (unitTest ⊤) - (F w) (unitTest ⊤)) / p.r⌋ = m
      rw [hm, N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty,
        mul_one, add_sub_cancel_left, mul_div_cancel_right₀ _ hr.ne', Int.floor_intCast]
    have hf0 := (N24_5Ray.atTip_of_generated hw.1 0).1
    have hal0 : ((e' w).addIndex 0).aligned p (F w) := by
      rw [planeRay_addIndex_zero]
      exact hal
    have halm := N29_1.aligned_add_int (e := e' w) hf0 hal0 m
    rw [zero_add, ← hm] at halm
    exact ⟨k w, hkm.symm ▸ halm, rfl⟩

end IGBlueprint.Lib.N29_7.Canonical
