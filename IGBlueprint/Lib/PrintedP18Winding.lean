import IGBlueprint.Lib.PrintedP18Canon
import IGBlueprint.Lib.PrintedP18Orders
import IGBlueprint.Lib.PrintedP18Plane
import IGBlueprint.Lib.N30_2FinCode
import IGBlueprint.Lib.N30_2FinA2
import IGBlueprint.Lib.N30_4FinCutRep
import IGBlueprint.Lib.N30_4FinSMeG

/-!
# IG IV, Theorem 1.8 in the plane: the integers of the mixture

"where `h` is defined up to a global multiple of `2πχ` if `D = ℂ`" and "with flow line boundary conditions
with angle `θ_{ξ_j}` on each of `η_{ξ_j}([0,τ_j])`".

`windingPlane`: given the paths alone, the law of the field is a mixture over integers, and every mean in the
mixture has the flow line heights up to full turns, one number of turns for each line.

The proof: a pair (record, integers) of positive weight comes from a sample with the same record and these
integers, for almost every record. For this the sample space has to be almost standard (`PrintedP18Canon`).
Two samples with the same record have the same pieces, and their rays differ by one integer for each line.
-/

set_option autoImplicit false
-- some lemmas on one sample do not use the measurable structure
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18Winding
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2FinG IGBlueprint.PrintedIV.P18

/-! ### Two rays with the same record -/

section Rays

variable {p : Seed} {V : Window} {g g' : Ray}

theorem absolute_of_past {a b : PlaneRay} {t : ℝ} (h : SamePast b (a.absolute t) t) :
    a.absolute t = b.absolute t := by
  have e : ∀ u, min t (min t u) = min t u := fun u => by rw [← min_assoc, min_self]
  have hU : a.U ∘ min t = b.U ∘ min t := funext fun u => by
    have h1 : b.U (min t u) = a.U (min t (min t u)) := h.U (mem_Iic.2 (min_le_left t u))
    rw [e] at h1; exact h1.symm
  have hX : a.X ∘ min t = b.X ∘ min t := funext fun u => by
    have h1 : b.X (min t u) = a.X (min t (min t u)) := h.X (mem_Iic.2 (min_le_left t u))
    rw [e] at h1; exact h1.symm
  have hη : a.η ∘ min t = b.η ∘ min t := funext fun u => by
    have h1 : b.η (min t u) = a.η (min t (min t u)) := h.η (mem_Iic.2 (min_le_left t u))
    rw [e] at h1; exact h1.symm
  unfold PlaneRay.absolute
  rw [hU, hX, hη]

theorem clock_absolute (h : Rg p V g) {k : ℕ} {t : ℝ} (hk : t ≤ Ray.endTime V g k) :
    Ray.atClock V g t = (g k).absolute t :=
  absolute_of_past (N30_4FinSMe.clock_past h le_rfl ⟨k, hk⟩ hk)

theorem endTime_mono (h : Rg p V g) : Monotone (Ray.endTime V g) :=
  (strictMono_nat_of_lt_succ (N30_4FinCut.endTime_lt h)).monotone

/-- Two rays whose shown pieces agree up to `δ` turns are, at a shown time, the same up to `δ` turns. -/
theorem piece (h : Rg p V g) (h' : Rg p V g') {c : RayCut} {δ : ℤ} (hv : c.valid V g') {t : ℝ}
    (hc : c.containsTime t) (hl : Ray.live V g t) (he : c.sample g = (c.sample g').addIndex δ) :
    Ray.live V g' t ∧ Ray.atClock V g t = (Ray.atClock V g' t).addIndex δ := by
  have hl' : Ray.live V g' t := by
    cases c with
    | seed => exact hc.elim
    | cut s => exact N30_3FinAdv.live_mono hv hc
    | full =>
      have he' : g = g'.addIndex δ := he
      obtain ⟨k, hk⟩ := hl
      rw [he'] at hk
      exact ⟨k, hk⟩
  refine ⟨hl', ?_⟩
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hl'
  rw [clock_absolute h (ha.trans (endTime_mono h (le_max_left a b))),
    clock_absolute h' (hb.trans (endTime_mono h' (le_max_right a b)))]
  have hk := congrFun he (max a b)
  cases c with
  | seed => exact hc.elim
  | cut s =>
    have hts : t ≤ s := hc
    have hk' : (g (max a b)).absolute s = ((g' (max a b)).absolute s).addIndex δ := hk
    have e1 : ∀ e : PlaneRay, (e.absolute s).absolute t = e.absolute t := fun e => by
      rw [N22_1.absolute_absolute, min_eq_right hts]
    rw [← e1 (g _), hk', ← e1 (g' _)]
    rfl
  | full =>
    have hk' : g (max a b) = (g' (max a b)).addIndex δ := hk
    rw [hk']
    rfl

theorem turn_unique {e : PlaneRay} {a b : ℤ} (h : e.addIndex a = e.addIndex b) : a = b := by
  have h1 : e.U 0 + a * fullTurn = e.U 0 + b * fullTurn := congrFun (congrArg PlaneRay.U h) 0
  exact_mod_cast mul_right_cancel₀ fullTurn_ne_zero (add_left_cancel h1)

theorem turn_turn (e : PlaneRay) (a b : ℤ) : (e.addIndex a).addIndex b = e.addIndex (a + b) :=
  congrFun (ray_addIndex_addIndex (fun _ => e) a b) 0

theorem addIndex_zero (g : Ray) : Ray.addIndex g 0 = g := by
  funext k
  simp [Ray.addIndex, PlaneRay.addIndex]

end Rays

/-! ### Two samples with the same record -/

section Samples

variable {n m : ℕ} {U : Window} {z : Fin n → ℂ}

theorem of_record [NeZero n] {γ γ' : Fin n → Ray} {s s' : Schedule n m}
    (h : Schedule.record U z γ s .geometric = Schedule.record U z γ' s' .geometric) (j : Fin m) :
    (s j).label = (s' j).label ∧ (s j).atCut = (s' j).atCut ∧
      ((s j).atCut ≠ .seed → (s j).atCut.sample (γ (s j).label) =
        ((s' j).atCut.sample (γ' (s' j).label)).addIndex ((s j).index U z γ - (s' j).index U z γ')) := by
  have e : entry (Schedule.record U z γ s .geometric) j = entry (Schedule.record U z γ' s' .geometric) j := by
    rw [h]
  rw [entry_record, entry_record] at e
  have e2 : (s j).atCut = (s' j).atCut := congrArg (fun a => a.2.1) e
  refine ⟨congrArg (fun a => a.1) e, e2, fun hc => ?_⟩
  have hc' : (s' j).atCut ≠ .seed := e2 ▸ hc
  have e3 := congrArg (fun a => a.2.2.2) e
  simp only [rep1, Request.shows, ite_eq_right hc, ite_eq_right hc', Bool.false_eq_true, ite_false] at e3
  have e4 := congrArg (fun g => Ray.addIndex g ((s j).index U z γ)) e3
  simp only [ray_addIndex_addIndex, neg_add_cancel, addIndex_zero] at e4
  rw [e4]
  congr 1
  ring

variable {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {r : SurveyRun d m Ω}

theorem complement_eq {x x' : Ω} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hg' : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x' i)) (hf : d.cutsFit (r.γ x) (r.s x))
    (hf' : d.cutsFit (r.γ x') (r.s x')) (hZ : r.Z x' = r.Z x) : r.complement x' = r.complement x := by
  have h1 := outside_eq_readWin' (U := d.b.U) (z := d.z) .geometric hf hg
  have h2 := outside_eq_readWin' (U := d.b.U) (z := d.z) .geometric hf' hg'
  have h3 : Schedule.record d.b.U d.z (r.γ x') (r.s x') .geometric =
      Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric := hZ
  rw [h3] at h2
  exact h2.trans h1.symm

/-- The clause on the pieces in `SurveyRun.prescriptions`, at one sample. -/
def Pieces (r : SurveyRun d m Ω) (x : Ω) (M : Fld d.b.U) : Prop :=
  let V := r.complement x
  ∀ j : Fin m, ∀ t : ℚ, (r.s x j).atCut.containsTime t →
    let i := (r.s x j).label
    let z := d.z i
    let U := around d.b.U z
    let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
    Ray.live U (r.γ x i) t → e.freshTip t →
    ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
      ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points V) →
      (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
      ∀ u ∈ Ioo 0 R, oddAcross u
        (fun w => hvalue M (f w) - (e.mean d.p t (f w-z) - d.θ i*d.p.σ))

/-- `Pieces` with the label as a variable. -/
theorem Pieces.at {x : Ω} {M : Fld d.b.U} (h : Pieces r x M) (j : Fin m) (t : ℚ)
    (hc : (r.s x j).atCut.containsTime t) (i : Fin n) (hi : (r.s x j).label = i) (e : PlaneRay)
    (he : e = (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t).addIndex (-r.origin x))
    (hl : Ray.live (around d.b.U (d.z i)) (r.γ x i) t) (hfr : e.freshTip t) (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (h1 : ContinuousOn f (closure (halfDisk R))) (h2 : InjOn f (closure (halfDisk R)))
    (h3 : DifferentiableOn ℂ f (halfDisk R)) (h4 : MapsTo f (halfDisk R) (points (r.complement x)))
    (h5 : ∀ y ∈ Ioo (-R) R, f y - d.z i ∈ e.trace t) :
    ∀ u ∈ Ioo 0 R, oddAcross u
      (fun w => hvalue M (f w) - (e.mean d.p t (f w - d.z i) - d.θ i * d.p.σ)) := by
  subst hi he
  exact h j t hc hl hfr f R hR h1 h2 h3 h4 h5

/-- **Two samples with the same record**: the clause on the pieces passes from one to the other, with one
number of turns for each line. -/
theorem turned_of [NeZero n] {x x' : Ω} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hg' : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x' i)) (hf : d.cutsFit (r.γ x) (r.s x))
    (hf' : d.cutsFit (r.γ x') (r.s x')) (hZ : r.Z x' = r.Z x) {N : Fld d.b.U} (hb : Pieces r x' N) :
    ∃ b : Fin n → ℤ, turned r x N b := by
  have hrec : Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric =
      Schedule.record d.b.U d.z (r.γ x') (r.s x') .geometric := hZ.symm
  set ix : Fin m → ℤ := fun j => (r.s x j).index d.b.U d.z (r.γ x) with hix
  set ix' : Fin m → ℤ := fun j => (r.s x' j).index d.b.U d.z (r.γ x') with hix'
  -- the rays of one piece
  have key : ∀ (j : Fin m) (i : Fin n), (r.s x j).label = i → (r.s x j).atCut ≠ .seed → ∀ t : ℝ,
      (r.s x j).atCut.containsTime t → Ray.live (around d.b.U (d.z i)) (r.γ x i) t →
      Ray.live (around d.b.U (d.z i)) (r.γ x' i) t ∧
        Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t =
          (Ray.atClock (around d.b.U (d.z i)) (r.γ x' i) t).addIndex (ix j - ix' j) := by
    rintro j _ rfl hc t ht hl
    obtain ⟨h1, h2, h3⟩ := of_record hrec j
    have h4 := h3 hc
    have hv : (r.s x' j).atCut.valid (around d.b.U (d.z (r.s x' j).label)) (r.γ x' (r.s x' j).label) := hf' j
    rw [← h1, ← h2] at h4 hv
    exact piece (hg _) (hg' _) hv ht hl h4
  -- the shift is the same for all pieces of a line
  have hlow : ∀ j : Fin m, (r.s x j).atCut ≠ .seed → ∃ t₀ : ℝ, ∀ t ≤ t₀, (r.s x j).atCut.containsTime t ∧
      Ray.live (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) t := by
    intro j hc
    have hv : (r.s x j).atCut.valid (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) := hf j
    cases h : (r.s x j).atCut with
    | seed => exact absurd h hc
    | cut s =>
      rw [h] at hv
      exact ⟨s, fun t ht => ⟨ht, N30_3FinAdv.live_mono hv ht⟩⟩
    | full => exact ⟨Ray.endTime _ _ 0, fun t ht => ⟨trivial, 0, ht⟩⟩
  have huniq : ∀ j j' : Fin m, (r.s x j).atCut ≠ .seed → (r.s x j').atCut ≠ .seed →
      (r.s x j').label = (r.s x j).label → ix j - ix' j = ix j' - ix' j' := by
    intro j j' hc hc' hj
    obtain ⟨t₁, h1⟩ := hlow j hc
    obtain ⟨t₂, h2⟩ := hlow j' hc'
    obtain ⟨a1, a2⟩ := h1 _ (min_le_left t₁ t₂)
    have b1 := (h2 _ (min_le_right t₁ t₂)).1
    exact turn_unique ((key j _ rfl hc _ a1 a2).2.symm.trans (key j' _ hj hc' _ b1 a2).2)
  let b : Fin n → ℤ := fun i =>
    if h : ∃ j, (r.s x j).label = i ∧ (r.s x j).atCut ≠ .seed then
      r.origin x - r.origin x' - (ix h.choose - ix' h.choose) else 0
  have hbj : ∀ j, (r.s x j).atCut ≠ .seed →
      b (r.s x j).label = r.origin x - r.origin x' - (ix j - ix' j) := by
    intro j hc
    have h : ∃ j', (r.s x j').label = (r.s x j).label ∧ (r.s x j').atCut ≠ .seed := ⟨j, rfl, hc⟩
    show (if h : ∃ j', (r.s x j').label = (r.s x j).label ∧ (r.s x j').atCut ≠ .seed then
      r.origin x - r.origin x' - (ix h.choose - ix' h.choose) else 0) = _
    rw [dite_eq_left h, huniq j h.choose hc h.choose_spec.2 h.choose_spec.1]
  have hC := complement_eq hg hg' hf hf' hZ
  refine ⟨b, ?_⟩
  intro j t hc i z U e hl hfr f R hR h1 h2 h3 h4 h5
  have hact : (r.s x j).atCut ≠ .seed := fun h => by rw [h] at hc; exact hc
  obtain ⟨hl', ha⟩ := key j _ rfl hact t hc hl
  obtain ⟨l1, l2, -⟩ := of_record hrec j
  have he : e = (Ray.atClock (around d.b.U (d.z i)) (r.γ x' i) t).addIndex (-r.origin x') := by
    show (Ray.atClock (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) t).addIndex
      (-r.origin x + b (r.s x j).label) = _
    rw [ha, turn_turn, hbj j hact]
    congr 1
    ring
  exact hb.at j t (l2 ▸ hc) i l1.symm e he hl' hfr f R hR h1 h2 h3 (by rw [hC]; exact h4) h5

end Samples

/-! ### Values of positive weight come from samples -/

section Charged

theorem StdAe.mono {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} (h : StdAe P) (hQ : Q ≪ P) : StdAe Q := by
  obtain ⟨S, i, j, c, d, hc, hd, h⟩ := h
  exact ⟨S, i, j, c, d, hc, hd, hQ.ae_le h⟩

theorem charged {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hP : StdAe P) (hX : StdAe (P.map F)) {q : Ω → Prop} (hq : ∀ᵐ x ∂P, q x) (a : Y) :
    ∀ᵐ x ∂P, K (F x) {a} ≠ 0 → ∃ x', q x' ∧ F x' = F x ∧ G x' = a := by
  obtain ⟨hF, hG, hK, -, hj⟩ := h
  have ha : MeasurableSet ({a} : Set Y) := measurableSet_singleton a
  have hA : NullMeasurableSet (G ⁻¹' {a}) P := hG.nullMeasurableSet_preimage ha
  have hac : P.restrict (G ⁻¹' {a}) ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hstd : StdAe ((P.restrict (G ⁻¹' {a})).map (hF.mk F)) := by
    refine StdAe.mono hX ?_
    rw [Measure.map_congr hF.ae_eq_mk]
    exact hac.map hF.measurable_mk
  have h1 : ∀ᵐ x ∂P.restrict (G ⁻¹' {a}), ∃ x', q x' ∧ F x' = hF.mk F x ∧ G x' = a := by
    filter_upwards [ae_restrict_mem₀ hA, ae_restrict_of_ae hq, ae_restrict_of_ae hF.ae_eq_mk] with x a1 a2 a3
    exact ⟨x, a2, a3, a1⟩
  have h2 := ae_map_of_ae' hF.measurable_mk (StdAe.mono hP hac) hstd
    (p := fun y => ∃ x', q x' ∧ F x' = y ∧ G x' = a) h1
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h3 : P {ω | F ω ∈ B ∧ G ω ∈ ({a} : Set Y)} = 0 := by
    rw [Measure.map_apply hF.measurable_mk hBm, Measure.restrict_apply (hF.measurable_mk hBm)] at hB0
    rw [← hB0]
    refine measure_congr ?_
    filter_upwards [hF.ae_eq_mk] with x hx
    refine propext ?_
    show F x ∈ B ∧ G x ∈ ({a} : Set Y) ↔ hF.mk F x ∈ B ∧ G x ∈ ({a} : Set Y)
    rw [hx]
  rw [hj B {a} hBm ha] at h3
  have hKm : AEMeasurable (fun x => K (F x) {a}) P :=
    (Measure.measurable_coe ha).comp_aemeasurable (hK.comp_aemeasurable hF)
  rw [lintegral_eq_zero_iff' hKm.restrict] at h3
  have h4 := (ae_restrict_iff'₀ (hF.nullMeasurableSet_preimage hBm)).1 h3
  filter_upwards [h4] with x hx hne
  by_contra hcon
  exact hne (hx (hB hcon))

end Charged

/-! ### The record lives on an almost standard space -/

section Record

variable {n m : ℕ}

/-- A measurable form of `GoodRec`. -/
theorem ae_goodRec [NeZero n] {Q : Measure (Reports n)}
    (h : ∀ᵐ L ∂Q, L ∈ N30_2Fin.GoodRec n m) : StdAe Q := N30_2Fin.std_rec.stdAe h

theorem goodRec_iff [NeZero n] (L : Reports n) : L ∈ N30_2Fin.GoodRec n m ↔
    L[m]? = none ∧ (∀ i : Fin m, L[(i : ℕ)]? ≠ none) ∧ ∀ (i : Fin m) (k : ℕ), (entry L i).2.2.2 k ∈ Good := by
  constructor
  · rintro ⟨e, rfl, he⟩
    refine ⟨by simp, fun i => by simp, fun i k => ?_⟩
    rw [entry_ofFn]
    exact he i k
  · rintro ⟨h1, h2, h3⟩
    have hlen : L.length = m := by
      refine le_antisymm (List.getElem?_eq_none_iff.1 h1) (not_lt.1 fun hlt => ?_)
      exact h2 ⟨L.length, hlt⟩ (List.getElem?_eq_none_iff.2 le_rfl)
    refine ⟨fun i => entry L i, ?_, h3⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    simp [entry, List.getElem?_eq_getElem hi]

theorem measurableSet_goodRec [NeZero n] : MeasurableSet (N30_2Fin.GoodRec n m) := by
  have e : N30_2Fin.GoodRec n m = (fun L : Reports n => L[m]?) ⁻¹' {none} ∩
      ((⋂ i : Fin m, ((fun L : Reports n => L[(i : ℕ)]?) ⁻¹' {none})ᶜ) ∩
        ⋂ (i : Fin m) (k : ℕ), (fun L : Reports n => (entry L i).2.2.2 k) ⁻¹' Good) := by
    ext L
    rw [goodRec_iff]
    simp
  rw [e]
  refine (measurable_getElem?' m N2_3.measurableSet_none_opt).inter ((MeasurableSet.iInter fun i : Fin m =>
    (measurable_getElem?' (i : ℕ) N2_3.measurableSet_none_opt).compl).inter
    (MeasurableSet.iInter fun i : Fin m => MeasurableSet.iInter fun k => ?_))
  exact ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_entry (i : ℕ)))))) measurableSet_good

theorem geo_mem {p : Seed} {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {s : Schedule n m}
    (hg : ∀ i, Rg p (around U (z i)) (γ i)) :
    Schedule.record U z γ s .geometric ∈ N30_2Fin.GoodRec n m := by
  refine ⟨_, record_eq _ _ _ _ _, fun i k => ?_⟩
  have h0 : ∀ j k, γ j k ∈ Good := gfam_of_rg hg
  by_cases h : (s i).atCut = .seed
  · have e : (rep1 U z γ .geometric (Request.origin U z γ (List.ofFn s)) (s i)).2.2.2 = default :=
      ite_eq_left h
    rw [e]
    exact N30_2Fin.good_default
  · have e : (rep1 U z γ .geometric (Request.origin U z γ (List.ofFn s)) (s i)).2.2.2 =
        Ray.addIndex ((s i).atCut.sample (γ (s i).label)) (-((s i).index U z γ)) := ite_eq_right h
    rw [e]
    refine N30_2Fin.good_addIndex ?_ _
    cases h' : (s i).atCut with
    | seed => exact absurd h' h
    | cut t => exact good_absolute (h0 _ k) t
    | full => exact h0 _ k

end Record

/-! ### The clause on an almost standard space -/

section Std

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}

theorem std_record [NeZero n] (hZ : AEMeasurable r.Z P)
    (hg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) {Q : Measure Ω} (hQ : Q ≪ P) :
    StdAe (Q.map r.Z) :=
  ae_goodRec ((ae_map_iff (hZ.mono_ac hQ) (measurableSet_goodRec (n := n) (m := m))).2
    (hQ.ae_le (hg.mono fun _ hx => geo_mem hx)))

/-- The last clause of `WindingPlane`, at one sample. -/
def Clause (r : SurveyRun d m Ω) (K : Reports n → Measure (Charges m))
    (N₀ : Reports n × Charges m → Fld d.b.U) (x : Ω) : Prop :=
  ∀ a : Charges m, K (r.Z x) {a} ≠ 0 →
    HarmonicDist (N₀ (r.Z x, a)) (points (r.complement x)) ∧ ∃ b : Fin n → ℤ, turned r x (N₀ (r.Z x, a)) b

theorem clause_std [NeZero n] (hP : StdAe P) (hleg : r.legal P) {M : Ω → Fld d.b.U} (hmk : r.marked P M)
    (hpr : r.prescriptions P M) {K : Reports n → Measure (Charges m)} {N₀ : Reports n × Charges m → Fld d.b.U}
    (hG : Given (P.restrict r.positive) r.Z r.J K)
    (hM : ∀ᵐ x ∂P.restrict r.positive, M x = N₀ (r.Z x, r.J x)) :
    ∀ᵐ x ∂P.restrict r.positive, Clause r K N₀ x := by
  have hs := hleg.1
  have hprob : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hrg := (ae_rays hs).2
  have hfit : ∀ᵐ x ∂P, d.cutsFit (r.γ x) (r.s x) :=
    ae_all_iff.2 fun j => ((N30_5Fin.adapted_of_legal hleg).2 j).1
  have hac : P.restrict r.positive ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hq : ∀ᵐ x ∂P.restrict r.positive, (∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) ∧
      d.cutsFit (r.γ x) (r.s x) ∧ HarmonicDist (N₀ (r.Z x, r.J x)) (points (r.complement x)) ∧
        Pieces r x (N₀ (r.Z x, r.J x)) := by
    filter_upwards [hac.ae_le hrg, hac.ae_le hfit, hmk.2.2.2.2.2.1, hpr, hM] with x a1 a2 a3 a4 a5
    rw [← a5]
    exact ⟨a1, a2, a3, a4.2⟩
  have h1 := fun a => charged hG (StdAe.mono hP hac) (std_record hmk.1 hrg hac) hq a
  filter_upwards [ae_all_iff.2 h1, hac.ae_le hrg, hac.ae_le hfit] with x h2 a1 a2 a ha
  obtain ⟨x', ⟨b1, b2, b3, b4⟩, e1, e2⟩ := h2 a ha
  rw [e1, e2] at b3 b4
  rw [complement_eq a1 b1 a2 b2 e1] at b3
  exact ⟨b3, turned_of a1 b1 a2 b2 e1 b4⟩

end Std

/-! ### Back to the space of the run -/

section Pull

variable {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {P' : Measure Ω'} {Φ : Ω → Ω'}

theorem given_pull (hΦ : AEMeasurable Φ P) (hP : P.map Φ = P') {F' : Ω' → X} {G' : Ω' → Y} {K : X → Measure Y}
    (h : Given P' F' G' K) {F : Ω → X} {G : Ω → Y} (hF : ∀ᵐ x ∂P, F' (Φ x) = F x)
    (hG : ∀ᵐ x ∂P, G' (Φ x) = G x) : Given P F G K := by
  subst hP
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : P.map F = (P.map Φ).map F' := by
    rw [AEMeasurable.map_map_of_aemeasurable h1 hΦ]
    exact Measure.map_congr (hF.mono fun x a => a.symm)
  refine ⟨(h1.comp_aemeasurable hΦ).congr hF, (h2.comp_aemeasurable hΦ).congr hG, by rw [e]; exact h3,
    by rw [e]; exact h4, fun A B hA hB => ?_⟩
  have i1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = (P.map Φ) {y | F' y ∈ A ∧ G' y ∈ B} := by
    have hn : NullMeasurableSet {y | F' y ∈ A ∧ G' y ∈ B} (P.map Φ) :=
      (h1.nullMeasurableSet_preimage hA).inter (h2.nullMeasurableSet_preimage hB)
    rw [Measure.map_apply₀ hΦ hn]
    refine measure_congr ?_
    filter_upwards [hF, hG] with x a b
    refine propext ?_
    show F x ∈ A ∧ G x ∈ B ↔ F' (Φ x) ∈ A ∧ G' (Φ x) ∈ B
    rw [a, b]
  have j1 : (P.restrict (F ⁻¹' A)).map Φ = (P.map Φ).restrict (F' ⁻¹' A) :=
    N30_2FinA2.restrict_pull hΦ rfl (h1.nullMeasurableSet_preimage hA) (hF.mono fun x a => by
      show F' (Φ x) ∈ A ↔ F x ∈ A
      rw [a])
  have hKm : AEMeasurable (fun y => K (F' y) B) (P.map Φ) :=
    (Measure.measurable_coe hB).comp_aemeasurable (h3.comp_aemeasurable h1)
  rw [i1, h5 A B hA hB, ← j1, lintegral_map' (by rw [j1]; exact hKm.restrict) hΦ.restrict]
  refine lintegral_congr_ae (ae_restrict_of_ae (hF.mono fun x a => ?_))
  show K (F' (Φ x)) B = K (F x) B
  rw [a]

/-- A conditional expectation given an observation, read through a map. -/
theorem condExp_pull [IsFiniteMeasure P] (hΦ : AEMeasurable Φ P) (hP : P.map Φ = P') {F : Ω' → X}
    (hF : AEMeasurable F P') {f : Ω' → ℂ} (hfi : Integrable f P') :
    (fun x => (P'[f | readSigma P' F]) (Φ x)) =ᵐ[P] P[fun x => f (Φ x) | readSigma P fun x => F (Φ x)] := by
  subst hP
  set J := P.map Φ with hJ
  set v : Ω' → ℂ := J[f | readSigma J F]
  have hvm : StronglyMeasurable[readSigma J F] v := stronglyMeasurable_condExp
  have hvi : Integrable v J := integrable_condExp
  have hle := N42_1Fin.readSigma_le (P := P) fun x => F (Φ x)
  have hleJ := N42_1Fin.readSigma_le (P := J) F
  have hi1 : Integrable (fun x => f (Φ x)) P := (integrable_map_measure hfi.1 hΦ).1 hfi
  have hi2 : Integrable (fun x => v (Φ x)) P := (integrable_map_measure hvi.1 hΦ).1 hvi
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun s _ _ => hi2.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨-, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
    set C' : Set Ω' := toMeasurable J (F ⁻¹' C)
    have hC'm : MeasurableSet C' := measurableSet_toMeasurable _ _
    have hC' : ∀ᵐ y ∂J, y ∈ C' ↔ F y ∈ C := by
      have h5 : NullMeasurableSet (F ⁻¹' C) J := hF.nullMeasurableSet_preimage hC
      filter_upwards [h5.toMeasurable_ae_eq] with y hy
      exact iff_of_eq hy
    have hC'r : MeasurableSet[readSigma J F] C' := N22_1Fin.mem_readSigma.2 ⟨hC'm, C, hC, hC'⟩
    have h4 : s =ᵐ[P] Φ ⁻¹' C' := by
      filter_upwards [h3, ae_of_ae_map hΦ hC'] with x h5 h6
      exact propext (h5.trans h6.symm)
    rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
    have e1 : ∫ x in Φ ⁻¹' C', v (Φ x) ∂P = ∫ y in C', v y ∂J := by
      rw [setIntegral_map hC'm hvi.1 hΦ]
    have e2 : ∫ x in Φ ⁻¹' C', f (Φ x) ∂P = ∫ y in C', f y ∂J := by
      rw [setIntegral_map hC'm hfi.1 hΦ]
    rw [e1, e2]
    exact setIntegral_condExp hleJ hfi hC'r
  · refine ⟨fun x => v (hΦ.mk Φ x), hvm.comp_measurable (N27_3K1.measurable_pull hΦ rfl), ?_⟩
    filter_upwards [hΦ.ae_eq_mk] with x hx
    show v _ = v _
    rw [hx]

end Pull

section Run

variable {n m : ℕ} {d : Survey n} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} {r : SurveyRun d m Ω} {r' : SurveyRun d m Ω'} {Ψ : Ω → Ω'}

/-- The run with one sample. -/
def one (h : Fld d.b.U) (γ : Fin n → Ray) (s : Schedule n m) : SurveyRun d m Unit :=
  ⟨fun _ => h, fun _ => γ, fun _ => s⟩

/-- `r'` at `y` and `r` at `x` are the same. -/
def Same (r : SurveyRun d m Ω) (r' : SurveyRun d m Ω') (x : Ω) (y : Ω') : Prop :=
  r'.h y = r.h x ∧ r'.γ y = r.γ x ∧ r'.s y = r.s x

theorem Same.eq {x : Ω} {y : Ω'} (e : Same r r' x y) :
    one (r'.h y) (r'.γ y) (r'.s y) = one (d := d) (r.h x) (r.γ x) (r.s x) := by
  rw [e.1, e.2.1, e.2.2]

theorem Same.pieces {x : Ω} {y : Ω'} (e : Same r r' x y) {N : Fld d.b.U} (h : Pieces r' y N) : Pieces r x N := by
  have h1 : Pieces (one (r'.h y) (r'.γ y) (r'.s y)) () N := h
  rw [e.eq] at h1
  exact h1

theorem Same.clause {x : Ω} {y : Ω'} (e : Same r r' x y) {K : Reports n → Measure (Charges m)}
    {N₀ : Reports n × Charges m → Fld d.b.U} (h : Clause r' K N₀ y) : Clause r K N₀ x := by
  have h1 : Clause (one (r'.h y) (r'.γ y) (r'.s y)) K N₀ () := h
  rw [e.eq] at h1
  exact h1

theorem Same.Z {x : Ω} {y : Ω'} (e : Same r r' x y) : r'.Z y = r.Z x :=
  congrArg (fun q : SurveyRun d m Unit => q.Z ()) e.eq

theorem Same.R {x : Ω} {y : Ω'} (e : Same r r' x y) : r'.R y = r.R x :=
  congrArg (fun q : SurveyRun d m Unit => q.R ()) e.eq

theorem Same.J {x : Ω} {y : Ω'} (e : Same r r' x y) : r'.J y = r.J x :=
  congrArg (fun q : SurveyRun d m Unit => q.J ()) e.eq

theorem Same.complement {x : Ω} {y : Ω'} (e : Same r r' x y) : r'.complement y = r.complement x := by
  show Schedule.outside d.b.U d.z (r'.γ y) (r'.s y) = Schedule.outside d.b.U d.z (r.γ x) (r.s x)
  rw [e.2.1, e.2.2]

theorem Same.field {x : Ω} {y : Ω'} (e : Same r r' x y) : r'.field y = r.field x :=
  congrArg (fun q : SurveyRun d m Unit => q.field ()) e.eq

theorem Same.positive {x : Ω} {y : Ω'} (e : Same r r' x y) : y ∈ r'.positive ↔ x ∈ r.positive := by
  show Schedule.positive (r'.s y) ↔ Schedule.positive (r.s x)
  rw [e.2.2]

/-- The clauses of `marked`, with the mean composed with the map (`N30_2FinA2.pull_back` with its mean). -/
theorem marked_pull (hp : d.p.good) (hb : d.b.fits d.p) (hΨ : AEMeasurable Ψ P) (hP' : P.map Ψ = P')
    (he : ∀ᵐ x ∂P, Same r r' x (Ψ x)) {M : Ω' → Fld d.b.U} (hM : r'.marked P' M) :
    r.marked P fun x => M (Ψ x) := by
  have hlaw := N29_12Fin.isProb_bg hp hb
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hM
  have eR : ∀ᵐ x ∂P, r'.R (Ψ x) = r.R x := he.mono fun x hx => hx.R
  have eZ : ∀ᵐ x ∂P, r'.Z (Ψ x) = r.Z x := he.mono fun x hx => hx.Z
  have eC : ∀ᵐ x ∂P, r'.complement (Ψ x) = r.complement x := he.mono fun x hx => hx.complement
  have eJ : ∀ᵐ x ∂P, r'.J (Ψ x) = r.J x := he.mono fun x hx => hx.J
  have eF : ∀ᵐ x ∂P, r'.field (Ψ x) = r.field x := he.mono fun x hx => hx.field
  have eP : ∀ᵐ x ∂P, Ψ x ∈ r'.positive ↔ x ∈ r.positive := he.mono fun x hx => hx.positive
  have hnull := N30_2FinA2.null_positive c1
  have h1 : (P.restrict r.positive).map Ψ = P'.restrict r'.positive := N30_2FinA2.restrict_pull hΨ hP' hnull eP
  have h0 : (P.restrict r.positiveᶜ).map Ψ = P'.restrict r'.positiveᶜ :=
    N30_2FinA2.restrict_pull hΨ hP' hnull.compl (eP.mono fun x hx => not_congr hx)
  have a1 : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P.restrict r.positive, q x := fun h => ae_restrict_of_ae h
  have a0 : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P.restrict r.positiveᶜ, q x := fun h => ae_restrict_of_ae h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hP'] at c1
    exact (c1.comp_aemeasurable hΨ).congr eZ
  · exact N30_2FinA2.recovers_pull hΨ hP' c2 eZ eC
  · refine N30_2FinA2.recovers_pull hΨ hP' c3 eR ?_
    filter_upwards [eZ, eJ] with x a b using Prod.ext a b
  · refine N30_2FinA2.recovers_pull hΨ hP' c4 ?_ eR
    filter_upwards [eZ, eJ] with x a b using Prod.ext a b
  · exact N30_2FinA2.recovers_pull hΨ.restrict h1 c5 (a1 eR) (ae_of_all _ fun _ => rfl)
  · rw [← h1] at c6
    filter_upwards [ae_of_ae_map hΨ.restrict c6, a1 eC] with x a b
    rw [← b]; exact a
  · have h2 := N30_2FinA2.green_pull hΨ.restrict h1 c5.1 c7
    rw [N42_1Fin.readSigma_congr (a1 eR)] at h2
    refine ⟨h2.1, h2.2.1, fun φ => ?_⟩
    have h3 : (fun x => cis (r'.field (Ψ x) φ)) =ᵐ[P.restrict r.positive] fun x => cis (r.field x φ) :=
      (a1 eF).mono fun x hx => by beta_reduce; rw [hx]
    refine (condExp_congr_ae h3).symm.trans ((h2.2.2 φ).trans ?_)
    filter_upwards [a1 eC] with x hx
    show charGaussian _ (greenCov (points (r'.complement (Ψ x))) φ φ) = _
    rw [hx]; rfl
  · have h2 : AEMeasurable r'.R (P'.restrict r'.positiveᶜ) := c3.1.restrict
    exact N30_2FinA2.prod_pull hΨ.restrict h0 (N30_2FinA2.law_ne_dirac hp hb) c8 h2 (a0 eR)
      (a0 (he.mono fun x hx => hx.1))

end Run

/-- **The integers of the mixture in the plane.** -/
theorem windingPlane : WindingPlane := by
  intro n m Ω _ d P r hb hd hleg P₁
  have hs := hleg.1
  have hprob : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨M, hmk, hpr, ⟨K, N₀, g1, g2, g3, g4⟩, -⟩ := commutationPlane 0 m Ω d P r hb hd hleg
    refine ⟨M, K, N₀, hmk, hpr, g1, g2, g3, g4, ?_⟩
    have h0 : r.positive = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨i, _⟩ => (r.s x i).label.elim0
    have h1 : P₁ = 0 := by
      show P.restrict r.positive = 0
      rw [h0, Measure.restrict_empty]
    rw [h1, ae_zero]
    exact eventually_bot
  have : NeZero n := ⟨hn.ne'⟩
  have hU0 : d.b.U = ⊤ := by rw [hb]; rfl
  have hU : d.b = .plane d.p.r := by
    rcases bg_cases hs.2.2.2.1 with h | h
    · exact absurd hU0 h.1
    · exact h.2
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hleg', he⟩ := P18Canon.canonical_legal hU r hleg
  have he : ∀ᵐ x ∂P, Same r r' x (Ψ x) := he
  obtain ⟨M, hmk, hpr, ⟨K, N₀, g1, g2, g3, g4⟩, -⟩ := commutationPlane n m Ω' d P' r' hb hd hleg'
  have hcl := clause_std hstd hleg' hmk hpr g1 g3
  have a1 : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P₁, q x := fun h => ae_restrict_of_ae h
  have h1 : P₁.map Ψ = P'.restrict r'.positive :=
    N30_2FinA2.restrict_pull hΨ hP' (N30_2FinA2.null_positive hmk.1) (he.mono fun x hx => hx.positive)
  have hΨ1 : AEMeasurable Ψ P₁ := hΨ.restrict
  rw [← h1] at hcl g3
  refine ⟨fun x => M (Ψ x), K, N₀, marked_pull hs.1 hs.2.2.2.1 hΨ hP' he hmk, ?_,
    given_pull hΨ1 h1 g1 (a1 (he.mono fun x hx => hx.Z)) (a1 (he.mono fun x hx => hx.J)), g2, ?_, fun φ => ?_, ?_⟩
  · have hpr1 : ∀ᵐ y ∂P₁.map Ψ, Pieces r' y (M y) := by
      rw [h1]
      exact hpr.mono fun y hy => hy.2
    show ∀ᵐ x ∂P₁, _
    filter_upwards [ae_of_ae_map hΨ1 hpr1, a1 he] with x a b
    exact ⟨fun h => absurd hU0 h, b.pieces a⟩
  · filter_upwards [ae_of_ae_map hΨ1 g3, a1 he] with x a b
    rw [a, b.Z, b.J]
  · have hint : Integrable (fun y => cis (r'.field y φ)) (P'.restrict r'.positive) :=
      N30_2FinA2.green_int hmk.2.2.2.2.2.2.1 φ
    have k1 := condExp_pull hΨ1 h1 g1.1 hint
    have k2 := g4 φ
    rw [← h1] at k2
    have k3 := ae_of_ae_map hΨ1 k2
    rw [h1] at k3
    have k4 : (fun x => cis (r'.field (Ψ x) φ)) =ᵐ[P₁] fun x => cis (r.field x φ) :=
      a1 (he.mono fun x hx => by beta_reduce; rw [hx.field])
    rw [N42_1Fin.readSigma_congr (a1 (he.mono fun x hx => hx.Z))] at k1
    refine (condExp_congr_ae k4).symm.trans (k1.symm.trans ?_)
    filter_upwards [k3, a1 he] with x a b
    rw [a, b.Z, b.complement]
  · filter_upwards [ae_of_ae_map hΨ1 hcl, a1 he] with x a b
    exact b.clause a

end IGBlueprint.PrintedIV.P18Winding

