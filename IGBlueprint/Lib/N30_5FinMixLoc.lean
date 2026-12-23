import IGBlueprint.Lib.N30_5FinMixRpf
import IGBlueprint.Lib.N30_5FinMixNear
import IGBlueprint.Lib.N30_5FinMixDec
import IGBlueprint.Lib.N30_5FinMixUnmix

/-!
# Node 30.5, `RelMixed`: one scenario

`dec`: the resampling of the complete rays. `loc`: for given labels, kinds and exits numbers `k`, `K`, the event that the
sample is of this kind and that two requests are in one component of the replay run is read from the geometric record, and on
this event the relative integer is read from this record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_5Fin

/-- **Resampling of the complete rays.** -/
theorem dec {n : ℕ} (d : Survey n) : Dec d := dec_of (nearRead d)

variable {n m : ℕ} {d : Survey n} {lab : Fin m → Fin n} {kd : Fin m → Fin 3}

theorem measurable_kn : Measurable kn := by
  refine measurable_to_countable' fun i => ?_
  have h0 : MeasurableSet (kn ⁻¹' {0}) := by
    convert measurableSet_seed using 1; ext c; exact kn_seed
  have h2 : MeasurableSet (kn ⁻¹' {2}) := by
    convert measurableSet_fullCut using 1; ext c; exact kn_full
  have h1 : MeasurableSet (kn ⁻¹' {1}) := by
    convert (h0.union h2).compl using 1
    ext c; cases c <;> simp [kn]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  exacts [h0, h1, h2]

variable (lab kd) in
/-- The codes of the complete rays in a record. -/
def crd [NeZero n] (z : Reports n) : Cod n :=
  fun l a => if h : ∃ j, kd j = 2 ∧ lab j = l then rayCode ((entry z h.choose).2.2.2 a) else default

theorem measurable_crd [NeZero n] : Measurable (crd lab kd) := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a => ?_
  unfold crd
  by_cases h : ∃ j, kd j = 2 ∧ lab j = l
  · simp only [h, dite_true]
    exact measurable_rayCode.comp ((measurable_pi_apply a).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
      (measurable_entry _)))
  · simp only [h, dite_false]; exact measurable_const

variable (lab kd) in
/-- The codes of the finite requests in a record. -/
def wrd [NeZero n] (z : Reports n) : Fin m → ℝ × (ℕ → RayPath) := fun i => if kd i = 1 then wC (entry z i) else default

theorem measurable_wrd [NeZero n] : Measurable (wrd (n := n) kd) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold wrd
  split_ifs
  exacts [measurable_wC.comp (measurable_entry _), measurable_const]

variable (lab kd) in
/-- The records of the given kind with the two requests in one component of the replay run. -/
def Crd [NeZero n] (d : Survey n) (k K : ℕ) (i₀ j₀ : Fin m) : Set (Reports n) :=
  {z | (∀ i : Fin m, (entry z i).1 = lab i ∧ kn (entry z i).2.1 = kd i ∧
      (kd i = 1 → entry z i ∉ OutE d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) k)) ∧
    Out d (Lf lab kd) k K (crd lab kd z) ∧
    rRec lab kd d K (ac K (crd lab kd z)) (fun i => entry z i) ∈ Sc d _ (io lab kd i₀) (io lab kd j₀)}

theorem measurableSet_Crd [NeZero n] (k K : ℕ) (i₀ j₀ : Fin m) : MeasurableSet (Crd lab kd d k K i₀ j₀) := by
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (measurable_crd measurableSet_out) (measurable_rRec lab kd
    (measurable_ac.comp measurable_crd) (fun i => measurable_entry _) (measurableSet_Sc _ _ _)))
  refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurable_fst.comp (measurable_entry _) (measurableSet_singleton (lab i)))
  · exact measurableSet_setOfPred.1 (measurable_kn.comp ((measurable_fst.comp measurable_snd).comp (measurable_entry _))
      (measurableSet_singleton (kd i)))
  · exact Measurable.imp measurable_const (measurableSet_setOfPred.1 (measurable_entry _ (measurableSet_OutE _ _ _ _)).compl)

theorem iX_congr {i : Fin m} {v : Cod n} {s s' : ℝ} (h : kd i = 1 → s = s') (h0 : kd i ≠ 0) :
    iX lab kd d i (v, s) = iX lab kd d i (v, s') := by
  by_cases h2 : kd i = 2
  · unfold iX; rw [ite_eq_left h2, ite_eq_left h2]
  · rw [h (by omega)]

section Point

variable [NeZero n] {Ω : Type} {r : SurveyRun d m Ω} {x : Ω} {k K : ℕ}

theorem entry_Z (i : Fin m) : entry (r.Z x) i = rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x i) := by
  rw [Z_eq, entry_ofFn]

variable (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
include hg

theorem crd_eq {t : Ω → Fin m → ℝ} (H : Pat r lab kd t x) : crd lab kd (r.Z x) = cc d (Lf lab kd) (r.γ x) := by
  funext l a
  unfold crd
  by_cases h : ∃ j, kd j = 2 ∧ lab j = l
  · obtain ⟨h1, h2⟩ := h.choose_spec
    have hl : l ∈ Lf lab kd := (mem_Lf lab kd).2 h
    rw [dite_eq_left h, entry_Z]
    have key : ∀ a : Request n, a.label = l → a.atCut = .full → a = ⟨l, .full, a.showMark⟩ := by
      rintro ⟨_, _, _⟩ rfl rfl; rfl
    obtain ⟨b, hb⟩ : ∃ b, r.s x h.choose = ⟨l, .full, b⟩ :=
      ⟨_, key _ ((H.hl _).trans h2) (kn_full.1 ((H.hk _).trans h1))⟩
    rw [hb, ← fE_eq hg hl b]
    show rayCode (rayDecode (cc d (Lf lab kd) (r.γ x) l a)) = _
    rw [dec_cc hg hl]; unfold cc; rw [ite_eq_left hl]
  · rw [dite_eq_right h]; unfold cc; rw [ite_eq_right fun hl => h ((mem_Lf lab kd).1 hl)]

theorem ent_cE (H : Nr r lab kd k x) {i : Fin m} (hi : kd i = 1) :
    entry (r.Z x) i = cE d (nc k (r.γ x)) (lab i) (tcv (r.s x i).atCut) := by
  obtain ⟨b, hb⟩ : ∃ b, r.s x i = ⟨lab i, .cut (tcv (r.s x i).atCut), b⟩ :=
    ⟨(r.s x i).showMark, by rw [← H.1.cut hi, ← H.1.hl i]⟩
  rw [cE_eq hg (H.2 i hi).le b, entry_Z, ← hb]

omit [NeZero n] in
theorem rRec_eq (H : Nr r lab kd k x) {e : Fin m → Entry n}
    (he : ∀ i, kd i = 1 → e i = cE d (nc k (r.γ x)) (lab i) (tcv (r.s x i).atCut)) :
    rRec lab kd d K (ac K (cc d (Lf lab kd) (r.γ x))) e =
      (rR (d := d) lab kd r.h r.γ K fun x i => tcv (r.s x i).atCut).Z x := by
  rw [Z_rep hg fun i hi => (H.2 i hi).le]
  refine congrArg (fun f => zA d (Lf lab kd) K _ ++ List.ofFn f) (funext fun i => ?_)
  unfold qE
  by_cases hi : kd i = 1
  · rw [ite_eq_left hi, ite_eq_left hi]; exact he i hi
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem mem_Crd (hz : ∀ i, d.z i ∈ points d.b.U) (i₀ j₀ : Fin m) : r.Z x ∈ Crd lab kd d k K i₀ j₀ ↔
    Nr r lab kd k x ∧ Out d (Lf lab kd) k K (cc d (Lf lab kd) (r.γ x)) ∧
      (rR (d := d) lab kd r.h r.γ K fun x i => tcv (r.s x i).atCut).sameComponent x (io lab kd i₀) (io lab kd j₀) := by
  have h1 : (∀ i : Fin m, (entry (r.Z x) i).1 = lab i ∧ kn (entry (r.Z x) i).2.1 = kd i ∧
      (kd i = 1 → entry (r.Z x) i ∉ OutE d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) k)) ↔
      Nr r lab kd k x := by
    have key : ∀ i, (r.s x i).label = lab i → kn (r.s x i).atCut = kd i → kd i = 1 →
        (entry (r.Z x) i ∉ OutE d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) k ↔
          tcv (r.s x i).atCut < et d (r.γ x) (lab i) k) := fun i a1 a2 a3 => by
      obtain ⟨b, hb⟩ : ∃ b, r.s x i = ⟨lab i, .cut (tcv (r.s x i).atCut), b⟩ :=
        ⟨(r.s x i).showMark, by rw [← kn_cut.1 (a2.trans a3), ← a1]⟩
      rw [entry_Z, hb, out_iff' hg, not_le]; rfl
    simp only [entry_Z] at key ⊢
    constructor
    · intro h
      exact ⟨⟨fun i => (h i).1, fun i => (h i).2.1, fun _ _ => rfl⟩, fun i hi => (key i (h i).1 (h i).2.1 hi).1 ((h i).2.2 hi)⟩
    · intro H i
      exact ⟨H.1.hl i, H.1.hk i, fun hi => (key i (H.1.hl i) (H.1.hk i) hi).2 (H.2 i hi)⟩
  unfold Crd
  rw [mem_ofPred_eq, h1]
  refine and_congr_right fun H => ?_
  rw [crd_eq hg H.1]
  refine and_congr_right fun _ => ?_
  rw [rRec_eq hg H fun i hi => ent_cE hg H hi]
  have h2 := rR_reg (r := r) (K := K) (t := fun x i => tcv (r.s x i).atCut) H.2
  exact (Sc_iff _ x h2.1 h2.2 hg hz _ _).symm

end Point

/-- **One scenario.** -/
theorem loc [NeZero n] (hM : ∀ m, MarkedOn d m) (ho : d.ordinary) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (hr : r.geometric P) (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k K : ℕ)
    (i₀ j₀ : Fin m) : ∃ F : Reports n → ℤ, Measurable F ∧ ∀ᵐ x ∂P, r.Z x ∈ Crd lab kd d k K i₀ j₀ →
      F (r.Z x) = r.J x i₀ - r.J x j₀ := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  obtain ⟨D, hD, hDe⟩ := tests hr
  obtain ⟨T, hT, hTe⟩ := times hrg hD hDe lab kd k
  obtain ⟨g, hg, hgT⟩ := dec d hM ho (Lf lab kd) k K P r.h r.γ hs
  have hc : AEMeasurable (fun x => cc d (Lf lab kd) (r.γ x)) P := by
    rcases (Lf lab kd).eq_empty_or_nonempty with hL | hL
    · have : (fun x => cc d (Lf lab kd) (r.γ x)) = fun _ => fun _ _ => default := by
        funext x l a; unfold cc; rw [ite_eq_right (by rw [hL]; simp)]
      rw [this]; exact aemeasurable_const
    · exact measurable_fst.comp_aemeasurable (chr_c hM hL hs).1
  obtain ⟨F, hF, hFe⟩ := unmix P (fun x => ac K (cc d (Lf lab kd) (r.γ x))) (fun x => nc k (r.γ x))
    (fun x => cc d (Lf lab kd) (r.γ x)) g {x | Out d (Lf lab kd) k K (cc d (Lf lab kd) (r.γ x))}
    (GD lab kd d k K D T (Sc d _ (io lab kd i₀) (io lab kd j₀))) (delD lab kd d T i₀ j₀) (rhoD lab kd d T)
    (measurable_ac.comp_aemeasurable hc) (measurable_nc.comp_aemeasurable hγ) hc hg
    (measurableSet_GD hT hD (measurableSet_Sc _ _ _)) (measurable_delD hT i₀ j₀) (measurable_rhoD hT) hgT
    (ae_of_all _ fun u => replay_fun ho hs k K hD T i₀ j₀ (f := fun a => g a u) (hg.comp (measurable_id.prodMk measurable_const)))
  refine ⟨fun z => F (ac K (crd lab kd z), crd lab kd z, (ac K (crd lab kd z), wrd kd z)), hF.comp
    ((measurable_ac.comp measurable_crd).prodMk (measurable_crd.prodMk ((measurable_ac.comp measurable_crd).prodMk
      measurable_wrd))), ?_⟩
  filter_upwards [hrg, hDe, hTe, hFe] with x a1 a2 a3 a4 hx
  obtain ⟨H, hO, hS⟩ := (mem_Crd a1 hz i₀ j₀).1 hx
  have b1 := a3 H
  have b2 : (ac K (cc d (Lf lab kd) (r.γ x)), nc k (r.γ x), cc d (Lf lab kd) (r.γ x)) ∈
      GD lab kd d k K D T (Sc d _ (io lab kd i₀) (io lab kd j₀)) := by
    refine ⟨fun j hj => ⟨?_, fun u => ?_⟩, ?_⟩
    · show T j (pX r lab kd k x) < exC d (lab j) k (nc k (r.γ x) (lab j) k)
      rw [b1 j hj, exC_nc a1]; exact H.2 j hj
    · show pX r lab kd k x ∈ _ ↔ T j (pX r lab kd k x) ≤ u
      rw [b1 j hj]; exact mem_SjD a1 H a2 hj (fun i _ hi => b1 i hi) u
    · have h2 := rR_reg (r := r) (K := K) (t := fun x i => tcv (r.s x i).atCut) H.2
      have h3 := (Sc_iff _ x h2.1 h2.2 a1 hz _ _).1 hS
      rw [← rRec_eq (K := K) a1 H (e := fun i => cE d (nc k (r.γ x)) (lab i) (T i (pX r lab kd k x)))
        fun i hi => by rw [b1 i hi]] at h3
      exact h3
  have b3 := a4 hO b2
  have b4 : wrd kd (r.Z x) = (rhoD lab kd d T (ac K (cc d (Lf lab kd) (r.γ x)), nc k (r.γ x), cc d (Lf lab kd) (r.γ x))).2 := by
    funext i
    show (if kd i = 1 then wC (entry (r.Z x) i) else default) =
      if kd i = 1 then wC (cE d (nc k (r.γ x)) (lab i) (T i (pX r lab kd k x))) else default
    by_cases hi : kd i = 1
    · rw [ite_eq_left hi, ite_eq_left hi, b1 i hi, ent_cE a1 H hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hact : ∀ {i}, r.active x i → iX lab kd d i (nc k (r.γ x), T i (pX r lab kd k x)) = (r.s x i).index d.b.U d.z (r.γ x) :=
    fun {i} hi => by
      rw [iX_eq a1 H.1 hi]
      exact iX_congr (b1 i) fun h => hi (kn_seed.1 ((H.1.hk i).trans h))
  rw [crd_eq a1 H.1, b4, N30_5FinHel.J_diff ((H.1.act i₀).1 hS.1) ((H.1.act j₀).1 hS.2.1), ← hact ((H.1.act i₀).1 hS.1),
    ← hact ((H.1.act j₀).1 hS.2.1)]
  exact b3

end IGBlueprint.Lib.N30_5FinMix
