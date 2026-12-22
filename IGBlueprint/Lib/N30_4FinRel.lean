import IGBlueprint.Lib.N30_4FinAsm

/-!
# Node 30.4: assembly, second part

`rel_ordinary`, `rel_conical`: the relative integers inside the components are read from the geometry.
`time_starts`: the continuation at fixed times, from the one at a current cut for a run with one request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}

theorem Recovers.trans {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {f : Ω → X}
    {g : Ω → Y} {h : Ω → Z} (h1 : Recovers P f g) (h2 : Recovers P g h) : Recovers P f h := by
  obtain ⟨hf, a, ha, hae⟩ := h1
  obtain ⟨-, b, hb, hbe⟩ := h2
  exact ⟨hf, fun x => b (a x), hb.comp ha, by filter_upwards [hae, hbe] with x h3 h4; rw [h3, h4]⟩

theorem Recovers.pair {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {f : Ω → X}
    {g : Ω → Y} {h : Ω → Z} (h1 : Recovers P f g) (h2 : Recovers P f h) : Recovers P f fun x => (g x, h x) := by
  obtain ⟨hf, a, ha, hae⟩ := h1
  obtain ⟨-, b, hb, hbe⟩ := h2
  exact ⟨hf, fun x => (a x, b x), ha.prodMk hb, by filter_upwards [hae, hbe] with x h3 h4; rw [h3, h4]⟩

theorem Geo.fit (h : Geo P r) : Fit P r := ⟨h.1, N30_2FinG.geomAll d m P r.h r.γ r.s h.1 h.2.2 h.2.1, h.2.2⟩

theorem Geo.meas (h : Geo P r) : AEMeasurable r.Z P := by
  obtain ⟨⟨M, hM⟩, -⟩ := n30_2_of P r ⟨h.1, Or.inl h.2.1⟩ h.2.2
  exact hM.1

/-- The run without its last request is geometric. -/
theorem Geo.init {r : SurveyRun d (m + 1) Ω} (h : Geo P r) : Geo P (initRun r) := by
  obtain ⟨hs, ⟨hm, ha⟩, hc⟩ := h
  have hF : Measurable fun s : Schedule n (m + 1) => (Fin.init s : Schedule n m) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  refine ⟨hs, ⟨hF.comp_aemeasurable hm, fun j => ?_⟩, hc.mono fun x hx j => hx j.castSucc⟩
  have ht : ∀ x, (List.ofFn (Fin.init (r.s x) : Schedule n m)).take j.val = (List.ofFn (r.s x)).take j.castSucc.val :=
    fun x => by
      have h1 : List.ofFn (r.s x) = List.ofFn (Fin.init (r.s x) : Schedule n m) ++ [r.s x (Fin.last m)] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [h1, Fin.val_castSucc, List.take_append_of_le_length (by simp [j.2.le])]
  have h2 := ha j.castSucc
  simp only [← ht] at h2
  exact h2

/-- **Ordinary rays**: the relative integers inside the components are read from the geometry. -/
theorem rel_ordinary (h3 : Input30_3) (hJ : OneMoreJoin d) (ho : d.ordinary) : ∀ (m : ℕ) (r : SurveyRun d m Ω),
    Geo P r → r.relativeKnown P
  | 0, _, h => ⟨h.meas, fun _ i => i.elim0, measurable_const, ae_of_all _ fun _ => funext fun i => i.elim0⟩
  | m + 1, r, h => hJ h3 ho m P r h (rel_ordinary h3 hJ ho m _ h.init)

/-- **Rays from one seed**: the same from the clause `commonSeed` of 30.2. -/
theorem rel_conical (ho : d.conical) (h : Geo P r) : r.relativeKnown P := by
  have hZ := h.meas
  refine ⟨hZ, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ _ _ => none, measurable_const, ae_of_all _ fun x => funext fun i => (r.s x i).label.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨-, hcs⟩ := n30_2_of P r ⟨h.1, Or.inl h.2.1⟩ h.2.2
  choose f hf hfe using fun i j => (hcs i j).2
  let A : Fin m → Set (Reports n) := fun i => {l | (N30_2Rec.entry l i).2.1 = .seed}ᶜ
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    ((measurable_fst.comp (measurable_snd.comp (N30_2Rec.measurable_entry (i : ℕ)))) N30_2Rec.measurableSet_seed).compl
  classical
  refine ⟨fun l i j => if l ∈ A i ∩ A j then some (f i j [N30_2Rec.entry l i, N30_2Rec.entry l j]) else none,
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_, ?_⟩
  · exact Measurable.ite ((hA i).inter (hA j))
      (N30_2Rec.measurable_some'.comp ((hf i j).comp (N30_2Rec.measurable_pairOf i j))) measurable_const
  · filter_upwards [ae_reg h.fit, ae_all_iff.2 fun i => ae_all_iff.2 (hfe i)] with x hx h1
    funext i j
    have hact : ∀ i, r.Z x ∈ A i ↔ r.active x i := fun i => by
      have : N30_2Rec.entry (r.Z x) i = _ := N30_2Rec.entry_record d.b.U d.z (r.γ x) (r.s x) .geometric i
      show ¬ _ ↔ _
      rw [mem_ofPred_eq, this]; rfl
    have hsame : r.sameComponent x i j ↔ r.active x i ∧ r.active x j := by
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hi, hj⟩ => ⟨hi, hj, ?_⟩⟩
      have e : r.anchor x i = r.anchor x j := (ho.1 _).trans (ho.1 _).symm
      rw [e]
      refine mem_connectedComponentIn (mem_iUnion.2 ⟨j, ?_⟩)
      unfold SurveyRun.pieces
      rw [ite_eq_left hj]
      exact (N30_2FinE.seen_connected (hx.rg _) (hx.fits j) hj (hx.full j)).2.1
    have hp : [N30_2Rec.entry (r.Z x) i, N30_2Rec.entry (r.Z x) j] = r.pairData i j x :=
      (N30_2Rec.pair_eq_of_record d.b.U d.z (r.γ x) (r.s x) i j).symm
    by_cases hij : r.active x i ∧ r.active x j
    · have h4 : r.Z x ∈ A i ∩ A j := ⟨(hact i).2 hij.1, (hact j).2 hij.2⟩
      simp only [ite_eq_left h4, ite_eq_left (hsame.2 hij)]
      rw [hp, h1 i j, ite_eq_left ⟨hij.1, hij.2, (ho.1 _).trans (ho.1 _).symm⟩]
    · have h4 : r.Z x ∉ A i ∩ A j := fun h => hij ⟨(hact i).1 h.1, (hact j).1 h.2⟩
      simp only [ite_eq_right h4, ite_eq_right fun h => hij (hsame.1 h)]

/-- **The continuation at rational times.** -/
theorem time_starts (hC : CapVersion d.p.q (capGraph d.p.q)) (hS : CurrentStarts d 1) (ho : d.ordinary)
    {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (q : ℚ), Ray.live (around d.b.U (d.z i)) (γ x i) q →
      Starts d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) q := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
  have hf := hs.2.2.2
  have hrg : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := N27_5FinHR.ae_rg1 hs.1 hf.1 (hf.2.2.2.1 i)
  have hP : IsProbabilityMeasure P := hf.2.1
  have hE : Exhausts (around d.b.U (d.z i)) (exhauster (around d.b.U (d.z i))) := by
    obtain ⟨x, hx⟩ := hrg.exists
    exact hx.ex
  have hall : ∀ k : ℕ, ∀ᵐ x ∂P, (q : ℝ) ≤ Ray.endTime (around d.b.U (d.z i)) (γ x i) k →
      Starts d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) q := fun k => by
    set W := exhauster (around d.b.U (d.z i)) k with hW
    let r : SurveyRun d 1 Ω := ⟨h, γ, fun x => oneCut i (some (q : ℝ)) W k (γ x)⟩
    have hfit : Fit P r := ⟨hs, (N30_2Fin.one_request d P h γ hs i (some (q : ℝ)) W k (hE.1 k).1 Subset.rfl).1,
      ae_of_all _ fun x j => by simp [r, oneCut]⟩
    filter_upwards [hS hC ho P r hfit] with x hx hq
    have ht : stp (some (q : ℝ)) W (γ x i k) = q := min_eq_left hq
    have hcut : ∀ j, (r.s x j).atCut = .cut q := fun j => by
      show RayCut.cut (stp (some (q : ℝ)) W (γ x i k)) = _
      rw [ht]
    have hadv : r.advancing x i q := fun j _ => Or.inr ⟨q, le_rfl, hcut j⟩
    refine hx i q ⟨⟨k, hq⟩, hadv, fun v _ _ hv => ?_⟩ ⟨hadv, 0, rfl, hcut 0⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv
    obtain ⟨h1, -⟩ := mem_iUnion.1 hj
    exact h1 rfl
  filter_upwards [ae_all_iff.2 hall] with x hx ⟨k, hk⟩
  exact hx k hk

end IGBlueprint.Lib.N30_4Fin
