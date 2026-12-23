import IGBlueprint.Lib.N30_3FinTdC

/-!
# Node 30.3: the integrals of the weights go down along prolongations (`TiltDown`)

`cutRun ρ j` has the first `j` requests of `ρ`. Between two such runs one uses `Wt.one_req` for each
request; marks do not matter (`Wt.int_run`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinTd

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv LQGMetric
  LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {n m k j : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}
  {ρ ρ' : SurveyRun d k Ω} {A : Set Ω}

/-! ### Marks do not matter -/

omit [MeasurableSpace Ω] in
theorem Z_eq (ρ : SurveyRun d k Ω) (x : Ω) :
    ρ.Z x = List.ofFn fun i => rep1 d.b.U d.z (ρ.γ x) .geometric 0 (ρ.s x i) := record_eq _ _ _ _ _

omit [MeasurableSpace Ω] in
theorem run_congr {x : Ω} (hγ : ρ'.γ = ρ.γ)
    (hs : ∀ i, (ρ'.s x i).label = (ρ.s x i).label ∧ (ρ'.s x i).atCut = (ρ.s x i).atCut) :
    ρ'.Z x = ρ.Z x ∧ ∀ (v : ℂ → ℝ) (a : Charges m), x ∈ Hit r ρ' v a ↔ x ∈ Hit r ρ v a := by
  constructor
  · rw [Z_eq, Z_eq, hγ]
    congr 1
    funext i
    rw [← rep1_geometric_mark _ _ _ (ρ'.s x i) false, ← rep1_geometric_mark _ _ _ (ρ.s x i) false,
      (hs i).1, (hs i).2]
  · intro v a
    have h1 : ∀ i, ρ'.active x i ↔ ρ.active x i := fun i => by
      unfold SurveyRun.active; rw [(hs i).2]
    have h2 : ∀ i, chg ρ' v x i = chg ρ v x i := fun i => by
      unfold chg SurveyRun.active; rw [(hs i).1, (hs i).2]
    have h3 : ∀ i, (ρ'.s x i).seen d.b.U d.z (ρ'.γ x) = (ρ.s x i).seen d.b.U d.z (ρ.γ x) := fun i => by
      unfold Request.seen; rw [(hs i).1, (hs i).2, hγ]
    unfold Hit Gd
    simp only [mem_ofPred_eq, h1, h2, h3]

variable {v : ℕ → zsSub (d.b.U : Set ℂ)} {a : Charges m} {D : ℕ → Ω → ℝ≥0∞}
  {S : ∀ {m' : ℕ}, SurveyRun d m' Ω → Reports n → ℝ≥0∞}

/-- Two prolonged runs with the same labels and cuts have the same integrals. -/
theorem Wt.int_run (H : Wt P r v a D S) (h : Ext P r ρ) (h' : Ext P r ρ')
    (hs : ∀ᵐ x ∂P, ∀ i, (ρ'.s x i).label = (ρ.s x i).label ∧ (ρ'.s x i).atCut = (ρ.s x i).atCut)
    (hA : Rd P ρ.Z A) : ∫⁻ x in A, S ρ' (ρ'.Z x) ∂P = ∫⁻ x in A, S ρ (ρ.Z x) ∂P := by
  have hP : IsProbabilityMeasure P := H.smp.2.2.2.2.1
  obtain ⟨x₀, i₀, -⟩ := H.pos.exists
  have : NeZero n := ⟨fun h => (h ▸ (r.s x₀ i₀).label).elim0⟩
  have hγ : ρ'.γ = ρ.γ := h'.γ.trans h.γ.symm
  have h1 : ∀ᵐ x ∂P, ρ'.Z x = ρ.Z x := hs.mono fun x hx => (run_congr (r := r) hγ hx).1
  refine H.int_same h' h (hA.comp measurable_id h1) hA (fun i => rd_hit H.smp h' (H.flat i))
    (fun i => rd_hit H.smp h (H.flat i)) ?_
  filter_upwards [hs] with x hx _ i using (run_congr hγ hx).2 _ _

/-! ### The first requests of a run -/

/-- The first `j` requests. -/
def cutRun (ρ : SurveyRun d k Ω) (hj : j ≤ k) : SurveyRun d j Ω :=
  ⟨ρ.h, ρ.γ, fun x i => ρ.s x (Fin.castLE hj i)⟩

theorem ofFn_cut (s : Schedule n k) (hj : j ≤ k) :
    List.ofFn (fun i : Fin j => s (Fin.castLE hj i)) = (List.ofFn s).take j := by
  refine List.ext_getElem (by simp [hj]) fun i h1 h2 => ?_
  simp

omit [MeasurableSpace Ω] in
theorem Z_cut (hj : j ≤ k) (x : Ω) : (cutRun ρ hj).Z x = (ρ.Z x).take j := by
  show Schedule.record _ _ _ _ _ = (Schedule.record _ _ _ _ _).take j
  unfold Schedule.record
  rw [report_geometric, report_geometric, ← List.map_take, ← ofFn_cut _ hj]
  rfl

theorem geo_cut (h : ρ.geometric P) (hj : j ≤ k) : (cutRun ρ hj).geometric P := by
  refine ⟨aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.1 h.1 (Fin.castLE hj i), fun i => ?_⟩
  have h1 : Rule d.b.U d.z P ρ.γ (fun x => (ρ.s x (Fin.castLE hj i)).label)
      (fun x => (ρ.s x (Fin.castLE hj i)).atCut) (fun x => (ρ.s x (Fin.castLE hj i)).showMark)
      fun x => (List.ofFn (ρ.s x)).take i := h.2 (Fin.castLE hj i)
  have h2 : (fun x => (List.ofFn (ρ.s x)).take i) =
      fun x => (List.ofFn (fun i : Fin j => ρ.s x (Fin.castLE hj i))).take i := funext fun x => by
    rw [ofFn_cut, List.take_take, min_eq_left i.2.le]
  rw [h2] at h1
  exact h1

theorem ext_cut (h : Ext P r ρ) (hm : m ≤ j) (hj : j ≤ k) : Ext P r (cutRun ρ hj) := by
  refine ⟨h.h, h.γ, geo_cut h.geo hj, h.cpt.mono fun x hx i => hx _, ?_, h.lab.mono fun x hx i => hx _⟩
  filter_upwards [h.pre] with x hx
  obtain ⟨_, h1⟩ := pre_eq hx
  exact pre_of hm h1

/-- The mark of the last request may be removed. -/
theorem geo_unmark {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n k}
    {b : Ω → Request n}
    (h : Schedule.adapted U z P γ (fun x => (Fin.snoc (s x) (b x) : Schedule n (k + 1))) .geometric) :
    Schedule.adapted U z P γ (fun x => (Fin.snoc (s x) ⟨(b x).label, (b x).atCut, false⟩ :
      Schedule n (k + 1))) .geometric := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := adapted_snoc.1 h
  refine adapted_snoc.2 ⟨aemeasurable_pi_iff.2 fun i => ?_, h1, h2, h3, ⟨h4.1, fun _ => false,
    measurable_const, ae_of_all _ fun _ => rfl⟩, h5⟩
  have h6 := aemeasurable_pi_iff.1 h0
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h7 := h6 (Fin.last k)
    simp only [Fin.snoc_last] at h7 ⊢
    exact (measurable_mk false).comp_aemeasurable
      ((measurable_label.prodMk measurable_atCut).comp_aemeasurable h7)
  · have h7 := h6 i.castSucc
    simp only [Fin.snoc_castSucc] at h7 ⊢
    exact h7

omit [MeasurableSpace Ω] in
theorem cut_succ (ρ : SurveyRun d k Ω) (hj : j + 1 ≤ k) (x : Ω) : (cutRun ρ hj).s x =
    (Fin.snoc ((cutRun ρ (Nat.le_of_succ_le hj)).s x) (ρ.s x ⟨j, hj⟩) : Schedule n (j + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

/-- One request of a run. -/
theorem Wt.cut_le (H : Wt P r v a D S) (h : Ext P r ρ) (hm : m ≤ j) (hj : j + 1 ≤ k)
    (hA : Rd P (cutRun ρ (Nat.le_of_succ_le hj)).Z A) :
    ∫⁻ x in A, S (cutRun ρ hj) ((cutRun ρ hj).Z x) ∂P ≤
      ∫⁻ x in A, S (cutRun ρ (Nat.le_of_succ_le hj)) ((cutRun ρ (Nat.le_of_succ_le hj)).Z x) ∂P := by
  have hP : IsProbabilityMeasure P := H.smp.2.2.2.2.1
  obtain ⟨x₀, i₀, -⟩ := H.pos.exists
  have : NeZero n := ⟨fun h => (h ▸ (r.s x₀ i₀).label).elim0⟩
  have h0 := ext_cut h hm (Nat.le_of_succ_le hj)
  have h1 := ext_cut h (hm.trans j.le_succ) hj
  let l : Ω → Fin n := fun x => (ρ.s x ⟨j, hj⟩).label
  let c : Ω → RayCut := fun x => (ρ.s x ⟨j, hj⟩).atCut
  have hg : (snocRun (cutRun ρ (Nat.le_of_succ_le hj)) l c).geometric P := by
    have h2 := h1.geo
    unfold SurveyRun.geometric at h2
    rw [funext (cut_succ ρ hj)] at h2
    exact geo_unmark h2
  have h2 : Ext P r (snocRun (cutRun ρ (Nat.le_of_succ_le hj)) l c) :=
    ext_snoc h0 hg (h.cpt.mono fun x hx => hx _) (h.lab.mono fun x hx => hx _)
  have h3 : ∀ x i, ((cutRun ρ hj).s x i).label =
        ((snocRun (cutRun ρ (Nat.le_of_succ_le hj)) l c).s x i).label ∧
      ((cutRun ρ hj).s x i).atCut = ((snocRun (cutRun ρ (Nat.le_of_succ_le hj)) l c).s x i).atCut := by
    intro x
    rw [cut_succ]
    refine Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩
    · rw [snoc_s, Fin.snoc_castSucc]; exact ⟨rfl, rfl⟩
    · rw [snoc_last, Fin.snoc_last]; exact ⟨rfl, rfl⟩
  rw [H.int_run h2 h1 (ae_of_all _ h3) (rd_old hA)]
  exact H.one_req h0 h2 hA

/-- All later requests of a run. -/
theorem Wt.cut_mono (H : Wt P r v a D S) (h : Ext P r ρ) {j₀ : ℕ} (hm : m ≤ j₀) (h₀ : j₀ ≤ k)
    (hA : Rd P (cutRun ρ h₀).Z A) (hj₀ : j₀ ≤ j) : ∀ hj : j ≤ k,
    ∫⁻ x in A, S (cutRun ρ hj) ((cutRun ρ hj).Z x) ∂P ≤
      ∫⁻ x in A, S (cutRun ρ h₀) ((cutRun ρ h₀).Z x) ∂P := by
  induction j, hj₀ using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hj₀ ih =>
    intro hj
    refine (H.cut_le h (hm.trans hj₀) hj ?_).trans (ih _)
    refine hA.comp (N25_1Fin.measurable_take j₀) (ae_of_all _ fun x => ?_)
    rw [Z_cut, Z_cut, List.take_take, min_eq_left hj₀]

/-- **Down along prolongations.** -/
theorem tilt_down : TiltDown := by
  intro n m Ω _ d P r 𝒱 a D S hs hp hc hz _ hS m₁ m₂ r₁ r₂ h₁ h₂ h₁₂ B hB
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases 𝒱.eq_empty_or_nonempty with rfl | hne
  · have h1 : ∀ᵐ x ∂P, S r₂ (r₂.Z x) = 0 := (hS r₂ h₂).2.2.mono fun x hx => hx fun v hv => absurd hv (by simp)
    rw [lintegral_congr_ae (ae_restrict_of_ae h1), lintegral_zero]
    exact zero_le
  obtain ⟨v, rfl⟩ := hc.exists_eq_range hne
  have H : Wt P r v a (fun j => D (v j)) S :=
    { smp := hs
      pos := hp
      flat := fun j l => hz _ (mem_range_self j) l
      meas := fun r' hr' => (hS r' hr').1
      hit := fun r' hr' j B hB => (hS r' hr').2.1 _ (mem_range_self j) B hB
      off := fun r' hr' => (hS r' hr').2.2.mono fun x hx h1 => hx (by rintro _ ⟨j, rfl⟩; exact h1 j) }
  obtain ⟨x₀, hx₀, hx₁⟩ := (h₁.pre.and h₁₂).exists
  obtain ⟨hm, -⟩ := pre_eq hx₀
  obtain ⟨hm₁, -⟩ := pre_eq hx₁
  have hA : Rd P r₁.Z (r₁.Z ⁻¹' B) := Rd.pre hB
  have h3 := ext_cut h₂ hm hm₁
  have hsame : ∀ᵐ x ∂P, ∀ i, (r₁.s x i).label = ((cutRun r₂ hm₁).s x i).label ∧
      (r₁.s x i).atCut = ((cutRun r₂ hm₁).s x i).atCut := by
    filter_upwards [h₁₂] with x hx i
    obtain ⟨_, h4⟩ := pre_eq hx
    rw [h4 i]; exact ⟨rfl, rfl⟩
  have hA' : Rd P (cutRun r₂ hm₁).Z (r₁.Z ⁻¹' B) := hA.comp measurable_id (hsame.mono fun x hx =>
    (run_congr (r := r) (h₁.γ.trans h₂.γ.symm) hx).1.symm)
  rw [H.int_run h3 h₁ hsame hA']
  exact H.cut_mono h₂ hm hm₁ hA' hm₁ le_rfl

end IGBlueprint.Lib.N30_3FinTd
