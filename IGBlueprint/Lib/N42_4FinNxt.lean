import IGBlueprint.Lib.N42_4FinFlw

/-!
# Node 42.4: one more cut on an arc

`Flw.near`: if the next cut has its parameter in a small interval, then its time is in a given interval. `Flw.step`: a program with
one more available cut is a program with one more change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg Geo Good)
open IGBlueprint.Lib.N40_1Fin (Inc cut tm Al same_cut al_append run_append run_cons step_cut)

variable {k : ℝ} {ps ps' : ℕ → Switch} {g : HField} {Γ Γ' : ℝ → Sph} {S S₁ S₁' : ℝ} {U U' : List ℝ}

theorem Flw.near (F : Flw k ps g Γ S S₁ U) (hF : Fair k ps g) (hr : (sta k ps g U.length).runs k (ps U.length).1)
    {q : ℝ≥0} {v : ℝ≥0∞} (hq : (q : ℝ≥0∞) < v) (hv : v ≤ ((sta k ps g U.length).strand k (ps U.length).1).life) :
    ∃ a b, (S :: U)[U.length] ≤ a ∧ a < b ∧ b ≤ S₁ ∧ ∀ t ∈ Ioo a b, ∃ τ : ℝ≥0, q < τ ∧ (τ : ℝ≥0∞) < v ∧
      (sta k ps g U.length).past.trace ∪ pnt k (sta k ps g U.length) (ps U.length).1 '' Iic τ = Γ '' Icc S t := by
  obtain ⟨d1, d2⟩ := F.st U.length (by simp)
  have hs := hF.sound d1
  have hg := (hs.2 hr).ok
  have h3 := F.last
  rw [sta_succ] at h3
  obtain ⟨T, h4, h5⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  have h4' : q < T := ENNReal.coe_lt_coe.1 h4
  have h0 : (S :: U)[U.length] ∈ Ico S S₁ := F.mem _ (List.getElem_mem _)
  have h6 : ∀ r ≤ T, pnt k (sta k ps g U.length) (ps U.length).1 r ∈ Γ '' Icc S S₁ := fun r hr' => by
    rw [← h3.2]
    exact dead_step hs h3.1 hr r (((ENNReal.coe_le_coe.2 hr').trans_lt h5).trans_le hv)
  obtain ⟨ρ, c1, c2, c3, c4, c5⟩ := strand_core F.cont F.inj ⟨h0.1, h0.2.le⟩ hs.1 hg.reg (h5.le.trans hv) d2 h6
  have hT : (0 : ℝ≥0) < T := lt_of_le_of_lt bot_le h4'
  have h7 : (S :: U)[U.length] < ρ T := (c5 T le_rfl hT).1
  have h8 : ρ q < ρ T := c1 (show q ∈ Iic T from h4'.le) (self_mem_Iic) h4'
  refine ⟨max (S :: U)[U.length] (ρ q), ρ T, le_max_left _ _, max_lt h7 h8, (c3 T le_rfl).1.2, fun t ht => ?_⟩
  have h9 : ContinuousOn ρ (Icc q T) := c2.mono fun x hx => hx.2
  obtain ⟨τ, h10, rfl⟩ := intermediate_value_Icc h4'.le h9 ⟨(le_max_right _ _).trans ht.1.le, ht.2.le⟩
  have h11 : q < τ := lt_of_le_of_ne h10.1 fun h => by
    rw [← h] at ht; exact absurd ht.1 (not_lt.2 (le_max_right _ _))
  exact ⟨τ, h11, (ENNReal.coe_le_coe.2 h10.2).trans_lt h5, (c5 τ h10.2 (lt_of_le_of_lt bot_le h11)).2⟩

/-- The cut of a program with one more parameter. -/
theorem Flw.cut_eq {t : ℝ} (F : Flw k ps g Γ S S₁ U) (F' : Flw k ps' g Γ' S S₁' (U ++ [t])) (hF : Fair k ps g) (hF' : Fair k ps' g)
    (ha : ∀ i ≤ U.length, (ps i).1 = (ps' i).1)
    (hΓ : ∀ i (_ : i ≤ U.length) (hi : i < (S :: U).length), Γ '' Icc S (S :: U)[i] = Γ' '' Icc S (S :: U)[i]) :
    (∀ i ≤ U.length, sta k ps g i = sta k ps' g i ∧ ∀ j < i, cta k (sta k ps g j) (ps j) = cta k (sta k ps g j) (ps' j)) ∧
      (sta k ps g U.length).runs k (ps U.length).1 ∧
      cta k (sta k ps g U.length) (ps' U.length) < ((sta k ps g U.length).strand k (ps U.length).1).life ∧
      (sta k ps g U.length).past.trace ∪ pnt k (sta k ps g U.length) (ps U.length).1 ''
        Iic (cta k (sta k ps g U.length) (ps' U.length)).toNNReal = Γ' '' Icc S t := by
  have h1 := F.same F' hF hF' le_rfl (by simp) (fun i hi => by
    rcases i with - | i
    · rfl
    · simp only [List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by omega)]) (fun i hi => ha i hi.le) hΓ
  obtain ⟨e, -⟩ := h1 _ le_rfl
  have a1 := F'.st (U.length + 1) (by simp)
  rw [sta_succ, ← e] at a1
  have hs := hF'.sound (m := U.length) (by rw [← e]; exact (F.st U.length (by simp)).1)
  rw [← e] at hs
  obtain ⟨c1, c2, c3, c4⟩ := live_step hs a1.1
  have hu := ha _ le_rfl
  rw [← hu] at c1 c2 c4
  refine ⟨h1, c1, c2, ?_⟩
  rw [← c4, a1.2]
  simp

theorem Flw.next (F : Flw k ps g Γ S S₁ U) (hF : Fair k ps g) (hr : (sta k ps g U.length).runs k (ps U.length).1)
    {q : ℝ≥0} {v : ℝ≥0∞} (hq : (q : ℝ≥0∞) < v) (hv : v ≤ ((sta k ps g U.length).strand k (ps U.length).1).life) :
    ∃ a b, (S :: U)[U.length] ≤ a ∧ a < b ∧ b ≤ S₁ ∧ ∀ t ∈ Ioo a b, ∀ {ps' : ℕ → Switch} {Γ' : ℝ → Sph} {S₁' : ℝ},
      Flw k ps' g Γ' S S₁' (U ++ [t]) → Fair k ps' g → (∀ i ≤ U.length, (ps i).1 = (ps' i).1) →
      (∀ i (_ : i ≤ U.length) (hi : i < (S :: U).length), Γ '' Icc S (S :: U)[i] = Γ' '' Icc S (S :: U)[i]) →
      Γ '' Icc S t = Γ' '' Icc S t →
      (ps' U.length).2 (sta k ps g U.length).record ((sta k ps g U.length).strand k (ps U.length).1) ∈ Ioo (q : ℝ≥0∞) v := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := F.near hF hr hq hv
  refine ⟨a, b, h1, h2, h3, fun t ht ps' Γ' S₁' F' hF' ha hΓ hΓt => ?_⟩
  obtain ⟨τ, h5, h6, h7⟩ := h4 t ht
  obtain ⟨-, -, c2, c3⟩ := F.cut_eq F' hF hF' ha hΓ
  have h8 := time_inj (hF.sound (F.st U.length (by simp)).1) hr (h6.le.trans hv)
    (by rw [ENNReal.coe_toNNReal c2.ne_top]; exact c2.le) (h7.trans (hΓt.trans c3.symm))
  have h9 : cta k (sta k ps g U.length) (ps' U.length) = τ := by rw [h8, ENNReal.coe_toNNReal c2.ne_top]
  have h10 : (ps' U.length).2 (sta k ps g U.length).record ((sta k ps g U.length).strand k (ps U.length).1) = τ := by
    rw [← h9]; unfold cta; rw [ha _ le_rfl]
  rw [h10]
  exact ⟨ENNReal.coe_lt_coe.2 h5, h6⟩

theorem al_seg {m : ℕ} (h : ∀ i ≤ m, sta k ps g i = sta k ps' g i ∧ ∀ j < i, cta k (sta k ps g j) (ps j) = cta k (sta k ps g j) (ps' j))
    (ha : ∀ i < m, (ps i).1 = (ps' i).1) (hA : Al k (gst k g) (seg ps m)) : Al k (gst k g) (seg ps' m) := by
  induction m with
  | zero => exact trivial
  | succ m ih =>
    rw [seg_succ] at hA ⊢
    obtain ⟨h1, h2, -⟩ := al_append.1 hA
    refine al_append.2 ⟨ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega)) h1, ?_, trivial⟩
    have h3 := (h m (by omega)).1
    have h4 := (h (m + 1) le_rfl).2 m (by omega)
    have h5 := ha m (by omega)
    change (sta k ps' g m).available k (ps' m)
    change (sta k ps g m).available k (ps m) at h2
    rw [← h3]
    have h6 : ps' m = ((ps m).1, (ps' m).2) := by rw [h5]
    rw [h6]
    refine (same_cut (c := sta k ps g m) (θ := (ps m).1) (T := (ps m).2) (T' := (ps' m).2) ?_).1.1 h2
    refine h4.trans ?_
    unfold cta; rw [h5]

/-- **One more available cut is one more change.** -/
theorem Flw.step (F : Flw k ps g Γ S S₁ U) (F' : Flw k ps' g Γ' S S₁' U') (hF : Fair k ps g) (hF' : Fair k ps' g)
    (hU : U' = U ∨ ∃ t, U' = U ++ [t]) (ha : ∀ i ≤ U.length, (ps i).1 = (ps' i).1)
    (hΓ : ∀ i (_ : i ≤ U.length) (hi : i < (S :: U).length), Γ '' Icc S (S :: U)[i] = Γ' '' Icc S (S :: U)[i]) {l : List Switch}
    (h : Al k (gst k g) (seg ps U.length ++ ((ps U.length).1, (ps' U.length).2) :: l)) :
    U'.length = U.length + 1 ∧ Al k (gst k g) (seg ps' (U.length + 1) ++ l) ∧
      (gst k g).run k (seg ps U.length ++ ((ps U.length).1, (ps' U.length).2) :: l) =
        (gst k g).run k (seg ps' (U.length + 1) ++ l) := by
  have h0 := F.same F' hF hF' (N := U.length) le_rfl (by rcases hU with rfl | ⟨t, rfl⟩ <;> simp) (fun i hi => by
    rcases hU with rfl | ⟨t, rfl⟩
    · rfl
    · rcases i with - | i
      · rfl
      · simp only [List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by omega)]) (fun i hi => ha i hi.le) hΓ
  obtain ⟨e, -⟩ := h0 _ le_rfl
  have hu := ha _ le_rfl
  have h6 : ((ps U.length).1, (ps' U.length).2) = ps' U.length := by rw [hu]
  rw [h6] at h ⊢
  obtain ⟨h1, h2, h3⟩ := al_append.1 h
  change (sta k ps g U.length).available k (ps' U.length) at h2
  change Al k (cut (sta k ps g U.length) k (ps' U.length)) l at h3
  have e2 : (sta k ps g U.length).step k (ps' U.length) = sta k ps' g (U.length + 1) := by rw [sta_succ, ← e]
  have e3 := step_cut h2
  refine ⟨?_, ?_, ?_⟩
  · rcases hU with rfl | ⟨t, rfl⟩
    · have h7 := F'.last.1
      rw [← e2, e3] at h7
      exact Bool.noConfusion h7
    · simp
  · refine al_append.2 ⟨?_, ?_⟩
    · rw [seg_succ]
      refine al_append.2 ⟨al_seg h0 (fun i hi => ha i hi.le) h1, ?_, trivial⟩
      change (sta k ps' g U.length).available k (ps' U.length)
      rw [← e]; exact h2
    · change Al k (sta k ps' g (U.length + 1)) l
      rw [← e2, e3]; exact h3
  · rw [run_append, run_append, run_cons]
    change ((sta k ps g U.length).step k (ps' U.length)).run k l = (sta k ps' g (U.length + 1)).run k l
    rw [e2]

end IGBlueprint.Lib.N42_4Fin
