import IGBlueprint.Lib.PrintedP4AnyCut

/-! The record of pieces with stops in any order is recovered, almost surely, from the record with
later stops, by the stopping time property of the earlier stops. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- The entry of one piece in the record. -/
abbrev Ent : Type := (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))

/-! ### An earlier stop as an infimum over rational times -/

theorem iInf_rat_line {a b : ℝ≥0∞} (h : a ≤ b) :
    b ⊓ (⨅ t : ℚ≥0, if ((t : ℝ≥0) : ℝ≥0∞) < b ∧ a ≤ ((t : ℝ≥0) : ℝ≥0∞)
      then ((t : ℝ≥0) : ℝ≥0∞) else ⊤) = a := by
  refine le_antisymm ?_ (le_inf h (le_iInf fun t => ?_))
  swap
  · split_ifs with ht
    · exact ht.2
    · exact le_top
  rcases h.eq_or_lt with h | h
  · exact inf_le_left.trans h.ge
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, hr, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hc h)
  obtain ⟨t, ht⟩ : ∃ t : ℚ≥0, (t : ℝ≥0) = Real.toNNReal r := by
    refine ⟨⟨r, hr⟩, NNReal.coe_injective ?_⟩
    rw [Real.coe_toNNReal _ (by exact_mod_cast hr)]
    rfl
  have e : ((t : ℝ≥0) : ℝ≥0∞) = (Real.toNNReal r : ℝ≥0∞) := by rw [ht]
  refine inf_le_right.trans ((iInf_le _ t).trans ?_)
  rw [e, ite_eq_left ⟨h2.trans_le (min_le_right _ _), h1.le⟩]
  exact (h2.trans_le (min_le_left _ _)).le

theorem iInf_rat_ray {a b : EReal} (h : a ≤ b) :
    b ⊓ (⨅ t : ℚ, if ((t : ℝ) : EReal) < b ∧ a ≤ ((t : ℝ) : EReal)
      then ((t : ℝ) : EReal) else ⊤) = a := by
  refine le_antisymm ?_ (le_inf h (le_iInf fun t => ?_))
  swap
  · split_ifs with ht
    · exact ht.2
    · exact le_top
  rcases h.eq_or_lt with h | h
  · exact inf_le_left.trans h.ge
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 (lt_min hc h)
  refine inf_le_right.trans ((iInf_le _ r).trans ?_)
  rw [ite_eq_left ⟨h2.trans_le (min_le_right _ _), h1.le⟩]
  exact (h2.trans_le (min_le_left _ _)).le

/-! ### Interior lines -/

/-- The recorded part of an interior line stopped at `r`. -/
def rayLog {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (r : EReal) (ω : Ω) : ℚ → ℂ :=
  if r = ⊤ then rayWhole z γ k θ ω
  else if r = ⊥ then 0
  else rayPast z γ k θ r.toReal ω

theorem cutR_rayLog {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω)
    (hfine : N28_2Fin.Fine (around hWin z) (γ ω)) (t : ℝ) (r : EReal) (htr : (t : EReal) < r) :
    cutR t (rayLog z γ k θ r ω) = rayPast z γ k θ t ω := by
  set A := Passage.ray hWin z (γ ω) k θ with hA
  set F : ℝ → ℂ := fun s => if s ∈ A.I then Ray.logPath (around hWin z) (γ ω) s else 0 with hF
  have hdown : ∀ s t : ℝ, s ≤ t → t ∈ A.I → s ∈ A.I := fun s t hst ⟨n, hn⟩ => ⟨n, hst.trans hn⟩
  have hpos : ∀ t, A.pos t = Complex.exp (Ray.logPath (around hWin z) (γ ω) t) + z := fun t => by
    change Complex.exp (deck 0 (Ray.logPath (around hWin z) (γ ω) t)) + z = _
    simp [deck]
  have hη : ∀ n t, t ≤ Ray.endTime (around hWin z) (γ ω) n →
      (γ ω n).η t ≠ 0 ∧ A.pos t = (γ ω n).η t + z := by
    intro n t ht
    have hr := hfine.walks.read ht
    have hne : (γ ω n).η t ≠ 0 := ((hfine.ord n).2.2 t ht).1
    have he := hfine.walks.exp_logPath ⟨n, ht⟩ (by rw [hr.2]; exact hne)
    rw [hr.2] at he
    exact ⟨hne, by rw [hpos, he]⟩
  have hlog : ContinuousOn (Ray.logPath (around hWin z) (γ ω)) A.I := fun t ht => by
    obtain ⟨n, hn⟩ := ht
    refine (hfine.walks.continuousAt_logPath ⟨n, hn⟩ ?_).continuousWithinAt
    rw [(hfine.walks.read hn).2]
    exact (hη n t hn).1
  have hcont : ContinuousOn A.pos A.I :=
    ((Complex.continuous_exp.comp_continuousOn hlog).add_const z).congr fun t _ => hpos t
  have hFon : ∀ s ∈ A.I, F s = Ray.logPath (around hWin z) (γ ω) s := fun s hs => ite_eq_left hs
  have hne : ∀ a b : ℝ, a < b → b ∈ A.I → ∃ u : ℚ, (u : ℝ) ∈ Ioo a b ∧ F u ≠ 0 := by
    intro a b hab hb
    by_contra hcon
    push Not at hcon
    have hsub : Icc a b ⊆ A.I := fun t ht => hdown t b ht.2 hb
    have h : ∀ u : ℚ, (u : ℝ) ∈ Ioo a b → A.pos u = z + 1 := fun u hu => by
      rw [hpos, ← hFon _ (hsub (Ioo_subset_Icc_self hu)), hcon u hu, Complex.exp_zero, add_comm]
    have heq : EqOn A.pos (fun _ => z + 1) (Icc a b) := by
      refine EqOn.of_subset_closure (s := Ioo a b ∩ range ((↑) : ℚ → ℝ)) ?_ (hcont.mono hsub)
        continuousOn_const (inter_subset_left.trans Ioo_subset_Icc_self) ?_
      · rintro _ ⟨hu, u, rfl⟩
        exact h u hu
      · rw [← closure_Ioo hab.ne]
        exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
          isClosed_closure
    obtain ⟨n, hn⟩ := hb
    refine N27_1.StoppedRead.not_const_eta_to (hfine.walks.geo n) hab hn fun t ht => ?_
    have h1 := (hη n t (ht.2.trans hn)).2
    have h2 := (hη n a (hab.le.trans hn)).2
    exact add_right_cancel (h1.symm.trans ((heq ht).trans
      ((heq (left_mem_Icc.2 hab.le)).symm.trans h2)))
  have hopen : ∀ t ∈ A.I, ∃ s ∈ A.I, t < s := fun t ⟨n, hn⟩ =>
    ⟨_, ⟨n + 1, le_rfl⟩, hn.trans_lt (hfine.walks.strict n)⟩
  have key : ∀ (m : ℝ → ℝ), (∀ q : ℝ, q ≤ t → m q = q) → (∀ q : ℝ, t < q → t < m q) →
      (∃ T : ℝ, t < T ∧ ∀ q ≤ T, m q = q) → ∀ g : ℚ → ℂ, (∀ q : ℚ, g q = F (m q)) →
      cutR t g = rayPast z γ k θ t ω := fun m h1 h2 h3 g hg => funext fun q =>
    cutR_min A.I F hdown hopen (hlog.congr hFon) (fun s hs => ite_eq_right hs) hne t m h1 h2 h3
      g hg q
  unfold rayLog
  split_ifs with htop hbot
  · exact key id (fun _ _ => rfl) (fun _ h => h) ⟨t + 1, by linarith, fun _ _ => rfl⟩ _
      fun q => rfl
  · rw [hbot] at htr
    exact absurd htr not_lt_bot
  · have hr : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal htop hbot
    have htT : t < r.toReal := by
      rw [← hr] at htr
      exact_mod_cast htr
    exact key (fun q => min q r.toReal) (fun q hq => min_eq_left (hq.trans htT.le))
      (fun q hq => lt_min hq htT) ⟨r.toReal, htT, fun q hq => min_eq_left hq⟩ _ fun q => rfl

/-! ### One step of the recovery -/

/-- The line entry of a record. -/
def getL : Ent → ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) := Sum.elim id fun _ => (0, (⊤, 0))

/-- The interior entry of a record. -/
def getR : Ent → EReal × (ℚ → ℂ) := Sum.elim (fun _ => (⊥, 0)) id

theorem measurable_getL : Measurable getL := measurable_id.sumElim measurable_const

theorem measurable_getR : Measurable getR := measurable_const.sumElim measurable_id

variable {B : Type} [MeasurableSpace B]

/-- The earlier stop of a line, from the earlier pieces `y.1` and the entry `y.2` at a later
stop. -/
def stopL (C : ℚ≥0 → Set (B × (ℝ≥0∞ × (ℚ≥0 → ℂ)))) (y : B × Ent) : ℝ≥0∞ :=
  (getL y.2).1 ⊓ ⨅ t : ℚ≥0, if ((t : ℝ≥0) : ℝ≥0∞) < (getL y.2).1 ∧
    (y.1, cutL ((t : ℝ≥0) : ℝ≥0∞) (getL y.2).2) ∈ C t then ((t : ℝ≥0) : ℝ≥0∞) else ⊤

def backL (C : ℚ≥0 → Set (B × (ℝ≥0∞ × (ℚ≥0 → ℂ)))) (y : B × Ent) : Ent :=
  if stopL C y < (getL y.2).1 then .inl (stopL C y, cutL (stopL C y) (getL y.2).2) else y.2

theorem measurable_backL (C : ℚ≥0 → Set (B × (ℝ≥0∞ × (ℚ≥0 → ℂ))))
    (hC : ∀ t, MeasurableSet (C t)) : Measurable (backL C) := by
  have hp : Measurable fun y : B × Ent => getL y.2 := measurable_getL.comp measurable_snd
  have hcut : ∀ f : B × Ent → ℝ≥0∞, Measurable f →
      Measurable fun y : B × Ent => cutL (f y) (getL y.2).2 := fun f hf =>
    measurable_cutL.comp (hf.prodMk hp.snd)
  have hs : Measurable (stopL C) := by
    refine hp.fst.min (Measurable.iInf fun t => Measurable.ite ?_ measurable_const
      measurable_const)
    exact (measurableSet_lt measurable_const hp.fst).inter
      ((measurable_fst.prodMk (hcut _ measurable_const)) (hC t))
  exact Measurable.ite (measurableSet_lt hs hp.fst)
    (measurable_inl.comp (hs.prodMk (hcut _ hs))) measurable_snd

omit [MeasurableSpace B] in
theorem backL_eq {Ω : Type} (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ω : Ω)
    (hc : ContinuousOn (η ω) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ζ ω})
    (C : ℚ≥0 → Set (B × (ℝ≥0∞ × (ℚ≥0 → ℂ)))) (x : B) (a b : ℝ≥0∞) (hab : a ≤ b)
    (hC : ∀ t : ℚ≥0, a ≤ ((t : ℝ≥0) : ℝ≥0∞) ↔ (x, linePast η ζ ((t : ℝ≥0) : ℝ≥0∞) ω) ∈ C t) :
    backL C (x, .inl (b, linePast η ζ b ω)) = .inl (a, linePast η ζ a ω) := by
  have hs : stopL C (x, .inl (b, linePast η ζ b ω)) = a := by
    refine Eq.trans ?_ (iInf_rat_line hab)
    refine congrArg (b ⊓ ·) (iInf_congr fun t => if_congr (and_congr_right fun ht => ?_) rfl rfl)
    show (x, cutL ((t : ℝ≥0) : ℝ≥0∞) (linePast η ζ b ω)) ∈ C t ↔ _
    have e : cutL ((t : ℝ≥0) : ℝ≥0∞) (linePast η ζ b ω) = linePast η ζ ((t : ℝ≥0) : ℝ≥0∞) ω :=
      cutL_linePast η ζ ω hc _ _ ht
    rw [e]
    exact (hC t).symm
  unfold backL
  rw [hs]
  split_ifs with h
  · show Sum.inl (a, cutL a (linePast η ζ b ω)) = _
    have e : cutL a (linePast η ζ b ω) = linePast η ζ a ω := cutL_linePast η ζ ω hc _ _ h
    rw [e]
  · obtain rfl : a = b := hab.eq_or_lt.resolve_right h
    rfl

/-- The earlier stop of an interior line. -/
def stopR (C : ℚ → Set (B × (ℚ → ℂ))) (y : B × Ent) : EReal :=
  (getR y.2).1 ⊓ ⨅ t : ℚ, if ((t : ℝ) : EReal) < (getR y.2).1 ∧
    (y.1, cutR (t : ℝ) (getR y.2).2) ∈ C t then ((t : ℝ) : EReal) else ⊤

def backR (C : ℚ → Set (B × (ℚ → ℂ))) (y : B × Ent) : Ent :=
  if stopR C y < (getR y.2).1 then
    .inr (stopR C y, if stopR C y = ⊥ then 0 else cutR (stopR C y).toReal (getR y.2).2)
  else y.2

theorem measurable_backR (C : ℚ → Set (B × (ℚ → ℂ))) (hC : ∀ t, MeasurableSet (C t)) :
    Measurable (backR C) := by
  have hp : Measurable fun y : B × Ent => getR y.2 := measurable_getR.comp measurable_snd
  have hcut : ∀ f : B × Ent → ℝ, Measurable f →
      Measurable fun y : B × Ent => cutR (f y) (getR y.2).2 := fun f hf =>
    measurable_cutR.comp (hf.prodMk hp.snd)
  have hs : Measurable (stopR C) := by
    refine hp.fst.min (Measurable.iInf fun t => Measurable.ite ?_ measurable_const
      measurable_const)
    exact (measurableSet_lt measurable_const hp.fst).inter
      ((measurable_fst.prodMk (hcut _ measurable_const)) (hC t))
  refine Measurable.ite (measurableSet_lt hs hp.fst)
    (measurable_inr.comp (hs.prodMk ?_)) measurable_snd
  exact Measurable.ite (hs (measurableSet_singleton _)) measurable_const
    (hcut _ (measurable_ereal_toReal.comp hs))

omit [MeasurableSpace B] in
theorem backR_eq {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω)
    (hfine : N28_2Fin.Fine (around hWin z) (γ ω))
    (C : ℚ → Set (B × (ℚ → ℂ))) (x : B) (a b : EReal) (hab : a ≤ b)
    (hC : ∀ t : ℚ, a ≤ ((t : ℝ) : EReal) ↔ (x, rayPast z γ k θ t ω) ∈ C t) :
    backR C (x, .inr (b, rayLog z γ k θ b ω)) = .inr (a, rayLog z γ k θ a ω) := by
  have hs : stopR C (x, .inr (b, rayLog z γ k θ b ω)) = a := by
    refine Eq.trans ?_ (iInf_rat_ray hab)
    refine congrArg (b ⊓ ·) (iInf_congr fun t => if_congr (and_congr_right fun ht => ?_) rfl rfl)
    show (x, cutR (t : ℝ) (rayLog z γ k θ b ω)) ∈ C t ↔ _
    have e : cutR (t : ℝ) (rayLog z γ k θ b ω) = rayPast z γ k θ t ω :=
      cutR_rayLog z γ k θ ω hfine _ _ ht
    rw [e]
    exact (hC t).symm
  unfold backR
  rw [hs]
  split_ifs with h hbot
  · show Sum.inr (a, (0 : ℚ → ℂ)) = _
    unfold rayLog
    rw [ite_eq_right (hbot ▸ bot_ne_top), ite_eq_left hbot]
  · have htop : a ≠ ⊤ := ne_top_of_lt h
    have hr : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal htop hbot
    show Sum.inr (a, cutR a.toReal (rayLog z γ k θ b ω)) = _
    rw [cutR_rayLog z γ k θ ω hfine _ _ (hr.symm ▸ h)]
    unfold rayLog
    rw [ite_eq_right htop, ite_eq_right hbot]
  · obtain rfl : a = b := hab.eq_or_lt.resolve_right h
    rfl

/-! ### All pieces -/

/-- Entries which are recovered one after another from the earlier recovered entries are a
measurable function of the later records, piece by piece from the pieces before. -/
theorem exists_back {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (rec₀ rec₁ : Ω → Fin N → Ent)
    (V : (j : Fin N) → ({l : Fin N // l < j} → Ent) × Ent → Ent) (hV : ∀ j, Measurable (V j))
    (h : ∀ j, ∀ᵐ ω ∂P, V j (fun l => rec₀ ω l.1, rec₁ ω j) = rec₀ ω j) :
    ∃ W : (Fin N → Ent) → (Fin N → Ent), Measurable W ∧
      (∀ x y : Fin N → Ent, ∀ j, (∀ l ≤ j, x l = y l) → W x j = W y j) ∧
      ∀ᵐ ω ∂P, W (rec₁ ω) = rec₀ ω := by
  let w : (Fin N → Ent) → Fin N → Ent := fun x =>
    wellFounded_lt.fix fun j ih =>
      V j (fun l : {l : Fin N // l < j} => ih l.1 l.2, x j)
  have hw : ∀ x j, w x j = V j (fun l => w x l.1, x j) := fun x j =>
    wellFounded_lt.fix_eq _ j
  refine ⟨w, measurable_pi_iff.2 fun j => ?_, fun x y j => ?_, ?_⟩
  · induction j using WellFoundedLT.induction with
    | ind j ih =>
      simp only [hw _ j]
      exact (hV j).comp ((measurable_pi_iff.2 fun l : {l : Fin N // l < j} => ih l.1 l.2).prodMk
        (measurable_pi_apply j))
  · induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hxy
      rw [hw x j, hw y j, hxy j le_rfl]
      congr 2
      funext l
      exact ih l.1 l.2 fun m hm => hxy m (hm.trans l.2.le)
  · filter_upwards [ae_all_iff.2 h] with ω hω
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [hw]
      refine Eq.trans ?_ (hω j)
      congr 2
      funext l
      exact ih l.1 l.2

end IGBlueprint.PrintedIV
