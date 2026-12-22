import IGBlueprint.Lib.N30_5FinMovGeo

/-!
# Node 30.5: the lattice of a run which completes all rays

`fam r` is the run of all complete rays. `Tm U σ` turns displacements of the labels into displacements of the
requests: `σ` gives label and activity, and in the plane the value at the first active request is subtracted.
`cmp`: this is a bijection of the two lattices, and it keeps the limits of the costs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMov

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

omit [MeasurableSpace Ω]

/-- Labels and activity of the requests. -/
abbrev Pat (n m : ℕ) := Fin m → Fin n × Bool

def pat (r : SurveyRun d m Ω) (x : Ω) : Pat n m := fun i => ((r.s x i).label, decide (r.active x i))

/-- The value at the first active request, in the plane. -/
def pinv (U : Window) (σ : Pat n m) (b : Charges n) : ℤ :=
  if h : U = ⊤ ∧ ∃ i, (σ i).2 = true ∧ ∀ j < i, (σ j).2 = false then b (σ h.2.choose).1 else 0

/-- Displacements of labels as displacements of requests. -/
def Tm (U : Window) (σ : Pat n m) (b : Charges n) : Charges m := fun i =>
  if (σ i).2 = true then b (σ i).1 - pinv U σ b else 0

theorem pinv_add (U : Window) (σ : Pat n m) (b b' : Charges n) : pinv U σ (b + b') = pinv U σ b + pinv U σ b' := by
  unfold pinv; split_ifs <;> simp

theorem Tm_add (U : Window) (σ : Pat n m) (b b' : Charges n) : Tm U σ (b + b') = Tm U σ b + Tm U σ b' := by
  funext i
  simp only [Tm, Pi.add_apply, pinv_add]
  split_ifs <;> ring

theorem Tm_zero (U : Window) (σ : Pat n m) : Tm U σ 0 = 0 := by
  have h := Tm_add U σ 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem pinv_eq {U : Window} (hU : U = ⊤) {σ : Pat n m} {i : Fin m} (hi : (σ i).2 = true)
    (hj : ∀ j < i, (σ j).2 = false) (b : Charges n) : pinv U σ b = b (σ i).1 := by
  have h : U = ⊤ ∧ ∃ i, (σ i).2 = true ∧ ∀ j < i, (σ j).2 = false := ⟨hU, i, hi, hj⟩
  have e : h.2.choose = i := by
    obtain ⟨h1, h2⟩ := h.2.choose_spec
    rcases lt_trichotomy h.2.choose i with h3 | h3 | h3
    · rw [hj _ h3] at h1; exact absurd h1 (by simp)
    · exact h3
    · rw [h2 _ h3] at hi; exact absurd hi (by simp)
  unfold pinv
  rw [dite_eq_left h, e]

theorem pinv_ne {U : Window} (hU : U ≠ ⊤) (σ : Pat n m) (b : Charges n) : pinv U σ b = 0 :=
  dite_eq_right fun h => hU h.1

/-- The first active request. -/
theorem exists_first (h : ∃ i, r.active x i) : ∃ i, r.active x i ∧ ∀ j < i, ¬ r.active x j := by
  have := WellFounded.has_min (wellFounded_lt (α := Fin m)) {i | r.active x i} h
  obtain ⟨i, h1, h2⟩ := this
  exact ⟨i, h1, fun j hj hh => h2 j hh hj⟩

theorem pat_first {i : Fin m} (hi : r.active x i ∧ ∀ j < i, ¬ r.active x j) :
    ((pat r x) i).2 = true ∧ ∀ j < i, ((pat r x) j).2 = false :=
  ⟨decide_eq_true hi.1, fun j hj => decide_eq_false (hi.2 j hj)⟩

theorem Tm_on {U : Window} {i : Fin m} (hi : r.active x i) (b : Charges n) :
    Tm U (pat r x) b i = b (r.s x i).label - pinv U (pat r x) b := ite_eq_left (decide_eq_true hi)

theorem Tm_off {U : Window} {i : Fin m} (hi : ¬ r.active x i) (b : Charges n) :
    Tm U (pat r x) b i = 0 := ite_eq_right (by simpa [pat] using hi)

/-! ### All rays complete -/

/-- The run of all complete rays. -/
abbrev fam (r : SurveyRun d m Ω) : SurveyRun d n Ω := famRun d r.h r.γ

theorem fam_act (l : Fin n) : (fam r).active x l := active_full (r := fam r) rfl

theorem fam_smp (H : Smp r x) : Smp (fam r) x := ⟨H.rg, fun _ => trivial, H.seeds⟩

theorem fam_stage (l : Fin n) (j : ℕ) : (fam r).stages x j l =
    (Ray.geometry d.b.U (d.z l) (r.γ x l) j).finiteTrace := stage_full (r := fam r) rfl j

theorem fam_piece (l : Fin n) : (fam r).pieces x l = Ray.rangeAt d.b.U (d.z l) (r.γ x l) := piece_full (r := fam r) rfl

theorem fam_free0 {b : Charges n} (hb : b ∈ (fam r).free x) (hU : d.b.U = ⊤) (l : Fin n) (hl : ∀ l', ¬ l' < l) : b l = 0 :=
  hb.2.2 hU l (fam_act l) fun j hj => absurd hj (hl j)

/-- A piece lies in the range of its ray. -/
theorem piece_range (H : Smp r x) (i : Fin m) : r.pieces x i ⊆ (fam r).pieces x (r.s x i).label := by
  rw [fam_piece]
  by_cases hi : r.active x i
  · by_cases hf : (r.s x i).atCut = .full
    · rw [piece_full hf]
    · rw [piece_eq hi]
      have hv := H.val i
      unfold Request.seen
      rcases hc : (r.s x i).atCut with _ | t | _
      · exact absurd hc hi
      · rw [hc] at hv
        obtain ⟨N, hN⟩ := cut_geo (H.rg (r.s x i).label) hv
        exact (hN N le_rfl).trans (geo_range N)
      · exact absurd hc hf
  · rw [piece_off hi]; exact empty_subset _

/-- From some stage on the stages of the run lie in those of the family. -/
theorem stage_late (H : Smp r x) : ∃ N, ∀ j ≥ N, ∀ i, r.stages x j i ⊆ (fam r).stages x j (r.s x i).label := by
  have h1 : ∀ i, ∃ N, ∀ j ≥ N, r.stages x j i ⊆ (fam r).stages x j (r.s x i).label := fun i => by
    simp only [fam_stage]
    by_cases hf : (r.s x i).atCut = .full
    · exact ⟨0, fun j _ => (stage_full hf j).subset⟩
    · by_cases hi : r.active x i
      · have hv := H.val i
        rcases hc : (r.s x i).atCut with _ | t | _
        · exact absurd hc hi
        · rw [hc] at hv
          obtain ⟨N, hN⟩ := cut_geo (H.rg (r.s x i).label) hv
          refine ⟨N, fun j hj => ?_⟩
          rw [stage_cut hf, piece_eq hi]
          unfold Request.seen; rw [hc]; exact hN j hj
        · exact absurd hc hf
      · exact ⟨0, fun j _ => by rw [stage_off hi]; exact empty_subset _⟩
  choose N hN using h1
  exact ⟨Finset.univ.sup N, fun j hj i => hN i j ((Finset.le_sup (Finset.mem_univ i)).trans hj)⟩

variable (A : ∀ l, ∃ j, (r.s x j).label = l ∧ (r.s x j).atCut = .full)

include A in
theorem same_iff (H : Smp r x) (i j : Fin m) : r.sameComponent x i j ↔ r.active x i ∧ r.active x j ∧
    (fam r).sameComponent x (r.s x i).label (r.s x j).label := by
  have e : (⋃ i, r.pieces x i) = ⋃ l, (fam r).pieces x l := by
    refine Subset.antisymm (iUnion_subset fun i => (piece_range H i).trans (subset_iUnion _ _)) (iUnion_subset fun l => ?_)
    obtain ⟨j, h1, h2⟩ := A l
    rw [fam_piece, ← h1, ← piece_full h2]
    exact subset_iUnion _ _
  unfold SurveyRun.sameComponent
  rw [e]
  exact ⟨fun h => ⟨h.1, h.2.1, fam_act _, fam_act _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩⟩

include A in
/-- From some stage on the two families of plates have the same functions. -/
theorem plates_iff (H : Smp r x) : ∃ N, ∀ j ≥ N, ∀ (a : Charges m) (b : Charges n),
    (∀ i, r.active x i → a i = b (r.s x i).label) →
    ∀ g, plateValues d.b.U (r.stages x j) a g ↔ plateValues d.b.U ((fam r).stages x j) b g := by
  obtain ⟨N, hN⟩ := stage_late H
  refine ⟨N, fun j hj a b hab g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · refine N30_3Fin.plateValues_of (pz hg) fun l y hy => ?_
    obtain ⟨i, h1, h2⟩ := A l
    rw [fam_stage, ← h1, ← stage_full h2] at hy
    have h3 := plate_near hg hy
    rw [hab i (active_full h2), h1] at h3
    exact h3
  · refine N30_3Fin.plateValues_of (pz hg) fun i y hy => ?_
    have hi : r.active x i := by by_contra hi; rw [stage_off hi] at hy; exact hy
    rw [hab i hi]
    exact plate_near hg (hN j hj i hy)

include A in
/-- The costs of the two runs. -/
theorem costs (H : Smp r x) {a : Charges m} {b : Charges n} {c : ℤ} (hc : d.b.U ≠ ⊤ → c = 0)
    (hab : ∀ i, r.active x i → a i = b (r.s x i).label - c) :
    (finiteCost d.b.U (r.stages x) a ↔ finiteCost d.b.U ((fam r).stages x) b) ∧
      (finiteCost d.b.U ((fam r).stages x) b →
        limitingCost d.b.U (r.stages x) a = limitingCost d.b.U ((fam r).stages x) b) := by
  obtain ⟨N, hN⟩ := plates_iff A H
  have hs : ∀ j, ((∃ g, plateValues d.b.U ((fam r).stages x j) (fun l => b l - c) g) ↔
      ∃ g, plateValues d.b.U ((fam r).stages x j) b g) ∧ ((∃ g, plateValues d.b.U ((fam r).stages x j) b g) →
      plateCost d.b.U ((fam r).stages x j) (fun l => b l - c) = plateCost d.b.U ((fam r).stages x j) b) := fun j => by
    by_cases hU : d.b.U = ⊤
    · exact cost_shift (c := -c) hU (fun l => stage_cpt (fam_smp H) j l) fun l _ => by ring
    · have e : (fun l => b l - c) = b := by funext l; rw [hc hU]; ring
      rw [e]; exact ⟨Iff.rfl, fun _ => rfl⟩
  have h1 : ∀ j ≥ N, (∃ g, plateValues d.b.U (r.stages x j) a g) ↔
      ∃ g, plateValues d.b.U ((fam r).stages x j) (fun l => b l - c) g := fun j hj =>
    exists_congr (hN j hj a (fun l => b l - c) hab)
  refine tail (N := N) (stage_mono H) (stage_mono (fam_smp H)) (fun j hj => (h1 j hj).trans (hs j).1) fun j hj h => ?_
  rw [← (hs j).2 h]
  unfold plateCost
  simp only [hN j hj a (fun l => b l - c) hab]

include A in
/-- **The two lattices.** -/
theorem cmp (H : Smp r x) :
    Tm d.b.U (pat r x) '' (fam r).lattice x ((fam r).stages x) = r.lattice x (r.stages x) ∧
    InjOn (Tm d.b.U (pat r x)) ((fam r).lattice x ((fam r).stages x)) ∧
    (∀ b ∈ (fam r).lattice x ((fam r).stages x), limitingCost d.b.U (r.stages x) (Tm d.b.U (pat r x) b) =
      limitingCost d.b.U ((fam r).stages x) b) ∧
    ∀ L : Fin n → ℝ, ∃ L' : Fin m → ℝ, ∀ b ∈ (fam r).lattice x ((fam r).stages x),
      ∑ i, L' i * (Tm d.b.U (pat r x) b i : ℝ) = ∑ l, L l * (b l : ℝ) := by
  choose sel hsel hful using A
  have hact : ∀ l, r.active x (sel l) := fun l => active_full (hful l)
  have hcost := fun b => costs (fun l => ⟨sel l, hsel l, hful l⟩) H (a := Tm d.b.U (pat r x) b) (b := b)
    (c := pinv d.b.U (pat r x) b) (fun hU => pinv_ne hU _ _) fun i hi => Tm_on hi b
  have hsame := same_iff (fun l => ⟨sel l, hsel l, hful l⟩) H
  have hT : ∀ b l, Tm d.b.U (pat r x) b (sel l) = b l - pinv d.b.U (pat r x) b := fun b l => by
    rw [Tm_on (hact l), hsel l]
  refine ⟨Subset.antisymm ?_ ?_, ?_, fun b hb => (hcost b).2 hb.2, fun L => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨⟨fun i hi => Tm_off hi b, fun i j hij => ?_, fun hU i hi h => ?_⟩, (hcost b).1.2 hb.2⟩
    · obtain ⟨h1, h2, h3⟩ := (hsame i j).1 hij
      rw [Tm_on h1, Tm_on h2, hb.1.2.1 _ _ h3]
    · obtain ⟨h1, h2⟩ := pat_first ⟨hi, h⟩
      rw [Tm_on hi, pinv_eq hU h1 h2]; exact sub_self _
  · intro a ha
    set c : ℤ := if h : d.b.U = ⊤ ∧ 0 < n then a (sel ⟨0, h.2⟩) else 0 with hc
    set b : Charges n := fun l => a (sel l) - c with hb
    have hai : ∀ i, r.active x i → a (sel (r.s x i).label) = a i := fun i hi =>
      ha.1.2.1 _ _ (same_label H (hact _) hi (hsel _))
    have hTb : Tm d.b.U (pat r x) b = a := by
      funext i
      by_cases hi : r.active x i
      · have h1 : pinv d.b.U (pat r x) b = -c := by
          by_cases hU : d.b.U = ⊤
          · obtain ⟨i₀, h1, h2⟩ := exists_first ⟨i, hi⟩
            obtain ⟨h3, h4⟩ := pat_first ⟨h1, h2⟩
            rw [pinv_eq hU h3 h4]
            show a (sel (r.s x i₀).label) - c = -c
            rw [hai i₀ h1, ha.1.2.2 hU i₀ h1 h2]; ring
          · rw [pinv_ne hU, hc, dite_eq_right fun h => hU h.1]; rfl
        rw [Tm_on hi, h1]
        show a (sel (r.s x i).label) - c - -c = a i
        rw [hai i hi]; ring
      · rw [Tm_off hi, ha.1.1 i hi]
    refine ⟨b, ⟨⟨fun l hl => absurd (fam_act l) hl, fun l l' h => ?_, fun hU l _ h => ?_⟩, ?_⟩, hTb⟩
    · have h1 : r.sameComponent x (sel l) (sel l') := (hsame _ _).2 ⟨hact _, hact _, by rw [hsel, hsel]; exact h⟩
      show a (sel l) - c = a (sel l') - c
      rw [ha.1.2.1 _ _ h1]
    · have hn : 0 < n := l.pos
      have e : l = ⟨0, hn⟩ := by
        by_contra hne
        exact h ⟨0, hn⟩ (lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le _)) (Ne.symm hne)) (fam_act _)
      show a (sel l) - c = 0
      rw [hc, dite_eq_left ⟨hU, hn⟩, e]; exact sub_self _
    · exact (hcost b).1.1 (by rw [hTb]; exact ha.2)
  · intro b hb b' hb' he
    have h1 : ∀ l, b l - pinv d.b.U (pat r x) b = b' l - pinv d.b.U (pat r x) b' := fun l => by rw [← hT, ← hT, he]
    funext l
    have h2 : pinv d.b.U (pat r x) b = pinv d.b.U (pat r x) b' := by
      by_cases hU : d.b.U = ⊤
      · have h3 := h1 ⟨0, l.pos⟩
        rw [fam_free0 hb.1 hU _ fun l' => by simp [Fin.lt_def], fam_free0 hb'.1 hU _ fun l' => by simp [Fin.lt_def]] at h3
        linarith
      · rw [pinv_ne hU, pinv_ne hU]
    have h3 := h1 l
    linarith
  · by_cases h : d.b.U = ⊤ ∧ 0 < n
    · refine ⟨fun i => (∑ l, L l * if sel l = i then 1 else 0) - (∑ l, L l) * if sel ⟨0, h.2⟩ = i then 1 else 0,
        fun b hb => ?_⟩
      have h0 : b ⟨0, h.2⟩ = 0 := fam_free0 hb.1 h.1 _ fun l' => by simp [Fin.lt_def]
      have e1 : ∀ v : Fin m → ℝ, ∑ i, ((∑ l, L l * if sel l = i then (1 : ℝ) else 0) -
          (∑ l, L l) * if sel ⟨0, h.2⟩ = i then 1 else 0) * v i = (∑ l, L l * v (sel l)) - (∑ l, L l) * v (sel ⟨0, h.2⟩) := by
        intro v
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]; simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]; simp
      rw [e1, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hT, hT, h0]; push_cast; ring
    · refine ⟨fun i => ∑ l, L l * if sel l = i then 1 else 0, fun b _ => ?_⟩
      have h0 : pinv d.b.U (pat r x) b = 0 ∨ IsEmpty (Fin n) := by
        by_cases hU : d.b.U = ⊤
        · right; have : n = 0 := by by_contra hn; exact h ⟨hU, Nat.pos_of_ne_zero hn⟩
          subst this; infer_instance
        · exact Or.inl (pinv_ne hU _ _)
      simp only [Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      rcases h0 with h0 | h0
      · simp [hT, h0]
      · exact isEmptyElim l

theorem zero_mem (H : Smp r x) : (0 : Charges m) ∈ r.lattice x (r.stages x) := by
  have h0 : (0 : Charges m) ∈ r.free x := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  refine ⟨h0, exists_plate H h0, ⟨0, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  have h1 : plateValues d.b.U (r.stages x j) 0 (0 : LQGMetric.MarkovZB.zsSub (d.b.U : Set ℂ)).1 :=
    N30_3Fin.plateValues_of 0 fun i y _ => Eventually.of_forall fun z => by simp
  refine (cost_le h1).trans ?_
  rw [N30_3FinPl.energy_gd, show N25_1Fin.up (0 : LQGMetric.MarkovZB.zsSub (d.b.U : Set ℂ)) = 0 from rfl, map_zero]
  simp

end IGBlueprint.Lib.N30_5FinMov
