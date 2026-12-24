import IGBlueprint.Lib.N78_MylGoA
import IGBlueprint.Lib.N78_1FinMov

/-!
# Node 78.1: the true marks are a good observation, part 2

`proposals/w1-decorlaw-root/DL78/E4Good2.lean` (team/w1, commit 949428d3c760, by w1), text and names unchanged.
`goodOnTrue`: the statement `GoodOnTrue` of `N78_1FinMov`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

namespace Piece

/-- A function which is locally constant at every point of `(c, u]` is constant there. -/
theorem const_on_Ioc (h : ℝ → ℝ) (c u : ℝ)
    (hloc : ∀ y ∈ Ioc c u, ∃ ε > 0, ∀ z ∈ Ioo (y - ε) (y + ε), h z = h y) :
    ∀ y ∈ Ioc c u, h y = h u := by
  intro y hy
  haveI : PreconnectedSpace (Ioc c u) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hlc : IsLocallyConstant (fun z : Ioc c u => h z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨ε, hε, hz⟩ := hloc z z.2
    have h1 : ∀ᶠ w in 𝓝 (z : ℝ), h w = h z :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hz
    exact (continuous_subtype_val.tendsto z).eventually h1
  exact hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨u, right_mem_Ioc.2 (hy.1.trans_le hy.2)⟩

/-- The differences after a point beyond `u` do not count in the value at `u`. -/
theorem tele_zero (h : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (u : ℝ) (hg2 : ∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) :
    ∀ (l : List ℝ) (a : ℝ), (∀ b ∈ l, u < b) →
      ((List.zipWith (fun a b => (b, h b - h a)) (a :: l) l).map g).sum = 0 := by
  intro l
  induction l with
  | nil =>
    intro a _
    simp
  | cons b l ih =>
    intro a hb
    rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons,
      ih b (fun d hd => hb d (List.mem_cons.2 (Or.inr hd))),
      hg2 b (h b - h a) (not_le.2 (hb b (List.mem_cons.2 (Or.inl rfl))))]
    ring

/-- The differences of `h` along an increasing list, counted up to `u`, add up to `h c - h a`, where `c` is the last
point of the list not beyond `u`. -/
theorem tele (h : ℝ → ℝ) (u : ℝ) : ∀ (l : List ℝ) (a : ℝ), l.Pairwise (· < ·) → (∀ b ∈ l, a < b) → a ≤ u →
    ∃ c ∈ a :: l, c ≤ u ∧ (∀ b ∈ l, c < b → u < b) ∧ ∀ g : ℝ × ℝ → ℝ,
      (∀ x y : ℝ, x ≤ u → g (x, y) = y) → (∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) →
      ((List.zipWith (fun a b => (b, h b - h a)) (a :: l) l).map g).sum = h c - h a := by
  intro l
  induction l with
  | nil =>
    intro a _ _ ha
    refine ⟨a, List.mem_cons.2 (Or.inl rfl), ha, fun b hb => by simp at hb, fun g _ _ => ?_⟩
    simp
  | cons b l ih =>
    intro a hp hab hau
    rw [List.pairwise_cons] at hp
    have hbl : ∀ d ∈ l, b < d := hp.1
    by_cases hbu : b ≤ u
    · obtain ⟨c, hc, hcu, hcl, hsum⟩ := ih b hp.2 hbl hbu
      refine ⟨c, List.mem_cons.2 (Or.inr hc), hcu, fun d hd hcd => ?_, fun g hg1 hg2 => ?_⟩
      · rcases List.mem_cons.1 hd with hdb | hd'
        · exfalso
          rcases List.mem_cons.1 hc with hcb | hc'
          · rw [hcb, hdb] at hcd
            exact lt_irrefl _ hcd
          · rw [hdb] at hcd
            exact lt_asymm (hbl _ hc') hcd
        · exact hcl d hd' hcd
      · rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, hsum g hg1 hg2, hg1 b (h b - h a) hbu]
        ring
    · refine ⟨a, List.mem_cons.2 (Or.inl rfl), hau, fun d hd _ => ?_, fun g hg1 hg2 => ?_⟩
      · rcases List.mem_cons.1 hd with hdb | hd'
        · rw [hdb]
          exact not_le.1 hbu
        · exact lt_trans (not_le.1 hbu) (hbl d hd')
      · rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons,
          tele_zero h g u hg2 l b (fun d hd => lt_trans (not_le.1 hbu) (hbl d hd)), hg2 b (h b - h a) hbu]
        ring

/-- **The step function is the datum.** Under `Stepped`, in the open turn, the value of the step function of the
true marks is `heightFrom`. -/
theorem value_eq (p : PairParameters) (e : Exp) (m : Curve × Curve) (hs : Stepped p e m) (u : ℝ)
    (hu : u ∈ Ioo 0 fullTurn) : (trueObs p e m).boundary.value u = Datum.heightFrom p e m u := by
  obtain ⟨hfin, hright⟩ := hs
  obtain ⟨l, hl⟩ : ∃ l : List ℝ, l = hfin.toFinset.sort (· ≤ ·) := ⟨_, rfl⟩
  have hjl : Datum.jumps p e m = (0, Datum.heightFrom p e m 0) ::
      List.zipWith (fun a b => (b, Datum.heightFrom p e m b - Datum.heightFrom p e m a)) (0 :: l) l := by
    subst hl
    unfold Datum.jumps
    exact dif_pos hfin
  have hmem : ∀ b ∈ l, b ∈ Datum.breaks p e m := fun b hb => by
    rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset] at hb
    exact hb
  have hpw : l.Pairwise (· < ·) := by
    rw [hl]
    exact (hfin.toFinset.sortedLT_sort).pairwise
  obtain ⟨c, hc, hcu, hcl, hsum⟩ :=
    tele (Datum.heightFrom p e m) u l 0 hpw (fun b hb => (hmem b hb).1.1) hu.1.le
  have hval : (trueObs p e m).boundary.value u = Datum.heightFrom p e m c := by
    have key : ∀ g : ℝ × ℝ → ℝ, (∀ x y : ℝ, x ≤ u → g (x, y) = y) → (∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) →
        ((Datum.jumps p e m).map g).sum = Datum.heightFrom p e m c := by
      intro g hg1 hg2
      rw [hjl, List.map_cons, List.sum_cons, hsum g hg1 hg2, hg1 0 _ hu.1.le]
      ring
    unfold OuterObservation.boundary
    refine key _ ?_ ?_
    · intro x y hx
      exact if_pos hx
    · intro x y hx
      exact if_neg hx
  rw [hval]
  have hc0 : c ∈ insert (0 : ℝ) (Datum.breaks p e m) := by
    rcases List.mem_cons.1 hc with h0 | hc'
    · rw [h0]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hmem c hc')
  have hc00 : 0 ≤ c := by
    rcases Set.mem_insert_iff.1 hc0 with h0 | hc'
    · exact le_of_eq h0.symm
    · exact hc'.1.1.le
  rcases eq_or_lt_of_le hcu with heq | hlt
  · rw [heq]
  obtain ⟨ε, hε, hεc⟩ := hright c hc0
  have hloc : ∀ y ∈ Ioc c u, ∃ δ > 0, ∀ z ∈ Ioo (y - δ) (y + δ),
      Datum.heightFrom p e m z = Datum.heightFrom p e m y := by
    intro y hy
    by_contra hno
    have hb : y ∈ Datum.breaks p e m := ⟨⟨by linarith [hy.1], by linarith [hy.2, hu.2]⟩, hno⟩
    have hyl : y ∈ l := by
      rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset]
      exact hb
    linarith [hcl y hyl hy.1, hy.2]
  have hconst := const_on_Ioc (Datum.heightFrom p e m) c u hloc
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d < ε ∧ d ≤ u - c :=
    ⟨min (ε / 2) (u - c), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  rw [← hεc (c + d) ⟨by linarith, by linarith⟩]
  exact hconst (c + d) ⟨by linarith, by linarith⟩

theorem main_eq (p : PairParameters) (e : Exp) (m : Curve × Curve) (hf : Fit e m) (hs : Stepped p e m) (s : Bool)
    (a : ℝ) (ha : a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2)
    (hu : a + fullTurn * (Datum.offsets e m s : ℝ) -
      fullTurn * (⌊(a + fullTurn * (Datum.offsets e m s : ℝ)) / fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn) :
    (trueObs p e m).height p (a + fullTurn * (Datum.offsets e m s : ℝ)) + (if s then p.d else 0) =
      if e.side false then Datum.rightValue p else Datum.leftValue p := by
  unfold OuterObservation.height
  rw [value_eq p e m hs _ hu, heightFrom_eq p e m hf s a ha]
  unfold Datum.colour
  ring

end Piece

/-- **The heights on the receivers**, when the datum is a finite step function: the second clause of `matched`. -/
theorem heights_of_stepped (p : PairParameters) (hp : p.good) (e : Exp) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ) (hs : Stepped p e (line e x γ false, line e x γ true)) :
    let M := trueObs p e (line e x γ false, line e x γ true)
    ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
      ∀ a ∈ M.receivers s,
        let x := a + fullTurn * M.offsets s
        let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
        u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  intro M s
  refine ⟨if e.side false then Datum.rightValue p else Datum.leftValue p, ?_, ?_⟩
  · unfold Datum.rightValue Datum.leftValue
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro a ha x' u hu _
    exact Piece.main_eq p e _ (Piece.fit_of_base e x γ h) hs s a ha hu

/-- The second clause of `matched` for the true marks, almost surely. -/
theorem receiver_heights (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      let M := trueObs p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)
      ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
        ∀ a ∈ M.receivers s,
          let x := a + fullTurn * M.offsets s
          let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
          u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  filter_upwards [boundary_steps p P hp hP J hJ e S] with ω hω hb
  exact heights_of_stepped p hp e _ _ hb (hω hb)

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

/-- A turn of an arc shorter than a turn holds no end of another turn of it. -/
theorem turns_apart {a b : ℝ} (hb : b - a < fullTurn) {k k' : ℤ} {t : ℝ}
    (ht : t = a + fullTurn * k ∨ t = b + fullTurn * k) :
    t ∉ Ioo (a + fullTurn * k') (b + fullTurn * k') := by
  intro h
  have hT := fullTurn_pos'
  rcases ht with rfl | rfl
  · have h1 : (0 : ℝ) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h2 : fullTurn * ((k : ℝ) - k') < fullTurn * 1 := by
      have := h.2
      linarith
    have h3 : (0 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact pos_of_mul_pos_right h1 hT.le
    have h4 : ((k - k' : ℤ) : ℝ) < 1 := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : (0 : ℤ) < k - k' := by exact_mod_cast h3
    have h6 : k - k' < (1 : ℤ) := by exact_mod_cast h4
    omega
  · have h1 : fullTurn * ((k : ℝ) - k') < fullTurn * 0 := by
      have := h.2
      linarith
    have h2 : fullTurn * (-1) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h3 : ((k - k' : ℤ) : ℝ) < 0 := by
      push_cast
      exact lt_of_mul_lt_mul_left h1 hT.le
    have h4 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : k - k' < (0 : ℤ) := by exact_mod_cast h3
    have h6 : (-1 : ℤ) < k - k' := by exact_mod_cast h4
    omega

/-- **The receiver is the arc which holds the middle angle.** -/
theorem receiverEnds_of_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ A B : ℝ, Datum.receiverEnds e m j = (A, B) ∧ B - A < fullTurn ∧ Datum.midAngle e m j ∈ Ioo A B ∧
      ∃ θ ∈ Ioo A B, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  intro m
  have hT := fullTurn_pos'
  obtain ⟨a, b, hab, hlen, hR, ⟨y, hy, hye⟩, θ, hθ, hlim⟩ := receiver_arc e x γ h j
  have hmemR : ∀ (z : ℝ) (k : ℤ), z ∈ Ioo (a + fullTurn * k) (b + fullTurn * k) →
      z ∈ Datum.receiverSet e m j := fun z k hz => by
    rw [hR]
    exact mem_iUnion.2 ⟨k, hz⟩
  -- the middle angle exists
  have hex : ∃ z, z ∈ Ico (0 : ℝ) fullTurn ∧ z ∈ Datum.receiverSet e m j ∧
      (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m z := by
    set n : ℤ := ⌊y / fullTurn⌋ with hn
    refine ⟨y + fullTurn * ((-n : ℤ) : ℝ), ⟨?_, ?_⟩, hmemR _ (-n) ⟨?_, ?_⟩, ?_⟩
    · have h1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
      push_cast
      linarith
    · have h1 : y < ((n : ℝ) + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
      push_cast
      linarith
    · linarith [hy.1]
    · linarith [hy.2]
    · rw [← hye]
      simp only [Datum.edge, cis_turn]
      rfl
  have hmid := Classical.epsilon_spec hex
  set μ := Datum.midAngle e m j with hμdef
  have hμR : μ ∈ Datum.receiverSet e m j := hmid.2.1
  rw [hR, mem_iUnion] at hμR
  obtain ⟨k, hk⟩ := hμR
  set A := a + fullTurn * (k : ℝ) with hA
  set B := b + fullTurn * (k : ℝ) with hB
  have hsub : Ioo A B ⊆ Datum.receiverSet e m j := fun z hz => hmemR z k hz
  have hnot : ∀ t, t = A ∨ t = B → t ∉ Datum.receiverSet e m j := by
    intro t ht hmem
    rw [hR, mem_iUnion] at hmem
    obtain ⟨k', hk'⟩ := hmem
    exact turns_apart hlen ht hk'
  have h1 : {z | z ≤ μ ∧ Icc z μ ⊆ Datum.receiverSet e m j} = Ioc A μ := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨?_, hz⟩
      by_contra hc
      exact hnot A (Or.inl rfl) (hzs ⟨not_lt.1 hc, hk.1.le⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz', fun w hw => hsub ⟨hz.trans_le hw.1, hw.2.trans_lt hk.2⟩⟩
  have h2 : {z | μ ≤ z ∧ Icc μ z ⊆ Datum.receiverSet e m j} = Ico μ B := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hc
      exact hnot B (Or.inr rfl) (hzs ⟨hk.2.le, not_lt.1 hc⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, fun w hw => hsub ⟨hk.1.trans_le hw.1, hw.2.trans_lt hz'⟩⟩
  refine ⟨A, B, ?_, by rw [hA, hB]; linarith, hk, θ + fullTurn * (k : ℝ),
    ⟨by rw [hA]; linarith [hθ.1], by rw [hB]; linarith [hθ.2]⟩, ?_⟩
  · unfold Datum.receiverEnds
    rw [← hμdef, h1, h2, csInf_Ioc hk.1, csSup_Ico hk.2]
  · rw [cis_turn]
    exact hlim

/-- **The order of the receivers**: with the offsets the second one lies above the first and below its next copy. -/
theorem receivers_order (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ)
    (hdis : Disjoint (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) false).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) false).2)
      (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) true).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) true).2)) :
    let m := (line e x γ false, line e x γ true)
    ∀ s ∈ Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2,
    ∀ t ∈ Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2,
      (t + fullTurn * Datum.offsets e m true) - (s + fullTurn * Datum.offsets e m false) ∈ Ioo 0 fullTurn := by
  intro m s hs t ht
  have hT := fullTurn_pos'
  obtain ⟨A, B, hAB, hlen, hμ, -⟩ := receiverEnds_of_arc e x γ h false
  obtain ⟨C, E, hCE, hlen', hμ', -⟩ := receiverEnds_of_arc e x γ h true
  rw [hAB] at hs hdis
  rw [hCE] at ht hdis
  change s ∈ Ioo A B at hs
  change t ∈ Ioo C E at ht
  change Disjoint (cis '' Ioo A B) (cis '' Ioo C E) at hdis
  set μ := Datum.midAngle e m false with hμdef
  set ν := Datum.midAngle e m true with hνdef
  have ho0 : Datum.offsets e m false = 0 := rfl
  have ho1 : Datum.offsets e m true = ⌊(μ - ν) / fullTurn⌋ + 1 := rfl
  set o : ℤ := Datum.offsets e m true with ho
  have hlow : μ < ν + fullTurn * (o : ℝ) := by
    have h1 : μ - ν < ((⌊(μ - ν) / fullTurn⌋ : ℝ) + 1) * fullTurn :=
      (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
    rw [ho1]
    push_cast
    linarith
  have hhigh : ν + fullTurn * (o : ℝ) ≤ μ + fullTurn := by
    have h1 : (⌊(μ - ν) / fullTurn⌋ : ℝ) * fullTurn ≤ μ - ν := (le_div_iff₀ hT).1 (Int.floor_le _)
    rw [ho1]
    push_cast
    linarith
  have hapart : ∀ (w : ℝ) (k : ℤ), w ∈ Ioo A B → w + fullTurn * k ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) →
      False := by
    intro w k hw hw'
    have h1 : w + fullTurn * ((k - o : ℤ) : ℝ) ∈ Ioo C E := by
      push_cast
      exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
    exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ ⟨_, h1, cis_turn _ _⟩
  have hν' : ν + fullTurn * (o : ℝ) ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) :=
    ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩
  have hne : ν + fullTurn * (o : ℝ) < μ + fullTurn := by
    refine lt_of_le_of_ne hhigh fun he => hapart μ 1 hμ ?_
    rw [Int.cast_one, mul_one, ← he]
    exact hν'
  have hBC : B ≤ C + fullTurn * (o : ℝ) := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max μ (C + fullTurn * o) < min B (ν + fullTurn * o) :=
      max_lt (lt_min hμ.2 hlow) (lt_min hc hν'.1)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart w 0 ⟨hμ.1.trans hw1.1, hw2.1⟩ ?_
    rw [Int.cast_zero, mul_zero, add_zero]
    exact ⟨hw1.2, hw2.2.trans hν'.2⟩
  have hEA : E + fullTurn * (o : ℝ) ≤ A + fullTurn := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max (A + fullTurn) (ν + fullTurn * o) < min (E + fullTurn * o) (μ + fullTurn) :=
      max_lt (lt_min hc (by linarith [hμ.1])) (lt_min hν'.2 hne)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart (w - fullTurn) 1 ⟨by linarith [hw1.1], by linarith [hw2.2, hμ.2]⟩ ?_
    rw [Int.cast_one, mul_one, sub_add_cancel]
    exact ⟨hν'.1.trans hw1.2, hw2.1⟩
  rw [ho0, Int.cast_zero, mul_zero, add_zero]
  exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩

/-- **The true marks are a good observation**, from `receiver_arc` and `receiver_heights`. The statement is that of
`goodOn_of_trueData` (E4Data). -/
theorem goodOn_of_pieces (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) : GoodOn p P δ := by
  intro J hJ e S
  filter_upwards [h J hJ e S, receiver_heights p P hp hP J hJ e S] with ω hω hh hb
  have hδ := hω hb
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set m := (line e x γ false, line e x γ true) with hm
  have hdis := receivers_disjoint_of_base p e δ x γ hb hδ
  have hchart := chart_of_base e δ x γ hb
  have hheights := hh hb
  have hM : obs e δ x γ = trueObs p e m := by
    unfold obs trueObs
    simp only [← hm, hδ]
    rfl
  unfold DecorGood
  simp only
  rw [hM] at hdis hchart ⊢
  change Disjoint (cis '' Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2)
    (cis '' Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2) at hdis
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hchart
  have hne : ∀ j, (Datum.receiverEnds e m j).1 < (Datum.receiverEnds e m j).2 := fun j => by
    obtain ⟨A, B, hAB, -, hμ, -⟩ := receiverEnds_of_arc e x γ hb j
    rw [hAB]
    exact hμ.1.trans hμ.2
  obtain ⟨j1, j2⟩ := Datum.jumps_sorted p e m
  refine ⟨⟨c1, c2, c3, c4, c5, c6, c7, hne, hdis, c8, c9, j1, j2⟩,
    ⟨receivers_order e x γ hb hdis, hheights⟩, fun j => ?_⟩
  obtain ⟨A, B, hAB, -, -, θ, hθ, hlim⟩ := receiverEnds_of_arc e x γ hb j
  refine ⟨θ, ?_, hlim⟩
  show θ ∈ Ioo (Datum.receiverEnds e m j).1 (Datum.receiverEnds e m j).2
  rw [hAB]
  exact hθ

/-- **`GoodOnTrue`**, the words of `goodOn_of_trueData`. -/
theorem goodOnTrue : GoodOnTrue := fun p P hp hP δ h => goodOn_of_pieces p P hp hP δ h

end IGBlueprint.E3
