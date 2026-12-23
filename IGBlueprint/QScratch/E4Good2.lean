import IGBlueprint.QScratch.E4Good1

/-!
`goodOn_of_trueData` (PiecesData) from geometric statements, sorried here:

* `receiver_arc`: the receiver of line `j` is one open arc of the circle (and its turns): the side of the free arc from
  which path `j` arrives. It runs over the middle of the arc, and path `j`, read in the disk chart, lands in it.
* `boundary_steps` (almost surely, the ray fact): the outer datum is a finite step function.
* `heights_of_stepped`: then on the receivers the marks show the height of a line of the right colour.

Proved from them: the receivers are not empty, their order with the offsets, the arrival, and `GoodOn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **The receiver is one arc.** On `Base` there is an arc `(a, b)` of angles, shorter than a turn, whose turns are the
whole `receiverSet` of line `j`; it shows the point of the line at the middle of the free arc; and path `j`, read in the
disk chart, lands at a point of it. -/
theorem receiver_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ a b : ℝ, a < b ∧ b - a < fullTurn ∧
      Datum.receiverSet e m j = ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
      (∃ y ∈ Ioo a b, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) ∧
      ∃ θ ∈ Ioo a b, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  sorry

/-- The observation with the true marks. -/
def trueObs (p : PairParameters) (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, Datum.receiverEnds e m, Datum.jumps p e m, Datum.offsets e m, e.seed, fun j => (e.seed j, e.radius j)⟩

/-- The outer datum of two lines is a finite step function: finitely many breaks, continuous from the right at 0 and at
each of them. -/
def Stepped (p : PairParameters) (e : Exp) (m : Curve × Curve) : Prop :=
  (Datum.breaks p e m).Finite ∧ ∀ b ∈ insert (0 : ℝ) (Datum.breaks p e m),
    ∃ ε > 0, ∀ y ∈ Ioo b (b + ε), Datum.heightFrom p e m y = Datum.heightFrom p e m b

/-- **The ray fact**, almost surely. It is not a property of `Base`: `simpleEnd` says nothing about the initial piece of
an auxiliary, a flow line from an interior point. Seen from outside it has two banks which follow its time forward from
one force point to the tip, and it retraces no arc (IG.tex lem:exteriorword, l.13143). No supplier in Lean. -/
theorem boundary_steps (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) := by
  sorry

/-- **The heights on the receivers**, when the datum is a finite step function: the second clause of `matched`. -/
theorem heights_of_stepped (p : PairParameters) (hp : p.good) (e : Exp) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ) (hs : Stepped p e (line e x γ false, line e x γ true)) :
    let M := trueObs p e (line e x γ false, line e x γ true)
    ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
      ∀ a ∈ M.receivers s,
        let x := a + fullTurn * M.offsets s
        let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
        u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  sorry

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

theorem cis_turn (y : ℝ) (k : ℤ) : cis (y + fullTurn * k) = cis y := by
  unfold cis fullTurn
  have h : (((y + 2 * π * (k : ℝ) : ℝ)) : ℂ) * Complex.I
      = (y : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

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

#print axioms receiverEnds_of_arc
#print axioms receivers_order
#print axioms goodOn_of_pieces

end IGBlueprint.E3
