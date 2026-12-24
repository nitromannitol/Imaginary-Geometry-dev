import IGBlueprint.Lib.N78_SexMrkSid
import IGBlueprint.Lib.N78_SexFinLift
import IGBlueprint.Lib.N78_FlfFinCor
import IGBlueprint.Lib.N79_1GwgInv
import IGBlueprint.Lib.N77_2FinTai
import IGBlueprint.Lib.N77_2FinCor

/-!
# 78.1, `MarkStep`: the lift of the second path starts at a translate of the force

Let `O` be the point read at the force, `f` the line of the first path, `k` the line of the second one: `f ≤ k ≤ f + 2πi`. If `O ≠ 0`, the force is read
at a contact `P` of `f` and `f + 2πi`, so `P` is on `k`, and as the second path visits `O` once, its line is at `P` at the time of `O`. The lift starts at a point
`y i` of the inner edge which is read as `O`, and it is read by `k` on a turn `j`. Near `y i` the strip is above `f` (first bank) or below `f + 2πi` (second bank).
This and the single visit of `O` exclude all turns but one, and on this one `y` is the force.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_SexMrk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N78_FlfFin IGBlueprint.Lib.N78_SexFin
open IGBlueprint.Lib.N78_CrossPath (startPt)

variable {I : AnnularCut} {A B : Curve} {f k : ℝ → ℂ} {σ ρ : ℝ → ℝ} {t₁ a₁ a₂ : ℝ} {m₁ m₂ : ℝ → ℝ} {Λ : ℂ → ℂ} {n : ℤ}

/-- A curve read by a line, as a function of its time. -/
structure Lined (B : Curve) (k : ℝ → ℂ) (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ (Ioo 0 1)
  mono : StrictMonoOn ρ (Ioo 0 1)
  onto : ∀ x, ∃ τ ∈ Ioo (0:ℝ) 1, ρ τ = x
  run : ∀ τ ∈ Ioo (0:ℝ) 1, B.run τ = pt (exp (k (ρ τ)))
  zero : B.run 0 = pt 0

/-- **A point on two translates which are not neighbours** is visited twice by the line in the middle. -/
theorem twice (hM : Mid f k) {p q : ℤ} (hpq : p + 2 ≤ q) {Q : ℂ} (h1 : Q ∈ range (deck p ∘ f)) (h2 : Q ∈ range (deck q ∘ f)) :
    ∃ x x' : ℝ, x ≠ x' ∧ exp (k x) = exp Q ∧ exp (k x') = exp Q := by
  have hf := hM.cf.line
  have hk := hM.ck.line
  have key : ∀ i : ℤ, p ≤ i → i + 1 ≤ q → Q ∈ range (deck i ∘ k) := fun i hi hq => by
    have b1 : Below (deck p ∘ f) (deck i ∘ k) := (hM.cf.le hi).trans (below_trans hf hk hM.lo i)
    have b2 : Below (deck i ∘ k) (deck q ∘ f) := by
      have h := below_trans hk (N77_2Fin.proper_deck hf 1) hM.up i
      rw [N77_2Fin.deck_comp] at h
      exact h.trans (hM.cf.le hq)
    obtain ⟨u, rfl⟩ := h1
    refine mem_range_of_notMem (N77_2Fin.proper_deck hk i) (b1.down (N77_2Fin.proper_deck hf p) u) ?_
    obtain ⟨v, hv⟩ := h2
    rw [← hv]
    exact b2.up (N77_2Fin.proper_deck hf q) v
  obtain ⟨x, hx⟩ := key p le_rfl (by omega)
  obtain ⟨x', hx'⟩ := key (p + 1) (by omega) (by omega)
  refine ⟨x, x', ?_, ?_, ?_⟩
  · rintro rfl
    have := N78_FlfFin.deck_inj_int (hx.trans hx'.symm)
    omega
  · rw [← hx]; exact (N78_FlfFin.exp_deck p (k x)).symm
  · rw [← hx']; exact (N78_FlfFin.exp_deck (p + 1) (k x')).symm

/-- The line of a path which visits a point once is there at one place. -/
theorem Lined.once (L : Lined B k ρ) {z : ℂ} {t : ℝ} (h : B.times (pt (exp z)) = {t}) {x : ℝ} (hx : exp (k x) = exp z) : ρ t = x := by
  obtain ⟨τ, hτ, rfl⟩ := L.onto x
  have h1 : τ ∈ B.times (pt (exp z)) := ⟨Ioo_subset_Icc_self hτ, by rw [← hx]; exact L.run τ hτ⟩
  rw [h] at h1
  rw [show τ = t from h1]

theorem piece_time (h0 : 0 < a₁) (h12 : a₁ < a₂) (h1 : a₂ ≤ 1) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : a₁ + (a₂ - a₁) * u ∈ Ioo (0:ℝ) 1 := by
  have h2 := sub_pos.2 h12
  have h3 := mul_nonneg h2.le hu.1
  have h4 := mul_lt_mul_of_pos_left hu.2 h2
  exact ⟨by linarith, by linarith⟩

/-- Near its start the lift is in the open strip, between two neighbouring translates of the first line. -/
theorem near_start (H : Setup I A f σ t₁) (hM : Mid f k) (L : Lined B k ρ) (h0 : 0 < a₁) (h12 : a₁ < a₂) (h1 : a₂ ≤ 1)
    (hin : ∀ u ∈ Ico (0:ℝ) 1, piece B a₁ a₂ u ∈ I.outer.region) {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (hre : ∀ u ∈ Icc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus) (hrd : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β u) = piece B a₁ a₂ u) {j : ℤ}
    (hj : ∀ u ∈ Ico (0:ℝ) 1, Λ (β u) = deck j (k (ρ (a₁ + (a₂ - a₁) * u)))) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ I.openStrip, w ∈ ball (β 0) r ∧ Λ w ∈ upSet (deck j ∘ f) ∧ Λ w ∈ downSet (deck (j + 1) ∘ f) := by
  have hf := hM.cf.line
  have hd := sub_pos.2 h12
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hβ 0 ⟨le_rfl, zero_le_one⟩ (ball_mem_nhds _ hr))
  set v : ℝ := min (ε / 2) (1 / 2) with hv
  have hv0 : 0 < v := lt_min (by linarith) (by norm_num)
  have hv1 : v < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have T0 := piece_time h0 h12 h1 (u := 0) ⟨le_rfl, one_pos⟩
  have Tv := piece_time h0 h12 h1 (u := v) ⟨hv0.le, hv1⟩
  obtain ⟨x, hx, hg⟩ := hM.dense (L.mono T0 Tv (by simpa using mul_pos hd hv0))
  obtain ⟨τ, hτ, rfl⟩ := L.onto x
  have g1 := (L.mono.lt_iff_lt T0 hτ).1 hx.1
  have g2 := (L.mono.lt_iff_lt hτ Tv).1 hx.2
  rw [mul_zero, add_zero] at g1
  set u : ℝ := (τ - a₁) / (a₂ - a₁) with hu
  have eu : a₁ + (a₂ - a₁) * u = τ := by rw [hu]; field_simp; ring
  have u0 : 0 < u := div_pos (by linarith) hd
  have u1 : u < v := by rw [hu, div_lt_iff₀ hd]; linarith
  have uI : u ∈ Ico (0:ℝ) 1 := ⟨u0.le, u1.trans hv1⟩
  have uI' := Ico_subset_Icc_self uI
  have hrun : I.logPoint (β u) = pt (exp (k (ρ τ))) := by
    rw [hrd u uI', piece, eu, L.run τ hτ]
  have hstub : I.logPoint (β u) ∉ I.stub.trace := by
    rw [hrun]
    rintro ⟨w, hw, e⟩
    rw [H.stub w hw] at e
    rcases hw.1.eq_or_lt with h | h
    · rw [← h, mul_zero, H.zero] at e
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective e).symm
    · have hm := H.mul_mem ⟨h, hw.2⟩
      rw [H.run _ hm] at e
      refine Mid.gap_off hM.cf hg (σ (t₁ * w)) (mem_insert_of_mem _ ⟨σ (t₁ * w), self_mem_Iic, OnePoint.coe_injective e⟩)
  have hS : β u ∈ I.openStrip := by
    have h2 := hre u uI'
    refine ⟨lt_of_le_of_ne h2.1 fun h => hstub ((QGrow.strip_facts I H.marked).edge _ h.symm), lt_of_le_of_ne h2.2 fun h => ?_⟩
    refine N79_1Gwg.outer_off H.marked h ?_
    rw [hrd u uI']; exact hin u uI
  refine ⟨β u, hS, hb ⟨?_, uI'⟩, ?_⟩
  · rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]⟩
  · rw [hj u uI, eu]
    have s0 := (side_deck hf 0 j (k (ρ τ))).1
    have s1 := (side_deck hf 1 j (k (ρ τ))).2
    rw [zero_add, deck_zero_comp] at s0
    rw [add_comm 1 j] at s1
    exact ⟨s0.2 hg.1, s1.2 hg.2⟩

/-- **The place of the start**, for a lift which starts between the driver and its next translate. -/
theorem start_force (H : Setup I A f σ t₁) (K : N78_FlfFin.Marks I m₁ m₂) (G : Logs I f σ t₁ m₁ m₂ Λ n) (hM : Mid f k)
    (L : Lined B k ρ) (hO : B.times (startPt I true) = {a₁}) (h12 : a₁ < a₂) (h1 : a₂ ≤ 1)
    (hin : ∀ u ∈ Ico (0:ℝ) 1, piece B a₁ a₂ u ∈ I.outer.region) {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (hre : ∀ u ∈ Icc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus) (hrd : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β u) = piece B a₁ a₂ u) {y : ℝ}
    (hy : y ∈ Icc I.driver (I.driver + fullTurn)) (h0 : β 0 = (y:ℂ) * Complex.I) : y = I.force := by
  obtain ⟨hdf, hfd⟩ := H.lt
  have hf := hM.cf.line
  have hf1 : I.force ∈ Icc I.driver I.force := ⟨hdf.le, le_rfl⟩
  have hf2 : I.force ∈ Icc I.force (I.driver + fullTurn) := ⟨le_rfl, hfd.le⟩
  have ha₁ : a₁ ∈ B.times (startPt I true) := by rw [hO]; rfl
  have hyO : I.logPoint (y * Complex.I) = startPt I true := by
    rw [← h0, hrd 0 ⟨le_rfl, zero_le_one⟩, piece, mul_zero, add_zero]; exact ha₁.2
  have hfO : I.logPoint (I.force * Complex.I) = startPt I true := rfl
  -- a bank which is constant between `y` and the force
  have flat1 : y ≤ I.force → m₁ y = m₁ I.force → y = I.force := fun hle e => by
    by_contra hne
    refine QMeas.inner_not_const I H.marked (lt_of_le_of_ne hle hne) fun z hz => ?_
    have hzI : z ∈ Icc I.driver I.force := ⟨hy.1.trans hz.1, hz.2⟩
    have e1 : m₁ z = m₁ y := le_antisymm (K.a1 ⟨hy.1, hle⟩ hzI hz.1) (e ▸ K.a1 hzI hf1 hz.2)
    rw [(K.r1 z hzI).2, (K.r1 y ⟨hy.1, hle⟩).2, e1]
  have flat2 : I.force ≤ y → m₂ y = m₂ I.force → y = I.force := fun hle e => by
    by_contra hne
    refine QMeas.inner_not_const I H.marked (lt_of_le_of_ne hle (Ne.symm hne)) fun z hz => ?_
    have hzI : z ∈ Icc I.force (I.driver + fullTurn) := ⟨hz.1, hz.2.trans hy.2⟩
    have e1 : m₂ z = m₂ I.force := le_antisymm (e ▸ K.a2 hzI ⟨hle, hy.2⟩ hz.2) (K.a2 hf2 hzI hz.1)
    rw [(K.r2 z hzI).2, (K.r2 _ hf2).2, e1]
  by_cases hz : startPt I true = pt 0
  · -- the banks meet at 0
    rcases le_total y I.force with hle | hle
    · have hyI : y ∈ Icc I.driver I.force := ⟨hy.1, hle⟩
      refine flat1 hle ?_
      rw [(stub_zero H (K.r1 y hyI).1).1 (by rw [← (K.r1 y hyI).2, hyO, hz]), (stub_zero H (K.r1 _ hf1).1).1 (by rw [← (K.r1 _ hf1).2, hfO, hz])]
    · have hyI : y ∈ Icc I.force (I.driver + fullTurn) := ⟨hle, hy.2⟩
      refine flat2 hle ?_
      rw [(stub_zero H (K.r2 y hyI).1).1 (by rw [← (K.r2 y hyI).2, hyO, hz]), (stub_zero H (K.r2 _ hf2).1).1 (by rw [← (K.r2 _ hf2).2, hfO, hz])]
  -- the contact read at the force
  have hfz : I.logPoint (I.force * Complex.I) ≠ pt 0 := hz
  have hyz : I.logPoint (y * Complex.I) ≠ pt 0 := by rw [hyO]; exact hz
  obtain ⟨p1, hF, l1⟩ := G.one _ hf1 hfz
  obtain ⟨p2, -, l2⟩ := G.two _ hf2 hfz
  have q1 := H.mul_mem ⟨p1, (K.r1 _ hf1).1.2⟩
  have q2 := H.mul_mem ⟨p2, (K.r2 _ hf2).1.2⟩
  set P : ℂ := f (σ (t₁ * m₁ I.force)) with hP
  have hP2 : P = deck 1 (f (σ (t₁ * m₂ I.force))) := by
    rw [l1] at l2
    apply N78_FlfFin.deck_inj n
    rw [N78_FlfFin.deck_deck]; exact l2
  have hOP : startPt I true = pt (exp P) := by
    rw [← hfO, (K.r1 _ hf1).2, H.stub _ (K.r1 _ hf1).1, H.run _ q1]
  have hO' : B.times (pt (exp P)) = {a₁} := hOP ▸ hO
  have a0 : 0 < a₁ := by
    refine lt_of_le_of_ne ha₁.1.1 fun h => hz ?_
    rw [← ha₁.2, ← h, L.zero]
  obtain ⟨x₀, hx₀⟩ := hM.contact hP2
  have hρ : k (ρ a₁) = P := by rw [L.once hO' (by rw [hx₀]), hx₀]
  -- no point over `O` is on two translates which are not neighbours
  have no3 : ∀ {p q : ℤ} {Q : ℂ}, exp Q = exp P → p + 2 ≤ q → Q ∈ range (deck p ∘ f) → Q ∈ range (deck q ∘ f) → False := fun hQ hpq h2 h3 => by
    obtain ⟨x, x', hne, e1, e2⟩ := twice hM hpq h2 h3
    exact hne ((L.once hO' (e1.trans hQ)).symm.trans (L.once hO' (e2.trans hQ)))
  -- the turn of the lift
  have hsubI : Ico (0:ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  obtain ⟨-, j, hj⟩ := along G.cont G.exp (S := Ico (0:ℝ) 1) isPreconnected_Ico (α := fun u => k (ρ (a₁ + (a₂ - a₁) * u))) (hβ.mono hsubI)
    (hM.ck.line.cont.comp_continuousOn (L.cont.comp (by fun_prop) fun u hu => piece_time a0 h12 h1 hu)) (fun u hu => hre u (hsubI hu))
    (fun u hu => by rw [hrd u (hsubI hu)]; exact L.run _ (piece_time a0 h12 h1 hu))
  have hΛy : Λ (y * Complex.I) = deck j P := by
    have := hj 0 ⟨le_rfl, one_pos⟩
    rwa [mul_zero, add_zero, hρ, h0] at this
  have hns : ∀ r > 0, ∃ w ∈ I.openStrip, w ∈ ball ((y:ℂ) * Complex.I) r ∧ Λ w ∈ upSet (deck j ∘ f) ∧ Λ w ∈ downSet (deck (j + 1) ∘ f) := fun r hr => by
    have := near_start H hM L a0 h12 h1 hin hβ hre hrd hj hr
    rwa [h0] at this
  have m0 : deck j P ∈ range (deck j ∘ f) := ⟨_, rfl⟩
  have m1 : deck j P ∈ range (deck (j + 1) ∘ f) := ⟨σ (t₁ * m₂ I.force), by
    rw [hP2, N78_FlfFin.deck_deck]; rfl⟩
  have hQ : exp (deck j P) = exp P := N78_FlfFin.exp_deck j P
  have hyd : y ≠ I.driver ∧ y ≠ I.driver + fullTurn := by
    -- the tip is visited once, `O` is not the tip
    have hne : A.run t₁ ≠ startPt I true := fun e => by
      have h2 := lt_one_of H K ⟨hdf, hfd⟩ (K.r1 _ hf1).1 (K.r1 _ hf1).2
      have h3 := H.single _ (Ioo_subset_Icc_self q1) (by rw [H.run _ q1, ← hOP, e])
      nlinarith [H.mem.1]
    have hd : I.logPoint (I.driver * Complex.I) = A.run t₁ := by rw [H.marked.2.2.2.2.2.1, H.tip]
    constructor
    · rintro rfl; exact hne (hd.symm.trans hyO)
    · rintro rfl
      refine hne (hd.symm.trans ?_)
      rw [← hyO, ← N78_FlfFin.logPoint_deck I 1 (I.driver * Complex.I), deck_axis]
      simp
  rcases le_total y I.force with hle | hle
  · -- the first bank
    have hyI : y ∈ Icc I.driver I.force := ⟨hy.1, hle⟩
    obtain ⟨p, -, l⟩ := G.one y hyI hyz
    have q := H.mul_mem ⟨p, (K.r1 y hyI).1.2⟩
    rw [hΛy] at l
    have mn : deck j P ∈ range (deck n ∘ f) := ⟨_, l.symm⟩
    rcases lt_trichotomy j n with h | h | h
    · exfalso
      obtain ⟨r, hr, hU⟩ := bank_up H K G hfz ⟨lt_of_le_of_ne hy.1 (Ne.symm hyd.1), hle⟩
      obtain ⟨w, hw, hb, -, hdn⟩ := hns r hr
      exact disjoint_left.1 (N77_2Fin.proper_deck hf n).sides.2.2.1 (hU w hw hb) ((hM.cf.le (by omega : j + 1 ≤ n)).1 hdn)
    · subst h
      refine flat1 hle ?_
      have := H.injTime q1 q (N78_FlfFin.deck_inj j l)
      exact (mul_left_cancel₀ H.mem.1.ne' this).symm
    · exact (no3 hQ (by omega : n + 2 ≤ j + 1) mn m1).elim
  · -- the second bank
    have hyI : y ∈ Icc I.force (I.driver + fullTurn) := ⟨hle, hy.2⟩
    obtain ⟨p, -, l⟩ := G.two y hyI hyz
    have q := H.mul_mem ⟨p, (K.r2 y hyI).1.2⟩
    rw [hΛy] at l
    have mn : deck j P ∈ range (deck (n + 1) ∘ f) := ⟨_, l.symm⟩
    rcases lt_trichotomy j n with h | h | h
    · exact (no3 hQ (by omega : j + 2 ≤ n + 1) m0 mn).elim
    · subst h
      refine flat2 hle ?_
      rw [hP2, N78_FlfFin.deck_deck] at l
      have := H.injTime q2 q (N78_FlfFin.deck_inj (j + 1) l)
      exact (mul_left_cancel₀ H.mem.1.ne' this).symm
    · exfalso
      obtain ⟨r, hr, hU⟩ := bank_down H K G hfz ⟨hle, lt_of_le_of_ne hy.2 hyd.2⟩
      obtain ⟨w, hw, hb, hup, -⟩ := hns r hr
      exact disjoint_left.1 (N77_2Fin.proper_deck hf (n + 1)).sides.2.2.1 ((hM.cf.le (by omega : n + 1 ≤ j)).2 hup) (hU w hw hb)

/-- **`MarkStep`.** -/
theorem markStep : MarkStep := by
  intro I x a b s a₁ a₂ hC hP hE β hβ hre hrd
  obtain ⟨ca, cb⟩ := cuts_of_ordered hP.lifts
  have hM := mid_of_ordered hP.lifts
  obtain ⟨σ, H⟩ := exists_setup hC.marked hC.sep ca hP.lifts.1 hP.geo hP.tip hC.stub
  obtain ⟨m₁, m₂, K⟩ := exists_marks hC.marks
  obtain ⟨Λ, hΛ, hΛe, hΛd⟩ := exists_log hC.marked
  obtain ⟨n, -, h1, h2⟩ := H.banks K hΛ hΛe hΛd
  have hg : stubGeometry x.2 := by
    obtain ⟨e, -, hB, -, -, h3⟩ := stub_of_lift cb hP.lifts.2.1
    exact hB.stub h3
  obtain ⟨⟨ρ, r1, r2, r3, r4⟩, -, r5⟩ := exists_line cb hP.lifts.2.1 hg 0
  have hm : 0 < I.modulus := hC.marked.2.2.2.1
  have sf := QGrow.strip_facts I hC.marked
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hO : I.logPoint (β 0) = startPt I true := by
    have : a₁ ∈ x.2.times (startPt I true) := by rw [hE.once]; rfl
    rw [hrd 0 h01, piece, mul_zero, add_zero]; exact this.2
  -- the start is on the inner edge
  have hr0 : (β 0).re = 0 := by
    have h3 := hre 0 h01
    by_contra hne
    rcases h3.2.eq_or_lt with h | h
    · refine N79_1Gwg.outer_off hC.marked h ?_
      rw [hrd 0 h01]; exact hE.inside 0 ⟨le_rfl, one_pos⟩
    · refine (sf.mem (β 0) ⟨lt_of_le_of_ne h3.1 (Ne.symm hne), h⟩).2 ?_
      rw [hO]
      exact fun hc => connectedComponentIn_subset _ _ hc (sf.edge _ (by simp))
  -- a turn takes the start between the driver and its next translate
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  set q : ℤ := toIcoDiv hT I.driver (β 0).im with hq
  set y : ℝ := toIcoMod hT I.driver (β 0).im with hy
  have hyq : (β 0).im = y + fullTurn * q := by
    have := toIcoMod_add_toIcoDiv_zsmul hT I.driver (β 0).im
    rw [zsmul_eq_mul, mul_comm] at this
    exact this.symm
  have hymem : y ∈ Ico I.driver (I.driver + fullTurn) := toIcoMod_mem_Ico hT I.driver (β 0).im
  have e0 : β 0 = deck q ((y:ℂ) * Complex.I) := by
    rw [deck_axis, ← hyq]
    exact Complex.ext (by simp [hr0]) (by simp)
  have e1 : deck (-q) (β 0) = (y:ℂ) * Complex.I := by
    rw [e0, N78_FlfFin.deck_deck, neg_add_cancel, N78_FlfFin.deck_zero]
  refine ⟨q, ?_⟩
  have := start_force H K ⟨hΛ, hΛe, h1, h2⟩ hM ⟨r1, r2, r3, r4, r5⟩ hE.once hE.lt hE.le_one hE.inside (β := fun u => deck (-q) (β u))
    ((deck_cont (-q)).comp_continuousOn hβ) (fun u hu => by rw [N78_FlfFin.deck_re]; exact hre u hu)
    (fun u hu => by rw [N78_FlfFin.logPoint_deck]; exact hrd u hu) (Ico_subset_Icc_self hymem) e1
  rw [e0, this]

end IGBlueprint.Lib.N78_SexMrk
