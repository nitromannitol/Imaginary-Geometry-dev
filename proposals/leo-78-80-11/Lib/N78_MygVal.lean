import IGBlueprint.Lib.N78_MygRim
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MuaPku
import IGBlueprint.Lib.N79_1RulBnkWrd
import IGBlueprint.Lib.N79_1RulBasEdg
import IGBlueprint.Lib.N78_MwbCor
import IGBlueprint.Lib.N72_5FinHgt

/-!
# Node 78.1, `BankStep` and `EdgeStep`: the heights of a record on the two edges

`inner_lim`: the mean in the chart has the height of the word at a real point off the breaks and off the moving path. `chamber_bank`, `pocket_bank`,
`chamber_edge`: height of the word plus `χ` times the limit of the turn, minus the constant of the record, is `leftHeight` or `rightHeight`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Myg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec chart_pt)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb exists_pt closure_pt)
open IGBlueprint.Lib.N79_1Rul (chart_cont chart_inj chart_image chart_strip Walls BaseAt EdgeAt RailAt rail baseRange lift word_base left_key ray_or)
open IGBlueprint.Lib.N78_Mua (real_mem boundary_cases Hold hold_of)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}

/-- **The piece of the moving path in the chart of a chamber**, for every exit of the chamber. -/
theorem piece_any (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    ∃ P : Curve, cellPiece I D B = P.map (InverseOn D.chart (closure half)) ∧ P.Simple ∧ P.trace ⊆ closure D.U ∧ P.trace ⊆ B.trace := by
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · have h := N78_Mub.piece_facts hI o hD
    have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left dis]
    rwa [e] at h
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := N78_Mub.sep_of hI o
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B second o
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
    rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
  have ht : (B.part (B.firstTime {D.enter}) 1).trace = B.run '' Icc (B.firstTime {D.enter}) 1 := N15_1.trace_part B t1.1 lt.le le_rfl
  refine ⟨B.part (B.firstTime {D.enter}) 1, ?_, ?_, ?_, ?_⟩
  · unfold cellPiece; rw [ite_eq_right dis, N14_1.after_through_simple hB]
  · exact N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨1, right_mem_Icc.2 zero_le_one⟩) fun h => lt.ne (congrArg Subtype.val h)
  · rw [ht]
    rintro _ ⟨t, h, rfl⟩
    exact N78_Mub.Fr.last_in R hm (N78_Mub.finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
  · rw [ht]; exact image_mono (Icc_subset_Icc_left t1.1)

theorem marks_iff {w : Word} {x : ℝ} : x ∈ w.breaks ↔ x ∈ w.marks := by
  rw [N8_2Fin.breaks_eq, ← Finset.mem_coe, N7_1H.coe_marksF]

/-- **The limit of the mean in the chart.** -/
theorem inner_lim (hw : FlowWallStep) (hq : p.q ∈ Ioo (0 : ℝ) 4) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hv : v.ordered)
    {x : ℝ} (h0 : x ≠ 0) (hb : x ∉ v.breaks) (hx : D.chart (realPt x) ∉ B.trace) :
    Tendsto (inner p I A second B D v) (𝓝[H] (x : ℂ)) (𝓝 (v.heights p.q x)) := by
  by_cases h : D ∈ I.disks A second ∧ (B.openTrace ∩ D.U).Nonempty
  · rw [inner_in h]
    obtain ⟨P, e, h1, h2, h3⟩ := piece_any hI o h.1
    have hM : D.marked := h.1.2.1
    have hc : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
      rw [← N79_1RulWtr.chart_onto hM]
      exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (chart_cont hM) (chart_inj hM)
    have back : ∀ y ∈ closure D.U, D.chart (InverseOn D.chart (closure half) y) = y := fun y hy => by
      obtain ⟨q, -, e1, e2, -⟩ := N78_Mhd.place hM hy
      rw [e2, e1]
    have hi : InjOn (InverseOn D.chart (closure half)) (closure D.U) := fun x hx y hy h => by rw [← back x hx, ← back y hy, h]
    rw [e]
    refine hw p.q hq v hv _ (N7_4Fin.simple_map' h1 (hc.mono h2) (hi.mono h2)) x h0 (fun k => hx ?_) hb
    have k : pt (x : ℂ) ∈ (P.map (InverseOn D.chart (closure half))).trace := k
    rw [(N7_4Fin.map_facts' (hc.mono h2)).2.2] at k
    obtain ⟨y, hy, ey⟩ := k
    have : D.chart (realPt x) = y := by rw [← back y (h2 hy), ey]; rfl
    rw [this]; exact h3 hy
  · rw [inner_out h]
    exact (N7_1F.mean_spec p.q v).2.2 x fun k => hb (marks_iff.2 k)

/-- The word of a chamber is ordered, and off the outer edge it has the heights of the rule. -/
theorem word_off (hp : p.good) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (hv : ChamberWord p I A second D v) : v.ordered ∧ ∀ x : ℝ, x ≠ 0 → x ∉ v.breaks → x ∉ (I.word p second A D).breaks →
      D.chart (realPt x) ∉ I.oneEdge → v.heights p.q x = (I.word p second A D).heights p.q x := by
  have hr := N78_Mug.word_ready hp hI o hD
  rcases hv with ⟨-, rfl⟩ | ⟨-, h, -⟩
  · exact ⟨hr.1, fun _ _ _ _ _ => rfl⟩
  · refine ⟨h.1.1, fun x h0 h1 h2 h3 => ?_⟩
    obtain ⟨e, he⟩ := ray_or h0
    have hs : e.sign * |x| = x := (N79_1RulWal.ray_abs he).1
    rw [N79_1RulBnk.cum_heights h.1.1 p.q he h1, N79_1RulBnk.cum_heights hr.1 p.q he h2, h.2.1 e |x| (abs_nonneg x) (by rwa [hs])]

/-- What the walls say at a point which is not on the held path. -/
theorem no_rail_at {e : Side} {x : ℝ} {z : ℂ} (ez : D.chart (realPt x) = pt z) (hA : pole ∉ A.trace) (hz : ∀ j : ℤ, pt (deck j z) ∉ A.trace)
    (h : RailAt I A second D e x) : False := by
  obtain ⟨-, s, hs, e1⟩ := h.self_of_nhds
  rw [ez] at e1
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have re : ∃ n : ℤ, rail I A second e s = deck n (N79_1Cross.ext A s) := by
    cases second <;> cases e
    · exact ⟨0, by simp [rail, deck, Side.select]; rfl⟩
    · exact ⟨-1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, by simp [rail, deck, Side.select]; rfl⟩
  obtain ⟨n, hn⟩ := re
  have e2 : z = deck n (N79_1Cross.ext A s) := by rw [← hn]; exact pt_emb.injective e1
  refine hz (-n) ?_
  have e3 : deck (-n) z = N79_1Cross.ext A s := by rw [e2]; simp only [deck]; push_cast; ring
  rw [e3, Arm.ext_mid hsI]
  obtain ⟨u, hu⟩ := exists_pt (fun h => hA (h ▸ ⟨s, hsI, rfl⟩) : A.run s ≠ pole)
  have : pt (value (A.run s)) = A.run s := by rw [hu]; rfl
  rw [this]; exact ⟨s, hsI, rfl⟩

/-- **A chamber on the bank.** -/
theorem chamber_bank (hp : p.good) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (hA : pole ∉ A.trace) (hv : ChamberWord p I A second D v) (hF : FitsWalls I A second D τ) :
    ∃ F : Finset ℝ, ∀ x : ℝ, x ≠ 0 → x ∉ F → ∀ y : ℝ, D.chart (realPt x) = pt ((y : ℂ) * Complex.I) →
      (∀ j : ℤ, pt (deck j ((y : ℂ) * Complex.I)) ∉ A.trace) →
        ∃ L : ℝ, Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 L) ∧ v.heights p.q x + chi p.q * L - (if second then p.d else 0) = I.leftHeight p y := by
  obtain ⟨T, -, -, -, -, -, -, E, hE⟩ := hF
  obtain ⟨hv1, hv2⟩ := word_off hp hI o hD hv
  have hm : 0 < I.modulus := hI.2.2.2.1
  refine ⟨E ∪ v.breaks ∪ (I.word p second A D).breaks, fun x h0 hx y ey hy => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨⟨x1, x2⟩, x3⟩ := hx
  obtain ⟨e, he⟩ := ray_or h0
  have hn : D.chart (realPt x) ∉ I.oneEdge := by rw [ey]; exact N79_1RulBnk.place_off hm y
  rcases hE e x he x1 with ⟨h, -⟩ | ⟨y', h1, h2, h3, h4⟩ | ⟨y', h1, -⟩
  · exact (no_rail_at ey hA hy h).elim
  · have e1 : y' = y := N78_Mhs.bank_inj (h2.1.symm.trans ey)
    subst e1
    refine ⟨_, h3, ?_⟩
    rw [hv2 x h0 x2 x3 hn, word_base hp (N78_Mub.sep_of hI o) he h1 h4]
    unfold lift; ring
  · exact (hn (h1.1 ▸ ⟨_, by simp, rfl⟩)).elim

/-- **A chamber on the outer edge.** -/
theorem chamber_edge (hI : I.marked) (hD : D ∈ I.disks A second)
    (hA : pole ∉ A.trace) (hv : ChamberWord p I A second D v) (hF : FitsWalls I A second D τ) :
    ∃ F : Finset ℝ, ∀ x : ℝ, x ≠ 0 → x ∉ F → ∀ y : ℝ, D.chart (realPt x) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) →
      (∀ j : ℤ, pt (deck j ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) ∉ A.trace) → y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        ∃ L : ℝ, Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 L) ∧ v.heights p.q x + chi p.q * L - (if second then p.d else 0) = I.rightHeight p y := by
  obtain ⟨T, -, -, -, -, -, -, E, hE⟩ := hF
  have hm : 0 < I.modulus := hI.2.2.2.1
  refine ⟨E ∪ v.breaks, fun x h0 hx y ey hy hc => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨e, he⟩ := ray_or h0
  have hn : D.chart (realPt x) ∈ I.oneEdge := by rw [ey]; exact ⟨_, by simp, rfl⟩
  have hcl : D.chart (realPt x) ∈ closure D.U := chart_image hD.2.1 ⟨_, real_mem x, rfl⟩
  rcases hE e x he x1 with ⟨h, -⟩ | ⟨y', -, h2, -⟩ | ⟨y', -, h3, -⟩
  · exact (no_rail_at ey hA hy h).elim
  · exact (N79_1RulBnk.place_off hm y' (h2.1 ▸ hn)).elim
  · refine ⟨_, h3, ?_⟩
    rcases hv with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact (disjoint_left.1 h hcl hn).elim
    · rw [h.2.2 x x2 y ey hc]
      cases e
      · have : ¬ 0 < x := by have h5 : 0 < Side.left.sign * x := he; simp only [Side.sign] at h5; linarith
        rw [ite_eq_right this]; simp only [Side.select, ite_true]; ring
      · have : 0 < x := by have h5 : 0 < Side.right.sign * x := he; simp only [Side.sign] at h5; linarith
        rw [ite_eq_left this]; simp only [Side.select, reduceCtorEq, ite_false]; ring

/-- A connected set lies between two limit points which are not in it. -/
theorem between {S : Set ℝ} (hS : IsPreconnected S) {a b y : ℝ} (ha : a ∈ closure S) (hb : b ∈ closure S) (na : a ∉ S) (nb : b ∉ S) (hab : a ≠ b)
    (hy : y ∈ S) : (a < y ∧ y < b) ∨ (b < y ∧ y < a) := by
  have hO := hS.ordConnected
  have up : ∀ {a b : ℝ}, a ∉ S → b ∈ closure S → a < b → ¬ y < a := fun {a b} na hb h1 h2 => by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 hb _ isOpen_Ioi h1
    exact na (hO.out hy hu' ⟨h2.le, le_of_lt hu⟩)
  have dn : ∀ {a b : ℝ}, b ∉ S → a ∈ closure S → a < b → ¬ b < y := fun {a b} nb ha h1 h2 => by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 ha _ isOpen_Iio h1
    exact nb (hO.out hu' hy ⟨le_of_lt hu, h2.le⟩)
  have n1 : y ≠ a := fun h => na (h ▸ hy)
  have n2 : y ≠ b := fun h => nb (h ▸ hy)
  rcases lt_or_gt_of_ne hab with h | h
  · exact Or.inl ⟨lt_of_le_of_ne (not_lt.1 (up na hb h)) n1.symm, lt_of_le_of_ne (not_lt.1 (dn nb ha h)) n2⟩
  · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 (up nb ha h)) n2.symm, lt_of_le_of_ne (not_lt.1 (dn na hb h)) n1⟩

/-- The heights of the bank side of a pocket: above the driver on the right, below it on the left. -/
theorem side_place (h : Hold I A) {r : Bool} (hP : E3.Pocket I A r D) {y : ℝ} (hy : y ∈ N78_Mua.side D r) :
    if r then y ∈ Ioo I.driver I.force else y ∈ Ioo (I.force - fullTurn) I.driver := by
  have hc := N78_Mua.cleanBank I A
  obtain ⟨a, b, ha, hb, e1, e2, hab⟩ := N78_Mua.ends_heights h hc hP
  obtain ⟨-, hD, -, -, h5, h6, -⟩ := N78_Mua.pocket_iff.1 hP
  have hs := N78_Mua.side_heights h hc hP hy
  have cl : ∀ {u : ℝ}, pt ((u : ℂ) * Complex.I) ∈ closure ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0) → u ∈ closure (N78_Mua.side D r) :=
    fun {u} h7 => by
      have h8 : ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0) ⊆ pt '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' N78_Mua.side D r) := by
        rintro _ ⟨ξ, hξ, rfl⟩
        obtain ⟨y, hy, e⟩ := N78_Mua.bank_point hP hξ
        exact ⟨_, ⟨y, hy, rfl⟩, e.symm⟩
      have h9 := closure_pt.1 (closure_mono h8 h7)
      have h10 := image_closure_subset_closure_image Complex.continuous_im ⟨_, h9, rfl⟩
      rw [image_image] at h10
      simpa using h10
  have off : ∀ {u : ℝ}, pt ((u : ℂ) * Complex.I) ∈ (N78_Mua.lift A r).trace → u ∉ N78_Mua.side D r := fun {u} h7 h8 => by
    have h9 := N78_Mua.side_off hc hP h8
    cases r; exacts [h9.2 h7, h9.1 h7]
  have hE := N78_Mua.end_limits (r := r) hD
  rw [e1, e2] at hE
  rw [e1] at h5
  rw [e2] at h6
  have key := between (N78_Mua.side_conn hP) (cl hE.1) (cl hE.2) (off h5.1) (off h6.1) hab hy
  cases r
  · have k1 := h.lift_false ha h5.1
    have k2 := h.lift_false hb h6.1
    show y ∈ Ioo _ _
    exact ⟨hs.1, by rcases key with k | k <;> linarith [k.1, k.2]⟩
  · have k1 := h.lift_true ha h5.1
    have k2 := h.lift_true hb h6.1
    show y ∈ Ioo _ _
    exact ⟨by rcases key with k | k <;> linarith [k.1, k.2], hs.2⟩

/-- **A pocket on the bank.** -/
theorem pocket_bank (hp : p.good) (hI : I.marked) (hA : HeldPath I A false) {r : Bool} (hP : E3.Pocket I A r D) (hτ : PocketTurn I D τ) :
    ∃ F : Finset ℝ, ∀ x : ℝ, x ≠ 0 → x ∉ F → ∀ y : ℝ, D.chart (realPt x) = pt ((y : ℂ) * Complex.I) →
      (∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.base) → (∀ j : ℤ, pt (deck j ((y : ℂ) * Complex.I)) ∉ A.trace) →
        ∃ L : ℝ, Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 L) ∧ (pocketWord p r).heights p.q x + chi p.q * L - pocketShift p r = I.leftHeight p y := by
  have h := hold_of hI hA
  have hl := (N79_1Rul.lam_pos hp).ne'
  obtain ⟨Y, P⟩ := h.arm
  obtain ⟨s1, s2⟩ := h.sep
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := N78_Mua.pocket_iff.1 hP
  refine ⟨∅, fun x h0 _ y ey harc hy => ⟨_, hτ.2.2 x h0 harc, ?_⟩⟩
  have hn : ∀ r' : Bool, pt ((y : ℂ) * Complex.I) ∉ (N78_Mua.lift A r').trace := fun r' h1 => by
    cases r'
    · have h2 := N78_Mhd.shift_back P.pole h1
      refine hy 1 ?_
      convert h2 using 2; simp only [deck]; push_cast; ring
    · have h1 : pt ((y : ℂ) * Complex.I) ∈ A.trace := h1
      exact hy 0 (by simpa [deck] using h1)
  cases r
  · have hx : x < 0 := by
      by_contra hx
      have := (h8 x (lt_of_le_of_ne (not_lt.1 hx) h0.symm)).2
      rw [show (if false then -x else x) = x from rfl, ey] at this
      exact hn false this
    have hs : y ∈ Ioo (I.force - fullTurn) I.driver := side_place h hP ⟨-x, by linarith, by simpa using ey⟩
    rw [left_key (-1) (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2]), ite_eq_right (by push_cast; linarith [hs.1])]
    simp only [pocketWord, pocketShift, Bool.false_eq_true, ite_false, Word.adjacent, N79_1Rul.one_heights, hx, ite_true, PairParameters.left]
    push_cast; field_simp; ring
  · have hx : 0 < x := by
      by_contra hx
      have := (h8 (-x) (by linarith [lt_of_le_of_ne (not_lt.1 hx) h0])).2
      rw [show (if true then - -x else -x) = x by simp, ey] at this
      exact hn true this
    have hs : y ∈ Ioo I.driver I.force := side_place h hP ⟨x, hx, by simpa using ey⟩
    rw [left_key 0 (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2]), ite_eq_left (by push_cast; linarith [hs.2])]
    simp only [pocketWord, pocketShift, ite_true, Word.adjacent, N79_1Rul.one_heights, not_lt.2 hx.le, ite_false, hx.le, PairParameters.right]
    push_cast; field_simp; ring

end IGBlueprint.Lib.N78_Myg
