import IGBlueprint.Lib.N78_MxsArc
import IGBlueprint.Lib.N78_MuaPkd
import IGBlueprint.Lib.N78_MueTrn

/-!
# Node 78.1, `side_lower`: only the lower lift carries an arc of the positive side

`HeldRoot.lean` (commit 8e0a8bb3) l. 73 of the other group. The positive side of a chamber runs along the lower lift of the held path, along the bank below the
beginning of the moving path, or along the outer edge (`N79_1RulWal.wall_of_tame`). The second piece is the upper lift and a segment of the bank above that
beginning. It has no arc with the lower lift (the moving path is between them), none with the bank below, and one point on the outer edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mxs

open IGBlueprint IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1Rul (RailAt BaseAt EdgeAt baseRange rail)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A B : Curve} {D : Chamber}

/-- The second piece beside a held second line: a segment of the bank from the driver up to at most the force point, and the line itself. -/
theorem piece_false (hI : I.marked) (o : I.ordered (B, A)) {z : ℂ} (h : pt z ∈ (I.pieces A false).2.trace) :
    (∃ y ∈ Icc I.driver I.force, z = (y : ℂ) * Complex.I) ∨ pt z ∈ A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, P⟩ := N78_Mhd.arms_of hm o
  have hs := N78_Mhd.separated_of hI o
  have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact ⟨q1, q2, q3, q4, q5, P.pole⟩
  have n2 := IGBlueprint.Piece.near_left hs hH
  have fin : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hv : I.nearestBase A .left ∈ Icc I.driver I.force := by
    have h0 : I.force ∈ {y ∈ Icc I.driver I.force | pt (y*Complex.I) ∈ A.trace} :=
      ⟨⟨by linarith [hs.1], le_rfl⟩, by rw [← P.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    have e : I.nearestBase A .left = sInf {y ∈ Icc I.driver I.force | pt (y*Complex.I) ∈ A.trace} := by
      unfold AnnularCut.nearestBase; simp
    rw [e]
    exact ⟨le_csInf ⟨_, h0⟩ fun y hy => hy.1.1, csInf_le ⟨I.driver, fun y hy => hy.1.1⟩ h0⟩
  have h : pt z ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
       (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h
  rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h
  rcases h with h | h
  · obtain ⟨t, ht, e⟩ := line_trace _ _ |>.1 h
    rw [uIcc_of_ge hv.1] at ht
    exact Or.inl ⟨t, ⟨ht.1, ht.2.trans hv.2⟩, pt_emb.injective e⟩
  · exact Or.inr (IGBlueprint.Piece.between_sub n2 fin h)

/-- The second piece beside a held first line: the bank from the force point to the driver one turn higher, and the shifted line. -/
theorem piece_true (hI : I.marked) (o : I.ordered (A, B)) {z : ℂ} (h : pt z ∈ (I.pieces A true).2.trace) :
    (∃ y ∈ Icc I.force (I.driver + fullTurn), z = (y : ℂ) * Complex.I) ∨ z ∈ range (deck 1 ∘ ext A) := by
  obtain ⟨P, -⟩ := N78_Mhd.arms_of hI.2.2.2.1 o
  have hs := N78_Mhd.separated_of hI o
  rcases ((N78_Mhs.walls_true o P (pt z)).2).1 h with h | h
  · obtain ⟨t, ht, e⟩ := line_trace _ _ |>.1 h
    rw [uIcc_of_ge (by linarith [hs.2])] at ht
    exact Or.inl ⟨t, ht, pt_emb.injective e⟩
  · right
    rw [← P.range_shift 1]
    exact (P.shift 1).range_iff.2 (Or.inr (Or.inl h))

/-- **An arc of the wall near `x` which is not at infinity**: the coordinate along a small interval. -/
theorem wall_arc (hD : D.marked) {x : ℝ} {Q : ℂ → Prop} (h : ∀ᶠ ξ in 𝓝 x, ∃ z : ℂ, D.chart (realPt ξ) = pt z ∧ Q z) :
    ∃ (γ : ℝ → ℂ) (a b : ℝ), a < b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ ∀ ξ ∈ Icc a b, Q (γ ξ) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  have h1 : ∀ ξ ∈ Icc x (x + ε / 2), D.chart (realPt ξ) = pt (value (D.chart (realPt ξ))) ∧ Q (value (D.chart (realPt ξ))) := fun ξ hξ => by
    obtain ⟨z, h1, h2⟩ := hb (show dist ξ x < ε by rw [Real.dist_eq, abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2])
    rw [h1]; exact ⟨rfl, h2⟩
  refine ⟨fun ξ => value (D.chart (realPt ξ)), x, x + ε / 2, by linarith, fun ξ hξ => ?_, fun ξ hξ η hη e => ?_, fun ξ hξ => (h1 ξ hξ).2⟩
  · refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (N79_1Rul.wall_cont hD).continuousWithinAt
    rw [(h1 ξ hξ).1]; exact N74_1Full.continuousAt_value' _
  · have e1 : D.chart (realPt ξ) = D.chart (realPt η) := by rw [(h1 ξ hξ).1, (h1 η hη).1]; exact congrArg pt e
    have e2 := N79_1Rul.chart_inj hD (N9_8.realPt_mem_closure_half ξ) (N9_8.realPt_mem_closure_half η) e1
    exact_mod_cast pt_emb.injective e2

/-- An arc in two closed sets has a smaller one in one of them. -/
theorem split_arc {γ : ℝ → ℂ} {a b : ℝ} (h : a < b) (hc : ContinuousOn γ (Icc a b)) {F G : Set ℂ} (hF : IsClosed F)
    (hFG : ∀ ξ ∈ Icc a b, γ ξ ∈ F ∨ γ ξ ∈ G) : ∃ c d, c < d ∧ Icc c d ⊆ Icc a b ∧ ((∀ ξ ∈ Icc c d, γ ξ ∈ F) ∨ ∀ ξ ∈ Icc c d, γ ξ ∈ G) := by
  have h1 : IsClosed (Icc a b ∩ γ ⁻¹' F) := hc.preimage_isClosed_of_isClosed isClosed_Icc hF
  obtain ⟨c, d, hcd, hs, h2⟩ := half_in (F := Icc a b ∩ γ ⁻¹' F) (G := γ ⁻¹' G) h1 h fun ξ hξ => (hFG ξ hξ).imp (fun h => ⟨hξ, h⟩) id
  exact ⟨c, d, hcd, hs, h2.imp (fun h ξ hξ => (h hξ).2) fun h ξ hξ => h hξ⟩

theorem ext_deck_zero (B : Curve) : deck 0 ∘ ext B = ext B := by funext t; simp [deck]

/-- A wall along the lower lift. -/
theorem rail_out (hI : I.marked) {second : Bool} (o : I.ordered (if second then (A, B) else (B, A))) (hD : D.marked) {x : ℝ}
    (h1 : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).2.trace) (h2 : RailAt I A second D .right x) : False := by
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
    have hH := N78_Mua.hold_of hI ⟨B, o⟩
    obtain ⟨γ, a, b, hab, hc, hi, hQ⟩ := wall_arc hD (Q := fun z => pt z ∈ (I.pieces A false).2.trace ∧ ∃ s ∈ Ioo (0 : ℝ) 1, z = deck (-1) (ext A s)) (by
      filter_upwards [h1, h2] with ξ h1 h2
      obtain ⟨-, s, hs, e⟩ := h2
      exact ⟨_, e, e ▸ h1, s, hs, rfl⟩)
    refine no_arc hI o (Or.inl rfl) hab hc hi (fun ξ hξ => ?_) fun ξ hξ => ?_
    all_goals
      obtain ⟨p1, s, hs, e⟩ := hQ ξ hξ
      have hA : pt (γ ξ) ∈ A.trace := by
        rcases piece_false hI o p1 with ⟨y, hy, e1⟩ | h
        · exfalso
          have hr : pt (((y + fullTurn : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
            have e2 : ext A s = ((y + fullTurn : ℝ) : ℂ) * Complex.I := by
              have e3 := e.symm.trans e1
              simp only [deck] at e3
              push_cast at e3 ⊢
              linear_combination e3
            rw [← e2, Arm.ext_mid ⟨hs.1.le, hs.2.le⟩, ← R.two.run_pt ⟨hs.1.le, hs.2.le⟩]
            exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
          exact (hH.high hr).2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · exact h
    · exact R.two.range_iff.2 (Or.inr (Or.inl hA))
    · rw [ext_deck_zero]
      have p := N29_2.properLine_deck R.two.proper (-1)
      refine squeeze p R.one.proper R.two.proper ?_ R.low ⟨s, e.symm⟩ (R.two.range_iff.2 (Or.inr (Or.inl hA)))
      have := Below.deck R.two.proper (N29_2.properLine_deck R.one.proper 1) R.high (-1)
      rwa [deck_comp, show (-1 : ℤ) + 1 = 0 by norm_num, ext_deck_zero] at this
  · have o : I.ordered (A, B) := o
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
    obtain ⟨γ, a, b, hab, hc, hi, hQ⟩ := wall_arc hD (Q := fun z => pt z ∈ (I.pieces A true).2.trace ∧ ∃ s ∈ Ioo (0 : ℝ) 1, z = ext A s) (by
      filter_upwards [h1, h2] with ξ h1 h2
      obtain ⟨-, s, hs, e⟩ := h2
      have e' : rail I A true .right s = ext A s := rfl
      rw [e'] at e
      exact ⟨_, e, e ▸ h1, s, hs, rfl⟩)
    have hA : ∀ ξ ∈ Icc a b, γ ξ ∈ range (ext A) := fun ξ hξ => by obtain ⟨-, s, -, e⟩ := hQ ξ hξ; exact ⟨s, e.symm⟩
    refine no_arc hI o (Or.inl rfl) hab hc hi (fun ξ hξ => ?_) fun ξ hξ => by rw [ext_deck_zero]; exact hA ξ hξ
    obtain ⟨p1, s, hs, e⟩ := hQ ξ hξ
    rcases piece_true hI o p1 with ⟨y, hy, e1⟩ | h
    · have : pt ((y : ℂ) * Complex.I) ∈ A.trace := by
        rw [← e1, e, Arm.ext_mid ⟨hs.1.le, hs.2.le⟩, ← R.one.run_pt ⟨hs.1.le, hs.2.le⟩]; exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
      rw [e1]
      exact R.two.range_iff.2 (Or.inr (Or.inl (N78_Mhs.pocket_hit hI o hy this)))
    · exact squeeze R.one.proper R.two.proper (N29_2.properLine_deck R.one.proper 1) R.low R.high (hA ξ hξ) h

/-- A wall along the bank below the beginning of the moving path. -/
theorem base_out (hI : I.marked) {second : Bool} (o : I.ordered (if second then (A, B) else (B, A))) (hD : D.marked) {x y : ℝ}
    (h1 : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).2.trace) (hy : y ∈ baseRange I second .right) (h2 : BaseAt I D x y) : False := by
  cases second
  · have o : I.ordered (B, A) := o
    have hH := N78_Mua.hold_of hI ⟨B, o⟩
    have hy : y ∈ Ioo (I.force - fullTurn) I.driver := hy
    have h3 := h1.self_of_nhds
    rw [h2.1] at h3
    rcases piece_false hI o h3 with ⟨t, ht, e⟩ | h
    · have := congrArg Complex.im e
      simp at this; linarith [ht.1, hy.2]
    · exact (hH.high h).1 ⟨hy.1.le, hy.2.le⟩
  · have o : I.ordered (A, B) := o
    have hy : y ∈ Ioo I.driver I.force := hy
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
    obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat (second := true) hI o
    obtain ⟨P, -⟩ := N78_Mhd.arms_of hI.2.2.2.1 o
    have hc := (N79_1Rul.wall_cont hD).continuousAt (x := x)
    have hv : ContinuousAt (fun ξ : ℝ => (value (D.chart (realPt ξ))).im) x := by
      refine Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (g := value) ?_ hc)
      rw [h2.1]; exact N74_1Full.continuousAt_value' _
    have h0 : (value (D.chart (realPt x))).im = y := by rw [h2.1]; simp [value, pt]
    have hv' : Tendsto (fun ξ : ℝ => (value (D.chart (realPt ξ))).im) (𝓝 x) (𝓝 y) := by
      have := hv.tendsto; rwa [h0] at this
    have h4 : ∀ᶠ ξ in 𝓝 x, (value (D.chart (realPt ξ))).im ∈ Ioo I.driver I.force := hv'.eventually (Ioo_mem_nhds hy.1 hy.2)
    obtain ⟨γ, a, b, hab, hc, hi, hQ⟩ := wall_arc hD (Q := fun z => pt z ∈ (I.pieces A true).2.trace ∧ ∃ t ∈ Ioo I.driver I.force, z = (t : ℂ) * Complex.I) (by
      filter_upwards [h1, h2.2, h4] with ξ h1 h3 h4
      obtain ⟨z, hz, e⟩ := h3
      rw [← e] at h1 h4
      exact ⟨z, e.symm, h1, z.im, h4, Complex.ext (by simpa using hz) (by simp)⟩)
    refine no_arc hI o (Or.inr rfl) hab hc hi (fun ξ hξ => ?_) fun ξ hξ => ?_
    · obtain ⟨p1, t, ht, e⟩ := hQ ξ hξ
      refine R.two.range_iff.2 (Or.inr (Or.inl (N78_Mhs.hit_contact S ⟨?_, p1⟩)))
      refine (N78_Mhs.walls_true o P _).1.2 (Or.inl ?_)
      rw [e]
      exact N78_Mhs.mem_line.2 (by rw [uIcc_of_le (hy.1.trans hy.2).le]; exact ⟨ht.1.le, ht.2.le⟩)
    · obtain ⟨p1, t, ht, e⟩ := hQ ξ hξ
      rcases piece_true hI o p1 with ⟨u, hu, e1⟩ | h
      · have := congrArg Complex.im (e.symm.trans e1)
        simp at this; linarith [ht.2, hu.1]
      · exact h

/-- A wall along the outer edge. -/
theorem edge_out (hI : I.marked) {second : Bool} (hA : HeldPath I A second) (hD : D.marked) {x y : ℝ}
    (h1 : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).2.trace) (h2 : EdgeAt I D x y) : False := by
  obtain ⟨Y, hY⟩ := N78_Mua.edge_one hI hA (Or.inr rfl)
  obtain ⟨γ, a, b, hab, -, hi, hQ⟩ := wall_arc hD (Q := fun z => z.re = I.modulus ∧ z.im = Y) (by
    filter_upwards [h1, h2.2] with ξ h1 h3
    obtain ⟨z, hz, e⟩ := h3
    rw [← e] at h1
    exact ⟨z, e.symm, hz, hY z h1 hz⟩)
  have l1 := hQ a (left_mem_Icc.2 hab.le)
  have l2 := hQ b (right_mem_Icc.2 hab.le)
  exact hab.ne (hi (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) (Complex.ext (l1.1.trans l2.1.symm) (l1.2.trans l2.2.symm)))

/-- **`side_lower`** for every held path. -/
theorem sideLowerStep : N78_Mua.SideLowerStep := by
  intro I hI A second hA D hD E hE x hx harc
  rcases hE with h | rfl
  · exact h
  exfalso
  have hA' := hA
  obtain ⟨B, o⟩ := hA
  obtain ⟨a, ha⟩ := N79_1Rul.exists_arg hD
  obtain ⟨k, T, -, -, -, -, -, -, F, hF⟩ := N78_Mue.exists_turn hI hA' hD ha
  have h3 : ∀ᶠ ξ in 𝓝 x, 0 < ξ ∧ ∀ᶠ η in 𝓝 ξ, D.chart (realPt η) ∈ (I.pieces A second).2.trace := (lt_mem_nhds hx).and harc.eventually_nhds
  have h4 : ∃ᶠ ξ in 𝓝 x, ξ ∉ F := mem_closure_iff_frequently.1 (F.finite_toSet.countable.dense_compl ℝ x)
  obtain ⟨ξ, ⟨h5, h6⟩, h7⟩ := (h3.and_frequently h4).exists
  rcases hF .right ξ (by simpa [Side.ray, Side.sign] using h5) h7 with ⟨h, -⟩ | ⟨y, hy, h, -⟩ | ⟨y, h, -⟩
  · exact rail_out hI o hD.2.1 h6 h
  · exact base_out hI o hD.2.1 h6 hy h
  · exact edge_out hI hA' hD.2.1 h6 h

end IGBlueprint.Lib.N78_Mxs
