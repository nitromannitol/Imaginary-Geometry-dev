import IGBlueprint.Lib.N11_4AwcMrk

/-!
# Node 11.4, `ChartStepC`: the two banks of the slit

`bank_run`: if a side has reached a point of the slit whose way from the tip is in the window, then up to there it lies over this way.
`open_bank`: at a point in the open half plane the side stays on the slit. `exists_bank`: the end `ℓ` of the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_win)
open IGBlueprint.Lib.N11_4Wlk.Rch (shore_wall shore_bar shore_closed ray_off end_win)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord} {k : Key} {U : Set Sph} {f : SphereMap}

theorem run_mem (c : Curve) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : c.run u ∈ c.trace := mem_image_of_mem _ hu

theorem fin_far (hJ : Fit J) (hk : SlitA J k) : k.2.run 1 ∉ Win J := fun h => hk.finish (near_sub _ (by linarith [hJ.pos]) h)

theorem pole_cases (e : End) : pole = e.turn (pt 0) ∨ pole = e.turn pole := by
  cases e
  · right; rfl
  · left; exact N33_1Fin.exchange_zero.symm

/-- **Up to a point of the slit** the side lies over the way from the tip. -/
theorem bank_run (X : Ctx J S (x.key J .redraw) U f) (F : FlanksA J P Z x) (hS : SplitB J Z x) (s : Side) {y t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : ∀ u ∈ Icc 0 t, (x.key J .redraw).2.run u ∈ Win J) (e : Vl f s y = (x.key J .redraw).2.run t) :
    ∀ y' ∈ Icc 0 y, Vl f s y' ∈ (x.key J .redraw).2.run '' Icc 0 t := by
  have hJ := X.ok
  set k := x.key J .redraw with hkd
  intro y' hy'
  by_contra hcon
  have m0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have h0' : 0 < y' := hy'.1.lt_of_ne fun h => hcon ⟨0, m0, by rw [← h, X.vl_zero]; rfl⟩
  have hlt : y' < y := hy'.2.lt_of_ne fun h => hcon ⟨t, ⟨ht.1, le_rfl⟩, by rw [h, e]⟩
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
    have h1 := X.uniq_tip (line_cl (s.sign * y)) (show Vl f s y = _ by rw [e, ← h]; rfl)
    have h2 : s.sign * y = 0 := by exact_mod_cast OnePoint.coe_injective h1
    have h3 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact (h0'.trans hlt).ne' ((mul_eq_zero.1 h2).resolve_left h3)
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => fin_far hJ X.slit (hw 1 ⟨zero_le_one, h.ge⟩)
  set R := k.2.run '' Icc 0 t with hR
  have hRT : R ⊆ k.2.trace := image_mono hsub
  have hRW : R ⊆ Win J := by rintro _ ⟨u, hu, rfl⟩; exact hw u hu
  have heR : J.e.turn (pt 0) ∉ R := fun h => end_slit X.slit (hRT h)
  have hpR : pole ∉ R := fun h => by
    rcases pole_cases J.e with h' | h'
    · exact heR (h' ▸ h)
    · exact goal_out J.e _ (h' ▸ hRW h)
  have hc := N17_2Window.continuous_run k.2
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, t * u ∈ Icc 0 t := fun u hu => ⟨mul_nonneg ht0.le hu.1, mul_le_of_le_one_right ht0.le hu.2⟩
  have hbar : ∀ t', J.e.wallValue (J.p.wall t') ≠ 0 → Disjoint (shoreOf J k t') R := fun t' ht' => disjoint_left.2 fun p h1 h2 => by
    rw [shore_bar ht'] at h1
    exact disjoint_left.1 (X.apart t' ht') ⟨h1, hRW h2⟩ (hRT h2)
  set M₀ : Set Sph := (halfᶜ \ R) ∪ (Win J)ᶜ with hM₀
  have hq1 : J.e.turn pole ∈ halfᶜ \ R := ⟨fun h => pole_off ((turn_mem_half J.e _).1 h), fun h => goal_out J.e _ (hRW h)⟩
  have hM₀c : IsPreconnected M₀ := IsPreconnected.union (J.e.turn pole) hq1 (goal_out J.e _)
    (low_conn (fun p hp => ⟨low_sub hp, fun h => disjoint_left.1 low_off hp (X.slitCl (hRT h))⟩) sdiff_subset)
    (N11_4FrD.far_conn J.e _).isPreconnected
  have hNc : IsPreconnected (gcut J k \ R) := by
    refine isPreconnected_of_forall (J.e.turn pole) fun p hp => ?_
    have hM₀N : M₀ ⊆ gcut J k \ R := union_subset (fun q hq => ⟨low_gcut hq.1, hq.2⟩) fun q hq => ⟨far_gcut hq, fun h => hq (hRW h)⟩
    have hb : ∀ {q : Sph}, q ∈ halfᶜ → q ∉ R → q ∈ M₀ := fun h h' => Or.inl ⟨h, h'⟩
    rcases hp with ⟨((h | h) | ⟨u, hu, rfl⟩) | h, hpR'⟩
    · exact ⟨M₀, hM₀N, Or.inl hq1, hb h hpR', hM₀c⟩
    · exact ⟨M₀, hM₀N, Or.inl hq1, Or.inr h, hM₀c⟩
    · have hut : t < u := not_le.1 fun h => hpR' ⟨u, ⟨hu.1, h⟩, rfl⟩
      refine ⟨M₀ ∪ k.2.run '' Ioc t 1, union_subset hM₀N ?_, Or.inl (Or.inl hq1), Or.inr ⟨u, ⟨hut, hu.2⟩, rfl⟩,
        hM₀c.union (k.2.run 1) (Or.inr (fin_far hJ X.slit)) ⟨1, ⟨ht1, le_rfl⟩, rfl⟩ (isPreconnected_Ioc.image _ hc.continuousOn)⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨ht0.le.trans hv.1.le, hv.2⟩
      refine ⟨slit_gcut (run_mem _ hv1), ?_⟩
      rintro ⟨w, hw', e'⟩
      have := X.slit.simple (hsub hw') hv1 e'
      linarith [hv.1, hw'.2]
    · obtain ⟨t', h'⟩ := mem_iUnion.1 h
      by_cases h0 : J.e.wallValue (J.p.wall t') = 0
      · rw [shore_wall h0] at h'
        exact ⟨M₀, hM₀N, Or.inl hq1, hb (ray_off t' h') hpR', hM₀c⟩
      · obtain ⟨g, s', τ, A⟩ := exists_arm hS h0
        obtain ⟨v, hv, hvw⟩ := arm_far hJ F h0 A
        refine ⟨M₀ ∪ shoreOf J k t', union_subset hM₀N fun q hq => ⟨shore_gcut hq, disjoint_left.1 (hbar t' h0) hq⟩, Or.inl (Or.inl hq1), Or.inr h',
          hM₀c.union (g v) (Or.inr hvw) (A.sub hv) ?_⟩
        rw [← A.im]; exact isPreconnected_Icc.image _ A.cont
  refine X.cross_tip s h0' hlt (γ := fun u => k.2.run (t * u)) (hc.comp (by fun_prop)).continuousOn
    (fun a ha b hb e => mul_left_cancel₀ ht0.ne' (X.slit.simple (hsub (hm a ha)) (hsub (hm b hb)) e)) (by simp; rfl) (by rw [mul_one]; exact e.symm)
    (fun u hu h => hpR (h ▸ mem_image_of_mem _ (hm u hu))) (fun u hu h => dom_sub X.dom h (slit_gcut (run_mem _ (hsub (hm u hu))))) hNc
    (disjoint_left.2 fun p hp hU => dom_sub X.dom hU hp.1) (fun u hu h => h.2 (mem_image_of_mem _ (hm u hu)))
    ⟨X.im_cut (line_cl _) (line_off _), hcon⟩ ⟨low_gcut (turn_ne _), heR⟩

/-- In the open half plane and in the window the cut near a point of the slit is the slit. -/
theorem slit_nhds (X : Ctx J S k U f) {p : Sph} (hp : p ∈ k.2.trace) (hh : p ∈ half) (hw : p ∈ Win J) :
    ∀ᶠ q in 𝓝 p, q ∈ gcut J k → q ∈ k.2.trace := by
  have hoff : ∀ t, p ∉ shoreOf J k t := fun t h => by
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · rw [shore_wall ht] at h
      exact ray_off t h hh
    · rw [shore_bar ht] at h
      exact disjoint_left.1 (X.apart t ht) ⟨h, hw⟩ hp
  filter_upwards [N17_2Far.isOpen_half.mem_nhds hh, (isOpen_near J.e _).mem_nhds hw, (shore_closed J k .left).isOpen_compl.mem_nhds (hoff .left),
    (shore_closed J k .right).isOpen_compl.mem_nhds (hoff .right)] with q h1 h2 h3 h4 h
  rcases h with ((h | h) | h) | h
  · exact absurd h1 h
  · exact absurd h2 h
  · exact h
  · obtain ⟨t, h⟩ := mem_iUnion.1 h
    cases t
    · exact absurd h h3
    · exact absurd h h4

/-- The point `y` of the side `s` is on a bank: over a point of the slit whose way from the tip is in the window. -/
def OnBank (J : Junction) (k : Key) (f : SphereMap) (s : Side) (y : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc 0 t, k.2.run u ∈ Win J) ∧ Vl f s y = k.2.run t

theorem open_bank (X : Ctx J S k U f) (s : Side) {y : ℝ} (h : OnBank J k f s y) (hh : Vl f s y ∈ half) : ∀ᶠ y' in 𝓝 y, OnBank J k f s y' := by
  obtain ⟨t, ht, hw, e⟩ := h
  have hc := N17_2Window.continuous_run k.2
  have htw : k.2.run t ∈ Win J := hw t ⟨ht.1, le_rfl⟩
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => fin_far X.ok X.slit (h ▸ htw)
  obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually ((isOpen_near J.e _).mem_nhds htw))
  set t₁ := min (t + ε / 2) 1 with ht₁
  have h1 : t < t₁ := lt_min (by linarith) ht1
  have hoff : Vl f s y ∉ k.2.run '' Icc t₁ 1 := by
    rintro ⟨u, hu, e'⟩
    have := X.slit.simple ⟨ht.1.trans (h1.le.trans hu.1), hu.2⟩ ht (e'.trans e)
    linarith [hu.1]
  have hclosed : IsClosed (k.2.run '' Icc t₁ 1) := (isCompact_Icc.image hc).isClosed
  filter_upwards [(X.vl_cont s).continuousAt.eventually (slit_nhds X (e ▸ run_mem _ ht) hh (e ▸ htw)),
    (X.vl_cont s).continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hoff)] with y' h2 h3
  obtain ⟨u, hu, e'⟩ := h2 (X.im_cut (line_cl _) (line_off _))
  have hut : u < t₁ := not_le.1 fun h => h3 ⟨u, ⟨h, hu.2⟩, e'⟩
  refine ⟨u, hu, fun v hv => ?_, e'.symm⟩
  rcases le_total v t with h | h
  · exact hw v ⟨hv.1, h⟩
  · refine hεw v ?_
    have : t₁ ≤ t + ε / 2 := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hv.2]

theorem start_win (hJ : Fit J) (hH : HullS J Z S) (D : DomB J S k U) : k.2.start ∈ Win J := by
  obtain ⟨C, hC, -, h, -⟩ := D.join
  exact near_win6 hJ (hH.near (hC h))

/-- A point of the slit on the line is in `Z`. -/
theorem slit_line (hP : SeatA J P Z) (hk : SlitA J k) {p : Sph} (hp : p ∈ k.2.trace) (hc : p ∈ closure half) (hh : p ∉ half) : p ∈ Z := by
  obtain ⟨c, hcK, hcv, -, hsub⟩ := hk.fam
  obtain ⟨ρ, hρ, h⟩ := hP.touch
  exact h c hcK hcv p (hsub hp) hc hh ⟨by show sdist p p < ρ; rw [Lib.sdist_self]; exact hρ, hc⟩

/-- **The end of the bank.** -/
theorem exists_bank (X : Ctx J S (x.key J .redraw) U f) (hP : SeatA J P Z) (F : FlanksA J P Z x) (hS : SplitB J Z x) (hH : HullS J Z S)
    (s : Side) {b : ℝ} (hb : ∀ y > b, Vl f s y ∉ Kt J (x.key J .redraw)) :
    ∃ ℓ, 0 < ℓ ∧ ℓ ≤ b ∧ (∀ y ∈ Ico 0 ℓ, ∃ t ∈ Ico (0 : ℝ) 1, Vl f s y = (x.key J .redraw).2.run t ∧
      (∀ u ∈ Icc 0 t, (x.key J .redraw).2.run u ∈ Win J) ∧ ∀ y' ∈ Icc 0 y, Vl f s y' ∈ (x.key J .redraw).2.run '' Icc 0 t) ∧
      ∀ y ≥ ℓ, Vl f s y ∈ (x.key J .redraw).2.trace → Vl f s y ∈ offB J Z := by
  have hJ := X.ok
  set k := x.key J .redraw with hkd
  set A : Set ℝ := {y | 0 ≤ y ∧ OnBank J k f s y} with hA
  have h0 : OnBank J k f s 0 := ⟨0, ⟨le_rfl, zero_le_one⟩, fun u hu => by
    rw [le_antisymm hu.2 hu.1]; exact start_win hJ hH X.dom, X.vl_zero s⟩
  have hAb : ∀ y ∈ A, y ≤ b := fun y ⟨_, t, ht, _, e⟩ => not_lt.1 fun h => hb y h (Or.inl (e ▸ run_mem _ ht))
  have hbdd : BddAbove A := ⟨b, hAb⟩
  have hAn : A.Nonempty := ⟨0, le_rfl, h0⟩
  have hgrow : ∀ y ∈ A, Vl f s y ∈ half → y < sSup A := fun y hy hh => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (open_bank X s hy.2 hh)
    refine lt_of_lt_of_le (show y < y + ε / 2 by linarith) (le_csSup hbdd ⟨by linarith [hy.1], h _ ?_⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hpos : 0 < sSup A := hgrow 0 ⟨le_rfl, h0⟩ (by rw [X.vl_zero]; exact start_half hJ X.slit)
  refine ⟨sSup A, hpos, csSup_le hAn hAb, fun y hy => ?_, fun y hy hyT => ?_⟩
  · obtain ⟨y₂, ⟨h1, t₂, ht₂, hw₂, e₂⟩, h2⟩ := exists_lt_of_lt_csSup hAn hy.2
    obtain ⟨t, ht, e⟩ := bank_run X F hS s ht₂ hw₂ e₂ y ⟨hy.1, h2.le⟩
    have hw : ∀ u ∈ Icc 0 t, k.2.run u ∈ Win J := fun u hu => hw₂ u ⟨hu.1, hu.2.trans ht.2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₂.2⟩
    exact ⟨t, ⟨ht.1, ht'.2.lt_of_ne fun h => fin_far hJ X.slit (h ▸ hw t ⟨ht.1, le_rfl⟩)⟩, e.symm, hw, bank_run X F hS s ht' hw e.symm⟩
  · obtain ⟨u, hu, e⟩ := hyT
    by_cases hw : ∀ v ∈ Icc 0 u, k.2.run v ∈ Win J
    · have hyA : y ∈ A := ⟨hpos.le.trans hy, u, hu, hw, e.symm⟩
      have hyh : Vl f s y ∉ half := fun h => not_lt.2 hy (hgrow y hyA h)
      exact Or.inl (slit_line hP X.slit (e ▸ run_mem _ hu) (X.im_cl (line_cl _)) hyh)
    · push Not at hw
      obtain ⟨v, hv, hvw⟩ := hw
      exact Or.inr (e ▸ X.slit.late v ⟨hv.1, hv.2.trans hu.2⟩ u hu hv.2 hvw)

end Lib.N11_4Awc
end IGBlueprint
