import IGBlueprint.Lib.N34_3_Separated
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N34_3_GapPockets
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N29_7LensData

/-! Node 34.3: the three wall lines of the right side of an ordinary contour. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

theorem isClosed_range_line {f : ℝ → ℂ} (hf : N29_1.ProperLine f) : IsClosed (range f) := by
  have h := hf.sides'
  have e : range f = (upSet f ∪ downSet f)ᶜ := by rw [h.2.2.2.1, compl_compl]
  rw [e]
  exact (h.1.union h.2.1).isClosed_compl

theorem dense_compl_line {f : ℝ → ℂ} (hf : N29_1.ProperLine f) : Dense (range f)ᶜ := by
  have h := hf.sides'
  rw [← interior_eq_empty_iff_dense_compl]
  refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
  have h1 : w ∈ closure (upSet f) := (h.2.2.2.2.2.2.2.2 (interior_subset hw)).1
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 h1 _ isOpen_interior hw
  have h2 : v ∈ (range f)ᶜ := by
    rw [← h.2.2.2.1]
    exact Or.inl hv2
  exact h2 (interior_subset hv1)

/-- A point of the plane off every deck translate of two proper lines. -/
theorem exists_off_turns {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) (hg : N29_1.ProperLine g) :
    ∃ w : ℂ, ∀ k : ℤ, w ∉ range (turnLine f k) ∧ w ∉ range (turnLine g k) := by
  have hd : Dense (⋂ k : ℤ, (range (turnLine f k))ᶜ ∩ (range (turnLine g k))ᶜ) := by
    refine dense_iInter_of_isOpen (fun k => ?_) fun k => ?_
    · exact (isClosed_range_line (properLine_turn hf k)).isOpen_compl.inter
        (isClosed_range_line (properLine_turn hg k)).isOpen_compl
    · exact (dense_compl_line (properLine_turn hf k)).inter_of_isOpen_left
        (dense_compl_line (properLine_turn hg k))
        (isClosed_range_line (properLine_turn hf k)).isOpen_compl
  obtain ⟨w, hw⟩ := hd.nonempty
  exact ⟨w, fun k => mem_iInter.1 hw k⟩

/-- The wall lines: `a0 = A 0`, `a1 = A 1`, `b` the next deck copy of `B 0`. -/
theorem room_data (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P,
      let p := Seed.flow k 0 0
      let a0 := sheets p (π/2) (wallData L R x).1 0
      let a1 := sheets p (π/2) (wallData L R x).1 1
      let B := sheets p (-π/2) (wallData L R x).2 0
      let b := deckBy 1 B
      StripData a0 b a1 ∧
      a0.arg = logSecants univ a0.pos ∧ b.arg = logSecants univ b.pos ∧
      a1.arg = logSecants univ a1.pos ∧ B.I = univ ∧ a0.I = univ ∧
      (∃ l : Lens, l.incident a0 a1) ∧
      Disjoint (range b.pos) (range a0.pos) ∧ Disjoint (range b.pos) (range a1.pos) ∧
      Disjoint (range B.pos) (range a0.pos) ∧ ProperLine B ∧ ProperLine a0 ∧
      IsConnected (a0.gapRegion a1) ∧ IsConnected (b.gapRegion a1) ∧
      IsConnected (B.gapRegion a0) ∧ InjOn Complex.exp (closure (B.gapRegion a0)) := by
  haveI := hp
  obtain ⟨hflow, hchi, -, -, -, -, -⟩ := Parameters k hk hu
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hq : (Seed.flow k 0 0).q < 4 := by
    show k < 4
    linarith
  obtain ⟨H, γ, hconic, hid⟩ := Center k P z h L R h28_3 hk hu hp hl hr
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hpr : (Seed.flow k 0 0).r = fullTurn * chi k := by
    have := (h28_3 k 0 0 hflow (by linarith)).2.1
    rwa [add_zero] at this
  have hd : θ 1 - θ 0 ∈ Ioo 0 ((Seed.flow k 0 0).r/(Seed.flow k 0 0).σ) := by
    have hσ : (Seed.flow k 0 0).σ = chi k := rfl
    rw [hθ0, hθ1, hpr, hσ, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    unfold fullTurn
    exact ⟨by linarith, by linarith⟩
  have h5 := h29_5 (Seed.flow k 0 0) P θ H γ hgood hq hconic hd
  filter_upwards [Separated_nested k P z h L R h28_3 h29_5 h29_7 h29_8 hk hu hp hl hr, h5, hid]
    with x hx h5x hix
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, hNa, hNb, hAt, hBt, hm⟩ := hx
  set p := Seed.flow k 0 0 with hpd
  intro p' a0 a1 B b
  have hp' : p' = p := rfl
  set γ1 := (L x).ground with hγ1
  set δ := (L x).companion (R x) with hδ
  set α : ℝ → ℂ := Ray.logPath ⊤ γ1 with hα
  set β0 : ℝ → ℂ := Ray.logPath ⊤ δ with hβ0
  set α1 := turnLine α 1 with hα1
  set β := turnLine β0 1 with hβ
  have hdeck0 : ∀ w : ℂ, deck 0 w = w := fun w => by simp [deck]
  have hdeck1 : ∀ w : ℂ, deck 1 w = w + ((1:ℤ):ℂ) * (fullTurn * Complex.I) := fun w => by
    unfold deck
    push_cast
    ring
  have ea0 : a0.pos = α := funext fun t => hdeck0 _
  have ea1 : a1.pos = α1 := funext fun t => hdeck1 _
  have eB : B.pos = β0 := funext fun t => hdeck0 _
  have eb : b.pos = β := funext fun t => by
    show deck 1 (B.pos t) = _
    rw [eB]
    exact hdeck1 _
  have hNr : ∀ {y : Ray}, NiceRay y → N29_1.ProperLine (Ray.logPath ⊤ y) := fun hy =>
    ⟨hy.1, fun s t e => hy.2.2.2.1 (by show Complex.exp _ = Complex.exp _; rw [e]),
      hy.2.1, hy.2.2.1⟩
  have hαl : N29_1.ProperLine α := hNr hNa
  have hβ0l : N29_1.ProperLine β0 := hNr hNb
  have hα1l : N29_1.ProperLine α1 := properLine_turn hαl 1
  have hβl : N29_1.ProperLine β := properLine_turn hβ0l 1
  have hmem : ∀ t, β t ∈ upSet α ∩ downSet α1 := by
    intro t
    have h1 := hm t
    rw [N27_1.TurnShift.logPath_addIndex, hdeck1] at h1
    have h2 : (sheets p (π/2) γ1 0).gapRegion (sheets p (π/2) γ1 1) = upSet α ∩ downSet α1 := by
      change upSet a0.pos ∩ downSet a1.pos = _
      rw [ea0, ea1]
    rw [← h2]
    exact h1
  have hup : range β ⊆ upSet α := by
    rintro _ ⟨t, rfl⟩
    exact (hmem t).1
  have hdn : range β ⊆ downSet α1 := by
    rintro _ ⟨t, rfl⟩
    exact (hmem t).2
  have o1 := lines_order hαl hβl hup
  have o2 := lines_order' hα1l hβl hdn
  have hup' : range α ⊆ upSet β0 := by
    rintro _ ⟨t, rfl⟩
    have h1 : α1 t ∈ upSet β := o2.2.2 (mem_range_self t)
    exact (upSet_turn hβ0l 1 (α t)).1 h1
  have hdn' : range α ⊆ downSet β := o1.2.2
  have o3 := lines_order hβ0l hαl hup'
  have hexpT : ∀ (w : ℂ) (n : ℤ), Complex.exp (w + (n:ℂ) * (fullTurn * Complex.I))
      = Complex.exp w := exp_turn
  -- the two branches and the two pockets
  have hBt' : (planeBranch z (R x)).trace = insert (pt z) (insert pole
      (range fun t => pt (Complex.exp (β t) + z))) := by
    have e : (fun t => pt (Complex.exp (β t) + z)) = fun t => pt (Complex.exp (β0 t) + z) := by
      funext t
      rw [show β t = β0 t + ((1:ℤ):ℂ) * (fullTurn * Complex.I) from rfl, hexpT]
    rw [e]
    exact hBt
  obtain ⟨w₀, hw₀⟩ := exists_off_turns hαl hβ0l
  have hoff : ∀ {f : ℝ → ℂ}, (∀ n : ℤ, w₀ ∉ range (turnLine f n)) → ∀ t,
      pt (Complex.exp (f t) + z) ≠ pt (Complex.exp w₀ + z) := by
    intro f hf t e
    have h1 : Complex.exp w₀ = Complex.exp (f t) :=
      (add_right_cancel (OnePoint.coe_injective e)).symm
    obtain ⟨n, hn⟩ := exp_eq_turn h1
    refine hf n ⟨t, ?_⟩
    show f t + (n:ℂ) * (fullTurn * Complex.I) = w₀
    rw [hn]
  have hnot : ∀ {f : ℝ → ℂ}, (∀ n : ℤ, w₀ ∉ range (turnLine f n)) →
      pt (Complex.exp w₀ + z) ∉ insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (f t) + z))) := by
    rintro f hf (e | e | ⟨t, e⟩)
    · have e' := OnePoint.coe_injective e
      exact Complex.exp_ne_zero w₀ (by simpa using e')
    · exact OnePoint.coe_ne_infty _ e
    · exact hoff hf t e
  have hw' : pt (Complex.exp w₀ + z) ∉
      (planeBranch z (L x)).trace ∪ (planeBranch z (R x)).trace := by
    rw [hAt, hBt]
    rintro (e | e)
    · exact hnot (fun n => (hw₀ n).1) e
    · exact hnot (fun n => (hw₀ n).2) e
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdis, hun⟩ := two_pockets (planeBranch z (L x))
    (planeBranch z (R x)) (pt z) m1 m2 m4 m5 m6 m7 (OnePoint.coe_ne_infty z) m3 _ hw'
  obtain ⟨-, hc1, hc2, -⟩ := gap_pockets hαl hβl hup hdn z _ _ hAt hBt' hUo hVo hUc hVc hdis hun
  have hup'' : range α ⊆ downSet (turnLine β0 1) := hdn'
  obtain ⟨-, hc3, -, -⟩ := gap_pockets hβ0l hαl hup' hup'' z _ _ hBt hAt hUo hVo hUc hVc hdis
    (by rw [hun, union_comm])
  -- the full gap of the first line
  have hsidesβ := hβl.sides'
  have hfull : IsConnected (upSet α ∩ downSet α1) := by
    have e : upSet α ∩ downSet α1 =
        ((upSet α ∩ downSet β) ∪ range β) ∪ ((upSet β ∩ downSet α1) ∪ range β) := by
      apply Subset.antisymm
      · intro w hw
        by_cases h1 : w ∈ range β
        · exact Or.inl (Or.inr h1)
        have h2 : w ∈ upSet β ∪ downSet β := by
          rw [hsidesβ.2.2.2.1]
          exact h1
        rcases h2 with h2 | h2
        · exact Or.inr (Or.inl ⟨h2, hw.2⟩)
        · exact Or.inl (Or.inl ⟨hw.1, h2⟩)
      · rintro w ((hw | hw) | (hw | hw))
        · exact ⟨hw.1, o2.1 hw.2⟩
        · exact ⟨hup hw, hdn hw⟩
        · exact ⟨o1.1 hw.1, hw.2⟩
        · exact ⟨hup hw, hdn hw⟩
    have hcl1 : IsPreconnected ((upSet α ∩ downSet β) ∪ range β) := by
      refine hc1.isPreconnected.subset_closure subset_union_left (union_subset subset_closure ?_)
      intro w hw
      exact hαl.sides'.1.inter_closure ⟨hup hw, (hsidesβ.2.2.2.2.2.2.2.2 hw).2⟩
    have hcl2 : IsPreconnected ((upSet β ∩ downSet α1) ∪ range β) := by
      refine hc2.isPreconnected.subset_closure subset_union_left (union_subset subset_closure ?_)
      intro w hw
      rw [inter_comm]
      exact hα1l.sides'.2.1.inter_closure ⟨hdn hw, (hsidesβ.2.2.2.2.2.2.2.2 hw).1⟩
    refine ⟨hc1.nonempty.mono fun w hw => ⟨hw.1, o2.1 hw.2⟩, ?_⟩
    rw [e]
    exact hcl1.union (β 0) (Or.inr (mem_range_self 0)) (Or.inr (mem_range_self 0)) hcl2
  -- injectivity on the closed right gap
  have hcld : closure (downSet α) ⊆ downSet β := by
    have h1 : closure (downSet α) ⊆ (upSet α)ᶜ :=
      closure_minimal (fun w hw hw' => disjoint_left.1 hαl.sides'.2.2.1 hw' hw)
        hαl.sides'.1.isClosed_compl
    intro w hw
    by_cases h2 : w ∈ range α
    · exact hdn' h2
    have h3 : w ∈ upSet α ∪ downSet α := by
      rw [hαl.sides'.2.2.2.1]
      exact h2
    exact o1.2.1 (h3.resolve_left (h1 hw))
  have hnest : ∀ n : ℕ, upSet (turnLine β0 ((n:ℤ)+1)) ⊆ upSet β := by
    have hb : range (turnLine β0 1) ⊆ upSet β0 := hup.trans o3.1
    have hstep : ∀ n : ℤ, upSet (turnLine β0 (n+1)) ⊆ upSet (turnLine β0 n) := by
      intro n
      refine (lines_order (properLine_turn hβ0l n) (properLine_turn hβ0l (n+1)) ?_).1
      rintro _ ⟨t, rfl⟩
      have h1 : turnLine β0 1 t ∈ upSet β0 := hb (mem_range_self t)
      have h2 := (upSet_turn hβ0l n (turnLine β0 1 t)).2 h1
      have e : turnLine β0 (n+1) t = turnLine β0 1 t + (n:ℂ) * (fullTurn * Complex.I) := by
        unfold turnLine
        push_cast
        ring
      rwa [e]
    intro n
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      refine Subset.trans ?_ ih
      have := hstep ((n:ℤ)+1)
      push_cast at this ⊢
      exact this
  have hsep : ∀ (w : ℂ) (n : ℤ), 0 < n → w ∈ closure (upSet β0) →
      w + (n:ℂ) * (fullTurn * Complex.I) ∈ closure (downSet α) → False := by
    intro w n hn hw hw'
    have h1 : w + (n:ℂ) * (fullTurn * Complex.I) ∈ closure (upSet (turnLine β0 n)) := by
      refine map_mem_closure (f := fun v : ℂ => v + (n:ℂ) * (fullTurn * Complex.I))
        (by fun_prop) hw fun v hv => ?_
      exact (upSet_turn hβ0l n v).2 hv
    obtain ⟨m, hm'⟩ : ∃ m : ℕ, n = (m:ℤ)+1 := ⟨(n-1).toNat, by omega⟩
    have h2 : closure (upSet (turnLine β0 n)) ⊆ closure (upSet β) := by
      rw [hm']
      exact closure_mono (hnest m)
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 (h2 h1) _ hsidesβ.2.1 (hcld hw')
    exact disjoint_left.1 hsidesβ.2.2.1 hv2 hv1
  have hinj : InjOn Complex.exp (closure (upSet β0 ∩ downSet α)) := by
    intro v hv w hw e
    have hv' := closure_inter_subset_inter_closure _ _ hv
    have hw' := closure_inter_subset_inter_closure _ _ hw
    obtain ⟨n, hn⟩ := exp_eq_turn e
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · refine (hsep v (-n) (by omega) hv'.1 ?_).elim
      have e' : v + ((-n:ℤ):ℂ) * (fullTurn * Complex.I) = w := by
        rw [hn]
        push_cast
        ring
      rw [e']
      exact hw'.2
    · rw [hn, h0]
      simp
    · refine (hsep w n h0 hw'.1 ?_).elim
      rw [← hn]
      exact hv'.2
  -- lines and arguments
  have hIa0 : a0.I = univ := eq_univ_of_forall fun t => hNa.2.2.2.2.2.2 t
  have hIa1 : a1.I = univ := hIa0
  have hIB : B.I = univ := eq_univ_of_forall fun t => hNb.2.2.2.2.2.2 t
  have hIb : b.I = univ := hIB
  have hline : ∀ (c : Passage) (f : ℝ → ℂ), c.I = univ → c.pos = f → N29_1.ProperLine f →
      c.line := fun c f hI e hf =>
    ⟨hI, e ▸ hf.cont, e ▸ hf.inj, e ▸ hf.lo, e ▸ hf.hi⟩
  have hPa0 : ProperLine a0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals rw [ea0]
    exacts [hαl.cont, hαl.inj, hαl.lo, hαl.hi]
  have hPa1 : ProperLine a1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals rw [ea1]
    exacts [hα1l.cont, hα1l.inj, hα1l.lo, hα1l.hi]
  have hPB : ProperLine B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals rw [eB]
    exacts [hβ0l.cont, hβ0l.inj, hβ0l.lo, hβ0l.hi]
  have hdis01 : Disjoint (range α) (range α1) := by
    refine disjoint_left.2 fun w h0 h1 => ?_
    have h2 : w ∈ upSet α := o1.1 (o2.2.2 h1)
    have h3 : w ∈ (range α)ᶜ := by
      rw [← hαl.sides'.2.2.2.1]
      exact Or.inl h2
    exact h3 h0
  have hoffline : ∀ {f : ℝ → ℂ}, N29_1.ProperLine f → ∀ {S : Set ℂ},
      S ⊆ upSet f ∨ S ⊆ downSet f → Disjoint S (range f) := by
    intro f hf S hS
    refine disjoint_left.2 fun w hw h0 => ?_
    have h3 : w ∈ (range f)ᶜ := by
      rw [← hf.sides'.2.2.2.1]
      exact hS.elim (fun h => Or.inl (h hw)) fun h => Or.inr (h hw)
    exact h3 h0
  -- the lens of the first line
  have hlens : ∃ l : Lens, l.incident a0 a1 := by
    set g := (γ x 0).groundIndex with hg
    set c0 := sheets p (θ 0) (γ x 0) 0 with hc0
    set c1 := sheets p (θ 0) (γ x 0) 1 with hc1'
    have hγg : γ1 = Ray.addIndex (γ x 0) g := hix.1.symm
    have hαg : ∀ t, α t = deck g (Ray.logPath ⊤ (γ x 0) t) := fun t => by
      rw [hα, hγg]
      exact N27_1.TurnShift.logPath_addIndex ⊤ (γ x 0) g t
    have e0 : ∀ t, a0.pos t = deck g (c0.pos t) := fun t => by
      rw [ea0, hαg]
      show _ = deck g (deck 0 _)
      rw [hdeck0]
    have e1 : ∀ t, a1.pos t = deck g (c1.pos t) := fun t => by
      show deck 1 (α t) = deck g (deck 1 _)
      rw [hαg]
      unfold deck
      push_cast
      ring
    have e0' : ∀ t, c0.pos t = deck (-g) (a0.pos t) := fun t => by
      rw [e0]
      unfold deck
      push_cast
      ring
    have e1' : ∀ t, c1.pos t = deck (-g) (a1.pos t) := fun t => by
      rw [e1]
      unfold deck
      push_cast
      ring
    have hPc0 : ProperLine c0 := ProperLine.shift (g := -g) hPa0 e0'
    have hPc1 : ProperLine c1 := ProperLine.shift (g := -g) hPa1 e1'
    have hdc : Disjoint (range c0.pos) (range c1.pos) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      have h1 : a1.pos t = a0.pos s := by rw [e1, e0, e]
      rw [ea0, ea1] at h1
      exact disjoint_left.1 hdis01 (mem_range_self s) ⟨t, h1⟩
    have hbij : BijOn Complex.exp (c0.gapRegion c1) c0.slitRegion := h5x.2.2.2.1
    have hslit : Complex.exp (β0 0) ∈ c0.slitRegion := by
      rintro (h0 | ⟨_, ⟨t, rfl⟩, e⟩)
      · exact Complex.exp_ne_zero _ h0
      have e' : Complex.exp (α t) = Complex.exp (β0 0) := by
        rw [← e, e0', ea0]
        exact (exp_turn (α t) (-g)).symm.trans (by
          congr 1
          unfold deck
          push_cast
          ring)
      have h1 : pt (Complex.exp (β0 0) + z) ∈
          (planeBranch z (L x)).trace ∩ (planeBranch z (R x)).trace := by
        rw [hAt, hBt]
        exact ⟨Or.inr (Or.inr ⟨t, by show pt (Complex.exp (α t) + z) = _; rw [e']⟩),
          Or.inr (Or.inr ⟨0, rfl⟩)⟩
      rw [m3] at h1
      rcases h1 with h1 | h1
      · have e2 := OnePoint.coe_injective h1
        exact Complex.exp_ne_zero (β0 0) (by simpa using e2)
      · exact OnePoint.coe_ne_infty _ h1
    obtain ⟨w, hw, -⟩ := hbij.surjOn hslit
    obtain ⟨-, l, hl, -⟩ := h5x.2.2.2.2.1 _ ⟨w, hw, rfl⟩
    exact ⟨_, shiftLens_incident l c0 c1 a0 a1 g hPc0 hPc1 hdc e0 e1 hl⟩
  have hns : ¬ (a0.project 0).sharedAny (b.project 0) := by
    rintro ⟨s, -, u, -, t, -, v, -, -, -, e⟩
    have hcont : ∀ (c : Passage) (f : ℝ → ℂ), c.pos = f → Continuous f → ∀ s u : ℝ,
        ((c.project 0).piece s u).trace =
          (fun r : ℝ => pt (Complex.exp (f (s+(u-s)*r)) + 0)) '' unitInterval := by
      intro c f ec hf s u
      subst ec
      refine N5_2.trace_ofFun (Continuous.continuousOn ?_)
      exact OnePoint.continuous_coe.comp ((Complex.continuous_exp.comp
        (hf.comp (by fun_prop))).add continuous_const)
    have h1 := congrArg Curve.trace e
    rw [hcont a0 α ea0 hαl.cont, hcont b β eb hβl.cont] at h1
    have h2 : pt (Complex.exp (α s) + 0) ∈
        (fun r : ℝ => pt (Complex.exp (β (t+(v-t)*r)) + 0)) '' unitInterval := by
      rw [← h1]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    obtain ⟨r, -, hr'⟩ := h2
    have h3 : Complex.exp (β0 (t+(v-t)*r)) = Complex.exp (α s) := by
      have h4 := add_right_cancel (OnePoint.coe_injective hr')
      rw [show β (t+(v-t)*r) = β0 (t+(v-t)*r) + ((1:ℤ):ℂ) * (fullTurn * Complex.I) from rfl,
        exp_turn] at h4
      exact h4
    have h5 : pt (Complex.exp (α s) + z) ∈
        (planeBranch z (L x)).trace ∩ (planeBranch z (R x)).trace := by
      rw [hAt, hBt]
      exact ⟨Or.inr (Or.inr ⟨s, rfl⟩), Or.inr (Or.inr ⟨t+(v-t)*r,
        by show pt (Complex.exp (β0 _) + z) = _; rw [h3]⟩)⟩
    rw [m3] at h5
    rcases h5 with h5 | h5
    · have e2 := OnePoint.coe_injective h5
      exact Complex.exp_ne_zero (α s) (by simpa using e2)
    · exact OnePoint.coe_ne_infty _ h5
  refine ⟨⟨hline a0 α hIa0 ea0 hαl, hline b β hIb eb hβl, hline a1 α1 hIa1 ea1 hα1l, ?_, ?_, hns⟩,
    ?_, ?_, ?_, hIB, hIa0, hlens, ?_, ?_, ?_, hPB, hPa0, ?_, ?_, ?_, ?_⟩
  · funext t
    show a1.pos t = deck 1 (a0.pos t)
    rw [ea1, ea0, hα1]
    unfold turnLine deck
    push_cast
    ring
  · show range b.pos ⊆ closure (upSet a0.pos) ∩ closure (downSet a1.pos)
    rw [eb, ea0, ea1]
    exact fun w hw => ⟨subset_closure (hup hw), subset_closure (hdn hw)⟩
  · show logSecants a0.I a0.pos = _
    rw [hIa0]
  · show B.arg = _
    refine Eq.trans ?_ (logSecants_deck univ B.pos 1).symm
    show logSecants B.I B.pos = _
    rw [hIB]
  · show logSecants a1.I a1.pos = _
    rw [hIa1]
  · rw [eb, ea0]
    exact hoffline hαl (Or.inl hup)
  · rw [eb, ea1]
    exact hoffline hα1l (Or.inr hdn)
  · rw [eB, ea0]
    exact (hoffline hβ0l (Or.inl hup')).symm
  · change IsConnected (upSet a0.pos ∩ downSet a1.pos)
    rw [ea0, ea1]
    exact hfull
  · change IsConnected (upSet b.pos ∩ downSet a1.pos)
    rw [eb, ea1]
    exact hc2
  · change IsConnected (upSet B.pos ∩ downSet a0.pos)
    rw [eB, ea0]
    exact hc3
  · change InjOn Complex.exp (closure (upSet B.pos ∩ downSet a0.pos))
    rw [eB, ea0]
    exact hinj

end IGBlueprint.Lib.N34_3
