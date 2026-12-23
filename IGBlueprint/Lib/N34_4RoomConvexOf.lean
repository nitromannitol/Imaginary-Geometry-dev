import IGBlueprint.Lib.N34_4ContRule
import IGBlueprint.Lib.N34_4RoomMerge
import IGBlueprint.Lib.N34_4PinchWalls
import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N34_4OneLift
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N34_4LineExit
import IGBlueprint.Lib.N34_4RoomExitReduce
import IGBlueprint.Lib.N34_4RoomLinesReduce

/-! Node 34.4: a room is visited without an excursion into another room, from two facts still to
come, written out as hypotheses: the rule at every meeting (`EveryMeeting`) and the two-seed rule
(`TwoSeedRule`). The flow line from
a point of another room enters a room only after its last common point with both walls
(`line_exit`), and from there it stays on a wall (`line_merges`; IG.tex, lem:cellblock). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N24_5Ray

local notation "I" => unitInterval

/-- The rule of the rays from `z`, as receivers, with one lift of the ray from `w`, at every
meeting, fresh or not. -/
def EveryMeeting : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k θ θ' φ : ℝ) (_ : flowing k) (b : Background) (_ : b.U = ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (_ : b.fits (.flow k 0 0)) (_ : HasLawOn P h b.law) (z w : ℂ) (X X' Y : Ω → Ray)
    (_ : RaySample b (.flow k 0 0) P z θ h X) (_ : RaySample b (.flow k 0 0) P z θ' h X')
    (_ : RaySample b (.flow k 0 0) P w φ h Y),
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U w) (Y x) s →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ z →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ w →
      ∃ m : ℤ,
        (∀ t, Ray.live (around b.U z) (X x) t →
          (Passage.fromRay b.U z (X x) (.flow k 0 0) θ 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X x) (.flow k 0 0) θ n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) ∧
        (∀ t, Ray.live (around b.U z) (X' x) t →
          (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s)

variable {Ω : Type} [MeasurableSpace Ω]

theorem wall_offsets (k : ℝ) (hk : 0 < k) (d : Walls) (e : Side) :
    (incidentPair k d e).2.offset = (incidentPair k d e).1.offset - π * chi k := by
  have hP := (div_eq_iff (N4_3.lam_pos hk).ne').1 (N4_3.period_div_lam hk)
  have hr : (Seed.flow k 0 0).r = fullTurn * chi k := by
    unfold Seed.flow Seed.r
    simp only [mul_zero, zero_div, add_zero]
    change (2-k+2)*lam k = fullTurn*chi k
    rw [show 2-k+2 = 4-k by ring, ← hP]
    rfl
  cases e <;>
  · simp [incidentPair, sheets, Passage.logLine, Seed.σ, Side.select, hr, fullTurn]
    simp [Seed.flow]
    ring

/-- From `A` and the own wall in the log plane to the two passages in the plane. -/
theorem sameOut_project {a b A B : Passage} {z : ℂ} (ha : Tame a) (hb : Tame b) (hA : Tame A)
    (hB : Tame B) (ea : ∀ t, Complex.exp (A.pos t) + z = a.pos t)
    (eb : ∀ t, Complex.exp (B.pos t) + z = b.pos t) {u v : ℝ} (h : A.sameOut B u v) :
    a.sameOut b u v := by
  obtain ⟨u1, -, v1, -, hu1, hv1, hpiece⟩ := h
  obtain ⟨h1, ψ, hm, hc, hs, ht, heq⟩ := match_of_piece hA hB hu1 hv1 hpiece
  have h2 : Match a b u v u1 v1 := by
    refine ⟨h1, ψ, hm, hc, hs, ht, fun x hx => ?_⟩
    have h3 : B.pos (ψ x) = A.pos x := heq hx
    change b.pos (ψ x) = a.pos x
    rw [← eb, ← ea, h3]
  obtain ⟨h3, h4⟩ := piece_of_match ha hb h2
  exact ⟨u1, by rw [ha.all]; exact mem_univ _, v1, by rw [hb.all]; exact mem_univ _, hu1, h3, h4⟩

omit [MeasurableSpace Ω] in
/-- The own wall in the log plane lies over the ray from `z`. -/
theorem own_exp {z : ℂ} {L R : Ω → Ray} {k θ : ℝ} (hθ : θ = π/2 ∨ θ = -π/2) {x : Ω} {e : Side}
    (t : ℝ) : Complex.exp ((ownPassage k (wallData L R x) e θ).pos t) + z =
      (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ).pos t := by
  have hdeck : ∀ (j : ℤ) (q : ℂ), Complex.exp (deck j q) = Complex.exp q := by
    intro j q
    unfold deck
    rw [Complex.exp_add]
    have h2 : (fullTurn : ℂ) * (j : ℂ) * Complex.I = j * (2 * Real.pi * Complex.I) := by
      unfold fullTurn
      push_cast
      ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hray : ∀ y : Ray, (Passage.ray ⊤ z y k θ).pos t =
      Complex.exp (Ray.logPath ⊤ y t) + z := by
    intro y
    change Complex.exp ((Passage.logLine (around ⊤ z) y (.flow k 0 0) θ 0).pos t) + z = _
    rw [around_top]
    change Complex.exp (deck 0 (Ray.logPath ⊤ y t)) + z = _
    rw [hdeck]
  rw [hray]
  congr 1
  rcases hθ with rfl | rfl
  · rw [ite_eq_left rfl]
    have h1 : (ownPassage k (wallData L R x) e (π/2)).pos t =
        deck 0 (Ray.logPath ⊤ ((L x).addIndex (L x).groundIndex) t) := by
      unfold ownPassage
      rw [ite_eq_left rfl]
      cases e <;> rfl
    rw [h1, N27_1.TurnShift.logPath_addIndex, hdeck, hdeck]
  · have hne : -π/2 ≠ π/2 := by
      have := Real.pi_pos
      intro h
      linarith
    rw [ite_eq_right hne]
    have h1 : ∃ j : ℤ, (ownPassage k (wallData L R x) e (-π/2)).pos t =
        deck j (Ray.logPath ⊤ ((R x).addIndex (L x).groundIndex) t) := by
      unfold ownPassage
      rw [ite_eq_right hne]
      cases e
      all_goals first | exact ⟨1, rfl⟩ | exact ⟨0, rfl⟩
    obtain ⟨j, h1⟩ := h1
    rw [h1, N27_1.TurnShift.logPath_addIndex, hdeck, hdeck]

/-- Once the line from `w` has come to a pinch point of a room, it stays on the wall from `z` of
its own angle. For `8/3 < k` the pinch point is the last of the line in the closed room. -/
theorem line_merges (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hEM : EveryMeeting) (h28_3 : type_of% @IGBlueprint.n28_3)
    (hT : ∀ θ φ : ℝ, (θ = π/2 ∨ θ = -π/2) → (φ = π/2 ∨ φ = -π/2) → TwoSeedRule k θ φ)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), m.atWalls k (wallData L R x) e →
      w ∈ points (m.window z) →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (m.window z)) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) →
      (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧
        (planeBranch w (Lθ x)).run r = pt (z + Complex.exp (l r))) →
      l s ∈ range (incidentPair k (wallData L R x) e).1.pos →
      l s ∈ range (incidentPair k (wallData L R x) e).2.pos →
      (8/3 < k → LastIn z (planeBranch w (Lθ x)) m s l) →
      ∀ t ∈ Icc s 1, (planeBranch w (Lθ x)).run t ∈ (ownWall z L R θ x).trace := by
  by_cases hwz : w = z
  · subst hwz
    refine ae_of_all _ fun x e m _ hw => absurd hw ?_
    intro hw
    have h1 : w ∈ (fun y => y + w) '' m.physical := by
      unfold Lens.window at hw
      exact interior_subset hw
    obtain ⟨y, ⟨q, -, rfl⟩, hy⟩ := h1
    exact Complex.exp_ne_zero q (by simp at hy)
  by_cases h83 : k ≤ 8/3
  · filter_upwards [line_merges_low k P z h L R hk h83 hp hl hr θ hθ w hwz Lθ hLθ] with x hx
    intro e m _ _ _ s hs l _ hl2 h1 h2 _
    refine hx e s hs (l s) (hl2 s (right_mem_Icc.2 hs.1)).2 ?_
    have key : ∀ (c : Prop) [Decidable c] (a b : Passage), l s ∈ range a.pos → l s ∈ range b.pos →
        l s ∈ range (if c then e.select a b else e.select b a).pos := by
      intro c _ a b ha hb
      unfold Side.select
      split_ifs
      exacts [ha, hb, hb, ha]
    exact key _ _ _ h1 h2
  replace h83 : 8/3 < k := not_le.1 h83
  have hk' : flowing k := ⟨by linarith, hu⟩
  have hX : ordinarySample P (.plane (period k)) k z θ h
      (fun x => if θ = π/2 then L x else R x) := by
    rcases hθ with rfl | rfl
    · simpa using hl
    · have hne : -π/2 ≠ π/2 := by
        have := Real.pi_pos
        intro h
        linarith
      simpa [hne] using hr
  have hrule := cont_of_contact k θ (hT θ θ hθ hθ) h83 hu P z w hwz h Lθ _ hp hLθ hX
  have hcont : ∀ᵐ x ∂P, ContRule (Passage.ray ⊤ w (Lθ x) k θ)
      (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ) :=
    hrule.mono fun _ hx => hx.2.2
  have hpinch : ∀ᵐ x ∂P, ∀ (e : Side), ∀ s ∈ Icc (0:ℝ) 1, ∀ q : ℂ,
      (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q) →
      q ∈ range (incidentPair k (wallData L R x) e).1.pos →
      q ∈ range (incidentPair k (wallData L R x) e).2.pos →
      (∃ m : Lens, m.atWalls k (wallData L R x) e ∧ w ∈ points (m.window z) ∧
        ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) ∧
          (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧
            (planeBranch w (Lθ x)).run r = pt (z + Complex.exp (l r))) ∧ l s = q ∧
          LastIn z (planeBranch w (Lθ x)) m s l) →
      ∀ g : ℝ → Sph, ContinuousOn g I →
      (∀ u, g (sig u) = pt ((Passage.ray ⊤ w (Lθ x) k θ).pos u)) →
      ∀ φ : I ≃o I, (∀ t : I, (planeBranch w (Lθ x)).run t = g (φ t)) →
      ∀ hs : s ∈ Icc (0:ℝ) 1, ∀ u : ℝ, sig u = φ ⟨s, hs⟩ →
        ∃ v, (Passage.ray ⊤ w (Lθ x) k θ).sameOut
          (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ) u v := by
    filter_upwards [hrule, one_lift_of k P z h L R (@hEM Ω _) h83 hu hp hl hr θ hθ w hwz Lθ hLθ,
      cellLines k P z h L R h28_3 (by linarith) hu hp hl hr]
      with x hx ho hcl e s hs q _ h1 h2 hQ g hg1 hg2 φ hφ hs' u hsu
    obtain ⟨m, hm, hw, l, hlc, hlr, rfl, hlv⟩ := hQ
    obtain ⟨A, hA, hb1, hb2, hexp, hAu, hin, hpar, hR, hS⟩ :=
      ho e m s hs l hlc hlr g hg2 φ hφ hs' u hsu
    obtain ⟨v1, hv1⟩ := h1
    obtain ⟨v2, hv2⟩ := h2
    have hend := pinch_is_end m _ _ (hcl e).1 (hcl e).2.1 hm.1 (hcl e).2.2.1 (l s)
      (hlr s ⟨hs.1, le_rfl⟩).1 ⟨v1, hv1⟩ ⟨v2, hv2⟩
    have hkey : ∀ (c : Prop) [Decidable c] (B : Passage), B = (if c then
          e.select (incidentPair k (wallData L R x) e).1 (incidentPair k (wallData L R x) e).2
        else e.select (incidentPair k (wallData L R x) e).2
          (incidentPair k (wallData L R x) e).1) →
        B = (incidentPair k (wallData L R x) e).1 ∨
          B = (incidentPair k (wallData L R x) e).2 := by
      intro c _ B hB
      unfold Side.select at hB
      split_ifs at hB
      exacts [Or.inl hB, Or.inr hB, Or.inr hB, Or.inl hB]
    have hcls : (∃ j : ℤ, A.offset = (incidentPair k (wallData L R x) e).1.offset + j * period k) ∨
        (∃ j : ℤ, A.offset = (incidentPair k (wallData L R x) e).2.offset + j * period k) := by
      rcases hkey _ (ownPassage k (wallData L R x) e θ) rfl with h | h
      · rw [h] at hpar
        exact Or.inl hpar
      · rw [h] at hpar
        exact Or.inr hpar
    have hpm := (pinch_walls k (by linarith) hu m A _ _ hA hb1 hb2 (hcl e).1 (hcl e).2.1 hm.1 hm.2
      (wall_offsets k (by linarith) _ e) u v1 v2 (hAu.trans hv1.symm) (hAu.trans hv2.symm) hin
      (hAu ▸ hend) hcls (hR v1 hv1) (hS v2 hv2)).2
    have hown : ∃ B : Passage, Tame B ∧
        (∀ t, Complex.exp (B.pos t) + z =
          (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ).pos t) ∧
        ∃ v, A.sameOut B u v := by
      have hex : ∀ t, Complex.exp ((ownPassage k (wallData L R x) e θ).pos t) + z =
          (Passage.ray ⊤ z (if θ = π/2 then L x else R x) k θ).pos t := by
        intro t
        exact own_exp hθ t
      rcases hkey _ (ownPassage k (wallData L R x) e θ) rfl with h | h
      · rw [h] at hex hpar
        exact ⟨_, hb1, hex, v1, hpm.1 hpar⟩
      · rw [h] at hex hpar
        exact ⟨_, hb2, hex, v2, hpm.2 hpar⟩
    obtain ⟨B, hB, heB, v, hAB⟩ := hown
    exact ⟨v, sameOut_project hx.1 hx.2.1 hA hB hexp heB hAB⟩
  filter_upwards [line_merges_of_pinch k P z h L R hk' hp hl hr θ hθ w hwz Lθ hLθ _ hcont hpinch]
    with x hx e m hm hw _ s hs l hlc hlr h1 h2 hlv
  exact hx e s hs (l s) (hlr s (right_mem_Icc.2 hs.1)).2 h1 h2
    ⟨m, hm, hw, l, hlc, hlr, rfl, hlv h83⟩


/-- The two flow lines from a point of one room miss every other room. -/
theorem lines_miss (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hEM : EveryMeeting) (h28_3 : type_of% @IGBlueprint.n28_3)
    (h32_3 : type_of% @IGBlueprint.n32_3)
    (hT : ∀ θ φ : ℝ, (θ = π/2 ∨ θ = -π/2) → (φ = π/2 ∨ φ = -π/2) → TwoSeedRule k θ φ)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e)
    (w : ℂ) (Lw Rw : Ω → Ray)
    (hLw : ordinarySample P (.plane (period k)) k w (π/2) h Lw)
    (hRw : ordinarySample P (.plane (period k)) k w (-π/2) h Rw) :
    ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
      Disjoint (onSphere (l.window z))
        ((planeBranch w (Lw x)).trace ∪ (planeBranch w (Rw x)).trace) := by
  refine lines_miss_of_exit h32_3 k P z h L R (by linarith) hu hp hl hr ?_ w Lw Rw hLw hRw
    (fun x e m c s => ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) ∧
      (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧ c.run r = pt (z + Complex.exp (l r))) ∧
      l s ∈ range (incidentPair k (wallData L R x) e).1.pos ∧
      l s ∈ range (incidentPair k (wallData L R x) e).2.pos ∧
      LastIn z c m s l)
    (fun θ hθ Lθ hLθ => line_exit h28_3 k P z h L R hk hu hp hl hr hg hT θ hθ w Lθ hLθ)
    (fun θ hθ Lθ hLθ => by
      filter_upwards [line_merges k P z h L R hEM h28_3 hT hk hu hp hl hr hg θ hθ w Lθ hLθ]
        with x hx e m hm hw hc s hs hQ
      obtain ⟨l, h1, h2, h3, h4, h5⟩ := hQ
      exact hx e m hm hw hc s hs l h1 h2 h3 h4 fun _ => h5)
  filter_upwards [hg] with x hx e
  exact ⟨(hx e).2.1, fun l hle => ((hx e).2.2 l hle).2.2⟩

/-- **Room convexity**, in the words which `bandOrderStep_of` asks for. -/
theorem room_convex (h28_3 : type_of% @IGBlueprint.n28_3)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (hEM : EveryMeeting)
    (hT : ∀ k θ φ : ℝ, 2 < k → k < 4 → (θ = π/2 ∨ θ = -π/2) → (φ = π/2 ∨ φ = -π/2) →
      TwoSeedRule k θ φ) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
      (h : Ω → PlaneField) (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      (∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) →
      ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
        ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
        ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
        ∀ t ∈ Icc s u,
          ((ordinaryContour k (h x)).outward z e).run t
            ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
          ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  intro Ω _ k P z h L R hk hu hp hl hr hg
  refine room_convex_of_lines h28_3 h32_2 h32_3 k P z h L R (by linarith) hu hp hl ?_
    (fun w Lw Rw hLw hRw => lines_miss k P z h L R hEM h28_3 h32_3
      (fun θ φ => hT k θ φ hk hu) hk hu hp hl hr hg w Lw Rw hLw hRw)
  filter_upwards [hg] with x hx e l hle
  exact ((hx e).2.2 l hle).2.2

end IGBlueprint.Lib.N34_4
