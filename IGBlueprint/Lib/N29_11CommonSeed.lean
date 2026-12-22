import IGBlueprint.Lib.N29_11Defs
import IGBlueprint.S28Graph
import IGBlueprint.S29Lifts
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N29_1SideCross
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N29_2FamilyFromIndex
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N28_4Graph
import IGBlueprint.Lib.N27_1TurnShift

/-! 29.11, a common seed in the plane: two rays from one point have no crossing pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11
open N29_1

variable {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
  {k : ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}

/-! ### Determinations of one passage -/

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (j + i) w := by
  simp only [deck]
  push_cast
  ring

theorem deck_zero (w : ℂ) : deck 0 w = w := by
  simp [deck]

/-- The projected passage does not see the determination of the lift. -/
theorem crossesAt_deck {a a' c c' : Passage} {w : ℂ} {m n : ℤ}
    (hu : a.arg = logSecants a.I a.pos) (hv : c.arg = logSecants c.I c.pos)
    (hu' : a'.arg = logSecants a'.I a'.pos) (hv' : c'.arg = logSecants c'.I c'.pos)
    (hI : a'.I = a.I) (hJ : c'.I = c.I)
    (hm : ∀ t, a'.pos t = deck m (a.pos t)) (hn : ∀ t, c'.pos t = deck n (c.pos t))
    (s t : ℝ) (e : Side) :
    (a'.project w).crossesAt (c'.project w) s t e ↔ (a.project w).crossesAt (c.project w) s t e := by
  have key : ∀ (d d' : Passage) (j : ℤ), d.arg = logSecants d.I d.pos →
      d'.arg = logSecants d'.I d'.pos → d'.I = d.I → (∀ t, d'.pos t = deck j (d.pos t)) →
      (d'.project w).pos = (d.project w).pos ∧
      ∀ s, (d'.project w).localArc s ↔ (d.project w).localArc s := by
    intro d d' j hd hd' hdI hdp
    have hpos : d'.pos = deck j ∘ d.pos := funext hdp
    have hp : (d'.project w).pos = (d.project w).pos := by
      funext t
      change Complex.exp (d'.pos t) + w = Complex.exp (d.pos t) + w
      rw [hdp, exp_deck]
    refine ⟨hp, fun s => (localArc_congr (a := d.project w) (a' := d'.project w) (n := -j)
      ?_ hp.symm ?_ s).symm⟩
    · exact hdI.symm
    · intro s t
      have harg : d'.arg s t = d.arg s t := by
        rw [hd, hd', hdI, hpos, logSecants_deck]
      change d.arg s t + expTurn (d.pos s) (d.pos t) =
        d'.arg s t + expTurn (d'.pos s) (d'.pos t) + ((-j : ℤ) : ℝ) * fullTurn
      rw [harg, hdp, hdp, expTurn_deck]
      push_cast
      ring
  obtain ⟨hpa, hla⟩ := key a a' m hu hu' hI hm
  obtain ⟨hpc, hlc⟩ := key c c' n hv hv' hJ hn
  exact crossesAt_congr hla hlc hpa hpc

theorem lift_pos (p : Seed) (δ : Ray) (φ : ℝ) (i : ℤ) (t : ℝ) :
    (Passage.logLine ⊤ δ p φ i).pos t = deck i ((Passage.logLine ⊤ δ p φ 0).pos t) := by
  change deck i (Ray.logPath ⊤ δ t) = deck i (deck 0 (Ray.logPath ⊤ δ t))
  rw [deck_zero]

/-- Plane rays with determinations changed give the same crossing pairs. -/
theorem crossPairs_addIndex (p : Seed) (w : ℂ) (γ0 γ1 : Ray) (θ0 θ1 θ0' θ1' : ℝ)
    (m n : ℤ) :
    (((Passage.logLine ⊤ (Ray.addIndex γ0 m) p θ0 0).project w).crossPairs
      ((Passage.logLine ⊤ (Ray.addIndex γ1 n) p θ1 0).project w)) =
    (((Passage.logLine ⊤ γ0 p θ0' 0).project w).crossPairs ((Passage.logLine ⊤ γ1 p θ1' 0).project w)) := by
  have hpos : ∀ (γ : Ray) (m : ℤ) (t : ℝ),
      deck 0 (Ray.logPath ⊤ (Ray.addIndex γ m) t) =
        deck m (deck 0 (Ray.logPath ⊤ γ t)) := by
    intro γ m t
    rw [N27_1.TurnShift.logPath_addIndex, deck_zero, deck_zero]
  ext ⟨s, t⟩
  refine exists_congr fun e => ?_
  exact crossesAt_deck (a := Passage.logLine ⊤ γ0 p θ0' 0) (c := Passage.logLine ⊤ γ1 p θ1' 0)
    (a' := Passage.logLine ⊤ (Ray.addIndex γ0 m) p θ0 0)
    (c' := Passage.logLine ⊤ (Ray.addIndex γ1 n) p θ1 0) (w := w) (m := m) (n := n)
    rfl rfl rfl rfl rfl rfl (fun t => hpos γ0 m t) (fun t => hpos γ1 n t) s t e

/-! ### The order of the lifts -/

theorem above_shift {F G : ℤ → ℝ → ℂ} (hF : ∀ i t, F i t = deck i (F 0 t))
    (hG : ∀ i t, G i t = deck i (G 0 t)) (i j n : ℤ) (h : Above (F i) (G j)) :
    Above (F (i + n)) (G (j + n)) := by
  have e : ∀ (H : ℤ → ℝ → ℂ), (∀ i t, H i t = deck i (H 0 t)) → ∀ i,
      H (i + n) = fun t => H i t + ((fullTurn * n : ℝ) : ℂ) * Complex.I := by
    intro H hH i
    funext t
    rw [hH (i + n), hH i]
    simp only [deck]
    push_cast
    ring
  rw [e F hF, e G hG]
  exact above_translate _ h

/-- Lines each below the next are all comparable with the first. -/
theorem comparable_of_steps {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i))
    (hstep : ∀ i, Above (F i) (F (i + 1))) (n : ℤ) :
    Above (F 0) (F n) ∨ Above (F n) (F 0) := by
  have chain : ∀ (n : ℕ) (m : ℤ), Above (F m) (F (m + n)) := by
    intro n
    induction n with
    | zero =>
        intro m
        rw [Nat.cast_zero, add_zero]
        exact fun z hz => ((hF m).subset_closure_sides hz).1
    | succ n ih =>
        intro m
        have h1 := Above.trans (hF m) (hF (m + n)) (ih m) (hstep (m + n))
        rwa [show m + ((n + 1 : ℕ) : ℤ) = m + n + 1 by push_cast; ring]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact Or.inl (by simpa using chain m 0)
  · exact Or.inr (by simpa using chain m (-m))

/-- Two families of lifts, the second lying between consecutive lines of the first, are totally
comparable with their lines of index zero. -/
theorem comparable_families {F G : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i))
    (hG : ∀ i, ProperLine (G i)) (hFt : ∀ i t, F i t = deck i (F 0 t))
    (hGt : ∀ i t, G i t = deck i (G 0 t))
    (hbet : ∀ j, ∃ i, range (G j) ⊆ closure (upSet (F i)) ∩ closure (downSet (F (i + 1))))
    (n : ℤ) :
    (Above (F 0) (F n) ∨ Above (F n) (F 0)) ∧ (Above (G 0) (G n) ∨ Above (G n) (G 0)) ∧
    (Above (F 0) (G n) ∨ Above (G n) (F 0)) ∧ (Above (G 0) (F n) ∨ Above (F n) (G 0)) := by
  have htr : ∀ i t, F i t = F 0 t + ((fullTurn * i : ℝ) : ℂ) * Complex.I := by
    intro i t
    rw [hFt i]
    simp only [deck]
    push_cast
    ring
  have hcmp : ∀ j, (∀ i, Above (F i) (F (i + 1))) ∧ (Above (F 0) (G j) ∨ Above (G j) (F 0)) :=
    fun j => comparable_of_between hF htr (hG j) (hbet j)
  have hstepF := (hcmp 0).1
  have hstepG : ∀ i, Above (G i) (G (i + 1)) := by
    obtain ⟨i₀, hi₀⟩ := hbet 0
    have h1 : Above (F i₀) (G 0) := fun _ hz => (hi₀ hz).1
    have h2 : Above (G 0) (F (i₀ + 1)) :=
      above_of_below (hG 0) (hF _) fun _ hz => (hi₀ hz).2
    have h3 : Above (F (i₀ + 1)) (G 1) := by
      simpa using above_shift hFt hGt i₀ 0 1 h1
    have h4 : Above (G 0) (G 1) := Above.trans (hG 0) (hF _) h2 h3
    intro i
    have := above_shift hGt hGt 0 1 i h4
    rwa [zero_add, add_comm 1 i] at this
  refine ⟨comparable_of_steps hF hstepF n, comparable_of_steps hG hstepG n, (hcmp n).2, ?_⟩
  rcases (hcmp (-n)).2 with h1 | h1
  · right
    simpa using above_shift hFt hGt 0 (-n) n h1
  · left
    simpa using above_shift hGt hFt (-n) 0 n h1

/-! ### No crossing between comparable lifts -/

theorem exp_add_eq_deck {u v w : ℂ} (h : Complex.exp u + w = Complex.exp v + w) :
    ∃ n : ℤ, u = deck n v := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel h)
  refine ⟨n, ?_⟩
  rw [hn]
  simp only [deck, fullTurn]
  push_cast
  ring

/-- If the line of index zero of one lift is comparable with all determinations of another, the
two projected passages do not cross. -/
theorem crossPairs_eq_empty_of_comparable (p : Seed) (w : ℂ) (δ ε : Ray) (φ ψ : ℝ)
    (ha : ProperLine (Passage.logLine ⊤ δ p φ 0).pos)
    (hc : ∀ n, ProperLine (Passage.logLine ⊤ ε p ψ n).pos)
    (hcmp : ∀ n, Above (Passage.logLine ⊤ δ p φ 0).pos (Passage.logLine ⊤ ε p ψ n).pos ∨
      Above (Passage.logLine ⊤ ε p ψ n).pos (Passage.logLine ⊤ δ p φ 0).pos) :
    ((Passage.logLine ⊤ δ p φ 0).project w).crossPairs ((Passage.logLine ⊤ ε p ψ 0).project w) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨s, t⟩ ⟨e, hcross⟩
  obtain ⟨n, hn⟩ := exp_add_eq_deck (w := w) hcross.1.2.2
  have hcn : (Passage.logLine ⊤ δ p φ 0).pos s = (Passage.logLine ⊤ ε p ψ n).pos t := by
    rw [lift_pos p ε ψ n]
    exact hn
  have hcross' : ((Passage.logLine ⊤ δ p φ 0).project w).crossesAt
      ((Passage.logLine ⊤ ε p ψ n).project w) s t e :=
    (crossesAt_deck (a := Passage.logLine ⊤ δ p φ 0) (c := Passage.logLine ⊤ ε p ψ 0)
      (a' := Passage.logLine ⊤ δ p φ 0) (c' := Passage.logLine ⊤ ε p ψ n) (w := w) (m := 0) (n := n)
      rfl rfl rfl rfl rfl rfl (fun _ => (deck_zero _).symm) (fun t => lift_pos p ε ψ n t)
      s t e).2 hcross
  have hside : range (Passage.logLine ⊤ ε p ψ n).pos ⊆ closure (upSet (Passage.logLine ⊤ δ p φ 0).pos) ∨
      range (Passage.logLine ⊤ ε p ψ n).pos ⊆ closure (downSet (Passage.logLine ⊤ δ p φ 0).pos) := by
    rcases hcmp n with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Above.dual (hc n) ha h1)
  exact no_projected_cross_of_closed_side ha (hc n).cont hcn hside hcross'

/-- Two samples of one plane field at distinct angles below a full turn: neither ray crosses the
other or itself after projection. -/
theorem crossPairs_eq_empty_of_angles {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hturn : p.r / p.σ = 2 * π)
    {μ : Measure Ω} {H : Ω → PlaneField} {δ ε : Ω → Ray} {φ ψ : ℝ}
    (hfit : (Background.plane p.r).fits p) (hμ : IsProbabilityMeasure μ)
    (hH : HasLawOn μ H (Background.plane p.r).law)
    (hsδ : RaySample (.plane p.r) p μ 0 φ H δ) (hsε : RaySample (.plane p.r) p μ 0 ψ H ε)
    (hind : IndependentOver μ H (fun x => ![δ x, ε x]))
    (h0 : 0 ≤ φ) (h01 : φ < ψ) (h1 : ψ < 2 * π) (w : ℂ) :
    ∀ᵐ x ∂μ,
      ((Passage.logLine ⊤ (δ x) p φ 0).project w).crossPairs ((Passage.logLine ⊤ (δ x) p φ 0).project w) = ∅ ∧
      ((Passage.logLine ⊤ (ε x) p ψ 0).project w).crossPairs ((Passage.logLine ⊤ (ε x) p ψ 0).project w) = ∅ ∧
      ((Passage.logLine ⊤ (δ x) p φ 0).project w).crossPairs ((Passage.logLine ⊤ (ε x) p ψ 0).project w) = ∅ ∧
      ((Passage.logLine ⊤ (ε x) p ψ 0).project w).crossPairs ((Passage.logLine ⊤ (δ x) p φ 0).project w) = ∅ := by
  have hg : conicPair p μ ![φ, ψ] H (fun x => ![δ x, ε x]) := by
    refine ⟨hfit, hμ, hH, ?_, hind⟩
    rw [Fin.forall_fin_two]
    exact ⟨hsδ, hsε⟩
  have h29 := n29_1 (p := p) (P := μ) (θ := ![φ, ψ]) (h := H) (γ := fun x => ![δ x, ε x]) (hp := hp) (hk := hk) (hg := hg)
    (ha := h0) (hb := h01) (hc := hturn ▸ h1)
  filter_upwards [h29] with x hx
  obtain ⟨-, -, hlines, hbet⟩ := hx
  set F : ℤ → ℝ → ℂ := fun i => (Passage.logLine ⊤ (δ x) p φ i).pos with hFdef
  set G : ℤ → ℝ → ℂ := fun i => (Passage.logLine ⊤ (ε x) p ψ i).pos with hGdef
  have hF : ∀ i, ProperLine (F i) := fun i => by
    have h : (Passage.logLine ⊤ (δ x) p φ i).line := (hlines i 0).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hG : ∀ i, ProperLine (G i) := fun i => by
    have h : (Passage.logLine ⊤ (ε x) p ψ i).line := (hlines 0 i).2.1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hcmp := fun n => comparable_families hF hG (fun i t => lift_pos p (δ x) φ i t)
    (fun i t => lift_pos p (ε x) ψ i t) (fun j => hbet j) n
  exact ⟨crossPairs_eq_empty_of_comparable p w (δ x) (δ x) φ φ (hF 0) hF fun n => (hcmp n).1,
    crossPairs_eq_empty_of_comparable p w (ε x) (ε x) ψ ψ (hG 0) hG fun n => (hcmp n).2.1,
    crossPairs_eq_empty_of_comparable p w (δ x) (ε x) φ ψ (hF 0) hG fun n => (hcmp n).2.2.1,
    crossPairs_eq_empty_of_comparable p w (ε x) (δ x) ψ φ (hG 0) hF fun n => (hcmp n).2.2.2⟩

/-! ### Samples at angles differing by full turns -/

theorem raySample_comp {p : Seed} {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {H : Ω → Ω'} (hH : HasLawOn μ H ν) {θ : ℝ} {g : Ω' → PlaneField}
    {S : Ω' → Ray} (hs : RaySample (.plane p.r) p ν 0 θ g S) :
    RaySample (.plane p.r) p μ 0 θ (fun x => g (H x)) (fun x => S (H x)) := by
  obtain ⟨hz, hS, hrest⟩ := hs
  have hSm : AEMeasurable S (μ.map H) := hH.2.symm ▸ hS
  refine ⟨hz, hSm.comp_aemeasurable hH.1, ?_⟩
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true] at hrest ⊢
  obtain ⟨e, hlaw, hae⟩ := hrest
  refine ⟨fun x => e (H x), ?_, ?_⟩
  · have hm : AEMeasurable (fun y => (e y, reduceField p.r (moveField ⊤ 0 (θ * p.σ) (g y))))
        (μ.map H) := by rw [hH.2]; exact hlaw.1
    refine ⟨hm.comp_aemeasurable hH.1, ?_⟩
    have h2 := AEMeasurable.map_map_of_aemeasurable hm hH.1
    rw [hH.2] at h2
    exact h2.symm.trans hlaw.2
  · have h1 : ∀ᵐ y ∂(μ.map H), ∃ i : ℤ,
        ((e y).addIndex i).aligned p (moveField ⊤ 0 (θ * p.σ) (g y)) ∧
          S y = ((e y).addIndex i).sequence := by
      rw [hH.2]
      exact hae
    exact ae_of_ae_map hH.1 h1

/-- A sample at any angle congruent to `φ` is the sample at `φ` up to its determination. -/
theorem sample_eq_addIndex {p : Seed} {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hturn : (2 * π) * p.σ = p.r) {μ : Measure Ω} {H : Ω → PlaneField}
    {γ δ : Ω → Ray} {θ φ : ℝ} {m : ℤ} (hθ : θ = φ + 2 * π * m)
    (hsγ : RaySample (.plane p.r) p μ 0 θ H γ) (hsδ : RaySample (.plane p.r) p μ 0 φ H δ) :
    ∀ᵐ x ∂μ, ∃ n : ℤ, γ x = Ray.addIndex (δ x) n := by
  have read : ∀ (β : ℝ) (ζ : Ω → Ray), RaySample (.plane p.r) p μ 0 β H ζ →
      ∀ᵐ x ∂μ, ∃ i : ℤ, ζ x = Ray.addIndex
        (F (reduceField p.r (moveField ⊤ 0 (β * p.σ) (H x)))).sequence i := by
    intro β ζ hs
    obtain ⟨-, -, hrest⟩ := hs
    have hU : (Background.plane p.r).U = ⊤ := rfl
    simp only [hU, ite_true] at hrest
    obtain ⟨e, hlaw, hae⟩ := hrest
    have hFe : ∀ᵐ x ∂μ, F (reduceField p.r (moveField ⊤ 0 (β * p.σ) (H x))) = e x := by
      have h1 := hF.2
      rw [← hlaw.2] at h1
      exact ae_of_ae_map hlaw.1 h1
    filter_upwards [hae, hFe] with x h2 hx
    obtain ⟨i, -, hseq⟩ := h2
    exact ⟨i, by rw [hseq, hx, PlaneTurn.sequence_addIndex]⟩
  have hred : ∀ x, reduceField p.r (moveField ⊤ 0 (θ * p.σ) (H x)) =
      reduceField p.r (moveField ⊤ 0 (φ * p.σ) (H x)) := by
    intro x
    have hc : θ * p.σ = φ * p.σ + (m : ℝ) * p.r := by rw [hθ, ← hturn]; ring
    rw [N34_3.moveField_zero_eq_shift, N34_3.moveField_zero_eq_shift, hc,
      ← N25_2Pin.shift_shift, N34_3.reduceField_shift_int]
  filter_upwards [read θ γ hsγ, read φ δ hsδ] with x ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨i - j, ?_⟩
  rw [hi, hj, hred x, N34_3.ray_addIndex_addIndex]
  congr 1
  ring

/-! ### The recentred field -/

/-- Two plane samples from one point, read as samples from the origin of one translated field,
together with canonical samples of that field at every angle. -/
theorem recentred_pair {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℂ} {θ0 θ1 : ℝ}
    {h : Ω → PlaneField} {γ0 γ1 : Ω → Ray} (hhm : AEMeasurable h μ)
    (hs0 : RaySample (.plane p.r) p μ w θ0 h γ0) (hs1 : RaySample (.plane p.r) p μ w θ1 h γ1) :
    ∃ (H : Ω → PlaneField) (J : Ω → ℤ) (S : ℝ → PlaneField → Ray),
      HasLawOn μ H (Background.plane p.r).law ∧ (∀ φ, Measurable (S φ)) ∧
      (∀ φ, RaySample (.plane p.r) p μ 0 φ H (fun x => S φ (H x))) ∧
      RaySample (.plane p.r) p μ 0 θ0 H (fun x => Ray.addIndex (γ0 x) (J x)) ∧
      RaySample (.plane p.r) p μ 0 θ1 H (fun x => Ray.addIndex (γ1 x) (J x)) := by
  have hrpos : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Ω → PlaneField, H₀ = fun x => moveField ⊤ w 0 (h x) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Ω → ℤ, J = fun x => -⌊(H₀ x) (unitTest ⊤) / p.r⌋ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Ω → PlaneField, H = fun x => N21_2.canon p.r (H₀ x) := ⟨_, rfl⟩
  have hHJ : ∀ x, H x = shift (moveField ⊤ w 0 (h x)) ((J x : ℝ) * p.r) := by
    intro x
    rw [hH, hJ, hH₀]
    rfl
  have hHrep : ∀ x, (reduceField p.r (H x)).rep = H x := by
    intro x
    have e1 : reduceField p.r (H x) = reduceField p.r (H₀ x) := by
      rw [hHJ x, N34_3.reduceField_shift_int, hH₀]
    rw [e1, N21_2.rep_reduce hrpos, hH]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = θ0 * p.σ := ⟨_, rfl⟩
  have hsl := hs0.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true, ← hc] at hsl
  obtain ⟨e, hlaw, -⟩ := hsl
  let Y : Ω → WPField p.r := fun x => reduceField p.r (moveField ⊤ w c (h x))
  have hYm : AEMeasurable Y μ := hlaw.1.snd
  have hYlaw : μ.map Y = wpField p.r := by
    have h1 : (μ.map (fun x => (e x, Y x))).map Prod.snd = μ.map Y :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1
    rw [← h1, show μ.map (fun x => (e x, Y x)) = entrance p from hlaw.2,
      N24_5.map_snd_entrance hp]
  have hQY : ∀ x, reduceField p.r (H x) = (Y x).raise (-c) := by
    intro x
    change _ = (reduceField p.r (moveField ⊤ w c (h x))).raise (-c)
    rw [N29_1.modField_raise_reduce hrpos, hHJ x, N34_3.reduceField_shift_int]
    have h1 := PlaneTurn.moveField_add w 0 c (h x)
    rw [zero_add] at h1
    rw [h1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hraise := N29_1.measurable_modField_raise hrpos (-c)
  have hQ : AEMeasurable (fun x => reduceField p.r (H x)) μ :=
    (hraise.comp_aemeasurable hYm).congr (ae_of_all _ fun x => (hQY x).symm)
  have hQlaw : μ.map (fun x => reduceField p.r (H x)) = wpField p.r := by
    rw [show (fun x => reduceField p.r (H x)) = (fun Z : WPField p.r => Z.raise (-c)) ∘ Y from
      funext hQY, ← AEMeasurable.map_map_of_aemeasurable hraise.aemeasurable hYm, hYlaw,
      N29_1.wpField_map_raise hp]
  have hHm : AEMeasurable H μ :=
    ((N21_2.measurable_rep hrpos).comp_aemeasurable hQ).congr (ae_of_all _ hHrep)
  have hHlaw : HasLawOn μ H (Background.plane p.r).law := by
    refine ⟨hHm, ?_⟩
    rw [N28_3.plane_background_law hp, ← hQlaw,
      AEMeasurable.map_map_of_aemeasurable (N21_2.measurable_rep hrpos).aemeasurable hQ]
    exact Measure.map_congr (ae_of_all _ fun x => (hHrep x).symm)
  have h0' := (N34_3.recenter hp hF hs0 J H hHJ hQ hQlaw hHrep).1
  have h1' := (N34_3.recenter hp hF hs1 J H hHJ hQ hQlaw hHrep).1
  -- canonical samples on the law of the translated field
  obtain ⟨ν, hν⟩ : ∃ ν : Measure PlaneField, ν = μ.map H := ⟨_, rfl⟩
  have hHν : HasLawOn μ H ν := ⟨hHm, hν.symm⟩
  have hmod : ∀ β : ℝ, ν.map (fun g => reduceField p.r (shift g (β * p.σ))) =
      (entrance p).map Prod.snd := by
    intro β
    have hr2 := N29_1.measurable_modField_raise hrpos (β * p.σ)
    have hm : Measurable fun g : PlaneField => reduceField p.r (shift g (β * p.σ)) :=
      (N21_2.measurable_reduce p.r).comp (N25_2.measurable_add_fld _)
    rw [hν, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hHm,
      show (fun g => reduceField p.r (shift g (β * p.σ))) ∘ H =
        (fun Z : WPField p.r => Z.raise (β * p.σ)) ∘ (fun x => reduceField p.r (H x)) from
        funext fun x => (N29_1.modField_raise_reduce hrpos _ _).symm,
      ← AEMeasurable.map_map_of_aemeasurable hr2.aemeasurable hQ, hQlaw,
      N29_1.wpField_map_raise hp, N24_5.map_snd_entrance hp]
  have hentrance : ∀ᵐ y ∂entrance p,
      y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep := by
    have h1 : ∀ᵐ a ∂((entrance p).map Prod.fst), a.generated ∧ Continuous a.X := by
      rw [N24_5.map_fst_entrance hp]
      exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, N28_3.ae_entrance_aligned hp]
      with y hy hal
    exact ⟨hy.1, hy.2, hal⟩
  obtain ⟨S, hS, hSs⟩ := N29_2.exists_plane_samples_of_entrance_index hp hF ν hmod hentrance
  exact ⟨H, J, S, hHlaw, hS, fun φ => raySample_comp (g := id) (S := S φ) hHν (hSs φ), h0', h1'⟩

/-! ### The common seed -/

theorem commonSeed (hf : SameField b k P z θ h γ) (hu : b.U = ⊤) (hz : z 0 = z 1) :
    ∀ᵐ x ∂P, Pairs b.U k z θ (γ x) = ∅ := by
  obtain ⟨hflow, hfits, hP, hh, hsamp⟩ := hf
  haveI := hP
  set p := Seed.flow k 0 0 with hpdef
  have hp : p.good := PlaneTurn.flow_good hflow
  have hrpos : 0 < p.r := N21_2.seed_r_pos hp
  have hb : b = Background.plane p.r := by
    obtain ⟨hvalid, -, hgauge⟩ := hfits
    have hg := hgauge hu
    obtain ⟨U, m, g⟩ := b
    subst hu
    change g = .turns p.r at hg
    rcases hvalid with hproper | ⟨-, hm, -⟩
    · exact absurd rfl hproper.2.1
    · change m = 0 at hm
      subst hm hg
      rfl
  subst hb
  have hk4 : p.q < 4 := hflow.2
  have hturn : (2 * π) * p.σ = p.r := PlaneTurn.flow_turn hflow.1
  have hσ : 0 < p.σ := N28_4.chi_pos28 hflow
  have hdiv : p.r / p.σ = 2 * π := by rw [← hturn]; field_simp
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := by
    have h28 := n28_3 k 0 0 hflow (by have := N28_4.chi_pos28 hflow; linarith)
    exact h28.2.2.2.1
  have hsz : RaySample (.plane p.r) p P (z 0) (θ 1) h (fun x => γ x 1) := by
    rw [hz]; exact hsamp 1
  obtain ⟨H, J, S, hHlaw, hS, hSs, h0, h1⟩ :=
    recentred_pair hp hF hh.1 (hsamp 0) hsz
  -- angles below a full turn
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let φ : Fin 2 → ℝ := fun i => toIcoMod h2π 0 (θ i)
  have hφ : ∀ i, 0 ≤ φ i ∧ φ i < 2 * π := fun i => by
    have h := toIcoMod_mem_Ico h2π 0 (θ i)
    rw [zero_add] at h
    exact h
  have hθ : ∀ i, θ i = φ i + 2 * π * (toIcoDiv h2π 0 (θ i) : ℝ) := fun i => by
    have h := toIcoMod_add_toIcoDiv_zsmul h2π 0 (θ i)
    rw [zsmul_eq_mul] at h
    change θ i = toIcoMod h2π 0 (θ i) + _
    linear_combination -h
  have hfit : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hrpos⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hind : ∀ α β : ℝ, IndependentOver P H (fun x => ![S α (H x), S β (H x)]) := by
    intro α β
    have hG : Measurable (fun g : PlaneField => ![S α g, S β g]) := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact hS α
      · exact hS β
    exact N34_3.independentOver_of_ae_comp hHlaw.1 hG (ae_of_all _ fun x => rfl)
  have core : ∀ α β : ℝ, 0 ≤ α → α < β → β < 2 * π → _ := fun α β hα hαβ hβ =>
    crossPairs_eq_empty_of_angles (p := p) hp hk4 hdiv hfit hP hHlaw (hSs α) (hSs β)
      (hind α β) hα hαβ hβ (z 0)
  have e0 := sample_eq_addIndex hF hturn (hθ 0) h0 (hSs (φ 0))
  have e1 := sample_eq_addIndex hF hturn (hθ 1) h1 (hSs (φ 1))
  -- it is enough to treat the canonical rays
  have main : ∀ᵐ x ∂P, ((Passage.logLine ⊤ (S (φ 0) (H x)) p (φ 0) 0).project (z 0)).crossPairs
      ((Passage.logLine ⊤ (S (φ 1) (H x)) p (φ 1) 0).project (z 0)) = ∅ := by
    rcases lt_trichotomy (φ 0) (φ 1) with hlt | heq | hlt
    · filter_upwards [core _ _ (hφ 0).1 hlt (hφ 1).2] with x hx
      exact hx.2.2.1
    · rw [← heq]
      by_cases h00 : φ 0 = 0
      · filter_upwards [core (φ 0) π (hφ 0).1 (by rw [h00]; exact Real.pi_pos)
          (by linarith [Real.pi_pos])] with x hx
        exact hx.1
      · filter_upwards [core 0 (φ 0) le_rfl (lt_of_le_of_ne (hφ 0).1 (Ne.symm h00))
          (hφ 0).2] with x hx
        exact hx.2.1
    · filter_upwards [core _ _ (hφ 1).1 hlt (hφ 0).2] with x hx
      exact hx.2.2.2
  filter_upwards [main, e0, e1] with x hx ⟨n0, hn0⟩ ⟨n1, hn1⟩
  have back : ∀ (a c : Ray) (n m : ℤ), Ray.addIndex a n = Ray.addIndex c m →
      a = Ray.addIndex c (m - n) := by
    intro a c n m h
    have h' := congrArg (fun r => Ray.addIndex r (-n)) h
    simp only [N34_3.ray_addIndex_addIndex] at h'
    rw [add_neg_cancel, ← sub_eq_add_neg] at h'
    rw [← h']
    funext q
    change a q = (a q).addIndex 0
    generalize a q = e'
    cases e'
    simp [PlaneRay.addIndex]
  have g0 : γ x 0 = Ray.addIndex (S (φ 0) (H x)) (n0 - J x) := back _ _ _ _ hn0
  have g1 : γ x 1 = Ray.addIndex (S (φ 1) (H x)) (n1 - J x) := back _ _ _ _ hn1
  have haround : ∀ u : ℂ, around (⊤ : Window) u = ⊤ := fun u => by
    unfold around
    exact if_pos rfl
  change (((Passage.logLine (around ⊤ (z 0)) (γ x 0) p (θ 0) 0).project (z 0)).crossPairs
    ((Passage.logLine (around ⊤ (z 1)) (γ x 1) p (θ 1) 0).project (z 1))) = ∅
  rw [haround, haround, ← hz, g0, g1, crossPairs_addIndex p (z 0) _ _ _ _ (φ 0) (φ 1)]
  exact hx

end IGBlueprint.Lib.N29_11
