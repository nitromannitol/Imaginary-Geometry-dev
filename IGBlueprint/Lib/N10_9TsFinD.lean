import IGBlueprint.Lib.N10_9TsFinB
import IGBlueprint.Lib.N10_9TsFinC

/-!
# Node 10.9: the local test

`Fm`, `Fs`: where a middle or a shield without the wall patterns may be; `ar_half`, `ar_wall`: the shape of the arcs
there. `margin`: a distance on the sphere gives a distance in the logarithmic coordinate. `tests`: the local test whose
accepted views are the good views.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin.Ts

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (exp_bank logPoint_bank)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Shapes -/

/-- The points far from the walls. -/
def Fm (δ : ℝ) : Set Sph := {p | ∃ y ∈ closure Side.left.physicalRay ∪ closure Side.right.physicalRay, dist p y < δ}ᶜ

/-- The points where the shield on the side `s` may be. -/
def Fs (q : Pr) (z : Side → Prop) (s : Side) : Set Sph := if z s then closure s.physicalRay else
  ({p | ∃ y ∈ closure s.opp.physicalRay, dist p y < q.δ} ∪ {p | ∃ n : ℕ, dist p (logPoint (wp s n)) < q.r n})ᶜ

theorem isClosed_Fm (δ : ℝ) : IsClosed (Fm δ) := (isOpen_near _ _).isClosed_compl

theorem isClosed_Fs (q : Pr) (z : Side → Prop) (s : Side) : IsClosed (Fs q z s) := by
  unfold Fs
  split_ifs
  · exact isClosed_closure
  · exact ((isOpen_near _ _).union (isOpen_disks _ _)).isClosed_compl

theorem ar_half {δ : ℝ} (hδ : 0 < δ) {A : ℝ} {ρ : ℕ → ℝ} {c : Curve} (hc : c ∈ Ar A ρ (Fm δ)) : c.trace ⊆ half := by
  intro p hp
  by_contra hn
  obtain ⟨s, hs⟩ := bdry_ray (hc.1.1 hp).1 hn
  refine hc.2 hp ⟨p, ?_, by rw [dist_self]; exact hδ⟩
  cases s
  · exact Or.inl hs
  · exact Or.inr hs

/-- The points of the wall line are dense. -/
theorem no_interval {c : Curve} {s : Side} (h : ∀ n, logPoint (wp s n) ∉ c.trace) : noRealInterval c s := by
  unfold noRealInterval
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hs : 0 < s.sign * x := (interior_subset hx).2
  have hcont : Continuous fun y : ℝ => s.sign * Real.exp y := continuous_const.mul Real.continuous_exp
  have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hU : IsOpen ((fun y : ℝ => s.sign * Real.exp y) ⁻¹' interior (c.realTrace ∩ s.ray)) :=
    isOpen_interior.preimage hcont
  obtain ⟨k, hy⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open hU ⟨Real.log (s.sign * x), by
    show s.sign * Real.exp (Real.log (s.sign * x)) ∈ interior (c.realTrace ∩ s.ray)
    rw [Real.exp_log hs, ← mul_assoc, hss, one_mul]; exact hx⟩
  have h1 : realPt (s.sign * Real.exp (TopologicalSpace.denseSeq ℝ k)) ∈ c.trace := (interior_subset hy).1
  have h2 : ws (2 * k) = TopologicalSpace.denseSeq ℝ k := by
    unfold ws
    rw [ite_eq_left (by omega), one_mul, Nat.mul_div_cancel_left k two_pos]
  refine h (2 * k) ?_
  have h3 : logPoint (wp s (2 * k)) = realPt (s.sign * Real.exp (TopologicalSpace.denseSeq ℝ k)) := by
    show pt (Complex.exp (wp s (2 * k))) = pt _
    rw [exp_bank (s := s) rfl, ← h2]; rfl
  rw [h3]; exact h1

theorem ar_wall (p : Profile) (e : End) {q : Pr} (hq : q.Pos) {A : ℝ} (s : Side) {c : Curve}
    (hc : c ∈ Ar A q.ρS (Fs q (fun s => e.displacement (p.wall s) = 0) s)) : WallShape p e s c := by
  obtain ⟨⟨h1, -⟩, h2⟩ := hc
  have h2 : c.trace ⊆ _ := h2
  unfold Fs at h2
  unfold WallShape
  split_ifs at h2 ⊢ with hz
  · intro x hx
    have h3 := h2 hx
    have h4 := (h1 hx).2
    rw [closure_ray] at h3
    rcases h3 with rfl | rfl | h3
    · exact absurd (Or.inl rfl) h4.2
    · exact absurd (Or.inl rfl) h4.1
    · exact h3
  · refine ⟨disjoint_left.2 fun x hx hx' => h2 hx (Or.inl ⟨x, subset_closure hx', ?_⟩), no_interval fun n hn =>
      h2 hn (Or.inr ⟨n, ?_⟩)⟩
    · rw [dist_self]; exact hq.δ
    · rw [dist_self]; exact hq.r n

/-! ### Distances -/

/-- **The margin.** -/
theorem margin {B δ : ℝ} (hδ : 0 < δ) : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
    (∀ {A : ℝ} {c c' : Curve}, B < A → ¬ Mt c.rep c'.rep (PrP A δ) → separation (inBand B c) (inBand B c') μ) ∧
    ∀ {A : ℝ} {c : Curve}, B < A →
      ¬ Occ c.rep (OnP (NrP A δ (closure Side.left.physicalRay ∪ closure Side.right.physicalRay))) →
      ∀ z ∈ inBand B c, μ ≤ z.im ∧ z.im ≤ π - μ := by
  obtain ⟨μ, hμ, H⟩ := log_dist B (half_pos hδ)
  have hr : ∀ {c : Curve} {z : ℂ}, z ∈ inBand B c → ∃ t : I, c.rep t = logPoint z := fun hz => by
    obtain ⟨t, ht, e⟩ := hz.1.2
    exact ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact e⟩
  refine ⟨min μ 1, lt_min hμ one_pos, min_le_right _ _, fun {A c c'} hA h x hx y hy => ?_, fun {A c} hA h z hz => ?_⟩
  · by_contra hn
    obtain ⟨t, ht⟩ := hr hx
    obtain ⟨t', ht'⟩ := hr hy
    have h1 := H x ⟨hx.1.1, hx.2⟩ y hy.1.1 ((not_le.1 hn).le.trans (min_le_left _ _))
    refine h ⟨t, t', ?_, ?_, ?_⟩
    · rw [ht]; exact Wd_log.2 (lt_of_le_of_lt hx.2 hA)
    · rw [ht']; exact Wd_log.2 (lt_of_le_of_lt hy.2 (by linarith))
    · show dist (c.rep t) (c'.rep t') < δ
      rw [ht, ht']; linarith
  · obtain ⟨t, ht⟩ := hr hz
    have key : ∀ s : Side, min μ 1 ≤ |z.im - bankCoord s| := fun s => by
      by_contra hn
      have h1 := H z ⟨hz.1.1, hz.2⟩ (foot s z) (bank_closed s _) (by
        rw [norm_foot]; exact (not_le.1 hn).le.trans (min_le_left _ _))
      have h2 : logPoint (foot s z) ∈ closure Side.left.physicalRay ∪ closure Side.right.physicalRay := by
        have h3 : logPoint (foot s z) ∈ closure s.physicalRay := subset_closure (logPoint_bank rfl)
        cases s
        · exact Or.inl h3
        · exact Or.inr h3
      have h4 : c.rep t ∈ NrP A δ (closure Side.left.physicalRay ∪ closure Side.right.physicalRay) := by
        rw [ht]; exact ⟨Wd_log.2 (lt_of_le_of_lt hz.2 hA), _, h2, by linarith⟩
      exact h ⟨t, t, t, le_rfl, le_rfl, h4, h4, h4⟩
    have h1 := key .right
    have h2 := key .left
    have e1 : bankCoord .right = 0 := rfl
    have e2 : bankCoord .left = π := rfl
    rw [e1, sub_zero, abs_of_nonneg hz.1.1.1] at h1
    rw [e2, abs_of_nonpos (by linarith [hz.1.1.2])] at h2
    exact ⟨h1, by linarith⟩

/-! ### The test -/

theorem moveHeight_zero (c : Curve) : moveHeight 0 c = c := by
  have e : dl 0 = id := funext fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((Real.exp (-0) : ℝ) : ℂ) * z) = pt z; simp
  show c.map (dl 0) = c
  rw [N61_1.map_eq_ofRaw (f := dl 0) (dil_cont 0) c]
  conv_rhs => rw [← N17_2Chart.ofRaw_rep c]
  congr 1
  ext t
  show dl 0 (c.rep t) = c.rep t
  rw [e]; rfl

/-- **S4: the local test** whose accepted views are the good views. -/
theorem _root_.IGBlueprint.Lib.N10_9Fin.tests (p : Profile) (e : End) {b L : ℝ} (hb : 0 < b) (hL : 10 ≤ L) {n : ℕ} (a : Fin n → ℝ) (q : Pr)
    (hq : q.Pos) (hA : q.A = (b + 1) * L + 1) (hA' : q.A + L ≤ q.A') (hg : q.g = L / 10) (ha : ∀ i, a i ∈ q.Λ)
    (hb1 : (b + 1 / 2) * L ∈ q.Λ) (hb2 : -((b + 1 / 2) * L) ∈ q.Λ) {V : ℝ} (hV : q.A' < V)
    (hV' : ∀ ℓ ∈ q.Λ, |ℓ| + q.g < V) :
    ∃ T : BandTests, T.view = V ∧ T.valid p e b L a ∧
      ∀ (h : ℝ) (v : Visible), (∀ c ∈ ({v.1, v.2.1.1, v.2.1.2, v.2.2} : Set Curve), halfChord c) →
        (v.localView h V ∈ T.accept ↔ Gd q (fun s => e.displacement (p.wall s) = 0) h v) := by
  set z : Side → Prop := fun s => e.displacement (p.wall s) = 0 with hz
  have hbL : 0 < b * L := by positivity
  have hAe : q.A = b * L + L + 1 := by rw [hA]; ring
  have hA0 := hq.A
  have hV0 : 0 < V := by linarith
  have hAA : q.A ≤ q.A' := by linarith
  have hc := continuous_clip hV0
  obtain ⟨P', hP', eP⟩ := push_tr hV0 (isOpen_PM q) (fib_PM hq.g hV0 hAA hV hV')
  choose S' hS' eS using fun s => push_tr hV0 (isOpen_PS q z s) (fib_PS hq.g hV0 hAA hV hV' z s)
  obtain ⟨Q', hQ', eQ⟩ := push_pr hV0 (isOpen_PrP q.A q.δ) (fib_PrP hV0 (by linarith))
  obtain ⟨μ, hμ, hμ1, s1, s2⟩ := margin (B := b * L) hq.δ
  have hB0 : 0 < (b + 1) * L := by positivity
  have hB1 : (b + 1) * L < q.A := by linarith
  have key : ∀ (h : ℝ) (v : Visible), v.localView h V ∈ {v | Gv P' S' Q' v} ↔ Gd q z h v := fun h v =>
    (gv_map hc eP eS eQ (v.map (moveHeight h))).trans gd_iff.symm
  refine ⟨⟨Ar ((b + 1) * L) q.ρM (Fm q.δ), fun s => Ar ((b + 1) * L) q.ρS (Fs q z s), {v | Gv P' S' Q' v}, μ,
    (b + 1) * L, V⟩, rfl, ⟨hμ, by show b * L < (b + 1) * L; linarith, by show (b + 1) * L < V; linarith,
      ar_compact hB0 hq.ρM (isClosed_Fm _), fun _ => ar_half hq.δ, fun s => ⟨ar_compact hB0 hq.ρS (isClosed_Fs _ _ _), fun _ => ar_wall p e hq s⟩,
      measurableSet_gv hP' hS' hQ', fun v => gv_swap, fun v hv hacc => ?_⟩, fun h v _ => key h v⟩
  have hG := gd_iff.1 ((key 0 v).1 hacc)
  have hv0 : v.map (moveHeight 0) = v := by
    show (moveHeight 0 v.1, (moveHeight 0 v.2.1.1, moveHeight 0 v.2.1.2), moveHeight 0 v.2.2) = v
    simp only [moveHeight_zero]
  rw [hv0] at hG
  obtain ⟨⟨g1, g2⟩, g3, ⟨g4, g5⟩, g6⟩ := hG
  have hv1 : halfChord v.1 := hv _ (by simp)
  have hv2 : halfChord v.2.2 := hv _ (by simp)
  have hvl : halfChord v.2.1.1 := hv _ (by simp)
  have hvr : halfChord v.2.1.2 := hv _ (by simp)
  have hBA : b * L < q.A := by linarith
  have arcm : ∀ c : Curve, halfChord c → ¬ Occ c.rep (PM q) → subarcIn (Ar ((b + 1) * L) q.ρM (Fm q.δ)) (b * L) μ c :=
    fun c hc1 hc2 => sub_arc hB0 hB1 (by linarith) (by rw [hg]; linarith) hb1 hb2 hc1 hc2
      (fun x hx hn hx' => hn ⟨hx, hx'⟩) (by rw [hg]; linarith)
  have arcs : ∀ (s : Side) (c : Curve), halfChord c → ¬ Occ c.rep (PS q z s) →
      subarcIn (Ar ((b + 1) * L) q.ρS (Fs q z s)) (b * L) μ c :=
    fun s c hc1 hc2 => sub_arc hB0 hB1 (by linarith) (by rw [hg]; linarith) hb1 hb2 hc1 hc2
      (fun x hx hn => by
        unfold Fs
        split_ifs at hn ⊢
        · by_contra hx'; exact hn ⟨hx, hx'⟩
        · rintro (hx' | hx')
          · exact hn (Or.inl ⟨hx, hx'⟩)
          · exact hn (Or.inr ⟨hx, hx'⟩)) (by rw [hg]; linarith)
  have ret : ∀ (i : Fin n) (c : Curve), ¬ Occ c.rep (RtP q.Λ q.g) → noReturn (a i) (L / 10) c := fun i c hc => by
    rw [← hg]; exact no_ret (ha i) hc
  have rm : ∀ c : Curve, ¬ Occ c.rep (PM q) → ¬ Occ c.rep (RtP q.Λ q.g) := fun c hc h => hc
    (occ_mono (fun x hx => Or.inl (Or.inr hx)) h)
  have rs : ∀ (s : Side) (c : Curve), ¬ Occ c.rep (PS q z s) → ¬ Occ c.rep (RtP q.Λ q.g) := fun s c hc h => hc
    (occ_mono (fun x hx => Or.inl (Or.inr hx)) h)
  have wall : ∀ c : Curve, ¬ Occ c.rep (PM q) → ∀ x ∈ inBand (b * L) c, μ ≤ x.im ∧ x.im ≤ π - μ := fun c hc =>
    s2 hBA fun h => hc (occ_mono (fun x hx => Or.inr hx) h)
  refine ⟨⟨s1 hBA g6, ?_⟩, arcm _ hv1 g1, arcm _ hv2 g2, arcs .left _ hvl (g3 .left), arcs .right _ hvr (g3 .right), ?_⟩
  · rintro c (rfl | rfl)
    · refine ⟨fun x hx y hy => ?_, wall _ g1⟩
      rcases hy with hy | hy
      · exact s1 hBA (g4 .left) x hx y hy
      · exact s1 hBA (g4 .right) x hx y hy
    · refine ⟨fun x hx y hy => ?_, wall _ g2⟩
      rcases hy with hy | hy
      · exact s1 hBA (g5 .left) x hx y hy
      · exact s1 hBA (g5 .right) x hx y hy
  · rintro i c (rfl | rfl | rfl | rfl)
    · exact ret i _ (rm _ g1)
    · exact ret i _ (rs .left _ (g3 .left))
    · exact ret i _ (rs .right _ (g3 .right))
    · exact ret i _ (rm _ g2)

end IGBlueprint.Lib.N10_9Fin.Ts
