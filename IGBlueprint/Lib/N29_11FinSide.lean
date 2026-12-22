import IGBlueprint.Lib.N29_1SideCross
import IGBlueprint.Lib.N29_11FinLine
import IGBlueprint.Lib.N29_11FinRule

/-!
# Node 29.11: sides of a line and crossings after projection

* `one_side`: a path which is locally on one side at its contacts with a proper line, or stays in
  the line from the contact on, and which stays in the line for ever once it runs along it, lies on
  one closed side (this is `N29_1.oneSided` with the possibility of merging into the line).
* `switched_iff`: crossings after projection by `exp` are directed switches between the sides.
* `XP`: crossings of two paths in positions; `subsingleton_of_sides`, `empty_of_sides`: the count for
  a path which is on one closed side of all lifts of a line but at most one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair LocallyOneSided Switches two_sided)

variable {f b : ℝ → ℂ}

/-- The switching argument between two visits to opposite sides. -/
theorem no_switch_or (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (hloc : ∀ s t, f s = b t → LocallyOneSided f b s t ∨ ∀ r, t ≤ r → b r ∈ range f)
    (harc : ∀ t₁ t₂, t₁ < t₂ → b '' Icc t₁ t₂ ⊆ range f → ∀ r, t₂ ≤ r → b r ∈ range f)
    {S S' : Set ℂ} (hSS : SidePair f S S') {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h0 : b t₀ ∈ S) :
    b t₁ ∉ S' := by
  intro h1
  obtain ⟨hSo, hS'o, hdisj, hcov⟩ := hSS.props hf
  set A := {t | t ∈ Icc t₀ t₁ ∧ b t ∈ S}
  have hAne : A.Nonempty := ⟨t₀, ⟨le_rfl, h01.le⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun t ht => ht.1.2⟩
  set ts := sSup A
  have hts0 : t₀ ≤ ts := le_csSup hAbdd ⟨⟨le_rfl, h01.le⟩, h0⟩
  have hts1 : ts ≤ t₁ := csSup_le hAne fun t ht => ht.1.2
  -- after `ts` the path is off `S`
  have hafter : ∀ t, ts < t → t ≤ t₁ → b t ∉ S := fun t ht ht1 hS =>
    absurd (le_csSup hAbdd ⟨⟨hts0.trans ht.le, ht1⟩, hS⟩) (not_le.2 ht)
  -- visits to `S` just before `ts`
  have hbefore : ∀ ε > 0, ∃ a, ts - ε < a ∧ a ≤ ts ∧ b a ∈ S := by
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hAne (show ts - ε < ts by linarith)
    exact ⟨a, hlt, le_csSup hAbdd ha, ha.2⟩
  have hbtsS : b ts ∉ S := by
    intro hS
    have hlt : ts < t₁ := lt_of_le_of_ne hts1 (fun h => by
      rw [h] at hS; exact Set.disjoint_left.1 hdisj hS h1)
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 (hSo.preimage hb) ts hS
    have := hafter (min (ts + ε / 2) t₁) (lt_min (by linarith) hlt) (min_le_right _ _)
    apply this
    apply hεS
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have := lt_min (show ts < ts + ε / 2 by linarith) hlt
      linarith
    · have := min_le_left (ts + ε / 2) t₁
      linarith
  have hbtsS' : b ts ∉ S' := by
    intro hS'
    obtain ⟨ε, hε, hεS'⟩ := Metric.isOpen_iff.1 (hS'o.preimage hb) ts hS'
    obtain ⟨a, ha1, ha2, haS⟩ := hbefore ε hε
    have : b a ∈ S' := hεS' (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact Set.disjoint_left.1 hdisj haS this
  have hbtsL : b ts ∈ range f := by
    by_contra hL
    exact hbtsS' (hSS.mem hf hL hbtsS)
  obtain ⟨s, hs⟩ := hbtsL
  have hlt1 : ts < t₁ := lt_of_le_of_ne hts1 (fun h => by
    rw [h] at hs; exact hcov.symm ▸ (Set.mem_union_right S h1) |> fun h' => h' ⟨s, hs⟩)
  have h1L : b t₁ ∉ range f := fun h => by
    have : b t₁ ∈ S ∪ S' := Or.inr h1
    rw [hcov] at this
    exact this h
  obtain ⟨φ, hφ, hside⟩ := (hloc s ts hs).resolve_right fun h => h1L (h t₁ hlt1.le)
  obtain ⟨W, hW, Sp, Sm, hpair, hWp⟩ := two_sided hf hφ
  have hbW : ∀ᶠ u in 𝓝 ts, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hs ▸ hW)
  -- the relevant local side and its points near `ts`
  obtain ⟨T, T', hTT, hnear⟩ : ∃ T T' : Set ℂ, SidePair f T T' ∧
      ∀ᶠ u in 𝓝 ts, b u ∈ T ∨ b u ∈ range f := by
    rcases hside with h | h
    · refine ⟨Sp, Sm, hpair, ?_⟩
      filter_upwards [h, hbW] with u hu huW
      rcases eq_or_lt_of_le hu with h0 | hpos
      · exact Or.inr ((hWp _ huW).2.2 h0.symm)
      · exact Or.inl ((hWp _ huW).1 hpos)
    · refine ⟨Sm, Sp, ?_, ?_⟩
      · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      filter_upwards [h, hbW] with u hu huW
      rcases eq_or_lt_of_le hu with h0 | hneg
      · exact Or.inr ((hWp _ huW).2.2 h0)
      · exact Or.inl ((hWp _ huW).2.1 hneg)
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff.1 hnear
  -- before `ts`: the local side is `S`
  obtain ⟨a, ha1, ha2, haS⟩ := hbefore ε hε
  have haT : b a ∈ T := by
    rcases hεn (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) with h | h
    · exact h
    · exact absurd h (fun hL => by
        have : b a ∈ S ∪ S' := Or.inl haS
        rw [hcov] at this
        exact this hL)
  have hTS : T = S := (hTT.eq hf hSS ⟨b a, haT, haS⟩).1
  -- after `ts`: the path runs along the line
  set η := min (ε / 2) (t₁ - ts)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  refine h1L (harc (ts + η / 2) (ts + η) (by linarith) ?_ t₁
    (by have := min_le_right (ε / 2) (t₁ - ts); linarith))
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ts < u := by linarith [hu.1]
  have hu2 : u ≤ t₁ := by have := min_le_right (ε / 2) (t₁ - ts); linarith [hu.2]
  have hu3 : dist u ts < ε := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) (t₁ - ts)
    constructor <;> linarith [hu.1, hu.2]
  rcases hεn hu3 with h | h
  · rw [hTS] at h
    exact absurd h (hafter u hu1 hu2)
  · exact h

/-- **One-sidedness**, with the possibility of merging into the line. -/
theorem one_side (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (hloc : ∀ s t, f s = b t → LocallyOneSided f b s t ∨ ∀ r, t ≤ r → b r ∈ range f)
    (harc : ∀ t₁ t₂, t₁ < t₂ → b '' Icc t₁ t₂ ⊆ range f → ∀ r, t₂ ≤ r → b r ∈ range f) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  have hfr := hf.subset_closure_sides
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 h1
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := not_subset.1 h2
  have huL : b u ∉ range f := fun h => hu (hfr h).1
  have hdL : b d ∉ range f := fun h => hd (hfr h).2
  have huD : b u ∈ downSet f := SidePair.mem hf
    (show SidePair f (upSet f) (downSet f) from Or.inl ⟨rfl, rfl⟩) huL
    (fun h => hu (subset_closure h))
  have hdU : b d ∈ upSet f := SidePair.mem hf
    (show SidePair f (downSet f) (upSet f) from Or.inr ⟨rfl, rfl⟩) hdL
    (fun h => hd (subset_closure h))
  rcases lt_trichotomy u d with hlt | heq | hgt
  · exact no_switch_or hf hb hloc harc (Or.inr ⟨rfl, rfl⟩) hlt huD hdU
  · rw [heq] at huD
    obtain ⟨-, -, hdisj, -⟩ := hf.sides
    exact Set.disjoint_left.1 hdisj hdU huD
  · exact no_switch_or hf hb hloc harc (Or.inl ⟨rfl, rfl⟩) hgt hdU huD

theorem prj_eq {z : ℂ} {s t : ℝ} (h : f s = b t) : prj z f s = prj z b t :=
  congrArg (fun w => Complex.exp w + z) h

/-- The projection of a line is locally a simple arc. -/
theorem locArc_line (hf : ProperLine f) (z : ℂ) (s : ℝ) : LocArc (prj z f) s := by
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 hf.cont.continuousAt 1 one_pos
  have hc : Continuous (prj z f) := (Complex.continuous_exp.comp hf.cont).add continuous_const
  refine ⟨ε / 2, by linarith, hc.continuousOn, fun p hp q hq he => hf.inj ?_⟩
  have hb : ∀ r ∈ Icc (s - ε / 2) (s + ε / 2), f r ∈ Metric.ball (f s) 1 := fun r hr => h (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  exact N29_1.exp_injOn_ball _ (hb p hp) (hb q hq) (add_right_cancel he)


/-! ### Crossings in positions -/

/-- The path `y` crosses `x` at the common point `x s = y t`. -/
def XP (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  x s = y t ∧ ∃ (e : Side) (F : Flattening), F.straight (pass x) s ∧ F.switched e (pass y) t

theorem XP.of_cross {a b : Passage} {q : ℝ × ℝ} (h : q ∈ a.crossPairs b) :
    XP a.pos b.pos q.1 q.2 := by
  obtain ⟨e, hp, F, hF, hs⟩ := h
  exact ⟨hp.2.2, e, F, hF, hs⟩

theorem XP.germ {x x' y y' : ℝ → ℂ} {s s' t t' : ℝ} (hx : Germ x x' s s') (hy : Germ y y' t t')
    (h : XP x y s t) : XP x' y' s' t' := by
  obtain ⟨h0, e, F, hF, hs⟩ := h
  exact ⟨by rw [hx.pos, hy.pos, h0], e, F, (Germ.symm hx).straight hF, switched_germ hy hs⟩

/-- The side of the line from which a crossing in direction `e` comes. -/
def sd1 (f : ℝ → ℂ) (e : Side) : Set ℂ := e.select (upSet f) (downSet f)

theorem pair_sd (f : ℝ → ℂ) (e : Side) : SidePair f (sd1 f e) (sd1 f e.opp) := by
  cases e
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem switched_iff (hf : ProperLine f) (hb : Continuous b) {z : ℂ} {s t : ℝ} (hst : f s = b t)
    {F : Flattening} (hF : F.straight (pass (prj z f)) s) (e : Side) :
    F.switched e (pass (prj z b)) t ↔ Switches b (sd1 f e) (sd1 f e.opp) t := by
  obtain ⟨W, hW, hside⟩ := N29_1.oriented_projected_sides
    (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) (z := z) hf hF
  have hn : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  have key : ∀ e' : Side, ∀ᶠ u in 𝓝 t,
      (0 < F.height e' (pass (prj z b)) u ↔ b u ∈ sd1 f e') := fun e' => by
    filter_upwards [hn] with u hu
    rw [N27_3Fin.height_pos_iff]
    cases e'
    · exact (hside _ hu).1
    · exact (hside _ hu).2
  exact and_congr (frequently_congr (nhdsWithin_le_nhds (key e)))
    (frequently_congr (nhdsWithin_le_nhds (key e.opp)))

/-- A path on one closed side of the line does not cross it. -/
theorem no_cross_of_side (hf : ProperLine f) (hb : Continuous b) {z : ℂ} {s t : ℝ}
    (hst : f s = b t) (hside : range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f)) :
    ¬ ∃ (e : Side) (F : Flattening), F.straight (pass (prj z f)) s ∧
      F.switched e (pass (prj z b)) t := by
  rintro ⟨e, F, hF, hs⟩
  exact N29_1.no_switch_of_closed_side hf hside (pair_sd f e) t ((switched_iff hf hb hst hF e).1 hs)

section Count

variable {M : ℤ → ℝ → ℂ} {z : ℂ}

/-- The lift of a common point of the projections. -/
theorem exists_deck (hM : ∀ i t, M i t = deck i (M 0 t)) {s t : ℝ}
    (h : prj z (M 0) s = prj z b t) : ∃ i, M i s = b t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel (b := z) h).symm
  refine ⟨n, ?_⟩
  rw [hM, hn]
  unfold deck fullTurn
  push_cast; ring

theorem prj_deck (hM : ∀ i t, M i t = deck i (M 0 t)) (i : ℤ) : prj z (M i) = prj z (M 0) := by
  funext t
  show Complex.exp (M i t) + z = _
  rw [hM, N29_1.exp_deck]; rfl

/-- On one closed side of every lift there is no crossing. -/
theorem empty_of_sides (hL : ∀ i, ProperLine (M i)) (hM : ∀ i t, M i t = deck i (M 0 t))
    (hb : Continuous b) (hside : ∀ i, range b ⊆ closure (upSet (M i)) ∨
      range b ⊆ closure (downSet (M i))) (s t : ℝ) : ¬ XP (prj z (M 0)) (prj z b) s t := by
  rintro ⟨h0, h⟩
  obtain ⟨i, hi⟩ := exists_deck hM h0
  rw [← prj_deck hM i] at h
  exact no_cross_of_side (hL i) hb hi (hside i) h

/-- With one exceptional lift there is at most one crossing. -/
theorem subsingleton_of_sides (hL : ∀ i, ProperLine (M i)) (hM : ∀ i t, M i t = deck i (M 0 t))
    (hb : Continuous b) (hloc : ∀ t, LocArc (prj z b) t) {k D : ℝ}
    (hR : ∀ s t, prj z (M 0) s = prj z b t → NR k D (prj z (M 0)) (prj z b) s t) (i₀ : ℤ)
    (hside : ∀ i, i ≠ i₀ → range b ⊆ closure (upSet (M i)) ∨ range b ⊆ closure (downSet (M i))) :
    {q : ℝ × ℝ | XP (prj z (M 0)) (prj z b) q.1 q.2}.Subsingleton := by
  set f := M i₀ with hf
  have hp : prj z f = prj z (M 0) := prj_deck hM i₀
  have key : ∀ s t, XP (prj z (M 0)) (prj z b) s t → f s = b t ∧
      ∃ e, Dir k D e ∧ Switches b (sd1 f e) (sd1 f e.opp) t := by
    rintro s t ⟨h0, h⟩
    obtain ⟨i, hi⟩ := exists_deck hM h0
    by_cases hii : i = i₀
    · subst hii
      refine ⟨hi, ?_⟩
      obtain ⟨e, F, hF, hs⟩ := h
      refine ⟨e, (hR s t h0).dir e F hF hs, ?_⟩
      rw [← hp] at hF
      exact (switched_iff (hL _) hb hi hF e).1 hs
    · rw [← prj_deck hM i] at h
      exact absurd h (no_cross_of_side (hL i) hb hi (hside i hii))
  have harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f := fun u v huv h => by
    obtain ⟨t, -, s, hs, h1⟩ := exists_run (hL i₀) hb hloc huv h
    rw [hp] at h1
    have h2 := hR s t (by rw [← hp]; exact prj_eq hs)
    exact h1.elim h2.out h2.rev
  rintro ⟨s, t⟩ h ⟨s', t'⟩ h'
  obtain ⟨h1, e, h2, h3⟩ := key s t h
  obtain ⟨h1', e', h2', h3'⟩ := key s' t' h'
  obtain rfl := h2.unique h2'
  have hsub := N29_1.switches_subsingleton (hL i₀) hb harc (pair_sd f e) (fun r hr hsw => by
    obtain ⟨u, hu⟩ := hr
    have hpu : prj z f u = prj z b r := prj_eq hu
    have hR' := hR u r (by rw [← hp]; exact hpu)
    obtain ⟨F, hF⟩ := exists_flat (x := prj z f) (s := u) (by
      obtain ⟨d, hd, hc, hi⟩ := locArc_line (hL i₀) z u
      exact ⟨d, hd, hc, hi⟩)
    have h4 : F.switched e.opp (pass (prj z b)) r := by
      refine (switched_iff (hL i₀) hb hu hF e.opp).2 ?_
      have : e.opp.opp = e := by cases e <;> rfl
      rw [this]; exact hsw
    rw [hp] at hF
    have h5 := (hR'.dir e.opp F hF h4).unique h2
    cases e <;> exact Side.noConfusion h5)
  obtain rfl : t = t' := hsub h3 h3'
  obtain rfl : s = s' := (hL i₀).inj (h1.trans h1'.symm)
  rfl

end Count

end IGBlueprint.Lib.N29_11Fin
