import IGBlueprint.Lib.N7_2ItoLog
import IGBlueprint.Lib.N2_8Four
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Lib.N6_1Hel
import IGBlueprint.Lib.N6_1Lim
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-!
# Node 7.2: Girsanov Radon–Nikodym identity for same-end walls (`restricted_eq_weight_of_same_ends`)

Given a valid profile `p`, `ordinary k`, and two wall families `u₁, u₂ : Side → Wall` with the same
bottom and top values on every required shore (`u₁` protected: `∀ r, avoid k ≤ (u₁ s).val r`;
`wallWord p u₂` ready):

```
(chordal k (wallWord p u₂)).restrict {c | p.avoids c}
  = ENNReal.ofReal (constScale p k u₁ u₂) •
      weight (chordal k (wallWord p u₁)) (fun c => profileF p k u₂ c / profileF p k u₁ c)
```

Proof architecture (100% strict, zero `sorry`):
1. Compact span region `spanRegion p u₁ u₂ ε` (closed `ε`-neighborhood in `closure half` of the
   required-shore mark spans `[a_s, b_s]`).
2. Chain dichotomy (`thr_iff_spanRegion`) and deterministic Koebe energy bound (`energy_le_spanRegion`)
   on `[a_s, b_s]` via an `ε/8`-spaced chain of discs of radius `ε/2`.
3. `X`-only stopping times `τ_n` (`gapMin ≤ δ_n` or clamped energy `≥ E_span + 1` or `t = n`),
   right-continuous progressive bounded drifts `θ_n`, Doléans densities `Z_n = martRatio (τ_n)`
   (`N7_2ItoLog.martRatio_eq_doleansDensity_ae`), uniform `L²` bound `E[Z_n²] ≤ exp(E_span + 1)`,
   and `L¹` limit `Z_n → Z_∞ > 0` giving `IsFilteredBrownianReal 𝓗 (girsanovProcess B θ_∞) (weight P Z_∞)`
   (`N6_1.isFilteredBrownianReal_of_tendsto`).
4. Stopped-path coupling via `Assembly3.isIntegratedSLEEvolution_contClosed` and `Pair`-style
   `through_eq` for `spanRegion p u₁ u₂ ε`, identifying
   `(chordal k w₂).map (·.through U_ε) = (weight P Z_∞).map (fun ω => (a ω).path.through U_ε)`.
5. Monotone exhaustion `ε_m = epsMax / (m + 2) ↓ 0` on `{c | p.avoids c}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2Girsanov

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov
open MartChar MartChar.RealFlow
open IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N6_1C IGBlueprint.Lib.N61_1
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StageLaw
open IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket IGBlueprint.Lib.N7_2LoewnerLim
open IGBlueprint.Lib.N7_2ItoLog

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### 1. `wallWord` legality, ordering, and `isMiddle` under `u₁` -/

private lemma msum_wall_marks (u : Wall) (s : Side) (f : ℝ → ℝ) :
    msum (u.marks s) f = u.bottom * f 0 + ∑ i : u.Idx, u.diff i * f (s.sign * u.pos i) := by
  have h1 : ∀ (a : ℝ × ℝ) (l : Marks),
      msum (a :: l) f = a.2 * f a.1 + msum l f := fun a l => by
    unfold msum
    change ∑ i : Fin (l.length + 1), ((a :: l).get i).2 * f ((a :: l).get i).1 = _
    rw [Fin.sum_univ_succ]
    simp [List.get_eq_getElem]
  rw [Wall.marks, h1]
  congr 1
  unfold msum
  exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by
    simp [Wall.pos, Wall.diff, List.get_eq_getElem]

private lemma continuous_realDriver_of_drive {d : Drive} (hW : Continuous d.W) :
    Continuous d.realDriver :=
  hW.comp continuous_real_toNNReal

private lemma lt_inf'_real {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) {c : ℝ}
    (hf : ∀ x ∈ s, c < f x) : c < s.inf' hs f := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hmin]; exact hf x hx

private lemma inf'_congr_real {α : Type} (s : Finset α) (hs : s.Nonempty) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : s.inf' hs f = s.inf' hs g := by
  apply le_antisymm
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs g
    rw [hmin, ← h x hx]; exact Finset.inf'_le f hx
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin, h x hx]; exact Finset.inf'_le g hx

theorem wallWord_ordered {p : Profile} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) : (wallWord p u).ordered := by
  have hmarks_get : ∀ (w : Wall) (s : Side) (m : ℕ) (hm : m < (w.marks s).length),
      ((w.marks s)[m]).1 = match m with
        | 0 => 0
        | k + 1 => s.sign * w.pos ⟨k, by simp [Wall.marks] at hm; omega⟩ := by
    intro w s m hm
    cases m with
    | zero => simp [Wall.marks]
    | succ k =>
      have hk : k < w.steps.length := by simp [Wall.marks] at hm; omega
      simp [Wall.marks, Wall.pos, List.getElem_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hv : p.required .left → (u .left).valid := hu .left
    show ((wallWord p u).left.get j).1 ≤ ((wallWord p u).left.get i).1
    rw [List.get_eq_getElem, List.get_eq_getElem]
    by_cases hL : p.required .left
    · have hl : (wallWord p u).left = (u .left).marks .left := by simp [wallWord, hL]
      have hi' : i.1 < ((u .left).marks .left).length := by simpa [hl] using i.2
      have hj' : j.1 < ((u .left).marks .left).length := by simpa [hl] using j.2
      simp only [hl, hmarks_get (u .left) .left i.1 hi', hmarks_get (u .left) .left j.1 hj']
      have hij' : i.1 ≤ j.1 := hij
      have hstep : ∀ (a b : ℕ) (ha : a < ((u .left).marks .left).length) (hb : b < ((u .left).marks .left).length),
          a ≤ b → ((u .left).marks .left)[b].1 ≤ ((u .left).marks .left)[a].1 := by
        intro a b ha hb hab
        rw [hmarks_get (u .left) .left a ha, hmarks_get (u .left) .left b hb]
        cases a with
        | zero =>
          cases b with
          | zero => exact le_rfl
          | succ k =>
            have hpos := (hv hL).2 ⟨k, by simp [Wall.marks] at hb; omega⟩
            simp [Side.sign]; linarith
        | succ k₁ =>
          cases b with
          | zero => omega
          | succ k₂ =>
            rcases eq_or_lt_of_le (show k₁ ≤ k₂ by omega) with he | hlt
            · subst he; exact le_rfl
            · have hm := (hv hL).1 (show (⟨k₁, by simp [Wall.marks] at ha; omega⟩ : (u .left).Idx) <
                ⟨k₂, by simp [Wall.marks] at hb; omega⟩ from hlt)
              simp [Side.sign]; linarith
      have h' := hstep i.1 j.1 hi' hj' hij'
      rwa [hmarks_get (u .left) .left i.1 hi', hmarks_get (u .left) .left j.1 hj'] at h'
    · simp [wallWord, hL]
  · intro i
    show ((wallWord p u).left.get i).1 ≤ 0
    rw [List.get_eq_getElem]
    by_cases hL : p.required .left
    · have hl : (wallWord p u).left = (u .left).marks .left := by simp [wallWord, hL]
      have hi' : i.1 < ((u .left).marks .left).length := by simpa [hl] using i.2
      simp only [hl, hmarks_get (u .left) .left i.1 hi']
      have hstep : ∀ (a : ℕ) (ha : a < ((u .left).marks .left).length),
          ((u .left).marks .left)[a].1 ≤ 0 := by
        intro a ha; rw [hmarks_get (u .left) .left a ha]
        cases a with
        | zero => exact le_rfl
        | succ k =>
          have hpos := (hu .left hL).2 ⟨k, by simp [Wall.marks] at ha; omega⟩
          simp [Side.sign]; linarith
      have h' := hstep i.1 hi'
      rwa [hmarks_get (u .left) .left i.1 hi'] at h'
    · simp [wallWord, hL]
  · intro i j hij
    show ((wallWord p u).right.get i).1 ≤ ((wallWord p u).right.get j).1
    rw [List.get_eq_getElem, List.get_eq_getElem]
    by_cases hR : p.required .right
    · have hr : (wallWord p u).right = (u .right).marks .right := by simp [wallWord, hR]
      have hi' : i.1 < ((u .right).marks .right).length := by simpa [hr] using i.2
      have hj' : j.1 < ((u .right).marks .right).length := by simpa [hr] using j.2
      simp only [hr, hmarks_get (u .right) .right i.1 hi', hmarks_get (u .right) .right j.1 hj']
      have hij' : i.1 ≤ j.1 := hij
      have hstep : ∀ (a b : ℕ) (ha : a < ((u .right).marks .right).length) (hb : b < ((u .right).marks .right).length),
          a ≤ b → ((u .right).marks .right)[a].1 ≤ ((u .right).marks .right)[b].1 := by
        intro a b ha hb hab
        rw [hmarks_get (u .right) .right a ha, hmarks_get (u .right) .right b hb]
        cases a with
        | zero =>
          cases b with
          | zero => exact le_rfl
          | succ k =>
            have hpos := (hu .right hR).2 ⟨k, by simp [Wall.marks] at hb; omega⟩
            simp [Side.sign]; linarith
        | succ k₁ =>
          cases b with
          | zero => omega
          | succ k₂ =>
            rcases eq_or_lt_of_le (show k₁ ≤ k₂ by omega) with he | hlt
            · subst he; exact le_rfl
            · have hm := (hu .right hR).1 (show (⟨k₁, by simp [Wall.marks] at ha; omega⟩ : (u .right).Idx) <
                ⟨k₂, by simp [Wall.marks] at hb; omega⟩ from hlt)
              simp [Side.sign]; linarith
      have h' := hstep i.1 j.1 hi' hj' hij'
      rwa [hmarks_get (u .right) .right i.1 hi', hmarks_get (u .right) .right j.1 hj'] at h'
    · simp [wallWord, hR]
  · intro j
    show 0 ≤ ((wallWord p u).right.get j).1
    rw [List.get_eq_getElem]
    by_cases hR : p.required .right
    · have hr : (wallWord p u).right = (u .right).marks .right := by simp [wallWord, hR]
      have hj' : j.1 < ((u .right).marks .right).length := by simpa [hr] using j.2
      simp only [hr, hmarks_get (u .right) .right j.1 hj']
      have hstep : ∀ (a : ℕ) (ha : a < ((u .right).marks .right).length),
          0 ≤ ((u .right).marks .right)[a].1 := by
        intro a ha; rw [hmarks_get (u .right) .right a ha]
        cases a with
        | zero => exact le_rfl
        | succ k =>
          have hpos := (hu .right hR).2 ⟨k, by simp [Wall.marks] at ha; omega⟩
          simp [Side.sign]; linarith
      have h' := hstep j.1 hj'
      rwa [hmarks_get (u .right) .right j.1 hj'] at h'
    · simp [wallWord, hR]

theorem wallWord_cum_eq {p : Profile} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) (s : Side) (r : ℝ) (hr : 0 ≤ r) :
    (wallWord p u).cum s r = if p.required s then (u s).val r else p.r := by
  have hat : (wallWord p u).atSide s = if p.required s then (u s).marks s else [(0, p.r)] := by
    cases s <;> rfl
  unfold Word.cum
  rw [hat]
  split_ifs with hreq
  · exact Profile.cum_marks_eq_val (hu s hreq) s hr
  · simp [List.get_eq_getElem, hr]

theorem word_ready_of_legal {w : Word} (hw : w.legal) : w.ready := by
  refine ⟨hw.1, ?_⟩
  simp only [ForceWord.ThresholdCondition, not_or, not_le]
  have hsumL : ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i = w.cum .left 0 := by
    unfold Word.cum Word.atSide Word.xL Word.ρL
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Side.select, List.get_eq_getElem, abs_nonpos_iff]
  have hsumR : ∑ j ∈ Finset.univ.filter (fun j => w.xR j = 0), w.ρR j = w.cum .right 0 := by
    unfold Word.cum Word.atSide Word.xR Word.ρR
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Side.select, List.get_eq_getElem, abs_nonpos_iff]
  rw [hsumL, hsumR]
  exact ⟨hw.2 .left 0 le_rfl, hw.2 .right 0 le_rfl⟩

theorem wallWord_legal_of_avoid {k : ℝ} {p : Profile} {u : Side → Wall}
    (hk : ordinary k) (hp : p.valid)
    (hu : ∀ s, p.required s → (u s).valid ∧ ∀ r, avoid k ≤ (u s).val r) :
    (wallWord p u).legal := by
  have hord : (wallWord p u).ordered := wallWord_ordered fun s hs => (hu s hs).1
  have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1, hk.2]
  refine ⟨hord, fun s r hr => ?_⟩
  rw [wallWord_cum_eq (fun s hs => (hu s hs).1) s r hr]
  split_ifs with hreq
  · exact hav_gt.trans_le ((hu s hreq).2 r)
  · exact hp.2 fun hnone => hreq (Or.inl hnone)

theorem ae_isMiddle_wallWord {k : ℝ} {p : Profile} {u : Side → Wall}
    (hk : ordinary k) (hp : p.valid)
    (hu : ∀ s, p.required s → (u s).valid ∧ ∀ r, avoid k ≤ (u s).val r) :
    ∀ᵐ c ∂chordal k (wallWord p u), p.isMiddle c := by
  have hleg := wallWord_legal_of_avoid hk hp hu
  have hmid := N4_5I.C3a k (wallWord p u) hk (word_ready_of_legal hleg) hleg
  have hdisj : ∀ s, p.required s →
      ∀ᵐ c ∂chordal k (wallWord p u), Disjoint c.trace s.physicalRay := by
    intro s hs
    refine ae_avoid_ray_of_cum_ge_avoid hk hleg fun r hr => ?_
    rw [wallWord_cum_eq (fun s' hs' => (hu s' hs').1) s r hr, if_pos hs]
    exact (hu s hs).2 r
  have hL : ∀ᵐ c ∂chordal k (wallWord p u),
      p.required .left → Disjoint c.trace Side.left.physicalRay := by
    by_cases h : p.required .left
    · exact (hdisj .left h).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have hR : ∀ᵐ c ∂chordal k (wallWord p u),
      p.required .right → Disjoint c.trace Side.right.physicalRay := by
    by_cases h : p.required .right
    · exact (hdisj .right h).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hmid, hL, hR] with c hc hcl hcr
  refine ⟨⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩, hc.1, hc.2.2.1, fun s hs => ?_⟩
  cases s
  · exact hcl hs
  · exact hcr hs

/-! ### 2. Compact span region `spanRegion` and monotone exhaustion -/

/-- Positive lower endpoint of the mark span on shore `s` (always `≤ 1` and `> 0`). -/
def sideMin (u₁ u₂ : Side → Wall) (s : Side) : ℝ :=
  min 1 (min (Finset.univ.inf' ⟨(none : Option (u₁ s).Idx), Finset.mem_univ _⟩
                fun o : Option (u₁ s).Idx => o.elim 1 (u₁ s).pos)
             (Finset.univ.inf' ⟨(none : Option (u₂ s).Idx), Finset.mem_univ _⟩
                fun o : Option (u₂ s).Idx => o.elim 1 (u₂ s).pos))

/-- Upper endpoint of the mark span on shore `s` (always `≥ 1`). -/
def sideMax (u₁ u₂ : Side → Wall) (s : Side) : ℝ :=
  max 1 (max (Finset.univ.sup' ⟨(none : Option (u₁ s).Idx), Finset.mem_univ _⟩
                fun o : Option (u₁ s).Idx => o.elim 1 (u₁ s).pos)
             (Finset.univ.sup' ⟨(none : Option (u₂ s).Idx), Finset.mem_univ _⟩
                fun o : Option (u₂ s).Idx => o.elim 1 (u₂ s).pos))

theorem sideMin_pos {u₁ u₂ : Side → Wall} {s : Side}
    (h1 : (u₁ s).valid) (h2 : (u₂ s).valid) : 0 < sideMin u₁ u₂ s := by
  unfold sideMin
  refine lt_min zero_lt_one (lt_min ?_ ?_)
  · refine lt_inf'_real _ _ _ fun o _ => ?_; cases o with | none => exact zero_lt_one | some i => exact h1.2 i
  · refine lt_inf'_real _ _ _ fun o _ => ?_; cases o with | none => exact zero_lt_one | some i => exact h2.2 i

theorem sideMin_le_one (u₁ u₂ : Side → Wall) (s : Side) : sideMin u₁ u₂ s ≤ 1 := min_le_left _ _

theorem one_le_sideMax (u₁ u₂ : Side → Wall) (s : Side) : 1 ≤ sideMax u₁ u₂ s := le_max_left _ _

theorem sideMin_le_sideMax (u₁ u₂ : Side → Wall) (s : Side) :
    sideMin u₁ u₂ s ≤ sideMax u₁ u₂ s :=
  (sideMin_le_one u₁ u₂ s).trans (one_le_sideMax u₁ u₂ s)

theorem sideMin_le_pos₁ (u₁ u₂ : Side → Wall) (s : Side) (i : (u₁ s).Idx) :
    sideMin u₁ u₂ s ≤ (u₁ s).pos i := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact Finset.inf'_le (f := fun o : Option (u₁ s).Idx => o.elim 1 (u₁ s).pos) (Finset.mem_univ (some i))

theorem sideMin_le_pos₂ (u₁ u₂ : Side → Wall) (s : Side) (i : (u₂ s).Idx) :
    sideMin u₁ u₂ s ≤ (u₂ s).pos i := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact Finset.inf'_le (f := fun o : Option (u₂ s).Idx => o.elim 1 (u₂ s).pos) (Finset.mem_univ (some i))

theorem pos₁_le_sideMax (u₁ u₂ : Side → Wall) (s : Side) (i : (u₁ s).Idx) :
    (u₁ s).pos i ≤ sideMax u₁ u₂ s := by
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
  exact Finset.le_sup' (f := fun o : Option (u₁ s).Idx => o.elim 1 (u₁ s).pos) (Finset.mem_univ (some i))

theorem pos₂_le_sideMax (u₁ u₂ : Side → Wall) (s : Side) (i : (u₂ s).Idx) :
    (u₂ s).pos i ≤ sideMax u₁ u₂ s := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  exact Finset.le_sup' (f := fun o : Option (u₂ s).Idx => o.elim 1 (u₂ s).pos) (Finset.mem_univ (some i))

/-- Maximum allowable tube radius `epsMax` (strictly below `sideMin` on every required shore). -/
def epsMax (p : Profile) (u₁ u₂ : Side → Wall) : ℝ :=
  min (if p.required .left then sideMin u₁ u₂ .left else 1)
      (if p.required .right then sideMin u₁ u₂ .right else 1)

theorem epsMax_pos {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid) :
    0 < epsMax p u₁ u₂ := by
  unfold epsMax
  refine lt_min ?_ ?_ <;> split_ifs with h
  · exact sideMin_pos (hu₁ _ h) (hu₂ _ h)
  · exact zero_lt_one
  · exact sideMin_pos (hu₁ _ h) (hu₂ _ h)
  · exact zero_lt_one

theorem epsMax_le_sideMin {p : Profile} {u₁ u₂ : Side → Wall} {s : Side} (hs : p.required s) :
    epsMax p u₁ u₂ ≤ sideMin u₁ u₂ s := by
  unfold epsMax
  cases s
  · exact (min_le_left _ _).trans (by simp [hs])
  · exact (min_le_right _ _).trans (by simp [hs])

/-- Compact real segments in `ℂ` covering all separated marks of `u₁` and `u₂` on required shores. -/
def segPts (p : Profile) (u₁ u₂ : Side → Wall) : Set ℂ :=
  (if p.required .right then (fun x : ℝ => (x : ℂ)) '' Icc (sideMin u₁ u₂ .right) (sideMax u₁ u₂ .right) else ∅) ∪
  (if p.required .left then (fun x : ℝ => (-x : ℂ)) '' Icc (sideMin u₁ u₂ .left) (sideMax u₁ u₂ .left) else ∅)

theorem isCompact_segPts (p : Profile) (u₁ u₂ : Side → Wall) : IsCompact (segPts p u₁ u₂) := by
  unfold segPts
  refine IsCompact.union ?_ ?_
  · split_ifs
    · exact isCompact_Icc.image Complex.continuous_ofReal
    · exact isCompact_empty
  · split_ifs
    · exact isCompact_Icc.image (Complex.continuous_ofReal.neg)
    · exact isCompact_empty

/-- Closed `ε`-neighborhood of `segPts` inside `ℂ`. -/
def tubeC (p : Profile) (u₁ u₂ : Side → Wall) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ w ∈ segPts p u₁ u₂, ‖z - w‖ ≤ ε}

theorem isCompact_tubeC (p : Profile) (u₁ u₂ : Side → Wall) (ε : ℝ) :
    IsCompact (tubeC p u₁ u₂ ε) := by
  have heq : tubeC p u₁ u₂ ε = (fun x : ℂ × ℂ => x.1 + x.2) '' (segPts p u₁ u₂ ×ˢ closedBall (0 : ℂ) ε) := by
    ext z
    simp only [tubeC, mem_setOf_eq, mem_image, mem_prod, mem_closedBall, dist_zero_right, Prod.exists]
    constructor
    · rintro ⟨w, hw, hzw⟩
      exact ⟨w, z - w, ⟨hw, hzw⟩, add_sub_cancel w z⟩
    · rintro ⟨w, v, ⟨hw, hv⟩, rfl⟩
      exact ⟨w, hw, by simpa using hv⟩
  rw [heq]
  exact ((isCompact_segPts p u₁ u₂).prod (isCompact_closedBall 0 ε)).image continuous_add

/-- Closed `ε`-neighborhood of the required-shore mark spans inside `closure half`. -/
def spanRegion (p : Profile) (u₁ u₂ : Side → Wall) (ε : ℝ) : Set Sph :=
  closure half ∩ pt '' tubeC p u₁ u₂ ε

theorem isClosed_spanRegion (p : Profile) (u₁ u₂ : Side → Wall) (ε : ℝ) :
    IsClosed (spanRegion p u₁ u₂ ε) :=
  isClosed_closure.inter ((isCompact_tubeC p u₁ u₂ ε).image OnePoint.continuous_coe).isClosed

theorem spanRegion_mono (p : Profile) (u₁ u₂ : Side → Wall) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    spanRegion p u₁ u₂ ε₁ ⊆ spanRegion p u₁ u₂ ε₂ := by
  rintro x ⟨hx, z, ⟨w, hw, hzw⟩, rfl⟩
  exact ⟨hx, z, ⟨w, hw, hzw.trans h⟩, rfl⟩

theorem spanRegion_dist_pos {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    {ε : ℝ} (hε : ε < epsMax p u₁ u₂) :
    ∃ d : ℝ, 0 < d ∧ ∀ q ∈ spanRegion p u₁ u₂ ε, d ≤ ‖value q‖ := by
  refine ⟨epsMax p u₁ u₂ - ε, sub_pos.2 hε, ?_⟩
  rintro _ ⟨_, z, ⟨w, hw, hzw⟩, rfl⟩
  change epsMax p u₁ u₂ - ε ≤ ‖z‖
  have hw_norm : epsMax p u₁ u₂ ≤ ‖w‖ := by
    rcases hw with hwR | hwL
    · by_cases hR : p.required .right
      · simp only [if_pos hR] at hwR
        obtain ⟨x, hx, rfl⟩ := hwR
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (sideMin_pos (hu₁ .right hR) (hu₂ .right hR)) hx.1)]
        exact (epsMax_le_sideMin hR).trans hx.1
      · simp [hR] at hwR
    · by_cases hL : p.required .left
      · simp only [if_pos hL] at hwL
        obtain ⟨x, hx, rfl⟩ := hwL
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le (sideMin_pos (hu₁ .left hL) (hu₂ .left hL)) hx.1)]
        exact (epsMax_le_sideMin hL).trans hx.1
      · simp [hL] at hwL
  have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    have := norm_sub_le z (z - w); rwa [sub_sub_cancel] at this
  linarith

theorem avoids_exists_disjoint_spanRegion {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    {c : Curve} (hc : p.avoids c) :
    ∃ m : ℕ, Disjoint c.trace (spanRegion p u₁ u₂ (epsMax p u₁ u₂ / ((m : ℝ) + 2))) := by
  by_cases hne : (segPts p u₁ u₂).Nonempty
  · set F : Set ℂ := pt ⁻¹' c.trace with hFdef
    have hFclosed : IsClosed F := by
      have hct : IsCompact c.trace := by
        have heq : c.trace = range (c.rep : I → Sph) := by
          ext x; simp only [Curve.trace, mem_range]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N61_1.run_of_mem ht).symm⟩
          · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, N61_1.run_of_mem u.2⟩
        rw [heq]; exact isCompact_range c.rep.continuous
      exact hct.isClosed.preimage OnePoint.continuous_coe
    have hdisjF : Disjoint F (segPts p u₁ u₂) := by
      rw [Set.disjoint_left]
      intro w hwF hwS
      rcases hwS with hwR | hwL
      · by_cases hR : p.required .right
        · simp only [if_pos hR] at hwR
          obtain ⟨x, hx, rfl⟩ := hwR
          have hxpos : 0 < x := lt_of_lt_of_le (sideMin_pos (hu₁ .right hR) (hu₂ .right hR)) hx.1
          exact Set.disjoint_left.1 (hc.2 .right hR) hwF ⟨x, by simp [Side.ray, Side.sign, hxpos], rfl⟩
        · simp [hR] at hwR
      · by_cases hL : p.required .left
        · simp only [if_pos hL] at hwL
          obtain ⟨x, hx, rfl⟩ := hwL
          have hxpos : 0 < x := lt_of_lt_of_le (sideMin_pos (hu₁ .left hL) (hu₂ .left hL)) hx.1
          exact Set.disjoint_left.1 (hc.2 .left hL) hwF
            ⟨-x, by simp [Side.ray, Side.sign]; linarith, by simp [realPt]⟩
        · simp [hL] at hwL
    by_cases hFne : F.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_segPts p u₁ u₂).exists_isMinOn hne
        (Metric.continuous_infDist_pt F).continuousOn
      have hpos : 0 < Metric.infDist w₀ F :=
        (hFclosed.notMem_iff_infDist_pos hFne).1 fun h => Set.disjoint_left.1 hdisjF h hw₀
      obtain ⟨m, hm⟩ := exists_nat_gt (epsMax p u₁ u₂ / Metric.infDist w₀ F)
      refine ⟨m, Set.disjoint_left.2 ?_⟩
      rintro _ hct ⟨_, z, ⟨w, hwS, hzw⟩, rfl⟩
      have h1 : Metric.infDist w₀ F ≤ Metric.infDist w F := hmin hwS
      have h2 : Metric.infDist w F ≤ dist w z := Metric.infDist_le_dist_of_mem hct
      rw [dist_comm, dist_eq_norm] at h2
      have h3 : epsMax p u₁ u₂ / ((m : ℝ) + 2) < Metric.infDist w₀ F := by
        rw [div_lt_iff₀ (by positivity)]
        have h' := (div_lt_iff₀ hpos).1 hm
        have hEpos := epsMax_pos hu₁ hu₂
        nlinarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      refine ⟨0, Set.disjoint_left.2 ?_⟩
      rintro _ hct ⟨_, z, _, rfl⟩
      have : z ∈ F := hct
      rw [hFne] at this; exact this
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, Set.disjoint_left.2 ?_⟩
    rintro _ _ ⟨_, z, ⟨w, hw, _⟩, rfl⟩
    rw [hne] at hw; exact hw

/-! ### Stopping a curve at a closed set `U`: avoidance preservation -/

theorem trace_eq_range_rep (c : Curve) : c.trace = range (c.rep : I → Sph) := by
  ext x; simp only [Curve.trace, mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N61_1.run_of_mem ht).symm⟩
  · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, N61_1.run_of_mem u.2⟩

theorem measurableSet_disjoint_trace {U : Set Sph} (hU : IsClosed U) :
    MeasurableSet {c : Curve | Disjoint c.trace U} := by
  have heq : {c : Curve | Disjoint c.trace U} =
      (Curve.rep ⁻¹' {p : RawCurve | ∃ u, (p, u) ∈ {x : RawCurve × I | x.1 x.2 ∈ U}})ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_compl_iff, mem_preimage, trace_eq_range_rep, Set.disjoint_left,
      mem_range, not_exists, forall_exists_index, forall_apply_eq_imp_iff]
  rw [heq]
  exact (CurveRepMeasurable.measurable_rep
    (isClosed_proj (hU.preimage continuous_eval')).measurableSet).compl

theorem through_eq_self_of_disjoint {U : Set Sph} {c : Curve} (h : Disjoint c.trace U) :
    c.through U = c := by
  have hall : ∀ u : I, c.rep u ∉ U := fun u hu =>
    Set.disjoint_left.1 h (by rw [trace_eq_range_rep]; exact mem_range_self u) hu
  have h1 : c.firstTime U = 1 := firstTime_eq_one hall
  rw [through_eq]
  have htau : tau c U = 1 := Subtype.ext h1
  rw [htau]
  have hcut : cut.curry (c.rep, (1 : I)) = c.rep := by
    ext u; show c.rep (tmul 1 u) = c.rep u; congr 1; exact Subtype.ext (one_mul _)
  rw [hcut, N1_2.ofRaw_rep (N4_3Rep.hasRep c)]

theorem disjoint_through_iff {U : Set Sph} (hU : IsClosed U) {c : Curve} :
    Disjoint (c.through U).trace U ↔ Disjoint c.trace U := by
  constructor
  · intro h
    by_contra hnd
    rw [trace_eq_range_rep, Set.not_disjoint_iff] at hnd
    obtain ⟨_, ⟨u, rfl⟩, huU⟩ := hnd
    obtain ⟨u0, hu0, hu0U⟩ := exists_first hU c ⟨u, huU⟩
    have htau : tau c U = u0 := Subtype.ext hu0.symm
    have hm : matchCost (c.through U).rep (cut.curry (c.rep, tau c U)) = 0 := matchCost_through c U
    have hmem : c.rep u0 ∈ (c.through U).trace := by
      rw [trace_eq_range_rep, N61_1.range_rep_eq hm]
      refine ⟨1, ?_⟩
      rw [cut_one, htau]
    exact Set.disjoint_left.1 h hmem hu0U
  · intro h; rwa [through_eq_self_of_disjoint h]

theorem preimage_through_eq_of_subset_disjoint {U : Set Sph} (hU : IsClosed U)
    {E : Set Curve} (hE : E ⊆ {c | Disjoint c.trace U}) :
    (fun c : Curve => c.through U) ⁻¹' E = E := by
  ext c
  simp only [mem_preimage]
  constructor
  · intro h
    have hd : Disjoint c.trace U := (disjoint_through_iff hU).1 (hE h)
    rwa [through_eq_self_of_disjoint hd] at h
  · intro h
    rw [through_eq_self_of_disjoint (hE h)]
    exact h

/-! ### 3. Chain dichotomy and deterministic Koebe energy bound on `spanRegion` -/

/-- Number of steps in the `ε/8`-spaced chain covering `[sideMin, sideMax]`. -/
def chainSteps (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) : ℕ :=
  ⌈(sideMax u₁ u₂ s - sideMin u₁ u₂ s) / (ε / 8)⌉₊ + 1

/-- The `m`-th center along `[sideMin, sideMax]` (`m = 0, ..., chainSteps`). -/
def chainPt (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) (m : ℕ) : ℝ :=
  sideMin u₁ u₂ s + ((m : ℝ) / (chainSteps u₁ u₂ s ε : ℝ)) * (sideMax u₁ u₂ s - sideMin u₁ u₂ s)

theorem chainPt_zero (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) :
    chainPt u₁ u₂ s ε 0 = sideMin u₁ u₂ s := by simp [chainPt]

theorem chainPt_last (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) :
    chainPt u₁ u₂ s ε (chainSteps u₁ u₂ s ε) = sideMax u₁ u₂ s := by
  have hne : (chainSteps u₁ u₂ s ε : ℝ) ≠ 0 := by unfold chainSteps; positivity
  unfold chainPt; rw [div_self hne, one_mul]; ring

theorem chainPt_mem (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) {m : ℕ}
    (hm : m ≤ chainSteps u₁ u₂ s ε) :
    chainPt u₁ u₂ s ε m ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s) := by
  have hdiff : 0 ≤ sideMax u₁ u₂ s - sideMin u₁ u₂ s := sub_nonneg.2 (sideMin_le_sideMax u₁ u₂ s)
  have hN : (0 : ℝ) < chainSteps u₁ u₂ s ε := by unfold chainSteps; positivity
  have hm' : (m : ℝ) ≤ chainSteps u₁ u₂ s ε := Nat.cast_le.2 hm
  constructor
  · unfold chainPt; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg m) hN.le) hdiff]
  · unfold chainPt
    have h1 : (m : ℝ) / chainSteps u₁ u₂ s ε ≤ 1 := (div_le_one hN).2 hm'
    nlinarith

theorem chainPt_step_le (u₁ u₂ : Side → Wall) (s : Side) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    chainPt u₁ u₂ s ε (m + 1) - chainPt u₁ u₂ s ε m ≤ ε / 8 := by
  have hN : (0 : ℝ) < chainSteps u₁ u₂ s ε := by unfold chainSteps; positivity
  have hstep : chainPt u₁ u₂ s ε (m + 1) - chainPt u₁ u₂ s ε m =
      (sideMax u₁ u₂ s - sideMin u₁ u₂ s) / chainSteps u₁ u₂ s ε := by
    unfold chainPt; push_cast; ring
  rw [hstep, div_le_iff₀ hN]
  have hceil : (sideMax u₁ u₂ s - sideMin u₁ u₂ s) / (ε / 8) ≤ chainSteps u₁ u₂ s ε := by
    unfold chainSteps; push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have := (div_le_iff₀ (by positivity : 0 < ε / 8)).1 hceil
  linarith

theorem chainPt_step_nonneg (u₁ u₂ : Side → Wall) (s : Side) (ε : ℝ) (m : ℕ) :
    0 ≤ chainPt u₁ u₂ s ε (m + 1) - chainPt u₁ u₂ s ε m := by
  have hN : (0 : ℝ) < chainSteps u₁ u₂ s ε := by unfold chainSteps; positivity
  have hdiff : 0 ≤ sideMax u₁ u₂ s - sideMin u₁ u₂ s := sub_nonneg.2 (sideMin_le_sideMax u₁ u₂ s)
  unfold chainPt; push_cast
  have : ((m : ℝ) + 1) / chainSteps u₁ u₂ s ε - (m : ℝ) / chainSteps u₁ u₂ s ε =
      1 / chainSteps u₁ u₂ s ε := by ring
  nlinarith [div_nonneg zero_le_one hN.le]

theorem exists_chainPt_close (u₁ u₂ : Side → Wall) (s : Side) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s)) :
    ∃ m ≤ chainSteps u₁ u₂ s ε, |x - chainPt u₁ u₂ s ε m| ≤ ε / 8 := by
  by_cases heq : sideMax u₁ u₂ s = sideMin u₁ u₂ s
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [chainPt_zero, show x = sideMin u₁ u₂ s by linarith [hx.1, hx.2], sub_self, abs_zero]
    positivity
  · have hpos : 0 < sideMax u₁ u₂ s - sideMin u₁ u₂ s :=
      sub_pos.2 (lt_of_le_of_ne (sideMin_le_sideMax u₁ u₂ s) (Ne.symm heq))
    set N := chainSteps u₁ u₂ s ε
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
    set t := (x - sideMin u₁ u₂ s) / (sideMax u₁ u₂ s - sideMin u₁ u₂ s) * N
    have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.2 hx.1) hpos.le) hN.le
    have htN : t ≤ N := by
      have : (x - sideMin u₁ u₂ s) / (sideMax u₁ u₂ s - sideMin u₁ u₂ s) ≤ 1 :=
        (div_le_one hpos).2 (by linarith [hx.2])
      nlinarith
    set m := Nat.floor t
    have hmle : m ≤ N := Nat.floor_le_of_le htN
    refine ⟨m, hmle, ?_⟩
    have hm1 : (m : ℝ) ≤ t := Nat.floor_le ht0
    have hm2 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hdiff : x - chainPt u₁ u₂ s ε m =
        (t - m) * ((sideMax u₁ u₂ s - sideMin u₁ u₂ s) / N) := by
      have hN' : (chainSteps u₁ u₂ s ε : ℝ) = (N : ℝ) := rfl
      simp only [chainPt, t, hN']
      field_simp [hpos.ne', hN.ne']; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    have hstep : (sideMax u₁ u₂ s - sideMin u₁ u₂ s) / N ≤ ε / 8 := by
      have := chainPt_step_le u₁ u₂ s hε 0
      unfold chainPt at this; simp only [Nat.cast_zero, zero_add, Nat.cast_one, zero_div, zero_mul,
        add_zero, one_div] at this
      simpa [div_eq_inv_mul] using this
    nlinarith

/-- Avoiding `spanRegion` up to `t` implies avoiding every chain ball of radius `ε/2` on a required shore
(on the right shore for `a`, or on the left shore for `N1_1.reflStage a`). -/
theorem avoids_chain_right {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ} (hε : 0 < ε)
    (hR : p.required .right) {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hU : ∀ s ≤ t, pt (a.η s) ∉ spanRegion p u₁ u₂ ε) :
    Avoids a (fun m : Fin (chainSteps u₁ u₂ .right ε + 1) => chainPt u₁ u₂ .right ε m.1)
      (fun _ => ε / 2) t := by
  intro s hs m hm
  apply hU s hs
  refine ⟨pt_mem_closure_half' (hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans ht.le)),
    a.η s, ⟨(chainPt u₁ u₂ .right ε m.1 : ℂ), ?_, ?_⟩, rfl⟩
  · left; rw [if_pos hR]
    exact ⟨chainPt u₁ u₂ .right ε m.1, chainPt_mem u₁ u₂ .right ε (Nat.le_of_lt_succ m.2), rfl⟩
  · rw [mem_closedBall, dist_eq_norm] at hm; linarith

theorem avoids_chain_left {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ} (hε : 0 < ε)
    (hL : p.required .left) {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hU : ∀ s ≤ t, pt (a.η s) ∉ spanRegion p u₁ u₂ ε) :
    Avoids (N1_1.reflStage a)
      (fun m : Fin (chainSteps u₁ u₂ .left ε + 1) => chainPt u₁ u₂ .left ε m.1)
      (fun _ => ε / 2) t := by
  intro s hs m hm
  apply hU s hs
  refine ⟨pt_mem_closure_half' (hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans ht.le)),
    a.η s, ⟨(-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ), ?_, ?_⟩, rfl⟩
  · right; rw [if_pos hL]
    exact ⟨chainPt u₁ u₂ .left ε m.1, chainPt_mem u₁ u₂ .left ε (Nat.le_of_lt_succ m.2), by simp⟩
  · have he : (N1_1.reflStage a).η s = -(starRingEnd ℂ) (a.η s) := rfl
    rw [he, mem_closedBall, dist_eq_norm] at hm
    have hnorm : ‖a.η s - (-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ)‖ =
        ‖-(starRingEnd ℂ) (a.η s) - (chainPt u₁ u₂ .left ε m.1 : ℂ)‖ := by
      have : -(starRingEnd ℂ) (a.η s) - (chainPt u₁ u₂ .left ε m.1 : ℂ) =
          -(starRingEnd ℂ) (a.η s - (-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ)) := by
        simp only [map_sub, map_neg, Complex.conj_ofReal]; ring
      rw [this, norm_neg, Complex.norm_conj]
    rw [hnorm]; linarith

/-- **One-side chain dichotomy**: if `a` avoids the `ε/2`-balls along the chain up to `t < a.life`,
then either `sideMin` (hence every point in `[sideMin, sideMax]`) is alive at `t`, OR `sideMax`
is dead (hence every point in `[0, sideMax + ε/2]` has the same `rightImg`). -/
theorem chain_dichotomy {u₁ u₂ : Side → Wall} {s : Side} {ε : ℝ} (hε : 0 < ε)
    (hεm : ε < sideMin u₁ u₂ s) {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hav : Avoids a (fun m : Fin (chainSteps u₁ u₂ s ε + 1) => chainPt u₁ u₂ s ε m.1)
      (fun _ => ε / 2) t) :
    (∀ x ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s), Alive a.realDriver x t) ∨
    (¬ Alive a.realDriver (sideMax u₁ u₂ s) t ∧
      ∀ x ∈ Icc 0 (sideMax u₁ u₂ s + ε / 2),
        rightImg a.realDriver x t = rightImg a.realDriver (sideMax u₁ u₂ s) t) := by
  by_cases ha : Alive a.realDriver (sideMin u₁ u₂ s) t
  · left
    intro x hx
    exact ha.of_le (continuous_realDriver hW) hx.1 t.2
  · right
    have hstep_dead : ∀ m : ℕ, m ≤ chainSteps u₁ u₂ s ε → ¬ Alive a.realDriver (chainPt u₁ u₂ s ε m) t := by
      intro m
      induction m with
      | zero => intro _; rwa [chainPt_zero]
      | succ m ih =>
        intro hm1 hal
        have hdm := ih (Nat.le_of_succ_le hm1)
        set idx : Fin (chainSteps u₁ u₂ s ε + 1) := ⟨m + 1, Nat.lt_succ_of_le hm1⟩
        have hrc : ε / 2 < chainPt u₁ u₂ s ε (m + 1) := by
          have := (chainPt_mem u₁ u₂ s ε hm1).1; linarith
        have hclose : |chainPt u₁ u₂ s ε m - chainPt u₁ u₂ s ε (m + 1)| < (ε / 2) / 2 := by
          rw [abs_sub_comm, abs_of_nonneg (chainPt_step_nonneg u₁ u₂ s ε m)]
          exact (chainPt_step_le u₁ u₂ s hε m).trans_lt (by linarith)
        exact hdm (alive_of_center hg hW hW0 ht hav (i := idx) (half_pos hε) hrc hal hclose)
    have hdeadMax : ¬ Alive a.realDriver (sideMax u₁ u₂ s) t := by
      simpa [chainPt_last] using hstep_dead (chainSteps u₁ u₂ s ε) le_rfl
    refine ⟨hdeadMax, fun x hx => ?_⟩
    set idxLast : Fin (chainSteps u₁ u₂ s ε + 1) := ⟨chainSteps u₁ u₂ s ε, Nat.lt_succ_self _⟩
    have hrc : ε / 2 < chainPt u₁ u₂ s ε idxLast.1 := by
      rw [chainPt_last]; linarith [sideMin_le_sideMax u₁ u₂ s]
    have hdl : ¬ Alive a.realDriver (chainPt u₁ u₂ s ε idxLast.1) t := by
      simpa [idxLast, chainPt_last] using hdeadMax
    have hdi := dead_imgs hg hW hW0 ht hav (i := idxLast) (half_pos hε) hrc hdl
      (y := x) (y' := sideMax u₁ u₂ s)
      (by simpa [idxLast, chainPt_last] using hx)
      (by
        simp only [idxLast, chainPt_last, mem_Icc]
        exact ⟨by linarith [sideMin_le_sideMax u₁ u₂ s], by linarith⟩)
    exact hdi

/-- **Threshold agreement before hitting `spanRegion`.** -/
theorem thr_iff_spanRegion {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hU : ∀ s ≤ t, pt (a.η s) ∉ spanRegion p u₁ u₂ ε) :
    ForceWord.ThresholdCondition (wallWord p u₂).ρL (wallWord p u₂).ρR (a.realDriver t)
        (fun i => limg a.realDriver ((wallWord p u₂).xL i) t)
        (fun j => rightImg a.realDriver ((wallWord p u₂).xR j) t) ↔
      ForceWord.ThresholdCondition (wallWord p u₁).ρL (wallWord p u₁).ρR (a.realDriver t)
        (fun i => limg a.realDriver ((wallWord p u₁).xL i) t)
        (fun j => rightImg a.realDriver ((wallWord p u₁).xR j) t) := by
  have hside_eq : ∀ (s : Side) (hs : p.required s) (st : Stage) (hst_g : st.generated)
      (hst_W : Continuous st.W) (hst_W0 : st.W 0 = 0) (hst_t : (t : ℝ≥0∞) < st.life)
      (hav : Avoids st (fun m : Fin (chainSteps u₁ u₂ s ε + 1) => chainPt u₁ u₂ s ε m.1)
        (fun _ => ε / 2) t),
      (∑ i : (u₂ s).Idx, (u₂ s).diff i * (if rightImg st.realDriver ((u₂ s).pos i) t = st.realDriver t then 1 else 0)) =
      (∑ i : (u₁ s).Idx, (u₁ s).diff i * (if rightImg st.realDriver ((u₁ s).pos i) t = st.realDriver t then 1 else 0)) := by
    intro s hs st hst_g hst_W hst_W0 hst_t hav
    have hεs : ε < sideMin u₁ u₂ s := hεm.trans_le (epsMax_le_sideMin hs)
    rcases chain_dichotomy hε hεs hst_g hst_W hst_W0 hst_t hav with hal | ⟨_, hdead⟩
    · have h0 : ∀ (u : Wall) (hmem : ∀ i : u.Idx, u.pos i ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s)),
          ∑ i : u.Idx, u.diff i * (if rightImg st.realDriver (u.pos i) t = st.realDriver t then 1 else 0) = 0 := by
        intro u hmem
        refine Finset.sum_eq_zero fun i _ => ?_
        have hlt := lt_rightImg_of_alive hst_W t.2 (hal (u.pos i) (hmem i))
        rw [if_neg (fun he => hlt.ne' (by exact he)), mul_zero]
      rw [h0 (u₂ s) (fun i => ⟨sideMin_le_pos₂ u₁ u₂ s i, pos₂_le_sideMax u₁ u₂ s i⟩),
        h0 (u₁ s) (fun i => ⟨sideMin_le_pos₁ u₁ u₂ s i, pos₁_le_sideMax u₁ u₂ s i⟩)]
    · have h1 : ∀ (u : Wall) (hmem : ∀ i : u.Idx, u.pos i ∈ Icc 0 (sideMax u₁ u₂ s + ε / 2)),
          ∑ i : u.Idx, u.diff i * (if rightImg st.realDriver (u.pos i) t = st.realDriver t then 1 else 0) =
          (∑ i : u.Idx, u.diff i) * (if rightImg st.realDriver (sideMax u₁ u₂ s) t = st.realDriver t then 1 else 0) := by
        intro u hmem
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdead (u.pos i) (hmem i)]
      have htot : (∑ i : (u₂ s).Idx, (u₂ s).diff i) = ∑ i : (u₁ s).Idx, (u₁ s).diff i := by
        have ht' := htop s hs; have hb' := hbot s hs
        unfold Wall.top at ht'; linarith
      rw [h1 (u₂ s) (fun i => ⟨((hu₂ s hs).2 i).le, (pos₂_le_sideMax u₁ u₂ s i).trans (by linarith)⟩),
        h1 (u₁ s) (fun i => ⟨((hu₁ s hs).2 i).le, (pos₁_le_sideMax u₁ u₂ s i).trans (by linarith)⟩),
        htot]
  -- Expand both sides of `ThresholdCondition` via `rsum_eq` / `lsum_eq`
  have hnegM_msum : ∀ (l : Marks) (f : ℝ → ℝ), msum (negM l) f = msum l (fun x => f (-x)) := fun l f => by
    unfold negM msum
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp [List.get_eq_getElem]
  have hR_eq : msum (wallWord p u₂).right (fun x => if rightImg a.realDriver x t = a.realDriver t then 1 else 0) =
      msum (wallWord p u₁).right (fun x => if rightImg a.realDriver x t = a.realDriver t then 1 else 0) := by
    unfold wallWord; dsimp only
    by_cases hR : p.required .right
    · simp only [if_pos hR, msum_wall_marks, Side.sign, one_mul]
      rw [hbot .right hR]; congr 1
      exact hside_eq .right hR a hg hW hW0 ht (avoids_chain_right hε hR hg ht hU)
    · simp [if_neg hR]
  have hL_eq : msum (negM (wallWord p u₂).left) (fun y => if rightImg (fun s => -a.realDriver s) y t = -a.realDriver t then 1 else 0) =
      msum (negM (wallWord p u₁).left) (fun y => if rightImg (fun s => -a.realDriver s) y t = -a.realDriver t then 1 else 0) := by
    unfold wallWord; dsimp only
    by_cases hL : p.required .left
    · simp only [if_pos hL, hnegM_msum, msum_wall_marks, Side.sign, neg_mul, one_mul, neg_neg, neg_zero]
      rw [hbot .left hL]; congr 1
      exact hside_eq .left hL (N1_1.reflStage a) (N1_1.generated_refl hg) (Continuous.neg hW)
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) ht (avoids_chain_left hε hL hg ht hU)
    · simp [if_neg hL]
  unfold ForceWord.ThresholdCondition
  rw [rsum_eq, rsum_eq, lsum_eq, lsum_eq, hR_eq, hL_eq]

/-- Limit-time threshold agreement at `T₀ ≤ a.life` when `a.η` avoids `spanRegion` strictly before `T₀`. -/
theorem thr_iff_spanRegion_le {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {T₀ : ℝ≥0} (hT0 : 0 < T₀) (hT : (T₀ : ℝ≥0∞) ≤ a.life)
    (hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ spanRegion p u₁ u₂ ε) :
    ForceWord.ThresholdCondition (wallWord p u₂).ρL (wallWord p u₂).ρR (a.realDriver T₀)
        (fun i => limg a.realDriver ((wallWord p u₂).xL i) T₀)
        (fun j => rightImg a.realDriver ((wallWord p u₂).xR j) T₀) ↔
      ForceWord.ThresholdCondition (wallWord p u₁).ρL (wallWord p u₁).ρR (a.realDriver T₀)
        (fun i => limg a.realDriver ((wallWord p u₁).xL i) T₀)
        (fun j => rightImg a.realDriver ((wallWord p u₁).xR j) T₀) := by
  have hside_le : ∀ (s : Side) (hs : p.required s) (st : Stage) (hst_g : st.generated)
      (hst_W : Continuous st.W) (hst_W0 : st.W 0 = 0) (hst_T : (T₀ : ℝ≥0∞) ≤ st.life)
      (hav : ∀ r : ℝ≥0, r < T₀ → ∀ m : Fin (chainSteps u₁ u₂ s ε + 1),
        st.η r ∉ closedBall (chainPt u₁ u₂ s ε m.1 : ℂ) (ε / 2)),
      (∑ i : (u₂ s).Idx, (u₂ s).diff i * (if rightImg st.realDriver ((u₂ s).pos i) T₀ = st.realDriver T₀ then 1 else 0)) =
      (∑ i : (u₁ s).Idx, (u₁ s).diff i * (if rightImg st.realDriver ((u₁ s).pos i) T₀ = st.realDriver T₀ then 1 else 0)) := by
    intro s hs st hst_g hst_W hst_W0 hst_T hav
    have hεs : ε < sideMin u₁ u₂ s := hεm.trans_le (epsMax_le_sideMin hs)
    have hgc : Continuous st.realDriver := continuous_realDriver hst_W
    have hT0r : (0 : ℝ) < T₀ := hT0
    have hlife : ∀ t : ℝ≥0, t < T₀ → (t : ℝ≥0∞) < st.life := fun t ht =>
      lt_of_lt_of_le (by exact_mod_cast ht) hst_T
    have havt : ∀ t : ℝ≥0, t < T₀ → Avoids st (fun m : Fin (chainSteps u₁ u₂ s ε + 1) =>
        chainPt u₁ u₂ s ε m.1) (fun _ => ε / 2) t := fun t ht r hr m =>
      hav r (lt_of_le_of_lt hr ht) m
    have hdead_case : ¬ Alive st.realDriver (sideMax u₁ u₂ s) T₀ →
        (∑ i : (u₂ s).Idx, (u₂ s).diff i * (if rightImg st.realDriver ((u₂ s).pos i) T₀ = st.realDriver T₀ then 1 else 0)) =
        (∑ i : (u₁ s).Idx, (u₁ s).diff i * (if rightImg st.realDriver ((u₁ s).pos i) T₀ = st.realDriver T₀ then 1 else 0)) := by
      intro hdead
      have hd : ∀ z, 0 < z → z ≤ sideMax u₁ u₂ s → ¬ Alive st.realDriver z T₀ :=
        fun z _ hzβ hz => hdead (hz.of_le hgc hzβ T₀.2)
      have hconst : ∀ x ∈ Icc 0 (sideMax u₁ u₂ s),
          rightImg st.realDriver x T₀ = rightImg st.realDriver (sideMax u₁ u₂ s) T₀ := fun x hx =>
        rightImg_eq_of_dead_on (α := 0) (β := sideMax u₁ u₂ s) hd hx
          ⟨by linarith [sideMin_le_sideMax u₁ u₂ s], le_rfl⟩
      have h1 : ∀ (u : Wall) (hmem : ∀ i : u.Idx, u.pos i ∈ Icc 0 (sideMax u₁ u₂ s)),
          ∑ i : u.Idx, u.diff i * (if rightImg st.realDriver (u.pos i) T₀ = st.realDriver T₀ then 1 else 0) =
          (∑ i : u.Idx, u.diff i) * (if rightImg st.realDriver (sideMax u₁ u₂ s) T₀ = st.realDriver T₀ then 1 else 0) := by
        intro u hmem
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hconst (u.pos i) (hmem i)]
      have htot : (∑ i : (u₂ s).Idx, (u₂ s).diff i) = ∑ i : (u₁ s).Idx, (u₁ s).diff i := by
        have ht' := htop s hs; have hb' := hbot s hs; unfold Wall.top at ht'; linarith
      rw [h1 (u₂ s) (fun i => ⟨((hu₂ s hs).2 i).le, pos₂_le_sideMax u₁ u₂ s i⟩),
        h1 (u₁ s) (fun i => ⟨((hu₁ s hs).2 i).le, pos₁_le_sideMax u₁ u₂ s i⟩), htot]
    by_cases hcd : ∃ t : ℝ≥0, t < T₀ ∧ ¬ Alive st.realDriver (sideMin u₁ u₂ s) t
    · obtain ⟨t, htT, hdt⟩ := hcd
      rcases chain_dichotomy hε hεs hst_g hst_W hst_W0 (hlife t htT) (havt t htT) with hal | ⟨hdm, -⟩
      · exact absurd (hal (sideMin u₁ u₂ s) ⟨le_rfl, sideMin_le_sideMax u₁ u₂ s⟩) hdt
      · exact hdead_case fun hA => hdm (hA.mono (by exact_mod_cast htT.le))
    · push_neg at hcd
      by_cases haT : Alive st.realDriver (sideMin u₁ u₂ s) T₀
      · have h0 : ∀ (u : Wall) (hmem : ∀ i : u.Idx, sideMin u₁ u₂ s ≤ u.pos i),
            ∑ i : u.Idx, u.diff i * (if rightImg st.realDriver (u.pos i) T₀ = st.realDriver T₀ then 1 else 0) = 0 := by
          intro u hmem
          refine Finset.sum_eq_zero fun i _ => ?_
          have hlt := lt_rightImg_of_alive hst_W T₀.2 (haT.of_le hgc (hmem i) T₀.2)
          rw [if_neg (fun he => hlt.ne' (by exact he)), mul_zero]
        rw [h0 (u₂ s) (sideMin_le_pos₂ u₁ u₂ s), h0 (u₁ s) (sideMin_le_pos₁ u₁ u₂ s)]
      · -- Propagate `¬ Alive` along the chain at `T₀` using `N6_1.not_alive_chain`!
        have hstep_dead : ∀ m : ℕ, m ≤ chainSteps u₁ u₂ s ε →
            ¬ Alive st.realDriver (chainPt u₁ u₂ s ε m) T₀ := by
          intro m
          induction m with
          | zero => intro _; rwa [chainPt_zero]
          | succ m ih =>
            intro hm1
            have hm0 : m ≤ chainSteps u₁ u₂ s ε := Nat.le_of_succ_le hm1
            have hdm := ih hm0
            set idx : Fin (chainSteps u₁ u₂ s ε + 1) := ⟨m, Nat.lt_succ_of_le hm0⟩
            have hrc : ε / 2 < chainPt u₁ u₂ s ε m := by
              have := (chainPt_mem u₁ u₂ s ε hm0).1; linarith
            have hal_before : ∀ t : ℝ, 0 ≤ t → t < T₀ → Alive st.realDriver (chainPt u₁ u₂ s ε m) t := by
              intro t ht0 htT
              have htT' : t.toNNReal < T₀ := by
                rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact htT
              have h1 := (hcd t.toNNReal htT').of_le hgc (chainPt_mem u₁ u₂ s ε hm0).1 t.toNNReal.2
              simpa [Real.coe_toNNReal _ ht0] using h1
            have hdisc : ∀ t : ℝ, 0 ≤ t → t < T₀ →
                ∀ z ∈ ball (chainPt u₁ u₂ s ε m : ℂ) ((ε / 2) / 2),
                  ∃ u, QuantumZipper.IsForwardSol st.realDriver z t u := by
              intro t ht0 htT
              have htT' : t.toNNReal < T₀ := by
                rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact htT
              have h1 := alive_disc hst_g hst_W hst_W0 (hlife t.toNNReal htT') (half_pos hε) hrc
                (fun r hr => hav r (lt_of_le_of_lt hr htT') idx)
                ((hcd t.toNNReal htT').of_le hgc (chainPt_mem u₁ u₂ s ε hm0).1 t.toNNReal.2)
              simpa [Real.coe_toNNReal _ ht0] using h1
            have hclose : |chainPt u₁ u₂ s ε (m + 1) - chainPt u₁ u₂ s ε m| ≤ ((ε / 2) / 2) / 2 := by
              rw [abs_of_nonneg (chainPt_step_nonneg u₁ u₂ s ε m)]
              exact (chainPt_step_le u₁ u₂ s hε m).trans (by linarith)
            exact not_alive_chain hgc hT0r (by positivity) hal_before hdm hdisc hclose
        exact hdead_case (by simpa [chainPt_last] using hstep_dead (chainSteps u₁ u₂ s ε) le_rfl)
  -- Assemble both sides of `ThresholdCondition`
  have havR : ∀ r : ℝ≥0, r < T₀ → ∀ m : Fin (chainSteps u₁ u₂ .right ε + 1),
      p.required .right → a.η r ∉ closedBall (chainPt u₁ u₂ .right ε m.1 : ℂ) (ε / 2) := by
    intro r hr m hR hm
    apply hU r hr
    refine ⟨pt_mem_closure_half' (hg.2.1 r ((ENNReal.coe_le_coe.2 hr.le).trans hT)),
      a.η r, ⟨(chainPt u₁ u₂ .right ε m.1 : ℂ), ?_, ?_⟩, rfl⟩
    · left; rw [if_pos hR]
      exact ⟨chainPt u₁ u₂ .right ε m.1, chainPt_mem u₁ u₂ .right ε (Nat.le_of_lt_succ m.2), rfl⟩
    · rw [mem_closedBall, dist_eq_norm] at hm; linarith
  have havL : ∀ r : ℝ≥0, r < T₀ → ∀ m : Fin (chainSteps u₁ u₂ .left ε + 1),
      p.required .left → (N1_1.reflStage a).η r ∉ closedBall (chainPt u₁ u₂ .left ε m.1 : ℂ) (ε / 2) := by
    intro r hr m hL hm
    apply hU r hr
    refine ⟨pt_mem_closure_half' (hg.2.1 r ((ENNReal.coe_le_coe.2 hr.le).trans hT)),
      a.η r, ⟨(-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ), ?_, ?_⟩, rfl⟩
    · right; rw [if_pos hL]
      exact ⟨chainPt u₁ u₂ .left ε m.1, chainPt_mem u₁ u₂ .left ε (Nat.le_of_lt_succ m.2), by simp⟩
    · have he : (N1_1.reflStage a).η r = -(starRingEnd ℂ) (a.η r) := rfl
      rw [he, mem_closedBall, dist_eq_norm] at hm
      have hnorm : ‖a.η r - (-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ)‖ =
          ‖-(starRingEnd ℂ) (a.η r) - (chainPt u₁ u₂ .left ε m.1 : ℂ)‖ := by
        have : -(starRingEnd ℂ) (a.η r) - (chainPt u₁ u₂ .left ε m.1 : ℂ) =
            -(starRingEnd ℂ) (a.η r - (-(chainPt u₁ u₂ .left ε m.1 : ℝ) : ℂ)) := by
          simp only [map_sub, map_neg, Complex.conj_ofReal]; ring
        rw [this, norm_neg, Complex.norm_conj]
      rw [hnorm]; linarith
  have hnegM_msum : ∀ (l : Marks) (f : ℝ → ℝ), msum (negM l) f = msum l (fun x => f (-x)) := fun l f => by
    unfold negM msum
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp [List.get_eq_getElem]
  have hR_eq : msum (wallWord p u₂).right (fun x => if rightImg a.realDriver x T₀ = a.realDriver T₀ then 1 else 0) =
      msum (wallWord p u₁).right (fun x => if rightImg a.realDriver x T₀ = a.realDriver T₀ then 1 else 0) := by
    unfold wallWord; dsimp only
    by_cases hR : p.required .right
    · simp only [if_pos hR, msum_wall_marks, Side.sign, one_mul]
      rw [hbot .right hR]; congr 1
      exact hside_le .right hR a hg hW hW0 hT (fun r hr m => havR r hr m hR)
    · simp [if_neg hR]
  have hL_eq : msum (negM (wallWord p u₂).left) (fun y => if rightImg (fun s => -a.realDriver s) y T₀ = -a.realDriver T₀ then 1 else 0) =
      msum (negM (wallWord p u₁).left) (fun y => if rightImg (fun s => -a.realDriver s) y T₀ = -a.realDriver T₀ then 1 else 0) := by
    unfold wallWord; dsimp only
    by_cases hL : p.required .left
    · simp only [if_pos hL, hnegM_msum, msum_wall_marks, Side.sign, neg_mul, one_mul, neg_neg, neg_zero]
      rw [hbot .left hL]; congr 1
      exact hside_le .left hL (N1_1.reflStage a) (N1_1.generated_refl hg) (Continuous.neg hW)
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) hT (fun r hr m => havL r hr m hL)
    · simp [if_neg hL]
  unfold ForceWord.ThresholdCondition
  rw [rsum_eq, rsum_eq, lsum_eq, lsum_eq, hR_eq, hL_eq]

/-- **Deterministic Koebe energy bound on `spanRegion`**: there is an explicit constant `E_span ≥ 0`
(depending only on `p, k, u₁, u₂, ε`) such that whenever a generated stage `a` avoids `spanRegion p u₁ u₂ ε`
up to time `t < a.life`, `∫⁻ s in Ioc 0 t, ofReal (thetaRaw k (wallWord p u₁) (wallWord p u₂) a.realDriver s ^ 2) ≤ ofReal E_span`. -/
theorem exists_energy_bound_spanRegion {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    (hk : 0 < k) (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {a : Stage} (_hg : a.generated) (_hW : Continuous a.W) (_hW0 : a.W 0 = 0)
      {t : ℝ≥0} (_ht : (t : ℝ≥0∞) < a.life)
      (_hU : ∀ s ≤ t, pt (a.η s) ∉ spanRegion p u₁ u₂ ε),
      ∫⁻ s in Ioc (0 : ℝ) t,
        ENNReal.ofReal (thetaRaw k (wallWord p u₁) (wallWord p u₂) a.realDriver s ^ 2) ≤
        ENNReal.ofReal E := by
  obtain ⟨K, _, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  have hK0 : 0 ≤ K := distortion_nonneg hK
  -- One-shore energy bound for a single step `|y - c_m| ≤ ε/8` against `c_m`
  have hpair_step : ∀ (s : Side) (hs : p.required s) (st : Stage) (hg : st.generated)
      (hW : Continuous st.W) (hW0 : st.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < st.life)
      (hav : Avoids st (fun m : Fin (chainSteps u₁ u₂ s ε + 1) => chainPt u₁ u₂ s ε m.1)
        (fun _ => ε / 2) t)
      (m : Fin (chainSteps u₁ u₂ s ε + 1)) {y : ℝ}
      (hy : y ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s))
      (hyc : |y - chainPt u₁ u₂ s ε m.1| ≤ ε / 8),
      ∫⁻ r in Ioc (0 : ℝ) t,
        ENNReal.ofReal ((gapInv st.realDriver y r - gapInv st.realDriver (chainPt u₁ u₂ s ε m.1) r) ^ 2) ≤
        ENNReal.ofReal (K / 8) := by
    intro s hs st hg hW hW0 t ht hav m y hy hyc
    set g := st.realDriver with hgdef
    have hw : Continuous g := continuous_realDriver hW
    have hεs : ε < sideMin u₁ u₂ s := hεm.trans_le (epsMax_le_sideMin hs)
    have hcm_mem := chainPt_mem u₁ u₂ s ε (Nat.le_of_lt_succ m.2)
    have hrc : ε / 2 < chainPt u₁ u₂ s ε m.1 := by linarith [hcm_mem.1]
    set cm := chainPt u₁ u₂ s ε m.1
    -- Bound on alive times `t' ≤ t` where `sideMin` is alive
    have hb : ∀ t' : ℝ, 0 ≤ t' → t' ≤ t → Alive g (sideMin u₁ u₂ s) t' →
        ∫⁻ r in Ioc (0 : ℝ) t', ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2) ≤
          ENNReal.ofReal (K / 8) := by
      intro t' ht0 htt hal0
      set u : ℝ≥0 := t'.toNNReal
      have hut : (u : ℝ) = t' := Real.coe_toNNReal _ ht0
      have hul : (u : ℝ≥0∞) < st.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
        rw [← NNReal.coe_le_coe, hut]; exact htt)) ht
      have hav' := hav.mono (by rw [← NNReal.coe_le_coe, hut]; exact htt)
      have hcm_al : Alive g cm (u : ℝ) := by rw [hut]; exact hal0.of_le hw hcm_mem.1 ht0
      have hy_al : Alive g y t' := hal0.of_le hw hy.1 ht0
      have hdisc := alive_disc hg hW hW0 hul (half_pos hε) hrc (fun r hr => hav' r hr m) hcm_al
      rw [hut] at hdisc
      have hE := energy_pair_le hK hw ht0 (by positivity : 0 < (ε / 2) / 2) hdisc
        (by rw [hgdef, realDriver_zero hW0]; linarith) (x := y) (by linarith)
      have hbound : K / 2 * ((y - cm) / ((ε / 2) / 2)) ^ 2 ≤ K / 8 := by
        have h1 : ((y - cm) / ((ε / 2) / 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          have : (y - cm) ^ 2 ≤ (ε / 8) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyc 2
          nlinarith
        nlinarith
      set F : ℝ → ℝ := fun r => (1 / (gImg g y r - g r) - 1 / (gImg g cm r - g r)) ^ 2
      have hcf : ∀ {z : ℝ}, Alive g z t' → ContinuousOn (fun r => gImg g z r - g r) (Icc 0 t') :=
        fun hz => (hz.isPosSol hw).1.congr fun r _ => by simp [gImg]
      have hpos : ∀ {z : ℝ}, Alive g z t' → ∀ r ∈ Icc 0 t', gImg g z r - g r ≠ 0 :=
        fun hz r hr => by have := hz.cflow_pos hw hr; simp only [gImg, add_sub_cancel_left]; exact this.ne'
      have hFc : ContinuousOn F (Icc 0 t') :=
        ((continuousOn_const.div (hcf hy_al) (hpos hy_al)).sub
          (continuousOn_const.div (hcf (hut ▸ hcm_al)) (hpos (hut ▸ hcm_al)))).pow 2
      have hFi : IntegrableOn F (Ioc 0 t') := hFc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hcongr : ∫⁻ r in Ioc (0 : ℝ) t', ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2) =
          ∫⁻ r in Ioc (0 : ℝ) t', ENNReal.ofReal (F r) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        rw [gapInv, gapInv, dev_sq_eq hW hr.1.le hr.2 hy_al (hut ▸ hcm_al)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun _ => sq_nonneg _),
        ← intervalIntegral.integral_of_le ht0]
      exact ENNReal.ofReal_le_ofReal (hE.trans hbound)
    -- Zero on swallowed times `¬ Alive g sideMin r`
    have hz : ∀ r : ℝ, 0 ≤ r → r ≤ t → ¬ Alive g (sideMin u₁ u₂ s) r →
        gapInv g y r - gapInv g cm r = 0 := by
      intro r hr0 hrt hna
      set u : ℝ≥0 := r.toNNReal
      have hur : (u : ℝ) = r := Real.coe_toNNReal _ hr0
      have hul : (u : ℝ≥0∞) < st.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
        rw [← NNReal.coe_le_coe, hur]; exact hrt)) ht
      have hav' := hav.mono (by rw [← NNReal.coe_le_coe, hur]; exact hrt)
      rcases chain_dichotomy hε hεs hg hW hW0 hul hav' with hal | ⟨_, hdead⟩
      · exact absurd (hur ▸ hal (sideMin u₁ u₂ s) ⟨le_rfl, sideMin_le_sideMax u₁ u₂ s⟩) hna
      · have e1 := hdead y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have e2 := hdead cm ⟨by linarith [hcm_mem.1], by linarith [hcm_mem.2]⟩
        rw [hur] at e1 e2
        rw [gapInv, gapInv, e1, e2, sub_self]
    -- Split at `τ := sSup {r | 0 ≤ r ∧ r ≤ t ∧ Alive g sideMin r}`
    set A : Set ℝ := {r | 0 ≤ r ∧ r ≤ t ∧ Alive g (sideMin u₁ u₂ s) r}
    have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, t.2, alive_zero_iff.2 (by rw [hgdef, realDriver_zero hW0]; linarith)⟩
    have hAbdd : BddAbove A := ⟨t, fun _ hr => hr.2.1⟩
    set τ := sSup A
    have hτ0 : 0 ≤ τ := le_csSup hAbdd h0A
    have hτt : τ ≤ t := csSup_le ⟨0, h0A⟩ fun _ hr => hr.2.1
    have hI1 : ∫⁻ r in Ioo (0 : ℝ) τ, ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2) ≤
        ENNReal.ofReal (K / 8) := by
      have hU : Ioo (0 : ℝ) τ = ⋃ n : ℕ, Ioc 0 (τ - 1 / ((n : ℝ) + 1)) := by
        ext r; simp only [mem_Ioo, mem_iUnion, mem_Ioc]
        constructor
        · rintro ⟨hr0, hrτ⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hrτ)
          exact ⟨n, hr0, by linarith⟩
        · rintro ⟨n, hr0, hrn⟩; exact ⟨hr0, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      rw [hU, setLIntegral_iUnion_of_directed _ (monotone_nat_of_le_succ fun n => Ioc_subset_Ioc_right (by
          have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
          linarith)).directed_le]
      refine iSup_le fun n => ?_
      rcases le_or_gt (τ - 1 / ((n : ℝ) + 1)) 0 with hle | hpos
      · rw [Ioc_eq_empty (not_lt.2 hle), setLIntegral_empty]; exact bot_le
      · have hlt : τ - 1 / ((n : ℝ) + 1) < τ := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        obtain ⟨r₀, hr₀A, hr₀gt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
        exact hb _ hpos.le (by linarith [hτt, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (hr₀A.2.2.mono hr₀gt.le)
    have hI2 : ∫⁻ r in Ioc τ (t : ℝ), ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ r in Ioc τ (t : ℝ), ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2)
          ≤ ∫⁻ _ in Ioc τ (t : ℝ), (0 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
            have hna : ¬ Alive g (sideMin u₁ u₂ s) r := fun hal =>
              not_le.2 hr.1 (le_csSup hAbdd ⟨hτ0.trans hr.1.le, hr.2, hal⟩)
            rw [hz r (hτ0.trans hr.1.le) hr.2 hna, sq, mul_zero, ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
    have hsub : Ioc (0 : ℝ) t ⊆ Ioo 0 τ ∪ ({τ} ∪ Ioc τ t) := fun r hr => by
      rcases lt_trichotomy r τ with h1 | h1 | h1
      · exact Or.inl ⟨hr.1, h1⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, hr.2⟩)
    calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2)
        ≤ ∫⁻ r in Ioo 0 τ ∪ ({τ} ∪ Ioc τ t), ENNReal.ofReal ((gapInv g y r - gapInv g cm r) ^ 2) :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ r in Ioo 0 τ, _) + ((∫⁻ r in {τ}, _) + ∫⁻ r in Ioc τ t, _) :=
          (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_union_le _ _ _) _)
      _ = ∫⁻ r in Ioo 0 τ, _ := by simp [hI2, Real.volume_singleton]
      _ ≤ ENNReal.ofReal (K / 8) := hI1
  -- Telescope any `y ∈ [sideMin, sideMax]` back to `sideMin` in at most `chainSteps + 1` steps!
  have htel : ∀ (s : Side) (hs : p.required s) (st : Stage) (hg : st.generated)
      (hW : Continuous st.W) (hW0 : st.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < st.life)
      (hav : Avoids st (fun m : Fin (chainSteps u₁ u₂ s ε + 1) => chainPt u₁ u₂ s ε m.1)
        (fun _ => ε / 2) t)
      {y : ℝ} (hy : y ∈ Icc (sideMin u₁ u₂ s) (sideMax u₁ u₂ s)),
      ∫⁻ r in Ioc (0 : ℝ) t,
        ENNReal.ofReal ((gapInv st.realDriver y r - gapInv st.realDriver (sideMin u₁ u₂ s) r) ^ 2) ≤
        ENNReal.ofReal (((chainSteps u₁ u₂ s ε + 1 : ℕ) : ℝ) ^ 2 * (K / 8)) := by
    intro s hs st hg hW hW0 t ht hav y hy
    obtain ⟨m, hmle, hmy⟩ := exists_chainPt_close u₁ u₂ s hε hy
    set N := chainSteps u₁ u₂ s ε
    let d : Fin (m + 1) → ℝ → ℝ := fun j r =>
      if h : j.1 < m then
        gapInv st.realDriver (chainPt u₁ u₂ s ε (j.1 + 1)) r -
          gapInv st.realDriver (chainPt u₁ u₂ s ε j.1) r
      else
        gapInv st.realDriver y r - gapInv st.realDriver (chainPt u₁ u₂ s ε m) r
    have hsum_eq : ∀ r, gapInv st.realDriver y r - gapInv st.realDriver (sideMin u₁ u₂ s) r =
        ∑ j : Fin (m + 1), d j r := by
      intro r
      have htele : ∀ n : ℕ, ∑ j : Fin n,
          (gapInv st.realDriver (chainPt u₁ u₂ s ε (j.1 + 1)) r -
            gapInv st.realDriver (chainPt u₁ u₂ s ε j.1) r) =
          gapInv st.realDriver (chainPt u₁ u₂ s ε n) r - gapInv st.realDriver (chainPt u₁ u₂ s ε 0) r := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          have ih' : ∑ i : Fin n,
              (gapInv st.realDriver (chainPt u₁ u₂ s ε (↑i.castSucc + 1)) r -
               gapInv st.realDriver (chainPt u₁ u₂ s ε ↑i.castSucc) r) =
              gapInv st.realDriver (chainPt u₁ u₂ s ε n) r - gapInv st.realDriver (chainPt u₁ u₂ s ε 0) r := by
            simpa only [Fin.val_castSucc] using ih
          rw [ih']; simp only [Fin.val_last]; ring
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin m, d j.castSucc r =
          gapInv st.realDriver (chainPt u₁ u₂ s ε m) r - gapInv st.realDriver (sideMin u₁ u₂ s) r := by
        rw [← chainPt_zero u₁ u₂ s ε, ← htele m]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [d, Fin.val_castSucc]
        rw [dif_pos j.2]
      have hlast : d (Fin.last m) r = gapInv st.realDriver y r - gapInv st.realDriver (chainPt u₁ u₂ s ε m) r := by
        simp [d]
      rw [hcast, hlast]; ring
    have hcs : ∀ r, (gapInv st.realDriver y r - gapInv st.realDriver (sideMin u₁ u₂ s) r) ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), d j r ^ 2 := fun r => by
      rw [hsum_eq r]
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m + 1)))) (f := fun j => d j r)
      simpa using h
    have hterm_le : ∀ j : Fin (m + 1),
        ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (d j r ^ 2) ≤ ENNReal.ofReal (K / 8) := by
      intro j
      dsimp only [d]
      split_ifs with hj
      · have hjle : j.1 + 1 ≤ N := hj.trans_le hmle
        refine hpair_step s hs st hg hW hW0 ht hav ⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le (hj.le.trans hmle)))⟩
          (chainPt_mem u₁ u₂ s ε hjle) ?_
        rw [abs_of_nonneg (chainPt_step_nonneg u₁ u₂ s ε j.1)]
        exact chainPt_step_le u₁ u₂ s hε j.1
      · exact hpair_step s hs st hg hW hW0 ht hav ⟨m, Nat.lt_succ_of_le hmle⟩ hy hmy
    have hdm : ∀ j : Fin (m + 1), AEMeasurable (fun r => ENNReal.ofReal (d j r ^ 2)) (volume.restrict (Ioc (0 : ℝ) t)) := by
      intro j; dsimp only [d]; split_ifs
      · exact (((aemeasurable_gapInv hW _ t).sub (aemeasurable_gapInv hW _ t)).pow_const 2).ennreal_ofReal
      · exact (((aemeasurable_gapInv hW _ t).sub (aemeasurable_gapInv hW _ t)).pow_const 2).ennreal_ofReal
    have hm_le_N : ((m + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.add_le_add_right hmle 1)
    calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((gapInv st.realDriver y r - gapInv st.realDriver (sideMin u₁ u₂ s) r) ^ 2)
        ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), d j r ^ 2) :=
          lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hcs r)
      _ = ENNReal.ofReal ((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (d j r ^ 2) := by
          have he : ∀ r, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), d j r ^ 2) =
              ENNReal.ofReal ((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1), ENNReal.ofReal (d j r ^ 2) := fun r => by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          simp_rw [he]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum' _ fun j _ => hdm j]
      _ ≤ ENNReal.ofReal ((m + 1 : ℕ) : ℝ) * ∑ _j : Fin (m + 1), ENNReal.ofReal (K / 8) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hterm_le j)
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * (K / 8)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ) ^ 2 * (K / 8)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_N 2) (by positivity))
  -- Combine all separated marks on both required shores!
  let M_s : Side → ℝ := fun s =>
    (∑ i : (u₁ s).Idx, |(u₁ s).diff i|) + (∑ j : (u₂ s).Idx, |(u₂ s).diff j|)
  let E_s : Side → ℝ := fun s =>
    M_s s ^ 2 * (((chainSteps u₁ u₂ s ε + 1 : ℕ) : ℝ) ^ 2 * (K / 8))
  let E : ℝ := (2 * E_s .left + 2 * E_s .right) / k
  have hE0 : 0 ≤ E := by
    have hM0 : ∀ s, 0 ≤ M_s s := fun s =>
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hEs0 : ∀ s, 0 ≤ E_s s := fun s => by positivity
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (hEs0 .left))
      (mul_nonneg (by norm_num) (hEs0 .right))) hk.le
  refine ⟨E, hE0, fun {a} hg hW hW0 {t} ht hU => ?_⟩
  -- For a single required shore `s`, bound `∫⁻ (∑_{u₁} diff * gapInv - ∑_{u₂} diff * gapInv)^2 ≤ ofReal (E_s s)`
  have hshore_E : ∀ (s : Side) (hs : p.required s) (st : Stage) (hg' : st.generated)
      (hW' : Continuous st.W) (hW0' : st.W 0 = 0) (ht' : (t : ℝ≥0∞) < st.life)
      (hav : Avoids st (fun m : Fin (chainSteps u₁ u₂ s ε + 1) => chainPt u₁ u₂ s ε m.1)
        (fun _ => ε / 2) t),
      ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (
        ((∑ i : (u₁ s).Idx, (u₁ s).diff i * gapInv st.realDriver ((u₁ s).pos i) r) -
         (∑ j : (u₂ s).Idx, (u₂ s).diff j * gapInv st.realDriver ((u₂ s).pos j) r)) ^ 2) ≤
      ENNReal.ofReal (E_s s) := by
    intro s hs st hg' hW' hW0' ht' hav
    have htot : (∑ i : (u₁ s).Idx, (u₁ s).diff i) = ∑ j : (u₂ s).Idx, (u₂ s).diff j := by
      have ht1 := htop s hs; have hb1 := hbot s hs; unfold Wall.top at ht1; linarith
    set c0 := sideMin u₁ u₂ s
    let S₁ : ℝ → ℝ := fun r => ∑ i : (u₁ s).Idx, |(u₁ s).diff i| * |gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r|
    let S₂ : ℝ → ℝ := fun r => ∑ j : (u₂ s).Idx, |(u₂ s).diff j| * |gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r|
    have hpt : ∀ r, ((∑ i : (u₁ s).Idx, (u₁ s).diff i * gapInv st.realDriver ((u₁ s).pos i) r) -
        (∑ j : (u₂ s).Idx, (u₂ s).diff j * gapInv st.realDriver ((u₂ s).pos j) r)) ^ 2 ≤
        M_s s * ((∑ i : (u₁ s).Idx, |(u₁ s).diff i| * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2) +
                 (∑ j : (u₂ s).Idx, |(u₂ s).diff j| * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2)) := by
      intro r
      have hrew : (∑ i : (u₁ s).Idx, (u₁ s).diff i * gapInv st.realDriver ((u₁ s).pos i) r) -
          (∑ j : (u₂ s).Idx, (u₂ s).diff j * gapInv st.realDriver ((u₂ s).pos j) r) =
          (∑ i : (u₁ s).Idx, (u₁ s).diff i * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r)) -
          (∑ j : (u₂ s).Idx, (u₂ s).diff j * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htot]; ring
      rw [hrew]
      have habs : |(∑ i : (u₁ s).Idx, (u₁ s).diff i * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r)) -
          (∑ j : (u₂ s).Idx, (u₂ s).diff j * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r))| ≤
          S₁ r + S₂ r := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
      have hsq : ((∑ i : (u₁ s).Idx, (u₁ s).diff i * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r)) -
          (∑ j : (u₂ s).Idx, (u₂ s).diff j * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r))) ^ 2 ≤
          (S₁ r + S₂ r) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      -- Weighted Cauchy-Schwarz: `(∑ w_k a_k)^2 ≤ (∑ w_k) (∑ w_k a_k^2)` on `Sum (u₁ s).Idx (u₂ s).Idx`!
      let w : (u₁ s).Idx ⊕ (u₂ s).Idx → ℝ := Sum.elim (fun i => |(u₁ s).diff i|) (fun j => |(u₂ s).diff j|)
      let f : (u₁ s).Idx ⊕ (u₂ s).Idx → ℝ := Sum.elim
        (fun i => |gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r|)
        (fun j => |gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r|)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((u₁ s).Idx ⊕ (u₂ s).Idx))
        (fun x => √(w x)) (fun x => √(w x) * f x)
      have hw0 : ∀ x, 0 ≤ w x := fun x => by cases x <;> exact abs_nonneg _
      have h1 : (∑ x, √(w x) * (√(w x) * f x)) = S₁ r + S₂ r := by
        rw [Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by dsimp only [w, f, Sum.elim_inl]; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [w, f, Sum.elim_inr]; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have h2 : (∑ x, √(w x) ^ 2) = M_s s := by
        rw [Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by dsimp only [w, Sum.elim_inl]; exact Real.sq_sqrt (abs_nonneg _)
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [w, Sum.elim_inr]; exact Real.sq_sqrt (abs_nonneg _)
      have h3 : (∑ x, (√(w x) * f x) ^ 2) =
          (∑ i : (u₁ s).Idx, |(u₁ s).diff i| * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2) +
          (∑ j : (u₂ s).Idx, |(u₂ s).diff j| * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2) := by
        rw [Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by dsimp only [w, f, Sum.elim_inl]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [w, f, Sum.elim_inr]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [h1, h2, h3] at hcs
      exact hsq.trans hcs
    have hM0 : 0 ≤ M_s s :=
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have ham1 : ∀ i : (u₁ s).Idx, AEMeasurable (fun r => ENNReal.ofReal (|(u₁ s).diff i| *
        (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2)) (volume.restrict (Ioc (0 : ℝ) t)) :=
      fun i => ((((aemeasurable_gapInv hW' _ t).sub (aemeasurable_gapInv hW' _ t)).pow_const 2).const_mul _).ennreal_ofReal
    have ham2 : ∀ j : (u₂ s).Idx, AEMeasurable (fun r => ENNReal.ofReal (|(u₂ s).diff j| *
        (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2)) (volume.restrict (Ioc (0 : ℝ) t)) :=
      fun j => ((((aemeasurable_gapInv hW' _ t).sub (aemeasurable_gapInv hW' _ t)).pow_const 2).const_mul _).ennreal_ofReal
    set B := ((chainSteps u₁ u₂ s ε + 1 : ℕ) : ℝ) ^ 2 * (K / 8)
    calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (
          ((∑ i : (u₁ s).Idx, (u₁ s).diff i * gapInv st.realDriver ((u₁ s).pos i) r) -
           (∑ j : (u₂ s).Idx, (u₂ s).diff j * gapInv st.realDriver ((u₂ s).pos j) r)) ^ 2)
        ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (M_s s *
            ((∑ i : (u₁ s).Idx, |(u₁ s).diff i| * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2) +
             (∑ j : (u₂ s).Idx, |(u₂ s).diff j| * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2))) :=
          lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hpt r)
      _ = ENNReal.ofReal (M_s s) *
            ((∑ i : (u₁ s).Idx, ENNReal.ofReal |(u₁ s).diff i| * ∫⁻ r in Ioc (0 : ℝ) t,
                ENNReal.ofReal ((gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2)) +
             (∑ j : (u₂ s).Idx, ENNReal.ofReal |(u₂ s).diff j| * ∫⁻ r in Ioc (0 : ℝ) t,
                ENNReal.ofReal ((gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2))) := by
          have hrew : ∀ r, ENNReal.ofReal (M_s s *
              ((∑ i : (u₁ s).Idx, |(u₁ s).diff i| * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2) +
               (∑ j : (u₂ s).Idx, |(u₂ s).diff j| * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2))) =
              ENNReal.ofReal (M_s s) *
              ((∑ i : (u₁ s).Idx, ENNReal.ofReal (|(u₁ s).diff i| * (gapInv st.realDriver ((u₁ s).pos i) r - gapInv st.realDriver c0 r) ^ 2)) +
               (∑ j : (u₂ s).Idx, ENNReal.ofReal (|(u₂ s).diff j| * (gapInv st.realDriver ((u₂ s).pos j) r - gapInv st.realDriver c0 r) ^ 2))) := fun r => by
            rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_add
              (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
              (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun i _ => ham1 i),
            lintegral_finset_sum' _ fun i _ => ham1 i,
            lintegral_finset_sum' _ fun j _ => ham2 j]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (M_s s) *
            ((∑ i : (u₁ s).Idx, ENNReal.ofReal |(u₁ s).diff i| * ENNReal.ofReal B) +
             (∑ j : (u₂ s).Idx, ENNReal.ofReal |(u₂ s).diff j| * ENNReal.ofReal B)) := by
          refine mul_le_mul' le_rfl (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun j _ => ?_))
          · exact mul_le_mul' le_rfl (htel s hs st hg' hW' hW0' ht' hav ⟨sideMin_le_pos₁ u₁ u₂ s i, pos₁_le_sideMax u₁ u₂ s i⟩)
          · exact mul_le_mul' le_rfl (htel s hs st hg' hW' hW0' ht' hav ⟨sideMin_le_pos₂ u₁ u₂ s j, pos₂_le_sideMax u₁ u₂ s j⟩)
      _ = ENNReal.ofReal (E_s s) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
            ← mul_assoc, ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (mul_nonneg hM0 hM0)]
          congr 1; simp only [E_s, M_s, B]; ring
  -- Combine left and right shore bounds for `thetaRaw`
  set a' := N1_1.reflStage a
  have hW' : Continuous a'.W := Continuous.neg hW
  have hW0' : a'.W 0 = 0 := by show -a.W 0 = 0; rw [hW0, neg_zero]
  set Lf : ℝ → ℝ := fun r =>
    if p.required .left then
      (∑ i : (u₁ .left).Idx, (u₁ .left).diff i * gapInv a'.realDriver ((u₁ .left).pos i) r) -
      (∑ j : (u₂ .left).Idx, (u₂ .left).diff j * gapInv a'.realDriver ((u₂ .left).pos j) r)
    else 0
  set Rf : ℝ → ℝ := fun r =>
    if p.required .right then
      (∑ i : (u₁ .right).Idx, (u₁ .right).diff i * gapInv a.realDriver ((u₁ .right).pos i) r) -
      (∑ j : (u₂ .right).Idx, (u₂ .right).diff j * gapInv a.realDriver ((u₂ .right).pos j) r)
    else 0
  have hth_eq : ∀ r, thetaRaw k (wallWord p u₁) (wallWord p u₂) a.realDriver r = (-Lf r + Rf r) / √k := by
    intro r
    unfold thetaRaw
    congr 1
    -- Split `wdrift` into seed (which cancels by `hbot`) + separated marks on `.left` and `.right`
    have hsplit : ∀ (u : Side → Wall),
        wdrift (wallWord p u) a.realDriver r =
        openWeight p u .left * (a.realDriver r - limg a.realDriver 0 r)⁻¹ +
        openWeight p u .right * gapInv a.realDriver 0 r -
        (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i * gapInv a'.realDriver ((u .left).pos i) r else 0) +
        (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j * gapInv a.realDriver ((u .right).pos j) r else 0) := by
      intro u
      have hL : msum (wallWord p u).left (fun x => (a.realDriver r - limg a.realDriver x r)⁻¹) =
          openWeight p u .left * (a.realDriver r - limg a.realDriver 0 r)⁻¹ -
          (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i * gapInv a'.realDriver ((u .left).pos i) r else 0) := by
        unfold wallWord openWeight; dsimp only
        by_cases hL : p.required .left
        · simp only [if_pos hL, msum_wall_marks, Side.sign, neg_mul, one_mul]
          have hsum_neg : ∑ i : (u .left).Idx, (u .left).diff i * (a.realDriver r - limg a.realDriver (-(u .left).pos i) r)⁻¹ =
              -(∑ i : (u .left).Idx, (u .left).diff i * gapInv a'.realDriver ((u .left).pos i) r) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [limg, neg_neg, gapInv, realDriver_refl]
            set R := rightImg (fun s => -a.realDriver s) ((u .left).pos i) r
            rw [show a.realDriver r - -R = -(-a.realDriver r - R) by ring, inv_neg]; ring_nf; rfl
          rw [hsum_neg, ← sub_eq_add_neg]
        · simp [if_neg hL, msum]
      have hR : msum (wallWord p u).right (fun x => gapInv a.realDriver x r) =
          openWeight p u .right * gapInv a.realDriver 0 r +
          (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j * gapInv a.realDriver ((u .right).pos j) r else 0) := by
        unfold wallWord openWeight; dsimp only
        by_cases hR : p.required .right
        · simp only [if_pos hR, msum_wall_marks, Side.sign, one_mul]
        · simp [if_neg hR, msum]
      unfold wdrift; rw [hL, hR]; ring
    have hoL : openWeight p u₁ .left = openWeight p u₂ .left := by
      unfold openWeight; split_ifs with h; exact hbot .left h; rfl
    have hoR : openWeight p u₁ .right = openWeight p u₂ .right := by
      unfold openWeight; split_ifs with h; exact hbot .right h; rfl
    rw [hsplit u₁, hsplit u₂, hoL, hoR]
    simp only [Lf, Rf]
    by_cases hL : p.required .left <;> by_cases hR : p.required .right <;> simp [hL, hR] <;> ring
  have hpt_tot : ∀ r, thetaRaw k (wallWord p u₁) (wallWord p u₂) a.realDriver r ^ 2 ≤
      (2 * Lf r ^ 2 + 2 * Rf r ^ 2) / k := fun r => by
    rw [hth_eq r, div_pow, Real.sq_sqrt hk.le]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Lf r + Rf r)]) hk.le
  have hL_bd : ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (Lf r ^ 2) ≤ ENNReal.ofReal (E_s .left) := by
    by_cases hL : p.required .left
    · simp only [Lf, if_pos hL]
      exact hshore_E .left hL a' (N1_1.generated_refl hg) hW' hW0' ht (avoids_chain_left hε hL hg ht hU)
    · simp only [Lf, if_neg hL, sq, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
  have hR_bd : ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (Rf r ^ 2) ≤ ENNReal.ofReal (E_s .right) := by
    by_cases hR : p.required .right
    · simp only [Rf, if_pos hR]
      exact hshore_E .right hR a hg hW hW0 ht (avoids_chain_right hε hR hg ht hU)
    · simp only [Rf, if_neg hR, sq, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
  have hLm : AEMeasurable (fun r => ENNReal.ofReal (2 * Lf r ^ 2)) (volume.restrict (Ioc (0 : ℝ) t)) := by
    by_cases hL : p.required .left
    · simp only [Lf, if_pos hL]
      exact ((((Finset.aemeasurable_fun_sum _ fun i _ => (aemeasurable_gapInv hW' _ t).const_mul _).sub
        (Finset.aemeasurable_fun_sum _ fun j _ => (aemeasurable_gapInv hW' _ t).const_mul _)).pow_const 2).const_mul 2).ennreal_ofReal
    · simp only [Lf, if_neg hL]; exact aemeasurable_const
  calc ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k (wallWord p u₁) (wallWord p u₂) a.realDriver r ^ 2)
      ≤ ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal ((2 * Lf r ^ 2 + 2 * Rf r ^ 2) / k) :=
        lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hpt_tot r)
    _ = ENNReal.ofReal k⁻¹ *
          (2 * (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (Lf r ^ 2)) +
           2 * (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (Rf r ^ 2))) := by
        have hrew : ∀ r, ENNReal.ofReal ((2 * Lf r ^ 2 + 2 * Rf r ^ 2) / k) =
            ENNReal.ofReal k⁻¹ * (ENNReal.ofReal (2 * Lf r ^ 2) + ENNReal.ofReal (2 * Rf r ^ 2)) := fun r => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 hk).le,
            ENNReal.ofReal_add (by positivity) (by positivity)]
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hLm]
        have h2 : ∀ x : ℝ, ENNReal.ofReal (2 * x ^ 2) = 2 * ENNReal.ofReal (x ^ 2) := fun x => by
          rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
        simp_rw [h2]
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal k⁻¹ * (2 * ENNReal.ofReal (E_s .left) + 2 * ENNReal.ofReal (E_s .right)) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hL_bd) (mul_le_mul' le_rfl hR_bd))
    _ = ENNReal.ofReal E := by
        have hEs0 : ∀ s, 0 ≤ E_s s := fun s => by
          have : 0 ≤ M_s s := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          positivity
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by linarith [hEs0 .left]) (by linarith [hEs0 .right]),
          ← ENNReal.ofReal_mul (inv_pos.2 hk).le, ← div_eq_inv_mul]

/-! ### 4. Generic closed-set `SpanPair` and `through_eq` for `spanRegion` -/

theorem exists_entry_closed {a : Stage} {U : Set Sph} (hU : IsClosed U) (hη : Continuous a.η)
    {t : ℝ≥0} (htU : ∀ s ≤ t, pt (a.η s) ∉ U) :
    ∃ σ : ℝ≥0∞, (t : ℝ≥0∞) < σ ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ U := by
  set E := {s : ℝ≥0 | pt (a.η s) ∈ U}
  have hE : IsClosed E := hU.preimage (OnePoint.continuous_coe.comp hη)
  rcases E.eq_empty_or_nonempty with he | hne
  · refine ⟨⊤, ENNReal.coe_lt_top, fun s _ hs => ?_⟩
    have : s ∈ E := hs; rw [he] at this; exact this
  · have hmem : sInf E ∈ E := hE.csInf_mem hne (OrderBot.bddBelow E)
    refine ⟨(sInf E : ℝ≥0), ?_, fun s hs hsE => ?_⟩
    · by_contra hle; push_neg at hle
      exact htU _ (by exact_mod_cast hle) hmem
    · exact not_le.2 (by exact_mod_cast hs) (csInf_le (OrderBot.bddBelow E) hsE)

/-- Local path of `wallWord p u₂` before hitting `spanRegion p u₁ u₂ ε`. -/
theorem vpath_span {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    (hk : 0 < k) (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {σ : ℝ≥0∞} (hσ : σ ≤ a.life)
    (hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ spanRegion p u₁ u₂ ε)
    {b : ℝ≥0 → ℝ}
    (hp : IsSLEPathUpTo k (wallWord p u₁).xL (wallWord p u₁).xR (wallWord p u₁).ρL (wallWord p u₁).ρR
      a.W (imgL (wallWord p u₁) a.realDriver) (imgR (wallWord p u₁) a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0) :
    IsSLEPathUpTo k (wallWord p u₂).xL (wallWord p u₂).xR (wallWord p u₂).ρL (wallWord p u₂).ρR
      a.W (imgL (wallWord p u₂) a.realDriver) (imgR (wallWord p u₂) a.realDriver)
      (btil k (wallWord p u₁) (wallWord p u₂) a.realDriver b) σ := by
  set w := wallWord p u₁
  set v := wallWord p u₂
  set g := a.realDriver
  have hgc : Continuous g := continuous_realDriver hW
  have hg0 : g 0 = 0 := realDriver_zero hW0
  have hWg : ∀ t : ℝ≥0, a.W t = g t := fun t => (realDriver_coe a.toDrive t).symm
  have hWf : (fun t : ℝ≥0 => g t) = a.W := realDriver_fun a.toDrive
  have hord : v.ordered := wallWord_ordered hu₂
  have hxL : ∀ i, v.xL i ≤ 0 := hord.2.1
  have hxR : ∀ j, 0 ≤ v.xR j := hord.2.2.2
  have hpR : ∀ y, IsForcePath a.W (fun t : ℝ≥0 => rightImg g y t) := fun y =>
    hWf ▸ isForcePath_rightImg hgc y
  have hpL : ∀ x, IsForcePath a.W (fun t : ℝ≥0 => limg g x t) := fun x =>
    hWf ▸ isForcePath_limg hgc x
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < σ → ∀ r ≤ t, (r : ℝ≥0∞) < σ := fun ht r hr =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) ht
  refine ⟨hp.w_zero, fun i => ?_, fun j => ?_, hp.continuousOn_w,
    fun i => (hpL _).1.continuousOn, fun j => (hpR _).1.continuousOn, fun {t} _ i j hij => ?_,
    fun {t} _ i => ?_, fun {t} _ j => ?_, fun {t} _ i j hij => ?_, fun {t} _ i => ?_,
    fun {t} _ j => ?_, fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_, fun i => ?_,
    fun j => ?_, fun {t} ht => ?_⟩
  · show limg g (v.xL i) ((0 : ℝ≥0) : ℝ) = v.xL i
    rw [NNReal.coe_zero, limg, rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0])
      (neg_nonneg.2 (hxL i)), neg_neg]
  · show rightImg g (v.xR j) ((0 : ℝ≥0) : ℝ) = v.xR j
    rw [NNReal.coe_zero, rightImg_zero hgc hg0 (hxR j)]
  · show limg g (v.xL j) t ≤ limg g (v.xL i) t
    simp only [limg]; exact neg_le_neg (rightImg_mono_index hgc.neg t.2 (neg_le_neg (hord.1 hij)))
  · show limg g (v.xL i) t ≤ a.W t
    rw [hWg]; simp only [limg]
    have := le_rightImg (Continuous.neg hgc) (-v.xL i) t.2; change -g t ≤ rightImg (fun s => -g s) (-v.xL i) t at this; linarith
  · show a.W t ≤ rightImg g (v.xR j) t
    rw [hWg]; exact le_rightImg hgc _ t.2
  · show rightImg g (v.xR i) t ≤ rightImg g (v.xR j) t
    exact rightImg_mono_index hgc t.2 (hord.2.2.1 hij)
  · exact (hpL _).intervalIntegrable_inv_sub t
  · exact (hpR _).intervalIntegrable_inv_sub t
  · have hw := hp.w_eq ht
    rw [add_assoc, sum_integral_eq_wdrift hgc w hWg t] at hw
    rw [add_assoc, sum_integral_eq_wdrift hgc v hWg t]
    have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hθ : √k * ∫ s in (0 : ℝ)..t, thetaRaw k w v g s =
        (∫ s in (0 : ℝ)..t, wdrift w g s) - ∫ s in (0 : ℝ)..t, wdrift v g s := by
      unfold thetaRaw
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_wdrift hgc w t) (intervalIntegrable_wdrift hgc v t)]
      field_simp
    unfold btil; rw [mul_add, hθ]; linarith
  · have e := limg_eq hgc hg0 (hxL i) fun r hr => hsL r (hlt ht r hr)
    show limg g (v.xL i) t = v.xL i + ∫ s in (0 : ℝ)..t,
      2 / (limg g (v.xL i) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]; exact e
  · have e := img_eq hgc hg0 (hxR j) fun r hr => hsR r (hlt ht r hr)
    show rightImg g (v.xR j) t = v.xR j + ∫ s in (0 : ℝ)..t,
      2 / (rightImg g (v.xR j) (s.toNNReal : ℝ) - a.W s.toNNReal)
    simp only [hWg]; exact e
  · refine measure_mono_null ?_ (hpL (v.xL i)).2.2.2; intro s hs; exact ⟨hs.1, hs.2.2.symm⟩
  · refine measure_mono_null ?_ (hpR (v.xR j)).2.2.2; intro s hs; exact ⟨hs.1, hs.2.2.symm⟩
  · have hlife : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le ht hσ
    have hT := thr_iff_spanRegion hu₁ hu₂ hbot htop hε hεm hg hW hW0 hlife
      fun r hr => hU r (hlt ht r hr)
    rw [realDriver_coe] at hT
    intro hv; exact hp.not_threshold ht (hT.1 hv)

/-- Sample-wise comparison data for `spanRegion p u₁ u₂ ε`. -/
structure SpanPair (k : ℝ) (p : Profile) (u₁ u₂ : Side → Wall) (ε : ℝ)
    (a a' : Stage) (b b' : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop where
  hg : a.generated
  hg' : a'.generated
  hW : Continuous a.W
  hW0 : a.W 0 = 0
  hW' : Continuous a'.W
  hη : Continuous a.η
  hη' : Continuous a'.η
  pw : IsIntegratedSLEPath k (wallWord p u₁).xL (wallWord p u₁).xR (wallWord p u₁).ρL
    (wallWord p u₁).ρR a.W (a.toDrive.left (wallWord p u₁)) (a.toDrive.right (wallWord p u₁)) b a.life
  pv : IsIntegratedSLEPath k (wallWord p u₂).xL (wallWord p u₂).xR (wallWord p u₂).ρL
    (wallWord p u₂).ρR a'.W (a'.toDrive.left (wallWord p u₂)) (a'.toDrive.right (wallWord p u₂)) b' a'.life
  T0 : 0 < T
  Tl : (T : ℝ≥0∞) < a.life
  TU : ∀ s ≤ T, pt (a.η s) ∉ spanRegion p u₁ u₂ ε
  ag : ∀ t < T, (t : ℝ≥0∞) < a'.life → a'.W t = a.W t ∧
    (∀ i, a'.toDrive.left (wallWord p u₂) i t = imgL (wallWord p u₂) a.realDriver i t) ∧
    ∀ j, a'.toDrive.right (wallWord p u₂) j t = imgR (wallWord p u₂) a.realDriver j t
  hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ spanRegion p u₁ u₂ ε) →
    b' t = btil k (wallWord p u₁) (wallWord p u₂) a.realDriver b t
  sR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
    (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0

theorem SpanPair.through_eq {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hk : 0 < k) (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hready₂ : (wallWord p u₂).ready)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂)
    (hP : SpanPair k p u₁ u₂ ε a a' b b' T) :
    a'.path.through (spanRegion p u₁ u₂ ε) = a.path.through (spanRegion p u₁ u₂ ε) := by
  set U := spanRegion p u₁ u₂ ε
  set w := wallWord p u₁
  set v := wallWord p u₂
  have hUc : IsClosed U := isClosed_spanRegion p u₁ u₂ ε
  have hpw_upTo : IsSLEPathUpTo k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life :=
    hP.pw.isSLEPathUpTo le_rfl
  have hpv_upTo : IsSLEPathUpTo k v.xL v.xR v.ρL v.ρR a'.W (a'.toDrive.left v) (a'.toDrive.right v) b' a'.life :=
    hP.pv.isSLEPathUpTo le_rfl
  have hagree_at : ∀ {T₀ : ℝ≥0}, 0 < T₀ → (T₀ : ℝ≥0∞) < a'.life →
      (∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
        ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t) →
      a'.W T₀ = a.W T₀ ∧ (∀ i, a'.toDrive.left v i T₀ = imgL v a.realDriver i T₀) ∧
        ∀ j, a'.toDrive.right v j T₀ = imgR v a.realDriver j T₀ := by
    intro T₀ hT0 hT₀' hag
    have hsub : Iic T₀ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := fun t ht =>
      lt_of_le_of_lt (by exact_mod_cast (show t ≤ T₀ from ht)) hT₀'
    have hgc := continuous_realDriver hP.hW
    refine ⟨Assembly.eq_of_eqOn_Iio hT0 hP.hW'.continuousOn hP.hW.continuousOn fun t ht => (hag t ht).1,
      fun i => Assembly.eq_of_eqOn_Iio hT0 ((hpv_upTo.continuousOn_vL i).mono hsub)
        (continuous_imgL hgc v i).continuousOn fun t ht => (hag t ht).2.1 i,
      fun j => Assembly.eq_of_eqOn_Iio hT0 ((hpv_upTo.continuousOn_vR j).mono hsub)
        (continuous_imgR hgc v j).continuousOn fun t ht => (hag t ht).2.2 j⟩
  have hagree : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < a.life → (t : ℝ≥0∞) < a'.life →
      (∀ s ≤ t, pt (a.η s) ∉ U) →
      a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
        ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := by
    intro t hta hta' htU
    rcases le_or_gt t T with htT | hTt
    · rcases lt_or_eq_of_le htT with htT' | rfl
      · exact hP.ag t htT' hta'
      · exact hagree_at hP.T0 hta' fun s hs => hP.ag s hs (lt_trans (by exact_mod_cast hs) hta')
    obtain ⟨σe, htσe, hσU⟩ := exists_entry_closed hUc hP.hη htU
    set σ := min a.life σe
    have hσl : σ ≤ a.life := min_le_left _ _
    have htσ : (t : ℝ≥0∞) < σ := lt_min hta htσe
    have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ U := fun s hs =>
      hσU s (hs.trans_le (min_le_right _ _))
    have hσ0 : 0 < σ := lt_of_le_of_lt bot_le htσ
    have hgeo := geom_path (hP.pw.isSLEPathUpTo hσl) hP.hW hσ0
    have hv := vpath_span hk hu₁ hu₂ hbot htop hε hεm hP.hg hP.hW hP.hW0 hσl hU hgeo
      (fun s hs => hP.sR s (hs.trans_le hσl)) (fun s hs => hP.sL s (hs.trans_le hσl))
    have hv' : IsSLEPathUpTo k v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
        b' σ := hv.congr_b fun s hs => hP.hb s (hs.trans_le hσl) fun r hr =>
          hU r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
    have hTt' : ((T : ℝ≥0) : ℝ≥0∞) ≤ t := by exact_mod_cast hTt.le
    have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt hTt' htσ
    have hTa' : (T : ℝ≥0∞) < a'.life := lt_of_le_of_lt hTt' hta'
    obtain ⟨e0, eL, eR⟩ := hagree_at hP.T0 hTa' fun s hs =>
      hP.ag s hs (lt_trans (by exact_mod_cast hs) hTa')
    have s1 := hv'.shift hTσ
    have s2 := hpv_upTo.shift hTa'
    have e1 : (fun i => a'.toDrive.left v i T - a'.W T) =
        fun i => imgL v a.realDriver i T - a.W T := funext fun i => by rw [eL i, e0]
    have e2 : (fun j => a'.toDrive.right v j T - a'.W T) =
        fun j => imgR v a.realDriver j T - a.W T := funext fun j => by rw [eR j, e0]
    rw [e1, e2] at s2
    have hsep : ∀ i j, imgL v a.realDriver i T - a.W T < imgR v a.realDriver j T - a.W T := fun i j => by
      have := imgL_lt_imgR (continuous_realDriver hP.hW) hready₂.1 hP.T0 i j; linarith
    have hlt : ((t - T : ℝ≥0) : ℝ≥0∞) < min (σ - T) (a'.life - T) := by
      rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff, add_tsub_cancel_of_le hTt.le]
      exact ⟨htσ, hta'⟩
    obtain ⟨hA0, hAL, hAR⟩ := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
    simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt.le] at hA0 hAL hAR
    exact ⟨by linarith, fun i => by linarith [hAL i], fun j => by linarith [hAR j]⟩
  -- Identical dichotomy to `N6_1Thru.Pair.through_eq`
  set E := {s : ℝ≥0 | pt (a.η s) ∈ U}
  have hE : IsClosed E := hUc.preimage (OnePoint.continuous_coe.comp hP.hη)
  have hW0' : a'.W 0 = 0 := hP.pv.1
  by_cases hA : ∃ s ∈ E, (s : ℝ≥0∞) < a.life ∧ (s : ℝ≥0∞) < a'.life
  · obtain ⟨s, hsE, hsa, hsa'⟩ := hA
    set s0 := sInf E
    have hs0E : s0 ∈ E := hE.csInf_mem ⟨s, hsE⟩ (OrderBot.bddBelow E)
    have hs0s : s0 ≤ s := csInf_le (OrderBot.bddBelow E) hsE
    have hbefore : ∀ r < s0, pt (a.η r) ∉ U := fun r hr hrE =>
      not_le.2 hr (csInf_le (OrderBot.bddBelow E) hrE)
    have hs0a : (s0 : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hs0s) hsa
    have hs0a' : (s0 : ℝ≥0∞) < a'.life := lt_of_le_of_lt (by exact_mod_cast hs0s) hsa'
    have hlt : ∀ {r : ℝ≥0}, r ≤ s0 → (r : ℝ≥0∞) < a.life ∧ (r : ℝ≥0∞) < a'.life := fun hr =>
      ⟨lt_of_le_of_lt (by exact_mod_cast hr) hs0a, lt_of_le_of_lt (by exact_mod_cast hr) hs0a'⟩
    have hWlt : ∀ r < s0, a'.W r = a.W r := fun r hr =>
      (hagree (hlt hr.le).1 (hlt hr.le).2 fun r' hr' => hbefore r' (lt_of_le_of_lt hr' hr)).1
    have hWag : ∀ r ≤ s0, a'.W r = a.W r := fun r hr => by
      rcases lt_or_eq_of_le hr with hr' | rfl
      · exact hWlt r hr'
      · rcases eq_or_ne s0 0 with h0 | h0
        · rw [h0, hW0', hP.hW0]
        · exact Assembly.eq_of_eqOn_Iio (pos_iff_ne_zero.2 h0) hP.hW'.continuousOn hP.hW.continuousOn hWlt
    have hηag : ∀ r ≤ s0, a'.η r = a.η r := fun r hr => by
      obtain ⟨h1, h2⟩ := hlt hr
      rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hW0' h2,
        ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 h1]
      exact LP.traceAt_congr fun r' hr' => hWag r' (hr'.trans hr)
    exact (path_through_eq (good_of_generated hP.hg) (good_of_generated hP.hg') hs0E hbefore hηag).symm
  · push_neg at hA
    have hnoE : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → (s : ℝ≥0∞) < a'.life →
        pt (a.η s) ∉ U := fun s h1 h2 hs => not_le.2 h2 (hA s hs h1)
    have hag : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (t : ℝ≥0∞) < a'.life →
        a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
          ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := fun t h1 h2 =>
      hagree h1 h2 fun s hs =>
        hnoE s (lt_of_le_of_lt (by exact_mod_cast hs) h1) (lt_of_le_of_lt (by exact_mod_cast hs) h2)
    have hlife_pos' : 0 < a'.life := by
      rcases eq_or_ne a'.life 0 with h0 | h0
      · exact absurd (hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hready₂.2
      · exact pos_iff_ne_zero.2 h0
    have hlife : a.life = a'.life := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hfin : a.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        set T₀ := a.life.toNNReal
        have hT₀e : (T₀ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        have hT0 : 0 < T₀ := by
          have : (T : ℝ≥0∞) < T₀ := by rw [hT₀e]; exact hP.Tl
          exact lt_of_le_of_lt bot_le (by exact_mod_cast this)
        have hT₀' : (T₀ : ℝ≥0∞) < a'.life := by rw [hT₀e]; exact hlt
        have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
          ⟨by rw [← hT₀e]; exact_mod_cast ht, lt_trans (by rw [← hT₀e]; exact_mod_cast ht) hlt⟩
        have hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ U := fun s hs => hnoE s (hbef s hs).1 (hbef s hs).2
        have htend_w : Tendsto (fun t => (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t))
            (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL w a.realDriver i T₀, fun j => imgR w a.realDriver j T₀)) := by
          have hgc := continuous_realDriver hP.hW
          have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL w a.realDriver i t, fun j => imgR w a.realDriver j t) :=
            hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc w i).prodMk
              (continuous_pi fun j => continuous_imgR hgc w j))
          refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hta : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le (by exact_mod_cast (show t < T₀ from ht)) hT₀e.le
          exact Prod.ext rfl (Prod.ext (funext fun i => (path_imgL hpw_upTo hP.hW hta i).symm)
            (funext fun j => (path_imgR hpw_upTo hP.hW hta j).symm))
        have hthw := hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _ htend_w
        have hT := thr_iff_spanRegion_le hu₁ hu₂ hbot htop hε hεm hP.hg hP.hW hP.hW0 hT0 hT₀e.le hU
        have hthv := hT.2 (by rw [realDriver_coe a.toDrive T₀]; exact hthw)
        obtain ⟨e0, eL, eR⟩ := hagree_at hT0 hT₀' fun t ht => hag t (hbef t ht).1 (hbef t ht).2
        apply hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T₀ hT₀'
        rw [e0, show (fun i => a'.toDrive.left v i T₀) = fun i => imgL v a.realDriver i T₀ from funext eL,
          show (fun j => a'.toDrive.right v j T₀) = fun j => imgR v a.realDriver j T₀ from funext eR]
        rwa [← realDriver_coe a.toDrive T₀]
      · have hfin : a'.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        set T₀ := a'.life.toNNReal
        have hT₀e : (T₀ : ℝ≥0∞) = a'.life := ENNReal.coe_toNNReal hfin
        have hT0 : 0 < T₀ := by rw [← hT₀e] at hlife_pos'; exact_mod_cast hlife_pos'
        have hT₀a : (T₀ : ℝ≥0∞) < a.life := by rw [hT₀e]; exact hlt
        have hbef : ∀ t < T₀, (t : ℝ≥0∞) < a.life ∧ (t : ℝ≥0∞) < a'.life := fun t ht =>
          ⟨lt_trans (by rw [← hT₀e]; exact_mod_cast ht) hlt, by rw [← hT₀e]; exact_mod_cast ht⟩
        have hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ U := fun s hs => hnoE s (hbef s hs).1 (hbef s hs).2
        have htend_v : Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left v i t, fun j => a'.toDrive.right v j t))
            (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL v a.realDriver i T₀, fun j => imgR v a.realDriver j T₀)) := by
          have hgc := continuous_realDriver hP.hW
          have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL v a.realDriver i t, fun j => imgR v a.realDriver j t) :=
            hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc v i).prodMk
              (continuous_pi fun j => continuous_imgR hgc v j))
          refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          obtain ⟨h1, h2, h3⟩ := hag t (hbef t ht).1 (hbef t ht).2
          exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))
        have hthv := hP.pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T₀ hT0 hT₀e _ _ _ htend_v
        have hT := thr_iff_spanRegion_le hu₁ hu₂ hbot htop hε hεm hP.hg hP.hW hP.hW0 hT0 hT₀a.le hU
        have hthw := hT.1 (by rw [realDriver_coe a.toDrive T₀]; exact hthv)
        apply hP.pw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T₀ hT₀a
        rw [show (fun i => a.toDrive.left w i T₀) = fun i => imgL w a.realDriver i T₀ from
            funext fun i => path_imgL hpw_upTo hP.hW hT₀a i,
          show (fun j => a.toDrive.right w j T₀) = fun j => imgR w a.realDriver j T₀ from
            funext fun j => path_imgR hpw_upTo hP.hW hT₀a j]
        rwa [← realDriver_coe a.toDrive T₀]
    have hWlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.W t = a.W t := fun t ht =>
      (hag t ht (hlife ▸ ht)).1
    have hηlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a'.η t = a.η t := fun t ht => by
      rw [← LP.traceAt_eq_of_isGeneratingTrace hP.hg'.1 hP.hW'.continuousOn hW0' (hlife ▸ ht),
        ← LP.traceAt_eq_of_isGeneratingTrace hP.hg.1 hP.hW.continuousOn hP.hW0 ht]
      exact LP.traceAt_congr fun r hr => hWlt r (lt_of_le_of_lt (by exact_mod_cast hr) ht)
    have hηeq : a'.η = a.η := funext fun t => by
      by_cases ht : (t : ℝ≥0∞) < a.life
      · exact hηlt t ht
      · push_neg at ht
        have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
        set ℓ := a.life.toNNReal
        have hℓe : (ℓ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        rw [hP.hg'.2.2.1 t (hlife ▸ ht), hP.hg.2.2.1 t ht, ← hlife]
        show a'.η ℓ = a.η ℓ
        rcases eq_or_ne ℓ 0 with h0 | h0
        · rw [h0, hP.hg'.1.1, hP.hg.1.1]
        · exact Complex.ext
            (Assembly.eq_of_eqOn_Iio (pos_iff_ne_zero.2 h0)
              (Complex.continuous_re.comp hP.hη').continuousOn
              (Complex.continuous_re.comp hP.hη).continuousOn fun s hs => by
                show (a'.η s).re = (a.η s).re; rw [hηlt s (by rw [← hℓe]; exact_mod_cast hs)])
            (Assembly.eq_of_eqOn_Iio (pos_iff_ne_zero.2 h0)
              (Complex.continuous_im.comp hP.hη').continuousOn
              (Complex.continuous_im.comp hP.hη).continuousOn fun s hs => by
                show (a'.η s).im = (a.η s).im; rw [hηlt s (by rw [← hℓe]; exact_mod_cast hs)])
    rw [path_eq_raw (good_of_generated hP.hg'), path_eq_raw (good_of_generated hP.hg),
      N61_1.raw_congr hηeq hlife.symm]

/-! ### 5. `X`-only stopping times, uniform `L²` Girsanov limit, and stopped-path coupling -/

/-- If `rightImg g x r > g r` for all `r ∈ [0, t]` (with `g 0 = 0`, `x > 0`), then `Alive g x t`. -/
theorem alive_of_forall_rightImg_gt {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hgt : ∀ r ∈ Icc (0 : ℝ) t, g r < rightImg g x r) :
    Alive g x t := by
  refine ⟨fun r => rightImg g x r - g r,
    (continuousOn_rightImg hg x |>.mono fun r hr => hr.1).sub hg.continuousOn,
    fun s hs => ⟨sub_pos.2 (hgt s hs), ?_⟩⟩
  have hfp := isForcePath_rightImg hg x
  have hdef := hfp.forceDefect_eq_of_forall_ne (a := (0 : ℝ≥0)) (b := s.toNNReal) bot_le
    fun r hr hcol => by
      have hr_le : (r : ℝ) ≤ s := by
        have := hr.2; rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1] at this
      have h1 := hgt r ⟨r.2, hr_le.trans hs.2⟩
      exact h1.ne' hcol
  have h0 : forceDefect (fun u : ℝ≥0 => g u) (fun u : ℝ≥0 => rightImg g x u) 0 = 0 := by
    simp [forceDefect]
  rw [h0] at hdef
  unfold forceDefect at hdef
  simp only [Real.coe_toNNReal s hs.1, NNReal.coe_zero, rightImg_zero hg hg0 hx.le] at hdef
  have hint : ∫ r in (0 : ℝ)..s, 2 / (rightImg g x (r.toNNReal : ℝ) - g (r.toNNReal : ℝ)) =
      ∫ r in (0 : ℝ)..s, 2 / (rightImg g x r - g r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    rw [Real.coe_toNNReal r hr.1]
  rw [hint] at hdef
  linarith

theorem sAlive_of_forall_gt {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    {s : Side} {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hgt : ∀ r ∈ Icc (0 : ℝ) t, 0 < |g r - sImg s g (s.sign * x) r|) :
    sAlive s g (s.sign * x) t := by
  cases s
  · show Alive (fun r => -g r) (-(Side.left.sign * x)) t
    have hx' : -(Side.left.sign * x) = x := by simp [Side.sign]
    rw [hx']
    refine alive_of_forall_rightImg_gt (Continuous.neg hg) (by simp [hg0]) hx ht fun r hr => ?_
    have hle := le_rightImg (Continuous.neg hg) x hr.1
    have hne : g r - (-rightImg (fun u => -g u) x r) ≠ 0 := by
      have := hgt r hr; simp only [sImg, limg, Side.sign, neg_mul, one_mul, neg_neg] at this
      exact abs_pos.1 this
    refine lt_of_le_of_ne hle fun h => hne ?_
    have hh : -g r = rightImg (fun u => -g u) x r := h
    rw [← hh]; ring
  · show Alive g (Side.right.sign * x) t
    have hx' : Side.right.sign * x = x := by simp [Side.sign]
    rw [hx']
    refine alive_of_forall_rightImg_gt hg hg0 hx ht fun r hr => ?_
    have hle := le_rightImg hg x hr.1
    have hne : g r - rightImg g x r ≠ 0 := by
      have := hgt r hr; simp only [sImg, Side.sign, one_mul] at this
      exact abs_pos.1 this
    exact lt_of_le_of_ne hle fun h => hne (by linarith)

/-- One-wall, one-shore minimum separation gap at time `t` (capped at `1`). -/
def wallShoreGap (u : Wall) (s : Side) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let g1 : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fun o : Option u.Idx =>
    o.elim 1 fun i =>
      min |g t - sImg s g (s.sign * u.pos i) t|
        (min |sImg s g (s.sign * u.pos i) t - sImg s g 0 t|
             |sImg s g (s.sign * u.pos i) t - sImg s.opp g 0 t|)
  let g2 : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fun o : Option (u.Idx × u.Idx) =>
    o.elim 1 fun ij => if ij.1 < ij.2 then
      |sImg s g (s.sign * u.pos ij.2) t - sImg s g (s.sign * u.pos ij.1) t| else 1
  min g1 g2

/-- Cross-shore minimum separation gap for one wall family `u` at time `t` (capped at `1`). -/
def wallCrossGap (u : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fun o : Option ((u .left).Idx × (u .right).Idx) =>
    o.elim 1 fun ij =>
      |sImg .right g ((u .right).pos ij.2) t - sImg .left g (-(u .left).pos ij.1) t|

/-- Combined minimum separation gap for `(u₁, u₂)` on required shores of `p`. -/
def gapMin (p : Profile) (u₁ u₂ : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  min (if p.required .left then min (wallShoreGap (u₁ .left) .left g t) (wallShoreGap (u₂ .left) .left g t) else 1)
    (min (if p.required .right then min (wallShoreGap (u₁ .right) .right g t) (wallShoreGap (u₂ .right) .right g t) else 1)
      (if p.required .left ∧ p.required .right then min (wallCrossGap u₁ g t) (wallCrossGap u₂ g t) else 1))

theorem continuousOn_sImg {g : ℝ → ℝ} (hg : Continuous g) (s : Side) (x : ℝ) :
    ContinuousOn (fun t : ℝ => sImg s g x t) (Ici 0) := by
  cases s
  · exact (continuousOn_rightImg (Continuous.neg hg) (-x)).neg
  · exact continuousOn_rightImg hg x

theorem continuous_sImg_nn {g : ℝ → ℝ} (hg : Continuous g) (s : Side) (x : ℝ) :
    Continuous (fun t : ℝ≥0 => sImg s g x t) :=
  (continuousOn_sImg hg s x).comp_continuous NNReal.continuous_coe fun t => t.2

theorem continuous_gapMin_nn (p : Profile) (u₁ u₂ : Side → Wall) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun t : ℝ≥0 => gapMin p u₁ u₂ g t := by
  have hcont_inf' : ∀ {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0 → ℝ),
      (∀ a ∈ s, Continuous (f a)) → Continuous fun t : ℝ≥0 => s.inf' hs (fun a => f a t) := by
    intro α s hs f hf
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hf a (Finset.mem_singleton_self a)
    | cons a t ha ht ih =>
      have heq : (fun x : ℝ≥0 => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun b => f b x)) =
          fun x => min (f a x) (t.inf' ht (fun b => f b x)) := by
        funext x; exact Finset.inf'_cons ht (fun b => f b x)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a t)).min (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  have hgc : Continuous fun t : ℝ≥0 => g t := hg.comp NNReal.continuous_coe
  have hws : ∀ (u : Wall) (s : Side), Continuous fun t : ℝ≥0 => wallShoreGap u s g t := fun u s => by
    unfold wallShoreGap
    refine Continuous.min ?_ ?_
    · refine hcont_inf' _ _ _ fun o _ => ?_
      cases o with
      | none => exact continuous_const
      | some i =>
        exact ((hgc.sub (continuous_sImg_nn hg s _)).abs).min
          ((((continuous_sImg_nn hg s _).sub (continuous_sImg_nn hg s 0)).abs).min
           (((continuous_sImg_nn hg s _).sub (continuous_sImg_nn hg s.opp 0)).abs))
    · refine hcont_inf' _ _ _ fun o _ => ?_
      cases o with
      | none => exact continuous_const
      | some ij =>
        by_cases h : ij.1 < ij.2
        · change Continuous fun t : ℝ≥0 => if ij.1 < ij.2 then _ else _
          simp only [if_pos h]
          exact ((continuous_sImg_nn hg s _).sub (continuous_sImg_nn hg s _)).abs
        · change Continuous fun t : ℝ≥0 => if ij.1 < ij.2 then _ else _
          simp only [if_neg h]; exact continuous_const
  have hwc : ∀ (u : Side → Wall), Continuous fun t : ℝ≥0 => wallCrossGap u g t := fun u => by
    unfold wallCrossGap
    refine hcont_inf' _ _ _ fun o _ => ?_
    cases o with
    | none => exact continuous_const
    | some ij => exact ((continuous_sImg_nn hg .right _).sub (continuous_sImg_nn hg .left _)).abs
  unfold gapMin
  refine Continuous.min (by split_ifs; exact (hws _ _).min (hws _ _); exact continuous_const)
    (Continuous.min (by split_ifs; exact (hws _ _).min (hws _ _); exact continuous_const)
      (by split_ifs; exact (hwc _).min (hwc _); exact continuous_const))

/-- Deterministic initial value `gapMin` at `t = 0` (when `g 0 = 0`), strictly positive! -/
def gapMin0 (p : Profile) (u₁ u₂ : Side → Wall) : ℝ :=
  gapMin p u₁ u₂ (fun _ => 0) 0

theorem gapMin_zero_eq {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    gapMin p u₁ u₂ g 0 = gapMin0 p u₁ u₂ := by
  have hs0 : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → sImg s g x 0 = sImg s (fun _ => 0) x 0 := by
    intro s x hx
    rw [sImg_zero_eq hg hg0 s hx, sImg_zero_eq continuous_const rfl s hx]
  have hws : ∀ (u : Wall) (s : Side), u.valid → wallShoreGap u s g 0 = wallShoreGap u s (fun _ => 0) 0 := by
    intro u s hu
    unfold wallShoreGap
    refine congrArg₂ min ?_ ?_
    · refine inf'_congr_real _ _ fun o _ => ?_
      cases o with
      | none => rfl
      | some i =>
        have hxi : 0 ≤ s.sign * (s.sign * u.pos i) := by
          rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 i).le
        simp only [Option.elim_some, hg0, hs0 s _ hxi, hs0 s 0 (by simp), hs0 s.opp 0 (by simp)]
    · refine inf'_congr_real _ _ fun o _ => ?_
      cases o with
      | none => rfl
      | some ij =>
        simp only [Option.elim_some]
        split_ifs
        · have hx1 : 0 ≤ s.sign * (s.sign * u.pos ij.1) := by
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 ij.1).le
          have hx2 : 0 ≤ s.sign * (s.sign * u.pos ij.2) := by
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 ij.2).le
          rw [hs0 s _ hx2, hs0 s _ hx1]
        · rfl
  have hwc : ∀ (u : Side → Wall), (u .left).valid → (u .right).valid →
      wallCrossGap u g 0 = wallCrossGap u (fun _ => 0) 0 := by
    intro u hL hR
    unfold wallCrossGap
    refine inf'_congr_real _ _ fun o _ => ?_
    cases o with
    | none => rfl
    | some ij =>
      simp only [Option.elim_some]
      rw [hs0 .right ((u .right).pos ij.2) (by simp [Side.sign, (hR.2 ij.2).le]),
        hs0 .left (-(u .left).pos ij.1) (by simp [Side.sign, (hL.2 ij.1).le])]
  unfold gapMin0 gapMin
  congr 1
  · split_ifs with hL; rw [hws _ _ (hu₁ .left hL), hws _ _ (hu₂ .left hL)]; rfl
  · congr 1
    · split_ifs with hR; rw [hws _ _ (hu₁ .right hR), hws _ _ (hu₂ .right hR)]; rfl
    · split_ifs with hLR; rw [hwc _ (hu₁ .left hLR.1) (hu₁ .right hLR.2), hwc _ (hu₂ .left hLR.1) (hu₂ .right hLR.2)]; rfl

theorem gapMin0_pos {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid) :
    0 < gapMin0 p u₁ u₂ := by
  have hs0 : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → sImg s (fun _ => 0) x 0 = x := fun s x hx =>
    sImg_zero_eq continuous_const rfl s hx
  have hws : ∀ (u : Wall) (s : Side), u.valid → 0 < wallShoreGap u s (fun _ => 0) 0 := fun u s hu => by
    unfold wallShoreGap
    refine lt_min ?_ ?_
    · refine lt_inf'_real _ _ _ fun o _ => ?_
      cases o with
      | none => exact zero_lt_one
      | some i =>
        have hxi : 0 ≤ s.sign * (s.sign * u.pos i) := by
          rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 i).le
        simp only [Option.elim_some, hs0 s _ hxi, hs0 s 0 (by simp), hs0 s.opp 0 (by simp)]
        have habs : |s.sign * u.pos i| = u.pos i := by
          rw [abs_mul, abs_of_pos (hu.2 i)]; cases s <;> simp [Side.sign]
        simp only [zero_sub, sub_zero, abs_neg, habs]
        exact lt_min (hu.2 i) (lt_min (hu.2 i) (hu.2 i))
    · refine lt_inf'_real _ _ _ fun o _ => ?_
      cases o with
      | none => exact zero_lt_one
      | some ij =>
        simp only [Option.elim_some]; split_ifs with hij
        · have hx1 : 0 ≤ s.sign * (s.sign * u.pos ij.1) := by
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 ij.1).le
          have hx2 : 0 ≤ s.sign * (s.sign * u.pos ij.2) := by
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hu.2 ij.2).le
          rw [hs0 s _ hx2, hs0 s _ hx1, ← mul_sub, abs_mul]
          have hsign : |s.sign| = 1 := by cases s <;> simp [Side.sign]
          rw [hsign, one_mul, abs_of_pos (sub_pos.2 (hu.1 hij))]
          exact sub_pos.2 (hu.1 hij)
        · exact zero_lt_one
  have hwc : ∀ (u : Side → Wall), (u .left).valid → (u .right).valid → 0 < wallCrossGap u (fun _ => 0) 0 := by
    intro u hL hR
    unfold wallCrossGap
    refine lt_inf'_real _ _ _ fun o _ => ?_
    cases o with
    | none => exact zero_lt_one
    | some ij =>
      simp only [Option.elim_some]
      rw [hs0 .right ((u .right).pos ij.2) (by simp [Side.sign, (hR.2 ij.2).le]),
        hs0 .left (-(u .left).pos ij.1) (by simp [Side.sign, (hL.2 ij.1).le])]
      rw [sub_neg_eq_add, abs_of_pos (add_pos (hR.2 ij.2) (hL.2 ij.1))]
      exact add_pos (hR.2 ij.2) (hL.2 ij.1)
  unfold gapMin0 gapMin
  refine lt_min (by split_ifs with hL; exact lt_min (hws _ _ (hu₁ .left hL)) (hws _ _ (hu₂ .left hL)); exact zero_lt_one)
    (lt_min (by split_ifs with hR; exact lt_min (hws _ _ (hu₁ .right hR)) (hws _ _ (hu₂ .right hR)); exact zero_lt_one)
      (by split_ifs with hLR; exact lt_min (hwc _ (hu₁ .left hLR.1) (hu₁ .right hLR.2)) (hwc _ (hu₂ .left hLR.1) (hu₂ .right hLR.2)); exact zero_lt_one))

theorem gapMin_pos_of_isMiddle {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    {a : Stage} (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hlife : a.life = ⊤)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hmid : p.isMiddle a.path) (t : ℝ≥0) :
    0 < gapMin p u₁ u₂ a.realDriver t := by
  have hWr : Continuous a.realDriver := continuous_realDriver hW
  have hpart : ∀ s, p.required s → ∀ x ∈ s.ray,
      sAlive s a.realDriver x t ∧ 0 < sGap s a.realDriver x t := fun s hreq x hx =>
    (tendsto_side_loewner hgen hs hlife hW hW0 hmid.1 hmid.2.1 (hmid.2.2.2 s hreq)).1 t x hx
  have hO_ord : limg a.realDriver 0 t ≤ a.realDriver t ∧ a.realDriver t ≤ rightImg a.realDriver 0 t := by
    constructor
    · unfold limg; rw [neg_zero]; exact neg_le.1 (le_rightImg (w := fun s => -a.realDriver s) (Continuous.neg hWr) 0 t.2)
    · exact le_rightImg hWr 0 t.2
  have hws : ∀ (u : Wall) (s : Side), p.required s → u.valid → 0 < wallShoreGap u s a.realDriver t := by
    intro u s hreq hu
    unfold wallShoreGap
    refine lt_min ?_ ?_
    · refine lt_inf'_real _ _ _ fun o _ => ?_
      cases o with
      | none => exact zero_lt_one
      | some i =>
        have hray : s.sign * u.pos i ∈ s.ray := by
          show 0 < s.sign * (s.sign * u.pos i)
          rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
        have ⟨hal, hgap⟩ := hpart s hreq _ hray
        have h1 : 0 < |a.realDriver t - sImg s a.realDriver (s.sign * u.pos i) t| := by
          cases s
          · simp only [sImg, Side.sign, neg_mul, one_mul, sAlive, limg, neg_neg] at hal ⊢
            have hlt : -a.realDriver t < rightImg (fun r => -a.realDriver r) (u.pos i) t :=
              lt_rightImg_of_alive (a := N1_1.reflStage a) (Continuous.neg hW) t.2 hal
            rw [abs_pos]; linarith
          · simp only [sImg, Side.sign, one_mul, sAlive] at hal ⊢
            have hlt : a.realDriver t < rightImg a.realDriver (u.pos i) t :=
              lt_rightImg_of_alive hW t.2 hal
            rw [abs_pos]; linarith
        have h2 : 0 < |sImg s a.realDriver (s.sign * u.pos i) t - sImg s a.realDriver 0 t| := by
          unfold sGap at hgap
          have hsign : |s.sign| = 1 := by cases s <;> simp [Side.sign]
          rw [← one_mul |sImg s a.realDriver (s.sign * u.pos i) t - sImg s a.realDriver 0 t|,
            ← hsign, ← abs_mul, abs_of_pos hgap]
          exact hgap
        have h3 : 0 < |sImg s a.realDriver (s.sign * u.pos i) t - sImg s.opp a.realDriver 0 t| := by
          unfold sGap at hgap
          cases s
          · simp only [Side.sign, Side.opp, sImg, neg_mul, one_mul] at hgap ⊢
            rw [abs_pos]; linarith [hO_ord.1, hO_ord.2]
          · simp only [Side.sign, Side.opp, sImg, one_mul] at hgap ⊢
            rw [abs_pos]; linarith [hO_ord.1, hO_ord.2]
        exact lt_min h1 (lt_min h2 h3)
    · refine lt_inf'_real _ _ _ fun o _ => ?_
      cases o with
      | none => exact zero_lt_one
      | some ij =>
        simp only [Option.elim_some]; split_ifs with hij
        · have hray1 : s.sign * u.pos ij.1 ∈ s.ray := by
            show 0 < s.sign * (s.sign * u.pos ij.1)
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 ij.1
          have hray2 : s.sign * u.pos ij.2 ∈ s.ray := by
            show 0 < s.sign * (s.sign * u.pos ij.2)
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 ij.2
          have hal1 := (hpart s hreq _ hray1).1
          have hal2 := (hpart s hreq _ hray2).1
          cases s
          · simp only [sImg, Side.sign, neg_mul, one_mul, sAlive, limg, neg_neg] at hal1 hal2 ⊢
            have e1 := rightImg_eq_gImg (w := fun s => -a.realDriver s) (Continuous.neg hWr) t.2 hal1
            have e2 := rightImg_eq_gImg (w := fun s => -a.realDriver s) (Continuous.neg hWr) t.2 hal2
            have hlt := (cflow_lt_and_sub_le (w := fun s => -a.realDriver s) (Continuous.neg hWr) hal1 (hu.1 hij) t.2 ⟨t.2, le_rfl⟩).1
            refine abs_pos.2 (sub_ne_zero.2 fun heq => ?_)
            have heq' : rightImg (fun s => -a.realDriver s) (u.pos ij.2) ↑t = rightImg (fun s => -a.realDriver s) (u.pos ij.1) ↑t := by
              have := neg_inj.1 heq; exact this
            simp only [gImg] at e1 e2
            have : cflow (fun s => -a.realDriver s) (u.pos ij.2) ↑t = cflow (fun s => -a.realDriver s) (u.pos ij.1) ↑t :=
              add_left_cancel (e2.symm.trans (heq'.trans e1))
            exact hlt.ne' this
          · simp only [sImg, Side.sign, one_mul, sAlive] at hal1 hal2 ⊢
            have e1 := rightImg_eq_gImg (w := a.realDriver) hWr t.2 hal1
            have e2 := rightImg_eq_gImg (w := a.realDriver) hWr t.2 hal2
            have hlt := (cflow_lt_and_sub_le (w := a.realDriver) hWr hal1 (hu.1 hij) t.2 ⟨t.2, le_rfl⟩).1
            refine abs_pos.2 (sub_ne_zero.2 fun heq => ?_)
            simp only [gImg] at e1 e2
            have : cflow a.realDriver (u.pos ij.2) ↑t = cflow a.realDriver (u.pos ij.1) ↑t :=
              add_left_cancel (e2.symm.trans (heq.trans e1))
            exact hlt.ne' this
        · exact zero_lt_one
  have hwc : ∀ (u : Side → Wall), p.required .left → p.required .right →
      (u .left).valid → (u .right).valid → 0 < wallCrossGap u a.realDriver t := by
    intro u hL hR huL huR
    unfold wallCrossGap
    refine lt_inf'_real _ _ _ fun o _ => ?_
    cases o with
    | none => exact zero_lt_one
    | some ij =>
      have hgapL := (hpart .left hL (-(u .left).pos ij.1) (by show 0 < (-1 : ℝ) * -(u .left).pos ij.1; linarith [huL.2 ij.1])).2
      have hgapR := (hpart .right hR ((u .right).pos ij.2) (by show 0 < (1 : ℝ) * (u .right).pos ij.2; linarith [huR.2 ij.2])).2
      unfold sGap at hgapL hgapR
      simp only [Option.elim_some, Side.sign, sImg, neg_mul, one_mul] at hgapL hgapR ⊢
      exact abs_pos.2 (by linarith [hO_ord.1, hO_ord.2])
  unfold gapMin
  refine lt_min (by split_ifs with hL; exact lt_min (hws _ _ hL (hu₁ .left hL)) (hws _ _ hL (hu₂ .left hL)); exact zero_lt_one)
    (lt_min (by split_ifs with hR; exact lt_min (hws _ _ hR (hu₁ .right hR)) (hws _ _ hR (hu₂ .right hR)); exact zero_lt_one)
      (by split_ifs with hLR; exact lt_min (hwc _ hLR.1 hLR.2 (hu₁ .left hLR.1) (hu₁ .right hLR.2)) (hwc _ hLR.1 hLR.2 (hu₂ .left hLR.1) (hu₂ .right hLR.2)); exact zero_lt_one))

theorem good_gap_of_gapMin_ge {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {δ : ℝ} (hδ : 0 < δ) {τ : ℝ≥0}
    (hge : ∀ r : ℝ≥0, r ≤ τ → δ ≤ gapMin p u₁ u₂ g r) :
    ∀ t : ℝ≥0, t ≤ τ →
      (∀ s, p.required s → ∀ i : (u₁ s).Idx,
        sAlive s g (s.sign * (u₁ s).pos i) t ∧
        δ ≤ |g t - sImg s g (s.sign * (u₁ s).pos i) t| ∧
        δ ≤ |sImg s g (s.sign * (u₁ s).pos i) t - sImg s g 0 t| ∧
        δ ≤ |sImg s g (s.sign * (u₁ s).pos i) t - sImg s.opp g 0 t|) ∧
      (∀ s, p.required s → ∀ i : (u₂ s).Idx,
        sAlive s g (s.sign * (u₂ s).pos i) t ∧
        δ ≤ |g t - sImg s g (s.sign * (u₂ s).pos i) t| ∧
        δ ≤ |sImg s g (s.sign * (u₂ s).pos i) t - sImg s g 0 t| ∧
        δ ≤ |sImg s g (s.sign * (u₂ s).pos i) t - sImg s.opp g 0 t|) ∧
      (∀ s, p.required s → ∀ i j : (u₁ s).Idx, i < j →
        δ ≤ |sImg s g (s.sign * (u₁ s).pos j) t - sImg s g (s.sign * (u₁ s).pos i) t|) ∧
      (∀ s, p.required s → ∀ i j : (u₂ s).Idx, i < j →
        δ ≤ |sImg s g (s.sign * (u₂ s).pos j) t - sImg s g (s.sign * (u₂ s).pos i) t|) ∧
      (p.required .left → p.required .right →
        (∀ (i : (u₁ .left).Idx) (j : (u₁ .right).Idx),
          δ ≤ |sImg .right g ((u₁ .right).pos j) t - sImg .left g (-(u₁ .left).pos i) t|) ∧
        (∀ (i : (u₂ .left).Idx) (j : (u₂ .right).Idx),
          δ ≤ |sImg .right g ((u₂ .right).pos j) t - sImg .left g (-(u₂ .left).pos i) t|)) := by
  have hsh₁ : ∀ r : ℝ≥0, r ≤ τ → ∀ s, p.required s → δ ≤ wallShoreGap (u₁ s) s g r := by
    intro r hr s hs
    have h := hge r hr; unfold gapMin at h
    cases s
    · simp only [if_pos hs] at h
      exact (le_min_iff.1 (le_min_iff.1 h).1).1
    · simp only [if_pos hs] at h
      exact (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 h).2).1).1
  have hsh₂ : ∀ r : ℝ≥0, r ≤ τ → ∀ s, p.required s → δ ≤ wallShoreGap (u₂ s) s g r := by
    intro r hr s hs
    have h := hge r hr; unfold gapMin at h
    cases s
    · simp only [if_pos hs] at h
      exact (le_min_iff.1 (le_min_iff.1 h).1).2
    · simp only [if_pos hs] at h
      exact (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 h).2).1).2
  have hextract : ∀ (u : Wall) (s : Side) (hu : u.valid) (t : ℝ≥0),
      (∀ r : ℝ≥0, r ≤ t → δ ≤ wallShoreGap u s g r) →
      (∀ i : u.Idx,
        sAlive s g (s.sign * u.pos i) t ∧
        δ ≤ |g t - sImg s g (s.sign * u.pos i) t| ∧
        δ ≤ |sImg s g (s.sign * u.pos i) t - sImg s g 0 t| ∧
        δ ≤ |sImg s g (s.sign * u.pos i) t - sImg s.opp g 0 t|) ∧
      (∀ i j : u.Idx, i < j →
        δ ≤ |sImg s g (s.sign * u.pos j) t - sImg s g (s.sign * u.pos i) t|) := by
    intro u s hu t hsh
    have h1_at : ∀ (r : ℝ≥0) (hr : r ≤ t) (i : u.Idx),
        δ ≤ |g r - sImg s g (s.sign * u.pos i) r| ∧
        δ ≤ |sImg s g (s.sign * u.pos i) r - sImg s g 0 r| ∧
        δ ≤ |sImg s g (s.sign * u.pos i) r - sImg s.opp g 0 r| := by
      intro r hr i
      have h := (le_min_iff.1 (hsh r hr)).1
      have hle := h.trans (Finset.inf'_le (f := fun o : Option u.Idx => o.elim 1 fun i =>
        min |g r - sImg s g (s.sign * u.pos i) r|
          (min |sImg s g (s.sign * u.pos i) r - sImg s g 0 r|
               |sImg s g (s.sign * u.pos i) r - sImg s.opp g 0 r|)) (Finset.mem_univ (some i)))
      exact ⟨(le_min_iff.1 hle).1, (le_min_iff.1 (le_min_iff.1 hle).2).1, (le_min_iff.1 (le_min_iff.1 hle).2).2⟩
    refine ⟨fun i => ⟨sAlive_of_forall_gt hg hg0 (hu.2 i) t.2 fun r hr => ?_, h1_at t le_rfl i⟩,
      fun i j hij => ?_⟩
    · have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      have h1 := (h1_at r.toNNReal hr' i).1
      rw [Real.coe_toNNReal r hr.1] at h1
      exact hδ.trans_le h1
    · have h := (le_min_iff.1 (hsh t le_rfl)).2
      have hle := h.trans (Finset.inf'_le (f := fun o : Option (u.Idx × u.Idx) => o.elim 1 fun ij =>
        if ij.1 < ij.2 then |sImg s g (s.sign * u.pos ij.2) t - sImg s g (s.sign * u.pos ij.1) t| else 1)
        (Finset.mem_univ (some (i, j))))
      simpa [hij] using hle
  intro t ht
  refine ⟨fun s hs => (hextract (u₁ s) s (hu₁ s hs) t fun r hr => hsh₁ r (hr.trans ht) s hs).1,
    fun s hs => (hextract (u₂ s) s (hu₂ s hs) t fun r hr => hsh₂ r (hr.trans ht) s hs).1,
    fun s hs => (hextract (u₁ s) s (hu₁ s hs) t fun r hr => hsh₁ r (hr.trans ht) s hs).2,
    fun s hs => (hextract (u₂ s) s (hu₂ s hs) t fun r hr => hsh₂ r (hr.trans ht) s hs).2,
    fun hL hR => ?_⟩
  have h := hge t ht; unfold gapMin at h
  simp only [if_pos (And.intro hL hR)] at h
  have hc := (le_min_iff.1 (le_min_iff.1 h).2).2
  constructor
  · intro i j
    exact ((le_min_iff.1 hc).1).trans (Finset.inf'_le
      (f := fun o : Option ((u₁ .left).Idx × (u₁ .right).Idx) => o.elim 1 fun ij =>
        |sImg .right g ((u₁ .right).pos ij.2) t - sImg .left g (-(u₁ .left).pos ij.1) t|)
      (Finset.mem_univ (some (i, j))))
  · intro i j
    exact ((le_min_iff.1 hc).2).trans (Finset.inf'_le
      (f := fun o : Option ((u₂ .left).Idx × (u₂ .right).Idx) => o.elim 1 fun ij =>
        |sImg .right g ((u₂ .right).pos ij.2) t - sImg .left g (-(u₂ .left).pos ij.1) t|)
      (Finset.mem_univ (some (i, j))))

/-- Separated-mark Loewner drift for a wall family `u : Side → Wall` on required shores of `p`. -/
def sepDrift (p : Profile) (u : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (if p.required .left then
    ∑ i : (u .left).Idx, (u .left).diff i / (g t - sImg .left g (-(u .left).pos i) t) else 0) +
  (if p.required .right then
    ∑ j : (u .right).Idx, (u .right).diff j / (g t - sImg .right g ((u .right).pos j) t) else 0)

/-- The separated-mark drift difference `(sepDrift u₁ - sepDrift u₂) / √k` (agrees identically with `thetaRaw`). -/
def sepTheta (p : Profile) (k : ℝ) (u₁ u₂ : Side → Wall) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (sepDrift p u₁ g t - sepDrift p u₂ g t) / √k

theorem sepTheta_eq_thetaRaw {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall}
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom) (g : ℝ → ℝ) (r : ℝ) :
    sepTheta p k u₁ u₂ g r = thetaRaw k (wallWord p u₁) (wallWord p u₂) g r := by
  unfold sepTheta thetaRaw
  congr 1
  have hw_split : ∀ (u : Side → Wall),
      wdrift (wallWord p u) g r =
      openWeight p u .left / (g r - sImg .left g 0 r) +
      openWeight p u .right / (g r - sImg .right g 0 r) +
      sepDrift p u g r := fun u => by
    have hL : msum (wallWord p u).left (fun x => (g r - limg g x r)⁻¹) =
        openWeight p u .left / (g r - sImg .left g 0 r) +
        (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r) else 0) := by
      unfold wallWord openWeight; dsimp only
      by_cases hL : p.required .left
      · simp only [if_pos hL, msum_wall_marks, Side.sign, neg_mul, one_mul, sImg, div_eq_mul_inv]
      · simp [if_neg hL, msum, sImg, div_eq_mul_inv]
    have hR : msum (wallWord p u).right (fun x => gapInv g x r) =
        openWeight p u .right / (g r - sImg .right g 0 r) +
        (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r) else 0) := by
      unfold wallWord openWeight; dsimp only
      by_cases hR : p.required .right
      · simp only [if_pos hR, msum_wall_marks, Side.sign, one_mul, gapInv, sImg, div_eq_mul_inv]
      · simp [if_neg hR, msum, gapInv, sImg, div_eq_mul_inv]
    unfold wdrift sepDrift; rw [hL, hR]; ring
  have hoL : openWeight p u₁ .left = openWeight p u₂ .left := by
    unfold openWeight; split_ifs with h; exact hbot .left h; rfl
  have hoR : openWeight p u₁ .right = openWeight p u₂ .right := by
    unfold openWeight; split_ifs with h; exact hbot .right h; rfl
  rw [hw_split u₁, hw_split u₂, hoL, hoR]; ring

/-- Total separated-mark absolute mass of `u₁` and `u₂` on required shores. -/
def sepMass (p : Profile) (u₁ u₂ : Side → Wall) : ℝ :=
  (if p.required .left then (∑ i : (u₁ .left).Idx, |(u₁ .left).diff i|) + (∑ j : (u₂ .left).Idx, |(u₂ .left).diff j|) else 0) +
  (if p.required .right then (∑ i : (u₁ .right).Idx, |(u₁ .right).diff i|) + (∑ j : (u₂ .right).Idx, |(u₂ .right).diff j|) else 0)

theorem sepMass_nonneg (p : Profile) (u₁ u₂ : Side → Wall) : 0 ≤ sepMass p u₁ u₂ := by
  unfold sepMass
  refine add_nonneg ?_ ?_ <;> split_ifs
  all_goals try exact le_rfl
  all_goals exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem abs_sepTheta_le_of_gapMin {k : ℝ} (hk : 0 < k) {p : Profile} {u₁ u₂ : Side → Wall}
    {g : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ gapMin p u₁ u₂ g t) :
    |sepTheta p k u₁ u₂ g t| ≤ sepMass p u₁ u₂ / (√k * δ) := by
  have hsqk : 0 < √k := Real.sqrt_pos.2 hk
  have hside_le : ∀ (u : Wall) (s : Side), δ ≤ wallShoreGap u s g t →
      |∑ i : u.Idx, u.diff i / (g t - sImg s g (s.sign * u.pos i) t)| ≤
        (∑ i : u.Idx, |u.diff i|) / δ := by
    intro u s hsh
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_div]
    have h1 := ((le_min_iff.1 hsh).1).trans (Finset.inf'_le (f := fun o : Option u.Idx =>
      o.elim 1 fun i => min |g t - sImg s g (s.sign * u.pos i) t|
        (min |sImg s g (s.sign * u.pos i) t - sImg s g 0 t|
             |sImg s g (s.sign * u.pos i) t - sImg s.opp g 0 t|)) (Finset.mem_univ (some i)))
    have hden : δ ≤ |g t - sImg s g (s.sign * u.pos i) t| := (le_min_iff.1 h1).1
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hden
  have hL_bd : |(if p.required .left then ∑ i : (u₁ .left).Idx, (u₁ .left).diff i / (g t - sImg .left g (-(u₁ .left).pos i) t) else 0) -
      (if p.required .left then ∑ j : (u₂ .left).Idx, (u₂ .left).diff j / (g t - sImg .left g (-(u₂ .left).pos j) t) else 0)| ≤
      (if p.required .left then (∑ i : (u₁ .left).Idx, |(u₁ .left).diff i|) + (∑ j : (u₂ .left).Idx, |(u₂ .left).diff j|) else 0) / δ := by
    by_cases hL : p.required .left
    · simp only [if_pos hL]
      unfold gapMin at hgap; simp only [if_pos hL] at hgap
      have h1 := hside_le (u₁ .left) .left (le_min_iff.1 (le_min_iff.1 hgap).1).1
      have h2 := hside_le (u₂ .left) .left (le_min_iff.1 (le_min_iff.1 hgap).1).2
      simp only [Side.sign, neg_mul, one_mul] at h1 h2
      rw [add_div]; exact (abs_sub _ _).trans (add_le_add h1 h2)
    · simp [if_neg hL]
  have hR_bd : |(if p.required .right then ∑ i : (u₁ .right).Idx, (u₁ .right).diff i / (g t - sImg .right g ((u₁ .right).pos i) t) else 0) -
      (if p.required .right then ∑ j : (u₂ .right).Idx, (u₂ .right).diff j / (g t - sImg .right g ((u₂ .right).pos j) t) else 0)| ≤
      (if p.required .right then (∑ i : (u₁ .right).Idx, |(u₁ .right).diff i|) + (∑ j : (u₂ .right).Idx, |(u₂ .right).diff j|) else 0) / δ := by
    by_cases hR : p.required .right
    · simp only [if_pos hR]
      unfold gapMin at hgap; simp only [if_pos hR] at hgap
      have h1 := hside_le (u₁ .right) .right (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hgap).2).1).1
      have h2 := hside_le (u₂ .right) .right (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hgap).2).1).2
      simp only [Side.sign, one_mul] at h1 h2
      rw [add_div]; exact (abs_sub _ _).trans (add_le_add h1 h2)
    · simp [if_neg hR]
  unfold sepTheta sepDrift sepMass
  rw [abs_div, abs_of_pos hsqk, div_le_iff₀ hsqk]
  have hsub : ((if p.required .left then ∑ i : (u₁ .left).Idx, (u₁ .left).diff i / (g t - sImg .left g (-(u₁ .left).pos i) t) else 0) +
      (if p.required .right then ∑ j : (u₁ .right).Idx, (u₁ .right).diff j / (g t - sImg .right g ((u₁ .right).pos j) t) else 0)) -
      ((if p.required .left then ∑ i : (u₂ .left).Idx, (u₂ .left).diff i / (g t - sImg .left g (-(u₂ .left).pos i) t) else 0) +
      (if p.required .right then ∑ j : (u₂ .right).Idx, (u₂ .right).diff j / (g t - sImg .right g ((u₂ .right).pos j) t) else 0)) =
      ((if p.required .left then ∑ i : (u₁ .left).Idx, (u₁ .left).diff i / (g t - sImg .left g (-(u₁ .left).pos i) t) else 0) -
       (if p.required .left then ∑ i : (u₂ .left).Idx, (u₂ .left).diff i / (g t - sImg .left g (-(u₂ .left).pos i) t) else 0)) +
      ((if p.required .right then ∑ j : (u₁ .right).Idx, (u₁ .right).diff j / (g t - sImg .right g ((u₁ .right).pos j) t) else 0) -
       (if p.required .right then ∑ j : (u₂ .right).Idx, (u₂ .right).diff j / (g t - sImg .right g ((u₂ .right).pos j) t) else 0)) := by ring
  rw [hsub]
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add hL_bd hR_bd)
    _ = _ := by field_simp [hsqk.ne', hδ.ne']

theorem continuousAt_sepTheta_of_gapMin_pos {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall}
    {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ≥0} (hgap : 0 < gapMin p u₁ u₂ g t) :
    ContinuousAt (fun r : ℝ≥0 => sepTheta p k u₁ u₂ g r) t := by
  have hgc : Continuous fun r : ℝ≥0 => g r := hg.comp NNReal.continuous_coe
  have hside_c : ∀ (u : Wall) (s : Side), 0 < wallShoreGap u s g t →
      ContinuousAt (fun r : ℝ≥0 => ∑ i : u.Idx, u.diff i / (g r - sImg s g (s.sign * u.pos i) r)) t := by
    intro u s hsh
    show Tendsto _ (𝓝 t) (𝓝 _)
    refine tendsto_finsetSum _ fun i _ => (continuousAt_const.div
      (hgc.continuousAt.sub (continuous_sImg_nn hg s _).continuousAt) ?_).tendsto
    have h1 := ((lt_min_iff.1 hsh).1).trans_le (Finset.inf'_le (f := fun o : Option u.Idx =>
      o.elim 1 fun i => min |g t - sImg s g (s.sign * u.pos i) t|
        (min |sImg s g (s.sign * u.pos i) t - sImg s g 0 t|
             |sImg s g (s.sign * u.pos i) t - sImg s.opp g 0 t|)) (Finset.mem_univ (some i)))
    exact abs_pos.1 (lt_min_iff.1 h1).1
  unfold sepTheta sepDrift
  refine ((ContinuousAt.add ?_ ?_).sub (ContinuousAt.add ?_ ?_)).div_const _
  · by_cases hL : p.required .left
    · simp only [if_pos hL]; unfold gapMin at hgap; simp only [if_pos hL] at hgap
      simpa [Side.sign] using hside_c (u₁ .left) .left (lt_min_iff.1 (lt_min_iff.1 hgap).1).1
    · simp only [if_neg hL]; exact continuousAt_const
  · by_cases hR : p.required .right
    · simp only [if_pos hR]; unfold gapMin at hgap; simp only [if_pos hR] at hgap
      simpa [Side.sign] using hside_c (u₁ .right) .right (lt_min_iff.1 (lt_min_iff.1 (lt_min_iff.1 hgap).2).1).1
    · simp only [if_neg hR]; exact continuousAt_const
  · by_cases hL : p.required .left
    · simp only [if_pos hL]; unfold gapMin at hgap; simp only [if_pos hL] at hgap
      simpa [Side.sign] using hside_c (u₂ .left) .left (lt_min_iff.1 (lt_min_iff.1 hgap).1).2
    · simp only [if_neg hL]; exact continuousAt_const
  · by_cases hR : p.required .right
    · simp only [if_pos hR]; unfold gapMin at hgap; simp only [if_pos hR] at hgap
      simpa [Side.sign] using hside_c (u₂ .right) .right (lt_min_iff.1 (lt_min_iff.1 (lt_min_iff.1 hgap).2).1).2
    · simp only [if_neg hR]; exact continuousAt_const

/-- Elementary `L¹` convergence from a.e. convergence and a uniform `L²` bound on a probability space
(Markov + dominated convergence). -/
theorem tendsto_L1_of_ae_of_L2_bdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hFm : ∀ n, Measurable (F n)) (hfm : Measurable f)
    (hF2 : ∀ n, Integrable (fun ω => F n ω ^ 2) P)
    (hFb : ∀ n, ∫ ω, F n ω ^ 2 ∂P ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) :
    Integrable f P ∧ Tendsto (fun n => ∫ ω, |F n ω - f ω| ∂P) atTop (𝓝 0) := by
  have hf2_le : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    refine lintegral_le_of_ae_tendsto (fun n => ((hFm n).pow_const 2).ennreal_ofReal.aemeasurable)
      (hlim.mono fun ω h => (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).tendsto _ |>.comp h))
      fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hF2 n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hFb n)
  have hf2 : Integrable (fun ω => f ω ^ 2) P := by
    refine ⟨(hfm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hf2_le.trans_lt ENNReal.ofReal_lt_top
  have hf2_int : ∫ ω, f ω ^ 2 ∂P ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ => sq_nonneg _)]
    exact hf2_le
  have hfi : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hf2).mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    change |f ω| ≤ 1 + f ω ^ 2
    nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]
  have hFi : ∀ n, Integrable (F n) P := fun n =>
    ((integrable_const (1 : ℝ)).add (hF2 n)).mono' (hFm n).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      change |F n ω| ≤ 1 + F n ω ^ 2
      nlinarith [sq_nonneg (|F n ω| - 1), sq_abs (F n ω)])
  have hD2 : ∀ n, Integrable (fun ω => (F n ω - f ω) ^ 2) P ∧ ∫ ω, (F n ω - f ω) ^ 2 ∂P ≤ 4 * B := by
    intro n
    have hle : ∀ ω, (F n ω - f ω) ^ 2 ≤ 2 * F n ω ^ 2 + 2 * f ω ^ 2 := fun ω => by
      nlinarith [sq_nonneg (F n ω + f ω)]
    have hi : Integrable (fun ω => (F n ω - f ω) ^ 2) P :=
      (((hF2 n).const_mul 2).add (hf2.const_mul 2)).mono' (((hFm n).sub hfm).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
    refine ⟨hi, ?_⟩
    calc ∫ ω, (F n ω - f ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * F n ω ^ 2 + 2 * f ω ^ 2) ∂P := integral_mono hi (((hF2 n).const_mul 2).add (hf2.const_mul 2)) hle
      _ = 2 * ∫ ω, F n ω ^ 2 ∂P + 2 * ∫ ω, f ω ^ 2 ∂P := by
          rw [integral_add ((hF2 n).const_mul 2) (hf2.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 4 * B := by linarith [hFb n, hf2_int]
  refine ⟨hfi, Metric.tendsto_atTop.2 fun η hη => ?_⟩
  set M : ℝ := max 1 (8 * B / η)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_le : 4 * B / M ≤ η / 2 := by
    rw [div_le_iff₀ hM]
    have : 8 * B / η ≤ M := le_max_right _ _
    have := (div_le_iff₀ hη).1 this
    linarith
  have hdct : Tendsto (fun n => ∫ ω, min M |F n ω - f ω| ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (measurable_const.min ((hFm n).sub hfm).abs).aestronglyMeasurable)
      (integrable_const M)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_min hM.le (abs_nonneg _))]; exact min_le_left _ _)
      (hlim.mono fun ω hω => by
        have h1 : Tendsto (fun n => |F n ω - f ω|) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n => F n ω - f ω) atTop (𝓝 0) := by simpa [sub_self] using hω.sub (tendsto_const_nhds (x := f ω))
          simpa [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
        exact (tendsto_const_nhds (x := M)).min h1 |>.congr' (Eventually.of_forall fun _ => rfl))
    simpa [min_eq_right hM.le] using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdct (η / 2) (half_pos hη)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hsplit : ∀ ω, |F n ω - f ω| ≤ min M |F n ω - f ω| + (F n ω - f ω) ^ 2 / M := fun ω => by
    rcases le_or_gt |F n ω - f ω| M with hle | hgt
    · rw [min_eq_right hle]; linarith [div_nonneg (sq_nonneg (F n ω - f ω)) hM.le]
    · have h1 : |F n ω - f ω| ≤ (F n ω - f ω) ^ 2 / M := by
        rw [le_div_iff₀ hM, ← sq_abs]; nlinarith [abs_nonneg (F n ω - f ω)]
      linarith [le_min hM.le (abs_nonneg (F n ω - f ω))]
  have hmin_i : Integrable (fun ω => min M |F n ω - f ω|) P :=
    (integrable_const M).mono' (measurable_const.min ((hFm n).sub hfm).abs).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (le_min hM.le (abs_nonneg _))]; exact min_le_left _ _)
  have h1 : ∫ ω, |F n ω - f ω| ∂P ≤ (∫ ω, min M |F n ω - f ω| ∂P) + (∫ ω, (F n ω - f ω) ^ 2 ∂P) / M := by
    rw [← integral_div, ← integral_add hmin_i ((hD2 n).1.div_const M)]
    exact integral_mono ((hFi n).sub hfi).abs (hmin_i.add ((hD2 n).1.div_const M)) hsplit
  have h2 : ∫ ω, min M |F n ω - f ω| ∂P < η / 2 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_min hM.le (abs_nonneg _))] at this
    exact this
  have h3 : (∫ ω, (F n ω - f ω) ^ 2 ∂P) / M ≤ 4 * B / M := div_le_div_of_nonneg_right (hD2 n).2 hM.le
  linarith

/-- Countable dense characterization of `∃ s ≤ t, f s ≤ c` for a continuous function `f : ℝ≥0 → ℝ`. -/
theorem exists_le_iff_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) (c : ℝ) :
    (∃ s ≤ t, f s ≤ c) ↔
      ∀ m : ℕ, ∃ q : ℚ, f (min (q : ℝ).toNNReal t) < c + 1 / ((m : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hst, hfs⟩ m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hnhds : {u : ℝ≥0 | f u < c + 1 / ((m : ℝ) + 1)} ∈ 𝓝 s :=
      (isOpen_lt hf continuous_const).mem_nhds (hfs.trans_lt (by linarith))
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) - r / 2 < (s : ℝ) + r / 2 by linarith)
    refine ⟨q, hball ?_⟩
    show dist (min (q : ℝ).toNNReal t) s < r
    rw [NNReal.dist_eq]
    have hq_nn : |(((q : ℝ).toNNReal : ℝ≥0) : ℝ) - (s : ℝ)| ≤ |(q : ℝ) - (s : ℝ)| := by
      rcases le_or_gt (0 : ℝ) (q : ℝ) with hq0 | hq0
      · rw [Real.coe_toNNReal _ hq0]
      · rw [Real.toNNReal_of_nonpos hq0.le, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ s from s.2),
          abs_of_neg (by linarith [show (0 : ℝ) ≤ s from s.2] : (q : ℝ) - (s : ℝ) < 0)]; linarith
    have hmin_le : |((min (q : ℝ).toNNReal t : ℝ≥0) : ℝ) - (s : ℝ)| ≤
        |(((q : ℝ).toNNReal : ℝ≥0) : ℝ) - (s : ℝ)| := by
      simp only [NNReal.coe_min]
      rcases le_total (((q : ℝ).toNNReal : ℝ≥0) : ℝ) (t : ℝ) with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.2 (show (s : ℝ) ≤ t from hst)),
          abs_of_nonneg (sub_nonneg.2 ((show (s : ℝ) ≤ t from hst).trans hle))]
        linarith
    have hqs : |(q : ℝ) - (s : ℝ)| < r := by rw [abs_lt]; constructor <;> linarith
    exact lt_of_le_of_lt (hmin_le.trans hq_nn) hqs
  · intro hall
    choose q hq using hall
    let u : ℕ → ℝ≥0 := fun m => min (q m : ℝ).toNNReal t
    have hu : ∀ m, u m ∈ Icc (0 : ℝ≥0) t := fun m => ⟨bot_le, min_le_right _ _⟩
    obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
    refine ⟨s, hs.2, ?_⟩
    have hf_lim : Tendsto (fun m => f (u (φ m))) atTop (𝓝 (f s)) := (hf.tendsto s).comp hlim
    have hc_lim : Tendsto (fun m => c + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 c) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
      simpa using tendsto_const_nhds.add h1
    exact le_of_tendsto_of_tendsto' hf_lim hc_lim fun m => (hq (φ m)).le

/-- **Fixed-tube Girsanov coupling on `spanRegion p u₁ u₂ ε`**:
for `0 < ε < epsMax p u₁ u₂`, the stopped law `(chordal k (wallWord p u₂)).map (·.through U_ε)` equals
`Q_ε.map (fun ω => (a ω).path.through U_ε)` where `Q_ε = weight P Z_ε` has `Z_ε = constScale * profileF u₂ / profileF u₁`
`P`-a.e. on `{ω | Disjoint (a ω).path.trace U_ε}`. -/
theorem stopped_eq_weight_spanRegion {k : ℝ} {p : Profile} {u₁ u₂ : Side → Wall} {ε : ℝ}
    (hk : ordinary k) (hp : p.valid)
    (hu₁ : ∀ s, p.required s → (u₁ s).valid ∧ ∀ r, avoid k ≤ (u₁ s).val r)
    (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hready₂ : (wallWord p u₂).ready)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top)
    (hε : 0 < ε) (hεm : ε < epsMax p u₁ u₂) :
    ∀ E : Set Curve, MeasurableSet E → E ⊆ {c | Disjoint c.trace (spanRegion p u₁ u₂ ε)} →
      chordal k (wallWord p u₂) E =
        (ENNReal.ofReal (constScale p k u₁ u₂) •
          weight (chordal k (wallWord p u₁))
            (fun c => profileF p k u₂ c / profileF p k u₁ c)) E := by
  set U := spanRegion p u₁ u₂ ε with hUdef
  set w₁ := wallWord p u₁ with hw₁def
  set w₂ := wallWord p u₂ with hw₂def
  have hUc : IsClosed U := isClosed_spanRegion p u₁ u₂ ε
  have hu₁v : ∀ s, p.required s → (u₁ s).valid := fun s hs => (hu₁ s hs).1
  have hleg₁ : w₁.legal := wallWord_legal_of_avoid hk hp hu₁
  have hready₁ : w₁.ready := word_ready_of_legal hleg₁
  have hwo : w₁.ordered := hready₁.1
  have hwr : ¬ ForceWord.ThresholdCondition w₁.ρL w₁.ρR 0 w₁.xL w₁.xR := hready₁.2
  have hvo : w₂.ordered := hready₂.1
  have hkpos : 0 < k := hk.1
  have hsqk : 0 < √k := Real.sqrt_pos.2 hkpos
  -- Deterministic Koebe energy bound on `U`
  obtain ⟨E_span, hE_span0, hE_span⟩ := exists_energy_bound_spanRegion hkpos hu₁v hu₂ hbot htop hε hεm
  set E_lim : ℝ := E_span + 1 with hElim_def
  have hElim_pos : 0 < E_lim := by linarith
  -- Build a good evolution of `w₁`
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hkpos w₁.xL w₁.xR w₁.ρL w₁.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, _, _, _, hBc, _⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hkpos hE
  set X := driveOf w₁ W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗def
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  have hBF : IsFilteredBrownianReal 𝓗 B P := hEv.2.1
  have hBpre : IsFilteredPreBrownian B 𝓗 P := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  obtain ⟨η, _, hηc, hgen⟩ := traceStep hkpos hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  -- Stage path law = `chordal k w₁`
  have hpath_law : chordal k w₁ = P.map fun ω => pathOf ((X ω).killed w₁) := by
    rw [chordal_eq_of_evolves hkpos hwo hEv,
      AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable (N2_1.aemeasurable_killed hkpos hEv)]
    rfl
  have hpath_eq_stage : ∀ᵐ ω ∂P, pathOf ((X ω).killed w₁) = (⟨X ω, η ω⟩ : Stage).path := by
    filter_upwards [hgen, hEv.2.2.2.2.2] with ω hg hp
    exact pathOf_killed (a := ⟨X ω, η ω⟩) w₁ hg (hXc ω) hp.1
  have hsimple_ae : ∀ᵐ ω ∂P, IGBlueprint.Lib.N2_8.SimpleStage ⟨X ω, η ω⟩ := by
    have hinj := IGBlueprint.Lib.N2_8Four.aux25_le hk.1 hk.2 hEv.2
    filter_upwards [hgen, hinj, hEv.2.2.2.2.2] with ω hg hi hp
    exact IGBlueprint.Lib.N2_8.simpleStage_of hg.1 (hXc ω) hp.1 (hi (η ω) hg.1)
  have hpath_meas : Measurable fun ω => pathOf ((X ω).killed w₁) :=
    measurable_pathOf.comp (N2_1.measurable_killed w₁ hXm fun ω => continuous_driveOf ω)
  have hpath_mid : ∀ᵐ ω ∂P, p.isMiddle (⟨X ω, η ω⟩ : Stage).path := by
    have hmid_law : ∀ᵐ c ∂(P.map fun ω => pathOf ((X ω).killed w₁)), p.isMiddle c :=
      hpath_law ▸ ae_isMiddle_wallWord hk hp hu₁
    set S := toMeasurable (P.map fun ω => pathOf ((X ω).killed w₁)) {c | ¬ p.isMiddle c}
    have hS0 : P ((fun ω => pathOf ((X ω).killed w₁)) ⁻¹' S) = 0 := by
      rw [← Measure.map_apply hpath_meas (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact ae_iff.1 hmid_law
    have hnotS : ∀ᵐ ω ∂P, pathOf ((X ω).killed w₁) ∉ S := ae_iff.2 (by simpa [preimage] using hS0)
    filter_upwards [hnotS, hpath_eq_stage] with ω hω heq
    by_contra hnm
    exact hω (subset_toMeasurable _ _ (by rw [heq]; exact hnm))
  -- Almost surely, `(X ω).life = ⊤` (since `w₁` is legal, `p.isMiddle` has `finish = pole`, or from `hleg₁`)
  have hlife_top : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by
    filter_upwards [hgen, hpath_mid] with ω hg hmid
    by_contra hne
    have hfin : (⟨X ω, η ω⟩ : Stage).path.finish = pt (η ω (X ω).life.toNNReal) := by
      have hg' := good_of_generated hg
      rw [path_eq_raw hg']
      show (Curve.ofRaw (raw ⟨X ω, η ω⟩)).finish = _
      have h1 := N4_3Rep.finish_ofRaw (raw ⟨X ω, η ω⟩)
      rw [h1, raw_apply, if_pos hg']
      show (⟨X ω, η ω⟩ : Stage).fromTime 1 = pt (η ω (X ω).life.toNNReal)
      unfold Stage.fromTime Stage.endPoint
      simp [hne]
    exact OnePoint.coe_ne_infty _ (hfin.symm.trans hmid.2.2.1)
  -- Adaptedness before `ζ` of `gapMin` and `sepTheta`
  set Wp : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
  set ζp : Ω → ℝ≥0∞ := fun ω => (X ω).life
  have hζ_meas : ∀ t : ℝ≥0, MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζp ω} := fun t => by
    simpa [ζp] using hXa t univ MeasurableSet.univ
  have hsImg_ab : ∀ (s : Side) (x : ℝ), AdaptedBefore 𝓗 ζp (fun t ω => sImg s (X ω).realDriver x t) := by
    intro s x
    cases s
    · have hWa' : AdaptedBefore 𝓗 ζp (fun t ω => -Wp t ω) := fun t A hA => by
        have := hXa t (Neg.neg ⁻¹' A) (measurable_neg hA); simpa [Wp] using this
      refine adaptedBefore_of_eq hζ_meas (Y' := fun t ω =>
        -rightImg (Bessel.realPath (N2_5.frzP (fun t ω => -Wp t ω) ζp t) ω) (-x) t)
        (fun t => (MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
          (W := N2_5.frzP (fun t ω => -Wp t ω) ζp t) (measurable_frzP hWa' t)
          (continuous_frzP (fun ω => (hXc ω).neg) t) (-x) t).neg) fun t ω ht => ?_
      have hYc := continuous_frzP (W := fun t ω => -Wp t ω) (ζ := ζp) (fun ω => (hXc ω).neg) t ω
      show -rightImg _ _ _ = -rightImg _ _ _
      congr 1
      refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show -(X ω).W r.toNNReal = N2_5.frzP (fun t ω => -Wp t ω) ζp t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζp ω from ht, ↓reduceIte, min_eq_left h1, Wp]
    · refine adaptedBefore_of_eq hζ_meas (Y' := fun t ω =>
        rightImg (Bessel.realPath (N2_5.frzP Wp ζp t) ω) x t)
        (fun t => MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
          (W := N2_5.frzP Wp ζp t) (measurable_frzP hXa t) (continuous_frzP hXc t) x t)
        fun t ω ht => ?_
      have hYc := continuous_frzP (W := Wp) (ζ := ζp) hXc t ω
      refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show (X ω).W r.toNNReal = N2_5.frzP Wp ζp t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζp ω from ht, ↓reduceIte, min_eq_left h1, Wp]
  -- Helper: measurable `frzP`-version of `gapMin` and `sepTheta` at time `s ≤ t`
  have hgapMin_ab : AdaptedBefore 𝓗 ζp (fun t ω => gapMin p u₁ u₂ (X ω).realDriver t) := by
    have hfrz_sImg : ∀ (t : ℝ≥0) (s : Side) (x : ℝ),
        Measurable[𝓗 t] fun ω => sImg s (Bessel.realPath (N2_5.frzP Wp ζp t) ω) x t := by
      intro t s x
      cases s
      · have hWa' : AdaptedBefore 𝓗 ζp (fun t ω => -Wp t ω) := fun s A hA => by
          have := hXa s (Neg.neg ⁻¹' A) (measurable_neg hA); simpa [Wp] using this
        have h1 := (MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
          (W := N2_5.frzP (fun t ω => -Wp t ω) ζp t) (measurable_frzP hWa' t)
          (continuous_frzP (fun ω => (hXc ω).neg) t) (-x) t).neg
        have heq : (fun ω => -rightImg (Bessel.realPath (N2_5.frzP (fun t ω => -Wp t ω) ζp t) ω) (-x) ↑t) =
            (fun ω => -rightImg (fun r => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) (-x) ↑t) := funext fun ω => by
          congr 1
          have hcn : Continuous (fun r : ℝ => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) :=
            Continuous.neg ((continuous_frzP (W := Wp) (ζ := ζp) hXc t ω).comp continuous_real_toNNReal)
          refine Supp8.GB6.rightImg_congr hcn t.coe_nonneg fun r _ => ?_
          by_cases h : (t : ℝ≥0∞) < ζp ω <;> simp [N2_5.frzP, Bessel.realPath, h]
        change Measurable[𝓗 t] fun ω => -rightImg (fun r => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) (-x) ↑t
        rwa [← heq]
      · exact MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t))
          (W := N2_5.frzP Wp ζp t) (measurable_frzP hXa t) (continuous_frzP hXc t) x t
    have hfrz_W : ∀ t : ℝ≥0, Measurable[𝓗 t] fun ω => Bessel.realPath (N2_5.frzP Wp ζp t) ω t := fun t => by
      simpa [Bessel.realPath] using measurable_frzP hXa t t
    have hfrz_gap : ∀ t : ℝ≥0, Measurable[𝓗 t] fun ω => gapMin p u₁ u₂ (Bessel.realPath (N2_5.frzP Wp ζp t) ω) t := by
      intro t
      have hmeas_inf' : ∀ {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ),
          (∀ i ∈ s, Measurable[𝓗 t] (f i)) → Measurable[𝓗 t] (fun ω => s.inf' hs fun i => f i ω) := by
        intro ι s hs f hf
        letI : MeasurableSpace Ω := 𝓗 t
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hf a (Finset.mem_singleton_self a)
        | cons a s ha hs ih =>
          have heq : (fun ω => (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) fun i => f i ω) =
              fun ω => min (f a ω) (s.inf' hs fun i => f i ω) := by
            funext ω; exact Finset.inf'_cons hs (fun i => f i ω)
          rw [heq]
          exact (hf a (Finset.mem_cons_self a s)).min (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hws : ∀ (u : Wall) (s : Side),
          Measurable[𝓗 t] fun ω => wallShoreGap u s (Bessel.realPath (N2_5.frzP Wp ζp t) ω) t := fun u s => by
        unfold wallShoreGap
        letI : MeasurableSpace Ω := 𝓗 t
        refine Measurable.min ?_ ?_
        · refine hmeas_inf' _ _ _ fun o _ => ?_
          cases o with
          | none => exact measurable_const
          | some i =>
            exact ((hfrz_W t).sub (hfrz_sImg t s _)).abs.min
              ((((hfrz_sImg t s _).sub (hfrz_sImg t s 0)).abs).min
               (((hfrz_sImg t s _).sub (hfrz_sImg t s.opp 0)).abs))
        · refine hmeas_inf' _ _ _ fun o _ => ?_
          cases o with
          | none => exact measurable_const
          | some ij =>
            by_cases h : ij.1 < ij.2
            · change Measurable[𝓗 t] fun ω => if ij.1 < ij.2 then _ else _
              simp only [if_pos h]; exact ((hfrz_sImg t s _).sub (hfrz_sImg t s _)).abs
            · change Measurable[𝓗 t] fun ω => if ij.1 < ij.2 then _ else _
              simp only [if_neg h]; exact measurable_const
      have hwc : ∀ (u : Side → Wall),
          Measurable[𝓗 t] fun ω => wallCrossGap u (Bessel.realPath (N2_5.frzP Wp ζp t) ω) t := fun u => by
        unfold wallCrossGap
        letI : MeasurableSpace Ω := 𝓗 t
        refine hmeas_inf' _ _ _ fun o _ => ?_
        cases o with
        | none => exact measurable_const
        | some ij => exact ((hfrz_sImg t .right _).sub (hfrz_sImg t .left _)).abs
      unfold gapMin
      letI : MeasurableSpace Ω := 𝓗 t
      refine Measurable.min (by split_ifs; exact (hws _ _).min (hws _ _); exact measurable_const)
        (Measurable.min (by split_ifs; exact (hws _ _).min (hws _ _); exact measurable_const)
          (by split_ifs; exact (hwc _).min (hwc _); exact measurable_const))
    refine adaptedBefore_of_eq hζ_meas hfrz_gap fun t ω ht => ?_
    have hYc := (continuous_frzP (W := Wp) (ζ := ζp) hXc t ω).comp continuous_real_toNNReal
    have hcongr_W : ∀ r ∈ Icc (0 : ℝ) t, (X ω).realDriver r = Bessel.realPath (N2_5.frzP Wp ζp t) ω r := fun r hr => by
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show (X ω).W r.toNNReal = N2_5.frzP Wp ζp t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζp ω from ht, ↓reduceIte, min_eq_left h1, Wp]
    have hs_eq : ∀ s x, sImg s (X ω).realDriver x t = sImg s (Bessel.realPath (N2_5.frzP Wp ζp t) ω) x t := fun s x => by
      cases s
      · exact limg_congr hYc t.coe_nonneg hcongr_W x
      · exact Supp8.GB6.rightImg_congr hYc t.coe_nonneg hcongr_W
    have hWt : (X ω).realDriver t = Bessel.realPath (N2_5.frzP Wp ζp t) ω t := hcongr_W t ⟨t.coe_nonneg, le_rfl⟩
    unfold gapMin wallShoreGap wallCrossGap
    simp only [hWt, hs_eq]
  -- Define `δ_n`, `C_n`, clamped energy `E_n`, stopping times `τ_n`, drifts `θ_n`, densities `Z_n`
  have hgm0_pos : 0 < gapMin0 p u₁ u₂ := gapMin0_pos hu₁v hu₂
  let δ : ℕ → ℝ := fun n => gapMin0 p u₁ u₂ / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_anti : Antitone δ := fun m n hmn => by
    dsimp only [δ]; exact div_le_div_of_nonneg_left hgm0_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hδ_lt0 : ∀ n, δ n < gapMin0 p u₁ u₂ := fun n => by
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
      push_cast; ring
    simpa [δ, div_eq_mul_inv] using h1.const_mul (gapMin0 p u₁ u₂)
  let C : ℕ → ℝ := fun n => sepMass p u₁ u₂ / (√k * δ n) + 1
  have hC_pos : ∀ n, 0 < C n := fun n => by
    dsimp only [C]; linarith [div_nonneg (sepMass_nonneg p u₁ u₂) (mul_pos hsqk (hδ_pos n)).le]
  have hC_mono : Monotone C := fun m n hmn => by
    dsimp only [C]
    have h1 := div_le_div_of_nonneg_left (sepMass_nonneg p u₁ u₂) (mul_pos hsqk (hδ_pos n))
      (mul_le_mul_of_nonneg_left (hδ_anti hmn) hsqk.le)
    linarith
  let sqC : ℕ → (ℝ → ℝ) → ℝ → ℝ := fun n g r => min (C n ^ 2) (sepTheta p k u₁ u₂ g r ^ 2)
  have hsqC_eq : ∀ n g r, sqC n g r = clampR (C n) (sepTheta p k u₁ u₂ g r) ^ 2 := fun n g r => by
    dsimp only [sqC]
    rcases le_or_gt |sepTheta p k u₁ u₂ g r| (C n) with hle | hgt
    · rw [clampR_of_abs_le hle, min_eq_right]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · have habs : |clampR (C n) (sepTheta p k u₁ u₂ g r)| = C n := by
        unfold clampR
        rcases le_total 0 (sepTheta p k u₁ u₂ g r) with hx | hx
        · rw [abs_of_nonneg hx] at hgt
          rw [min_eq_left hgt.le, max_eq_right (by linarith [hC_pos n]), abs_of_pos (hC_pos n)]
        · rw [abs_of_nonpos hx] at hgt
          rw [min_eq_right (by linarith [hC_pos n]), max_eq_left (by linarith), abs_neg, abs_of_pos (hC_pos n)]
      have hsq : clampR (C n) (sepTheta p k u₁ u₂ g r) ^ 2 = C n ^ 2 := by
        rw [← sq_abs, habs]
      rw [hsq, min_eq_left]
      rw [← sq_abs (sepTheta p k u₁ u₂ g r)]; exact pow_le_pow_left₀ (hC_pos n).le hgt.le 2
  let Eacc : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => ∫ r in (0 : ℝ)..(t : ℝ), sqC n (X ω).realDriver (r.toNNReal : ℝ)
  have hsqC_meas : ∀ n ω, Measurable fun r : ℝ => sqC n (X ω).realDriver (r.toNNReal : ℝ) := by
    intro n ω
    have hg : Continuous (X ω).realDriver := continuous_realDriver_of_drive (hXc ω)
    have hgm : Measurable fun r : ℝ => (X ω).realDriver (r.toNNReal : ℝ) :=
      (hg.comp NNReal.continuous_coe).measurable.comp measurable_real_toNNReal
    have hsIm : ∀ s x, Measurable fun r : ℝ => sImg s (X ω).realDriver x (r.toNNReal : ℝ) := fun s x =>
      (continuous_sImg_nn hg s x).measurable.comp measurable_real_toNNReal
    have hsep : ∀ u : Side → Wall, Measurable fun r : ℝ => sepDrift p u (X ω).realDriver (r.toNNReal : ℝ) := fun u => by
      unfold sepDrift
      refine Measurable.add ?_ ?_
      · by_cases hL : p.required .left
        · simp only [if_pos hL]
          exact Finset.measurable_sum _ fun i _ => measurable_const.div (hgm.sub (hsIm .left _))
        · simp only [if_neg hL]; exact measurable_const
      · by_cases hR : p.required .right
        · simp only [if_pos hR]
          exact Finset.measurable_sum _ fun j _ => measurable_const.div (hgm.sub (hsIm .right _))
        · simp only [if_neg hR]; exact measurable_const
    exact measurable_const.min ((((hsep u₁).sub (hsep u₂)).div_const √k).pow_const 2)
  have hsqC_int : ∀ n ω (a b : ℝ), IntervalIntegrable (fun r : ℝ => sqC n (X ω).realDriver (r.toNNReal : ℝ)) volume a b := by
    intro n ω a b
    refine intervalIntegrable_of_bdd (hsqC_meas n ω) (C := C n ^ 2) (fun r => ?_) a b
    rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _
  have hEacc_cont : ∀ n ω, Continuous fun t : ℝ≥0 => Eacc n t ω := fun n ω =>
    (intervalIntegral.continuous_primitive (fun a b => hsqC_int n ω a b) 0).comp NNReal.continuous_coe
  have hEacc_mono : ∀ n ω, Monotone fun t : ℝ≥0 => Eacc n t ω := fun n ω s t hst => by
    dsimp only [Eacc]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsqC_int n ω 0 s) (hsqC_int n ω s t)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (show (s : ℝ) ≤ t from hst)
      (f := fun r : ℝ => sqC n (X ω).realDriver (r.toNNReal : ℝ)) fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)]
  have hEacc_ab : ∀ n, AdaptedBefore 𝓗 ζp (Eacc n) := by
    intro n
    -- For fixed `t : ℝ≥0`, `Eacc n t ω` on `{(t : ℝ≥0∞) < ζp ω}` is `∫_0^t sqC n (frzP W ζ t ω) r dr`
    have hfrz_prog : ∀ t : ℝ≥0,
        Measurable[𝓗 t] fun ω => ∫ r in (0 : ℝ)..(t : ℝ),
          sqC n (Bessel.realPath (N2_5.frzP Wp ζp t) ω) (r.toNNReal : ℝ) := by
      intro t
      set F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 (𝓗 t) (𝓗.le t)
      have hYc := continuous_frzP (W := Wp) (ζ := ζp) hXc t
      have hWa := measurable_frzP hXa t
      have hsImg_prog : ∀ s x, IsStronglyProgressive F
          (fun u ω => sImg s (Bessel.realPath (N2_5.frzP Wp ζp t) ω) x u) := by
        intro s x
        refine isStronglyProgressive_of_rightContinuous (fun u => ?_) fun ω u =>
          (continuous_sImg_nn ((hYc ω).comp continuous_real_toNNReal) s x).continuousAt.continuousWithinAt
        cases s
        · have hWa' : AdaptedBefore 𝓗 ζp (fun s ω => -Wp s ω) := fun s A hA => by
            have := hXa s (Neg.neg ⁻¹' A) (measurable_neg hA); simpa [Wp] using this
          have h1 := (MartChar.measurable_rightImg_realPath (𝓕 := F)
            (W := N2_5.frzP (fun s ω => -Wp s ω) ζp t) (measurable_frzP hWa' t)
            (continuous_frzP (fun ω => (hXc ω).neg) t) (-x) u).neg
          have heq : (fun ω => -rightImg (Bessel.realPath (N2_5.frzP (fun s ω => -Wp s ω) ζp t) ω) (-x) ↑u) =
              (fun ω => -rightImg (fun r => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) (-x) ↑u) := funext fun ω => by
            congr 1
            have hcn : Continuous (fun r : ℝ => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) :=
              Continuous.neg ((hYc ω).comp continuous_real_toNNReal)
            refine Supp8.GB6.rightImg_congr hcn u.coe_nonneg fun r _ => ?_
            by_cases h : (t : ℝ≥0∞) < ζp ω <;> simp [N2_5.frzP, Bessel.realPath, h]
          have h2 : Measurable[𝓗 t] fun ω => -rightImg (fun r => -(Bessel.realPath (N2_5.frzP Wp ζp t) ω r)) (-x) ↑u := by
            rwa [← heq]
          exact h2.stronglyMeasurable
        · exact (MartChar.measurable_rightImg_realPath (𝓕 := F)
            (W := N2_5.frzP Wp ζp t) hWa hYc x u).stronglyMeasurable
      have hW_prog : IsStronglyProgressive F (fun u ω => Bessel.realPath (N2_5.frzP Wp ζp t) ω u) :=
        isStronglyProgressive_of_rightContinuous (fun u => by
          have heq : (fun ω => Bessel.realPath (N2_5.frzP Wp ζp t) ω u) = (fun ω => N2_5.frzP Wp ζp t u ω) :=
            funext fun ω => by simp [Bessel.realPath, Real.toNNReal_coe]
          have h2 : Measurable[𝓗 t] fun ω => Bessel.realPath (N2_5.frzP Wp ζp t) ω u := by
            rw [heq]; exact hWa u
          exact h2.stronglyMeasurable)
          (fun ω u => ((hYc ω).comp continuous_real_toNNReal |>.comp NNReal.continuous_coe).continuousAt.continuousWithinAt)
      have hsep_prog : ∀ u : Side → Wall, IsStronglyProgressive F
          (fun r ω => sepDrift p u (Bessel.realPath (N2_5.frzP Wp ζp t) ω) r) := fun u => by
        intro i
        letI : MeasurableSpace Ω := 𝓗 t
        have hmW : Measurable fun q : Iic i × Ω => Bessel.realPath (N2_5.frzP Wp ζp t) q.2 q.1 := (hW_prog i).measurable
        have hms : ∀ s x, Measurable fun q : Iic i × Ω => sImg s (Bessel.realPath (N2_5.frzP Wp ζp t) q.2) x q.1 :=
          fun s x => (hsImg_prog s x i).measurable
        refine Measurable.stronglyMeasurable (Measurable.add ?_ ?_)
        · by_cases hL : p.required .left
          · simp only [if_pos hL]
            exact Finset.measurable_sum _ fun j _ => measurable_const.div (hmW.sub (hms .left _))
          · simp only [if_neg hL]; exact measurable_const
        · by_cases hR : p.required .right
          · simp only [if_pos hR]
            exact Finset.measurable_sum _ fun j _ => measurable_const.div (hmW.sub (hms .right _))
          · simp only [if_neg hR]; exact measurable_const
      have hsq_prog : IsStronglyProgressive F
          (fun r ω => sqC n (Bessel.realPath (N2_5.frzP Wp ζp t) ω) r) := fun i => by
        letI : MeasurableSpace Ω := 𝓗 t
        exact (measurable_const.min ((((hsep_prog u₁ i).measurable.sub (hsep_prog u₂ i).measurable).div_const √k).pow_const 2)).stronglyMeasurable
      exact (stronglyMeasurable_integral_comp hsq_prog measurable_id t).measurable
    refine adaptedBefore_of_eq hζ_meas hfrz_prog fun t ω ht => ?_
    have hYc := (continuous_frzP (W := Wp) (ζ := ζp) hXc t ω).comp continuous_real_toNNReal
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hcongr_W : ∀ u ∈ Icc (0 : ℝ) (r.toNNReal : ℝ),
        (X ω).realDriver u = Bessel.realPath (N2_5.frzP Wp ζp t) ω u := fun u hu => by
      have hu1 : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hr'
      show (X ω).W u.toNNReal = N2_5.frzP Wp ζp t u.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζp ω from ht, ↓reduceIte, min_eq_left hu1, Wp]
    have hs_eq : ∀ s x, sImg s (X ω).realDriver x (r.toNNReal : ℝ) =
        sImg s (Bessel.realPath (N2_5.frzP Wp ζp t) ω) x (r.toNNReal : ℝ) := fun s x => by
      cases s
      · exact limg_congr hYc r.toNNReal.coe_nonneg hcongr_W x
      · exact Supp8.GB6.rightImg_congr hYc r.toNNReal.coe_nonneg hcongr_W
    have hWr : (X ω).realDriver (r.toNNReal : ℝ) = Bessel.realPath (N2_5.frzP Wp ζp t) ω (r.toNNReal : ℝ) :=
      hcongr_W _ ⟨r.toNNReal.coe_nonneg, le_rfl⟩
    dsimp only [sqC]; unfold sepTheta sepDrift
    simp only [hWr, hs_eq]
  -- Define `X`-only stopping times `τ n`
  let hitSet : ℕ → Ω → Set ℝ≥0 := fun n ω =>
    {s : ℝ≥0 | s = (n : ℝ≥0) ∨ ζp ω ≤ (s : ℝ≥0∞) ∨
      gapMin p u₁ u₂ (X ω).realDriver s ≤ δ n ∨ E_lim ≤ Eacc n s ω}
  have hhit_closed : ∀ n ω, IsClosed (hitSet n ω) := fun n ω =>
    isClosed_singleton.union
      ((isClosed_le continuous_const ENNReal.continuous_coe).union
        ((isClosed_le (continuous_gapMin_nn p u₁ u₂ (continuous_realDriver_of_drive (hXc ω))) continuous_const).union
          (isClosed_le continuous_const (hEacc_cont n ω))))
  have hhit_mem_n : ∀ n ω, (n : ℝ≥0) ∈ hitSet n ω := fun n ω => Or.inl rfl
  let τ : ℕ → Ω → ℝ≥0 := fun n ω => sInf (hitSet n ω)
  have hτ_mem : ∀ n ω, τ n ω ∈ hitSet n ω := fun n ω =>
    (hhit_closed n ω).csInf_mem ⟨(n : ℝ≥0), hhit_mem_n n ω⟩ (OrderBot.bddBelow _)
  have hτ_le_n : ∀ n ω, τ n ω ≤ (n : ℝ≥0) := fun n ω =>
    csInf_le (OrderBot.bddBelow _) (hhit_mem_n n ω)
  have hτ_st : ∀ n (t : ℝ≥0), MeasurableSet[𝓗 t] {ω | τ n ω ≤ t} := by
    intro n t
    by_cases htn : (n : ℝ≥0) ≤ t
    · have : {ω | τ n ω ≤ t} = univ := eq_univ_of_forall fun ω => (hτ_le_n n ω).trans htn
      rw [this]; exact MeasurableSet.univ
    · have ht_lt_n : t < (n : ℝ≥0) := not_le.1 htn
      have heq : {ω | τ n ω ≤ t} = {ω | ζp ω ≤ (t : ℝ≥0∞)} ∪
          ({ω | (t : ℝ≥0∞) < ζp ω} ∩
            ((⋂ m : ℕ, ⋃ q : ℚ, {ω | (t : ℝ≥0∞) < ζp ω ∧
                gapMin p u₁ u₂ (X ω).realDriver (min (q : ℝ).toNNReal t) < δ n + 1 / ((m : ℝ) + 1)}) ∪
             (⋂ m : ℕ, ⋃ q : ℚ, {ω | (t : ℝ≥0∞) < ζp ω ∧
                -Eacc n (min (q : ℝ).toNNReal t) ω < -E_lim + 1 / ((m : ℝ) + 1)}))) := by
        ext ω
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter, mem_iUnion]
        have hiff : τ n ω ≤ t ↔ ∃ s ≤ t, s ∈ hitSet n ω :=
          ⟨fun h => ⟨τ n ω, h, hτ_mem n ω⟩, fun ⟨s, hst, hs⟩ => (csInf_le (OrderBot.bddBelow _) hs).trans hst⟩
        rw [hiff]
        by_cases hζ : ζp ω ≤ (t : ℝ≥0∞)
        · simp only [hζ, true_or, iff_true]
          refine ⟨(ζp ω).toNNReal, ?_, Or.inr (Or.inl ?_)⟩
          · have hfin : ζp ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hζ
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact hζ
          · have hfin : ζp ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hζ
            rw [ENNReal.coe_toNNReal hfin]
        · have hζlt : (t : ℝ≥0∞) < ζp ω := not_le.1 hζ
          simp only [hζ, hζlt, false_or, true_and]
          have h1 : (∃ s ≤ t, s ∈ hitSet n ω) ↔
              (∃ s ≤ t, gapMin p u₁ u₂ (X ω).realDriver s ≤ δ n) ∨ (∃ s ≤ t, -Eacc n s ω ≤ -E_lim) := by
            constructor
            · rintro ⟨s, hst, hs | hs | hs | hs⟩
              · exact absurd (hs ▸ hst) (not_le.2 ht_lt_n)
              · exact absurd (hs.trans (ENNReal.coe_le_coe.2 hst)) hζ
              · exact Or.inl ⟨s, hst, hs⟩
              · exact Or.inr ⟨s, hst, by linarith⟩
            · rintro (⟨s, hst, hs⟩ | ⟨s, hst, hs⟩)
              · exact ⟨s, hst, Or.inr (Or.inr (Or.inl hs))⟩
              · exact ⟨s, hst, Or.inr (Or.inr (Or.inr (by linarith)))⟩
          rw [h1, exists_le_iff_rat (f := fun s : ℝ≥0 => gapMin p u₁ u₂ (X ω).realDriver s)
              (continuous_gapMin_nn p u₁ u₂ (continuous_realDriver_of_drive (hXc ω))) t (δ n),
            exists_le_iff_rat (f := fun s : ℝ≥0 => -Eacc n s ω) (Continuous.neg (hEacc_cont n ω)) t (-E_lim)]
          simp only [NNReal.coe_min]
      rw [heq]
      have hζc : MeasurableSet[𝓗 t] {ω | ζp ω ≤ (t : ℝ≥0∞)} := by
        have : {ω | ζp ω ≤ (t : ℝ≥0∞)} = {ω | (t : ℝ≥0∞) < ζp ω}ᶜ := by ext ω; simp
        rw [this]; exact (hζ_meas t).compl
      refine hζc.union ((hζ_meas t).inter (MeasurableSet.union ?_ ?_))
      · refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
        have hle : min (q : ℝ).toNNReal t ≤ t := min_le_right _ _
        have hm := 𝓗.mono hle _ (hgapMin_ab (min (q : ℝ).toNNReal t) (Iio (δ n + 1 / ((m : ℝ) + 1))) measurableSet_Iio)
        have hsub : {ω | (t : ℝ≥0∞) < ζp ω ∧ gapMin p u₁ u₂ (X ω).realDriver (min (q : ℝ).toNNReal t) < δ n + 1 / ((m : ℝ) + 1)} =
            {ω | (t : ℝ≥0∞) < ζp ω} ∩ {ω | ((min (q : ℝ).toNNReal t : ℝ≥0) : ℝ≥0∞) < ζp ω ∧
              gapMin p u₁ u₂ (X ω).realDriver (min (q : ℝ).toNNReal t) ∈ Iio (δ n + 1 / ((m : ℝ) + 1))} := by
          ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [hsub]; exact (hζ_meas t).inter hm
      · refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
        have hle : min (q : ℝ).toNNReal t ≤ t := min_le_right _ _
        have hm := 𝓗.mono hle _ (hEacc_ab n (min (q : ℝ).toNNReal t)
          ((fun x => -x) ⁻¹' Iio (-E_lim + 1 / ((m : ℝ) + 1))) (measurable_neg measurableSet_Iio))
        have hsub : {ω | (t : ℝ≥0∞) < ζp ω ∧ -Eacc n (min (q : ℝ).toNNReal t) ω < -E_lim + 1 / ((m : ℝ) + 1)} =
            {ω | (t : ℝ≥0∞) < ζp ω} ∩ {ω | ((min (q : ℝ).toNNReal t : ℝ≥0) : ℝ≥0∞) < ζp ω ∧
              Eacc n (min (q : ℝ).toNNReal t) ω ∈ (fun x => -x) ⁻¹' Iio (-E_lim + 1 / ((m : ℝ) + 1))} := by
          ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [hsub]; exact (hζ_meas t).inter hm
  -- Properties of `τ n` before/at `τ n ω`
  have hlt_τ : ∀ n ω {s : ℝ≥0}, s < τ n ω →
      (s : ℝ≥0∞) < ζp ω ∧ δ n < gapMin p u₁ u₂ (X ω).realDriver s ∧ Eacc n s ω < E_lim := by
    intro n ω s hs
    have hnot : s ∉ hitSet n ω := fun h => not_le.2 hs (csInf_le (OrderBot.bddBelow _) h)
    simp only [hitSet, mem_setOf_eq, not_or, not_le] at hnot
    exact ⟨hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  have hτ_le_props : ∀ n ω, (X ω).W 0 = 0 → ∀ s : ℝ≥0, s ≤ τ n ω →
      δ n ≤ gapMin p u₁ u₂ (X ω).realDriver s ∧ Eacc n s ω ≤ E_lim := by
    intro n ω hW0 s hs
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rcases eq_or_ne (τ n ω) 0 with h0 | hpos
      · rw [h0, NNReal.coe_zero, gapMin_zero_eq hu₁v hu₂ (continuous_realDriver_of_drive (hXc ω)) (realDriver_zero (a := ⟨X ω, η ω⟩) hW0)]
        refine ⟨(hδ_lt0 n).le, ?_⟩
        dsimp only [Eacc]; rw [NNReal.coe_zero, intervalIntegral.integral_same]; exact hElim_pos.le
      · have hpos' : 0 < τ n ω := pos_iff_ne_zero.2 hpos
        have hcont1 := (continuous_gapMin_nn p u₁ u₂ (continuous_realDriver_of_drive (hXc ω))).continuousAt (x := τ n ω)
        have hcont2 := (hEacc_cont n ω).continuousAt (x := τ n ω)
        have hseq : Tendsto (fun m : ℕ => τ n ω * (1 - 1 / ((m : ℝ≥0) + 2))) atTop (𝓝 (τ n ω)) := by
          have h1 : Tendsto (fun m : ℕ => (1 : ℝ≥0) - 1 / ((m : ℝ≥0) + 2)) atTop (𝓝 1) := by
            rw [← NNReal.tendsto_coe]
            have : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
              have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h0' : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
                (h0.comp (tendsto_add_atTop_nat 1)).congr fun m => by
                  change 1 / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2); push_cast; ring
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0'
            refine this.congr fun m => ?_
            have hle1 : (1 : ℝ≥0) / ((m : ℝ≥0) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) zero_le'
            rw [NNReal.coe_sub hle1]; push_cast; rfl
          simpa using tendsto_const_nhds.mul h1
        have hlt_seq : ∀ m : ℕ, τ n ω * (1 - 1 / ((m : ℝ≥0) + 2)) < τ n ω := fun m => by
          have hlt1 : (1 : ℝ≥0) - 1 / ((m : ℝ≥0) + 2) < 1 := by
            rw [← NNReal.coe_lt_coe]
            have hle1 : (1 : ℝ≥0) / ((m : ℝ≥0) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) zero_le'
            rw [NNReal.coe_sub hle1]; push_cast
            have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            linarith
          exact mul_lt_of_lt_one_right hpos' hlt1
        exact ⟨ge_of_tendsto (hcont1.tendsto.comp hseq) (Eventually.of_forall fun m => (hlt_τ n ω (hlt_seq m)).2.1.le),
          le_of_tendsto (hcont2.tendsto.comp hseq) (Eventually.of_forall fun m => (hlt_τ n ω (hlt_seq m)).2.2.le)⟩
    · exact ⟨(hlt_τ n ω hlt).2.1.le, (hlt_τ n ω hlt).2.2.le⟩
  -- Monotonicity `τ m ω ≤ τ n ω` for `m ≤ n` (whenever `(X ω).W 0 = 0`)
  have hτ_mono : ∀ ω, (X ω).W 0 = 0 → Monotone fun n => τ n ω := by
    intro ω hW0 m n hmn
    refine le_csInf ⟨(n : ℝ≥0), hhit_mem_n n ω⟩ fun s hs => ?_
    by_contra hlt
    push_neg at hlt
    have hs_lt : s < τ m ω := hlt
    have ⟨hζs, hgs, hEs⟩ := hlt_τ m ω hs_lt
    -- On `[0, s]`, `gapMin ≥ δ m`, so `|sepTheta| ≤ C m ≤ C n`, hence `Eacc n s ω = Eacc m s ω < E_lim`!
    have hEeq : Eacc n s ω = Eacc m s ω := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le s.coe_nonneg] at hr
      have hr' : r.toNNReal ≤ τ m ω := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs_lt.le
      have hgr := (hτ_le_props m ω hW0 r.toNNReal hr').1
      have hbd := abs_sepTheta_le_of_gapMin hkpos (hδ_pos m) hgr
      have hle_m : |sepTheta p k u₁ u₂ (X ω).realDriver (r.toNNReal : ℝ)| ≤ C m :=
        hbd.trans (by dsimp only [C]; linarith)
      have hle_n : |sepTheta p k u₁ u₂ (X ω).realDriver (r.toNNReal : ℝ)| ≤ C n :=
        hle_m.trans (hC_mono hmn)
      rw [hsqC_eq, hsqC_eq, clampR_of_abs_le hle_n, clampR_of_abs_le hle_m]
    rcases hs with rfl | hζ | hgap | hEn
    · exact not_le.2 hs_lt ((hτ_le_n m ω).trans (by exact_mod_cast hmn))
    · exact not_le.2 hζs hζ
    · exact not_lt.2 (hgap.trans (hδ_anti hmn)) hgs
    · linarith
  -- Define bounded progressive Riemann-regular drifts `θ n`
  let θ : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω =>
    if t < τ n ω then clampR (C n) (sepTheta p k u₁ u₂ (X ω).realDriver t) else 0
  have hθ_bdd : ∀ n t ω, |θ n t ω| ≤ C n := fun n t ω => by
    dsimp only [θ]; split_ifs
    · exact abs_clampR_le (hC_pos n).le _
    · rw [abs_zero]; exact (hC_pos n).le
  have hθ_zero_ge : ∀ (n : ℕ) (t : ℝ≥0) (ω : Ω), (n : ℝ≥0) ≤ t → θ n t ω = 0 := fun n t ω hnt => by
    dsimp only [θ]; rw [if_neg (not_lt.2 ((hτ_le_n n ω).trans hnt))]
  have hθ_prog : ∀ n, IsStronglyProgressive 𝓗 (θ n) := by
    intro n
    refine isStronglyProgressive_of_rightContinuous (fun t => ?_) fun ω t => ?_
    · -- Adapted at `t`
      have hlt_meas : MeasurableSet[𝓗 t] {ω | t < τ n ω} := by
        have : {ω | t < τ n ω} = {ω | τ n ω ≤ t}ᶜ := by ext ω; simp
        rw [this]; exact (hτ_st n t).compl
      have hth_eq : θ n t = fun ω => if t < τ n ω then
          clampR (C n) (thInt k w₁ w₂ X t ω) else 0 := funext fun ω => by
        dsimp only [θ]
        split_ifs with h
        · rw [thInt, if_pos (hlt_τ n ω h).1, sepTheta_eq_thetaRaw hbot]
        · rfl
      rw [hth_eq]
      exact (Measurable.ite hlt_meas
        ((continuous_clampR (C n)).measurable.comp (measurable_thInt hXa hXc t))
        measurable_const).stronglyMeasurable
    · -- Right-continuous at `t` for every `ω`
      by_cases ht : t < τ n ω
      · have hopen : {s : ℝ≥0 | s < τ n ω} ∈ 𝓝 t := (isOpen_Iio).mem_nhds ht
        have hgap_pos : 0 < gapMin p u₁ u₂ (X ω).realDriver t := (hδ_pos n).trans (hlt_τ n ω ht).2.1
        have hcont : ContinuousAt (fun s : ℝ≥0 => clampR (C n) (sepTheta p k u₁ u₂ (X ω).realDriver s)) t :=
          (continuous_clampR (C n)).continuousAt.comp
            (continuousAt_sepTheta_of_gapMin_pos (continuous_realDriver_of_drive (hXc ω)) hgap_pos)
        exact (hcont.congr_of_eventuallyEq (Filter.Eventually.mono hopen fun s hs => by simp [θ, hs])).continuousWithinAt
      · have hge : τ n ω ≤ t := not_lt.1 ht
        refine ((continuousWithinAt_const : ContinuousWithinAt (fun _ => (0 : ℝ)) _ _)).congr_of_eventuallyEq ?_ (by simp [θ, ht])
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [θ, not_lt.2 (hge.trans hs)]
  have hθ_reg : ∀ n, IsRiemannRegular P (θ n) := fun n =>
    Eventually.of_forall fun ω => by
      filter_upwards [ae_ne_real (τ n ω : ℝ)] with r hne
      rcases le_or_gt r 0 with hr0 | hrpos
      · rw [Real.toNNReal_of_nonpos hr0]
        refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => θ n 0 ω) (Iic 0) 0).congr ?_ rfl
        intro s hs
        rw [show s = 0 from le_antisymm hs bot_le]
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hr_lt : r.toNNReal < τ n ω := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hrpos.le]; exact hlt
          have hopen : {s : ℝ≥0 | s < τ n ω} ∈ 𝓝 r.toNNReal := isOpen_Iio.mem_nhds hr_lt
          have hgap_pos : 0 < gapMin p u₁ u₂ (X ω).realDriver r.toNNReal := (hδ_pos n).trans (hlt_τ n ω hr_lt).2.1
          have hcont : ContinuousAt (fun s : ℝ≥0 => clampR (C n) (sepTheta p k u₁ u₂ (X ω).realDriver s)) r.toNNReal :=
            (continuous_clampR (C n)).continuousAt.comp
              (continuousAt_sepTheta_of_gapMin_pos (continuous_realDriver_of_drive (hXc ω)) hgap_pos)
          exact (hcont.congr_of_eventuallyEq (Filter.Eventually.mono hopen fun s hs => by simp [θ, hs])).continuousWithinAt
        · have hr_gt : τ n ω < r.toNNReal := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hrpos.le]; exact hgt
          have hopen : {s : ℝ≥0 | τ n ω < s} ∈ 𝓝 r.toNNReal := isOpen_Ioi.mem_nhds hr_gt
          exact ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.mono hopen fun s hs => by simp [θ, not_lt.2 hs.le])).continuousWithinAt
  have hθ_quad : ∀ n ω (t : ℝ≥0), (X ω).W 0 = 0 → quadInt (θ n) t ω ≤ E_lim := by
    intro n ω t hW0
    unfold quadInt
    have hle : ∫ r in (0 : ℝ)..(t : ℝ), θ n r.toNNReal ω ^ 2 ≤ Eacc n (min t (τ n ω)) ω := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (f := fun r : ℝ => θ n r.toNNReal ω ^ 2) (a := (0 : ℝ)) (b := (min t (τ n ω) : ℝ≥0)) (c := (t : ℝ))
        (intervalIntegrable_of_bdd ((measurable_time_of_progressive (hθ_prog n) ω).pow_const 2)
          (C := C n ^ 2) (fun r => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd n _ ω) 2) _ _)
        (intervalIntegrable_of_bdd ((measurable_time_of_progressive (hθ_prog n) ω).pow_const 2)
          (C := C n ^ 2) (fun r => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd n _ ω) 2) _ _)
      have hzero : ∫ r in ((min t (τ n ω) : ℝ≥0) : ℝ)..(t : ℝ), θ n r.toNNReal ω ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (show ((min t (τ n ω) : ℝ≥0) : ℝ) ≤ (t : ℝ) from min_le_left t (τ n ω))]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
        have hge : τ n ω ≤ r.toNNReal := by
          rcases le_total t (τ n ω) with htτ | hτt
          · rw [min_eq_left htτ] at hr; exact absurd (hr.1.trans_le hr.2) (lt_irrefl _)
          · rw [min_eq_right hτt] at hr
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r ((τ n ω).coe_nonneg.trans hr.1.le)]; exact hr.1.le
        simp [θ, not_lt.2 hge]
      rw [← hsplit, hzero, add_zero]
      dsimp only [Eacc]
      refine intervalIntegral.integral_mono_on (min t (τ n ω)).coe_nonneg
        (intervalIntegrable_of_bdd ((measurable_time_of_progressive (hθ_prog n) ω).pow_const 2)
          (C := C n ^ 2) (fun r => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd n _ ω) 2) _ _)
        (hsqC_int n ω _ _) fun r _ => ?_
      dsimp only [θ]; rw [hsqC_eq]
      split_ifs
      · exact le_rfl
      · exact by rw [zero_pow (by norm_num)]; exact sq_nonneg _
    exact hle.trans (hτ_le_props n ω hW0 (min t (τ n ω)) (min_le_right _ _)).2
  -- Doléans densities `Z n`, Girsanov Brownian motions, uniform `L²` bound, and `Z n = martRatio (τ n)`!
  let Z : ℕ → Ω → ℝ := fun n => doleansDensity P 𝓗 B (θ n) n
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    ((stronglyMeasurable_doleansDensity (B := B) (hθ_prog n) (hθ_bdd n) (hθ_reg n) n).mono (𝓗.le _)).measurable
  have hZ_pos : ∀ n ω, 0 < Z n ω := fun n ω => doleansDensity_pos _ ω
  have hZ_int2 : ∀ n, Integrable (fun ω => Z n ω ^ 2) P := fun n =>
    (memLp_doleansDensity (B := B) (hθ_prog n).stronglyAdapted (hθ_bdd n) (hθ_reg n) n).integrable_sq
  have hZ_int : ∀ n, Integrable (Z n) P := fun n =>
    (memLp_doleansDensity (B := B) (hθ_prog n).stronglyAdapted (hθ_bdd n) (hθ_reg n) n).integrable one_le_two
  have hZ_L2 : ∀ n, ∫ ω, Z n ω ^ 2 ∂P ≤ Real.exp E_lim := fun n =>
    integral_sq_doleansDensity_le hBpre (hθ_prog n) (hθ_bdd n) (hθ_reg n) n
      (hEv.2.2.2.2.2.mono fun ω hp => hθ_quad n ω n hp.1)
  have hZ_BM : ∀ n, IsFilteredBrownianReal 𝓗 (girsanovProcess B (θ n)) (weight P (Z n)) := fun n =>
    isFilteredBrownianReal_girsanov hBF (hθ_prog n) (hθ_bdd n) (hθ_reg n) (hθ_zero_ge n)
  -- Identify `Z n = martRatio (τ n)` a.s. via `N7_2ItoLog.martRatio_eq_doleansDensity_ae`!
  have hgoodP : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath k w₁.xL w₁.xR w₁.ρL w₁.ρR (X ω).W ((X ω).left w₁) ((X ω).right w₁) (B · ω) (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => (X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (X ω).realDriver 0 t) t = 0) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0) := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hkpos hwo hEv.2, ae_seedL hkpos hwo hEv.2]
      with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver := continuous_realDriver_of_drive (hXc ω)
    exact ⟨hg, hp.1, hp, hsR _ hgc (fun t _ => realDriver_coe _ t),
      hsL _ hgc (fun t _ => realDriver_coe _ t)⟩
  have hZ_eq_mart : ∀ n, ∀ᵐ ω ∂P, Z n ω = martRatio p k u₁ u₂ (X ω).realDriver (τ n ω) := by
    intro n
    have h := martRatio_eq_doleansDensity_ae hBpre (ae_of_all _ hBc) hkpos (hδ_pos n) hu₁v hu₂ hbot
      hXa hXc (T := (n : ℝ≥0)) (τ := τ n) (hτ_le_n n) (hτ_st n)
      (hlife_top.mono fun ω htop => htop ▸ ENNReal.coe_lt_top)
      (hgoodP.mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (hEv.2.2.2.2.2.mono fun ω hp =>
        good_gap_of_gapMin_ge hu₁v hu₂ (continuous_realDriver_of_drive (hXc ω)) (realDriver_zero (a := ⟨X ω, η ω⟩) hp.1)
          (hδ_pos n) (fun r hr => (hτ_le_props n ω hp.1 r hr).1))
      (hθ_prog n) (hθ_bdd n) (hθ_reg n)
      (hEv.2.2.2.2.2.mono fun ω hp t ht => by
        dsimp only [θ]; rw [if_pos ht, sepTheta_eq_thetaRaw hbot]
        have hgap := (hlt_τ n ω ht).2.1.le
        have hbd := abs_sepTheta_le_of_gapMin hkpos (hδ_pos n) hgap
        rw [← sepTheta_eq_thetaRaw hbot]
        exact clampR_of_abs_le (hbd.trans (by dsimp only [C]; linarith)))
      (ae_of_all _ fun ω t ht => by dsimp only [θ]; rw [if_neg (not_lt.2 ht.le)])
    exact h.mono fun _ hω => hω.symm
  -- Pass to `n → ∞`: define `τ_inf`, `θ_inf`, and `Z_inf := limsup Z_n`
  let τ_inf : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ, (τ n ω : ℝ≥0∞)
  let θ_inf : ℝ≥0 → Ω → ℝ := fun t ω =>
    if (t : ℝ≥0∞) < τ_inf ω then sepTheta p k u₁ u₂ (X ω).realDriver t else 0
  let Z_inf : Ω → ℝ := fun ω => (limsup (fun n => ENNReal.ofReal (Z n ω)) atTop).toReal
  have hZ_inf_meas : Measurable Z_inf :=
    (Measurable.limsup fun n => (hZ_meas n).ennreal_ofReal).ennreal_toReal
  have hZ_inf_nn : ∀ ω, 0 ≤ Z_inf ω := fun _ => ENNReal.toReal_nonneg
  -- Almost sure convergence of `Z_n → Z_inf > 0`, and identification on `{Disjoint a.path.trace U}`!
  have hae_conv : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ≥0, s ≤ t → θ n s ω = θ_inf s ω) ∧
      0 < Z_inf ω ∧
      Tendsto (fun n => Z n ω) atTop (𝓝 (Z_inf ω)) ∧
      ((∀ t : ℝ≥0, ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w₁ w₂ (X ω).realDriver r ^ 2) ≤ ENNReal.ofReal E_span) →
        τ_inf ω = ⊤ ∧
        Z_inf ω = constScale p k u₁ u₂ * (profileF p k u₂ (⟨X ω, η ω⟩ : Stage).path /
          profileF p k u₁ (⟨X ω, η ω⟩ : Stage).path)) ∧
      (∀ t : ℝ≥0, (∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w₁ w₂ (X ω).realDriver r ^ 2) ≤ ENNReal.ofReal E_span) →
        (t : ℝ≥0∞) < τ_inf ω) := by
    have hallZ : ∀ᵐ ω ∂P, ∀ n, Z n ω = martRatio p k u₁ u₂ (X ω).realDriver (τ n ω) :=
      ae_all_iff.2 hZ_eq_mart
    filter_upwards [hgoodP, hpath_mid, hsimple_ae, hlife_top, hallZ] with ω hgp hmid hsimp hlife hZeq
    obtain ⟨hgenω, hW0ω, hpω, hsRω, hsLω⟩ := hgp
    set a : Stage := ⟨X ω, η ω⟩
    have hWr : Continuous a.realDriver := continuous_realDriver_of_drive (hXc ω)
    have hWr0 : a.realDriver 0 = 0 := realDriver_zero hW0ω
    -- `gapMin > 0` everywhere on `[0, ∞)` -> achieves positive minimum on every `[0, T]`!
    have hgm_pos : ∀ t : ℝ≥0, 0 < gapMin p u₁ u₂ a.realDriver t := fun t =>
      gapMin_pos_of_isMiddle hu₁v hu₂ hgenω hsimp hlife (hXc ω) hW0ω hmid t
    have hgm_min : ∀ T : ℝ≥0, ∃ m > 0, ∀ s ≤ T, m ≤ gapMin p u₁ u₂ a.realDriver s := fun T => by
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 bot_le)
        (continuous_gapMin_nn p u₁ u₂ hWr).continuousOn
      exact ⟨gapMin p u₁ u₂ a.realDriver s₀, hgm_pos s₀, fun s hs => hmin ⟨bot_le, hs⟩⟩
    -- Continuous exact running energy `E_exact t := ∫_0^t sepTheta^2` on `[0, ∞)`
    have hsep_cont : Continuous fun s : ℝ≥0 => sepTheta p k u₁ u₂ a.realDriver s :=
      continuous_iff_continuousAt.2 fun s => continuousAt_sepTheta_of_gapMin_pos hWr (hgm_pos s)
    let E_exact : ℝ≥0 → ℝ := fun t => ∫ r in (0 : ℝ)..(t : ℝ), sepTheta p k u₁ u₂ a.realDriver (r.toNNReal : ℝ) ^ 2
    have hE_exact_int : ∀ a₁ b₁ : ℝ, IntervalIntegrable (fun r : ℝ => sepTheta p k u₁ u₂ a.realDriver (r.toNNReal : ℝ) ^ 2) volume a₁ b₁ :=
      fun a₁ b₁ => ((hsep_cont.comp continuous_real_toNNReal).pow 2).intervalIntegrable a₁ b₁
    have hE_exact_cont : Continuous E_exact :=
      (intervalIntegral.continuous_primitive hE_exact_int 0).comp NNReal.continuous_coe
    have hE_exact_eq_lint : ∀ t : ℝ≥0, ENNReal.ofReal (E_exact t) =
        ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w₁ w₂ a.realDriver r ^ 2) := fun t => by
      have hi : IntegrableOn (fun r : ℝ => sepTheta p k u₁ u₂ a.realDriver (r.toNNReal : ℝ) ^ 2) (Ioc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 (hE_exact_int 0 t)
      rw [show E_exact t = ∫ r in Ioc (0 : ℝ) t, sepTheta p k u₁ u₂ a.realDriver (r.toNNReal : ℝ) ^ 2 from
        intervalIntegral.integral_of_le t.coe_nonneg,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [Real.coe_toNNReal r hr.1.le, sepTheta_eq_thetaRaw hbot]
    -- For any `T : ℝ≥0`, once `δ n < m_T` and `T < n`, on `[0, T]` we have `gapMin > δ n` and `Eacc n = E_exact`!
    have hlarge_on : ∀ T : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
        (T < (n : ℝ≥0)) ∧ (∀ s ≤ T, δ n < gapMin p u₁ u₂ a.realDriver s ∧ Eacc n s ω = E_exact s) := by
      intro T
      obtain ⟨m, hm, hmin⟩ := hgm_min T
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hδ_lim m hm
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (T : ℝ)
      refine ⟨max N₁ N₂, fun n hn => ⟨?_, fun s hs => ?_⟩⟩
      · exact_mod_cast hN₂.trans_le (Nat.cast_le.2 ((le_max_right N₁ N₂).trans hn))
      · have hδm : δ n < m := by
          have := hN₁ n ((le_max_left N₁ N₂).trans hn)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at this
        refine ⟨hδm.trans_le (hmin s hs), ?_⟩
        dsimp only [Eacc, E_exact]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le s.coe_nonneg] at hr
        have hr' : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs
        have hgr : δ n ≤ gapMin p u₁ u₂ a.realDriver r.toNNReal := (hδm.trans_le (hmin r.toNNReal hr')).le
        have hbd := abs_sepTheta_le_of_gapMin hkpos (hδ_pos n) hgr
        rw [hsqC_eq, clampR_of_abs_le (hbd.trans (by dsimp only [C]; linarith))]
    -- Identify `τ n ω` vs `S_ex := {s | E_lim ≤ E_exact s}`!
    have hτ_gt_of_E : ∀ t : ℝ≥0, E_exact t < E_lim → (t : ℝ≥0∞) < τ_inf ω := by
      intro t htE
      -- By continuity of `E_exact`, `∃ t' > t` with `E_exact t' < E_lim`!
      obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 ((isOpen_lt hE_exact_cont continuous_const).mem_nhds htE)
      set t' : ℝ≥0 := t + ⟨r / 2, by positivity⟩
      have htt' : t < t' := by show (t : ℝ) < t + r / 2; linarith
      have ht'E : E_exact t' < E_lim := hrball (by
        show dist t' t < r; rw [NNReal.dist_eq]; show |((t : ℝ) + r / 2) - (t : ℝ)| < r; rw [add_sub_cancel_left, abs_of_pos (half_pos hrpos)]; linarith)
      obtain ⟨N, hN⟩ := hlarge_on t'
      have hN' := hN N le_rfl
      have ht'_le_τ : t' ≤ τ N ω := by
        refine le_csInf ⟨(N : ℝ≥0), hhit_mem_n N ω⟩ fun s hs => ?_
        by_contra hlt; push_neg at hlt
        have ⟨hgs, hEs⟩ := hN'.2 s hlt.le
        rcases hs with rfl | hζ | hgap | hEn
        · exact not_lt.2 hlt.le hN'.1
        · change (X ω).life ≤ _ at hζ; rw [hlife] at hζ; exact not_le.2 ENNReal.coe_lt_top hζ
        · exact not_lt.2 hgap hgs
        · have hmono : E_exact s ≤ E_exact t' := by
            dsimp only [E_exact]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hE_exact_int 0 s) (hE_exact_int s t')]
            linarith [intervalIntegral.integral_nonneg (μ := volume)
              (f := fun r : ℝ => sepTheta p k u₁ u₂ a.realDriver (r.toNNReal : ℝ) ^ 2)
              (show (s : ℝ) ≤ t' from hlt.le) fun _ _ => sq_nonneg _]
          linarith
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (htt'.trans_le ht'_le_τ)) (le_iSup (fun n => (τ n ω : ℝ≥0∞)) N)
    have hτ_le_of_E : ∀ s : ℝ≥0, E_lim ≤ E_exact s → ∀ n, τ n ω ≤ s := by
      intro s hs n
      -- Wait: `Eacc n s ω ≤ E_exact s`, so if `E_exact s ≥ E_lim`, could `Eacc n s ω < E_lim`?
      -- Only if `gapMin ≤ δ n` occurred earlier (in which case `τ n ω ≤ s` ALREADY!)
      by_cases hgap : ∃ r ≤ s, gapMin p u₁ u₂ a.realDriver r ≤ δ n
      · obtain ⟨r, hrs, hr⟩ := hgap
        exact (csInf_le (OrderBot.bddBelow _) (show r ∈ hitSet n ω from Or.inr (Or.inr (Or.inl hr)))).trans hrs
      · push_neg at hgap
        have hEeq : Eacc n s ω = E_exact s := by
          dsimp only [Eacc, E_exact]
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le s.coe_nonneg] at hr
          have hr' : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
          have hbd := abs_sepTheta_le_of_gapMin hkpos (hδ_pos n) (hgap r.toNNReal hr').le
          rw [hsqC_eq, clampR_of_abs_le (hbd.trans (by dsimp only [C]; linarith))]
        exact csInf_le (OrderBot.bddBelow _) (Or.inr (Or.inr (Or.inr (hEeq ▸ hs))))
    -- Case split: `∀ t, E_exact t < E_lim` vs `∃ s, E_lim ≤ E_exact s`!
    have hconv_Z : 0 < Z_inf ω ∧ Tendsto (fun n => Z n ω) atTop (𝓝 (Z_inf ω)) ∧
        ((∀ t : ℝ≥0, E_exact t < E_lim) →
          τ_inf ω = ⊤ ∧
          Z_inf ω = constScale p k u₁ u₂ * (profileF p k u₂ a.path / profileF p k u₁ a.path)) := by
      by_cases hex : ∃ s : ℝ≥0, E_lim ≤ E_exact s
      · -- `τ_n ω` is EVENTUALLY CONSTANT equal to `t_* := sInf {s | E_lim ≤ E_exact s}`!
        set S_ex := {s : ℝ≥0 | E_lim ≤ E_exact s}
        have hS_cl : IsClosed S_ex := isClosed_le continuous_const hE_exact_cont
        set t_star : ℝ≥0 := sInf S_ex
        have ht_mem : t_star ∈ S_ex := hS_cl.csInf_mem hex (OrderBot.bddBelow _)
        have hτ_ev : ∀ᶠ n in atTop, τ n ω = t_star := by
          obtain ⟨N, hN⟩ := hlarge_on t_star
          filter_upwards [eventually_ge_atTop N] with n hn
          have hle := hτ_le_of_E t_star ht_mem n
          refine le_antisymm hle ?_
          refine le_csInf ⟨(n : ℝ≥0), hhit_mem_n n ω⟩ fun s hs => ?_
          by_contra hlt; push_neg at hlt
          have ⟨hgs, hEs⟩ := (hN n hn).2 s hlt.le
          rcases hs with rfl | hζ | hgap | hEn
          · exact not_lt.2 hlt.le (hN n hn).1
          · change (X ω).life ≤ _ at hζ; rw [hlife] at hζ; exact not_le.2 ENNReal.coe_lt_top hζ
          · exact not_lt.2 hgap hgs
          · exact not_le.2 hlt (csInf_le (OrderBot.bddBelow _) (show s ∈ S_ex from by change E_lim ≤ E_exact s; rw [← hEs]; exact hEn))
        set L : ℝ := martRatio p k u₁ u₂ a.realDriver t_star
        have hL_pos : 0 < L := by
          obtain ⟨N, hN⟩ := hlarge_on t_star
          have h1 := hτ_ev.and (eventually_ge_atTop N)
          obtain ⟨n, hn1, -⟩ := h1.exists
          have hpos_Zn := hZ_pos n ω
          rw [hZeq n, hn1] at hpos_Zn
          exact hpos_Zn
        have hZ_tend : Tendsto (fun n => Z n ω) atTop (𝓝 L) :=
          tendsto_const_nhds.congr' (hτ_ev.mono fun n hn => by dsimp only; rw [hZeq n, hn])
        have hZinf_eq : Z_inf ω = L := by
          dsimp only [Z_inf]
          have h1 : Tendsto (fun n => ENNReal.ofReal (Z n ω)) atTop (𝓝 (ENNReal.ofReal L)) := (ENNReal.continuous_ofReal.tendsto L).comp hZ_tend
          rw [h1.limsup_eq, ENNReal.toReal_ofReal hL_pos.le]
        refine ⟨hZinf_eq ▸ hL_pos, hZinf_eq ▸ hZ_tend, fun hall => ?_⟩
        obtain ⟨s, hs⟩ := hex
        exact absurd (hall s) (not_lt.2 hs)
      · push_neg at hex
        -- `τ n ω → ∞`!
        have hτ_top : Tendsto (fun n => τ n ω) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro T
          obtain ⟨N, hN⟩ := hlarge_on T
          refine ⟨N, fun n hn => ?_⟩
          refine le_csInf ⟨(n : ℝ≥0), hhit_mem_n n ω⟩ fun s hs => ?_
          by_contra hlt; push_neg at hlt
          have ⟨hgs, hEs⟩ := (hN n hn).2 s hlt.le
          rcases hs with rfl | hζ | hgap | hEn
          · exact not_lt.2 hlt.le (hN n hn).1
          · change (X ω).life ≤ _ at hζ; rw [hlife] at hζ; exact not_le.2 ENNReal.coe_lt_top hζ
          · exact not_lt.2 hgap hgs
          · exact not_lt.2 (by rw [← hEs]; exact hEn) (hex s)
        have hτ_inf_top : τ_inf ω = ⊤ := eq_top_iff.2 (le_of_forall_lt fun c hc => by
          rcases c with _ | c
          · exact absurd rfl hc.ne
          · obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hτ_top (c + 1)
            exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le (lt_add_one c) (hN N le_rfl)))
              (le_iSup (fun n => (τ n ω : ℝ≥0∞)) N))
        have hmart_lim := tendsto_martRatio hkpos hu₁v hu₂ hbot htop hgenω hsimp hlife (hXc ω) hW0ω hmid
        set L : ℝ := constScale p k u₁ u₂ * (profileF p k u₂ a.path / profileF p k u₁ a.path)
        have hL_pos : 0 < L := mul_pos (constScale_pos hu₁v hu₂)
          (div_pos (profileF_pos_of_isMiddle hu₂ hmid) (profileF_pos_of_isMiddle hu₁v hmid))
        have hZ_tend : Tendsto (fun n => Z n ω) atTop (𝓝 L) :=
          (hmart_lim.comp hτ_top).congr fun n => (hZeq n).symm
        have hZinf_eq : Z_inf ω = L := by
          dsimp only [Z_inf]
          have h1 : Tendsto (fun n => ENNReal.ofReal (Z n ω)) atTop (𝓝 (ENNReal.ofReal L)) := (ENNReal.continuous_ofReal.tendsto L).comp hZ_tend
          rw [h1.limsup_eq, ENNReal.toReal_ofReal hL_pos.le]
        exact ⟨hZinf_eq ▸ hL_pos, hZinf_eq ▸ hZ_tend, fun _ => ⟨hτ_inf_top, hZinf_eq⟩⟩
    -- Eventually-constant `θ n = θ_inf` on `[0, t]`!
    have hθ_ev : ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ≥0, s ≤ t → θ n s ω = θ_inf s ω := by
      intro t
      obtain ⟨N, hN⟩ := hlarge_on t
      refine ⟨N, fun n hn s hst => ?_⟩
      have hgs := (hN n hn).2 s hst |>.1
      have hbd := abs_sepTheta_le_of_gapMin hkpos (hδ_pos n) hgs.le
      have hclamp : clampR (C n) (sepTheta p k u₁ u₂ a.realDriver s) = sepTheta p k u₁ u₂ a.realDriver s :=
        clampR_of_abs_le (hbd.trans (by dsimp only [C]; linarith))
      dsimp only [θ, θ_inf]
      rw [hclamp]
      have hiff : s < τ n ω ↔ (s : ℝ≥0∞) < τ_inf ω := by
        constructor
        · intro h; exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h) (le_iSup (fun m => (τ m ω : ℝ≥0∞)) n)
        · intro h
          rw [lt_iSup_iff] at h
          obtain ⟨m, hm⟩ := h
          have hm' : s < τ m ω := by exact_mod_cast hm
          rcases le_or_gt m n with hmn | hnm
          · exact lt_of_lt_of_le hm' (hτ_mono ω hW0ω hmn)
          · -- Since `s ≤ t`, `s < τ m ω`, and `n ≥ N`, can `τ n ω ≤ s`? No, `gapMin > δ n` on `[0, s]` and `Eacc n = E_exact`!
            by_contra hle; push_neg at hle
            have hmem := hτ_mem n ω
            have hle_t : τ n ω ≤ t := hle.trans hst
            have ⟨hgτ, hEτ⟩ := (hN n hn).2 (τ n ω) hle_t
            rcases hmem with h1 | h2 | h3 | h4
            · exact not_lt.2 hle_t (h1 ▸ (hN n hn).1)
            · change (X ω).life ≤ _ at h2; rw [hlife] at h2; exact not_le.2 ENNReal.coe_lt_top h2
            · exact not_lt.2 h3 hgτ
            · have hE_eq_m : Eacc m (τ n ω) ω = E_exact (τ n ω) := (hN m (hn.trans hnm.le)).2 (τ n ω) hle_t |>.2
              have hlt_m : τ n ω < τ m ω := hle.trans_lt hm'
              have hlt_E := (hlt_τ m ω hlt_m).2.2
              linarith
      by_cases h : s < τ n ω
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
    refine ⟨hθ_ev, hconv_Z.1, hconv_Z.2.1, fun hall => hconv_Z.2.2 fun t => ?_, fun t ht => ?_⟩
    · have h1 := hall t
      rw [← hE_exact_eq_lint t, ENNReal.ofReal_le_ofReal_iff hE_span0] at h1
      linarith
    · rw [← hE_exact_eq_lint t, ENNReal.ofReal_le_ofReal_iff hE_span0] at ht
      exact hτ_gt_of_E t (by linarith)
  -- `L¹` convergence `Z n → Z_inf` and `IsFilteredBrownianReal 𝓗 (girsanovProcess B θ_inf) (weight P Z_inf)`!
  obtain ⟨hZ_inf_int, hZ_L1⟩ := tendsto_L1_of_ae_of_L2_bdd (Real.exp_pos E_lim).le
    hZ_meas hZ_inf_meas hZ_int2 hZ_L2 (hae_conv.mono fun _ h => h.2.2.1)
  -- Progressive, universally L²-bounded limit drift `θ_lim := eCut E_lim univ θ_inf`
  have hθ_inf_prog : IsStronglyProgressive 𝓗 θ_inf := by
    refine isStronglyProgressive_of_rightContinuous (fun t => ?_) fun ω t => ?_
    · have hlt_meas : MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < τ_inf ω} := by
        have heq : {ω | (t : ℝ≥0∞) < τ_inf ω} = ⋃ n : ℕ, {ω | t < τ n ω} := by
          ext ω; simp only [τ_inf, mem_setOf_eq, mem_iUnion, lt_iSup_iff, ENNReal.coe_lt_coe]
        rw [heq]
        refine MeasurableSet.iUnion fun n => ?_
        have : {ω | t < τ n ω} = {ω | τ n ω ≤ t}ᶜ := by ext ω; simp
        rw [this]; exact (hτ_st n t).compl
      have hth_eq : θ_inf t = fun ω => if (t : ℝ≥0∞) < τ_inf ω then thInt k w₁ w₂ X t ω else 0 := funext fun ω => by
        dsimp only [θ_inf]
        split_ifs with h
        · rw [lt_iSup_iff] at h
          obtain ⟨n, hn⟩ := h
          have hn' : t < τ n ω := by exact_mod_cast hn
          rw [thInt, if_pos (hlt_τ n ω hn').1, sepTheta_eq_thetaRaw hbot]
        · rfl
      rw [hth_eq]
      exact (Measurable.ite hlt_meas (measurable_thInt hXa hXc t) measurable_const).stronglyMeasurable
    · by_cases ht : (t : ℝ≥0∞) < τ_inf ω
      · rw [lt_iSup_iff] at ht
        obtain ⟨n, hn⟩ := ht
        have hn' : t < τ n ω := by exact_mod_cast hn
        have hopen : {s : ℝ≥0 | s < τ n ω} ∈ 𝓝 t := isOpen_Iio.mem_nhds hn'
        have hgap_pos : 0 < gapMin p u₁ u₂ (X ω).realDriver t := (hδ_pos n).trans (hlt_τ n ω hn').2.1
        have hcont : ContinuousAt (fun s : ℝ≥0 => sepTheta p k u₁ u₂ (X ω).realDriver s) t :=
          continuousAt_sepTheta_of_gapMin_pos (continuous_realDriver_of_drive (hXc ω)) hgap_pos
        exact (hcont.congr_of_eventuallyEq (Filter.Eventually.mono hopen fun s hs => by
          have hs' : (s : ℝ≥0∞) < τ_inf ω := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) (le_iSup (fun m => (τ m ω : ℝ≥0∞)) n)
          simp [θ_inf, hs'])).continuousWithinAt
      · have hge : τ_inf ω ≤ (t : ℝ≥0∞) := not_lt.1 ht
        refine ((continuousWithinAt_const : ContinuousWithinAt (fun _ => (0 : ℝ)) _ _)).congr_of_eventuallyEq ?_ (by simp [θ_inf, ht])
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [θ_inf, not_lt.2 (hge.trans (ENNReal.coe_le_coe.2 hs))]
  let θ_lim : ℝ≥0 → Ω → ℝ := eCut E_lim univ θ_inf
  have hθ_lim_prog : IsStronglyProgressive 𝓗 θ_lim :=
    isStronglyProgressive_eCut E_lim MeasurableSet.univ hθ_inf_prog
  have hθ_lim_sqint : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ_lim u.toNNReal ω ^ 2) volume 0 t := by
    intro ω t
    have hm := measurable_time_of_progressive hθ_lim_prog ω
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
      have hle := lintegral_eCut_le (e := E_lim) (G := univ) (θ := θ_inf) (fun ω' => measurable_time_of_progressive hθ_inf_prog ω') ω t
      exact hle.trans_lt ENNReal.ofReal_lt_top
    · refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
      -- On `Ioc t 0`, `u.toNNReal = 0`, so `θ_lim u.toNNReal ω ^ 2` is constant!
      refine (integrableOn_const (C := θ_lim 0 ω ^ 2) (hs := measure_Ioc_lt_top.ne)).congr_fun (fun u hu => ?_) measurableSet_Ioc
      rw [Real.toNNReal_of_nonpos hu.2]
  have hθ_lim_ae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, θ_lim t ω = θ_inf t ω := by
    filter_upwards [hae_conv, hEv.2.2.2.2.2] with ω hω hp t
    dsimp only [θ_lim, eCut]
    refine if_pos ⟨mem_univ _, ?_⟩
    obtain ⟨N, hN⟩ := hω.1 t
    unfold eAcc
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (θ_inf u.toNNReal ω ^ 2) =
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (θ N u.toNNReal ω ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [hN N le_rfl u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)]
    rw [hcongr]
    have hi : IntegrableOn (fun u : ℝ => θ N u.toNNReal ω ^ 2) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1
        (intervalIntegrable_of_bdd ((measurable_time_of_progressive (hθ_prog N) ω).pow_const 2)
          (C := C N ^ 2) (fun r => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd N _ ω) 2) 0 t)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hθ_quad N ω t hp.1)
  have hθ_lim_adapted : Adapted 𝓗 (girsanovProcess B θ_lim) := by
    intro t
    have hB_m : Measurable[𝓗 t] (B t) := hBF.2.1 t
    have hD_m : Measurable[𝓗 t] (drift θ_lim t) :=
      (stronglyMeasurable_integral_comp hθ_lim_prog measurable_id t).measurable
    exact hB_m.add hD_m
  have hθ_lim_cont : ∀ ω, Continuous (girsanovProcess B θ_lim · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθ_lim_prog hθ_lim_sqint ω)
  have hθ_lim_ev_drift : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      Tendsto (fun n => girsanovProcess B (θ n) t ω) atTop (𝓝 (girsanovProcess B θ_lim t ω)) := by
    intro t
    filter_upwards [hae_conv, hθ_lim_ae_eq] with ω hω hlim_eq
    obtain ⟨N, hN⟩ := hω.1 t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold girsanovProcess drift
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    rw [hlim_eq r.toNNReal]
    exact (hN n hn r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).symm
  -- Girsanov Brownian motion for `θ_lim` under `Q := weight P Z_inf`!
  have hZB : IsFilteredBrownianReal 𝓗 (girsanovProcess B θ_lim) (weight P Z_inf) :=
    isFilteredBrownianReal_of_tendsto P hZ_meas hZ_inf_meas (fun n ω => (hZ_pos n ω).le)
      hZ_inf_nn hZ_int hZ_inf_int hZ_L1 hZ_BM hθ_lim_ev_drift hθ_lim_adapted
      (ae_of_all _ hθ_lim_cont)
  set Q := weight P Z_inf with hQdef
  haveI hQ : IsProbabilityMeasure Q := hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- Build the coupled evolution of `w₂` under `Q` via `Assembly3.isIntegratedSLEEvolution_contClosed`!
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hkpos
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  obtain ⟨dU, hdU_pos, hdU⟩ := spanRegion_dist_pos hu₁v hu₂ hεm
  set r : ℝ := min (min (LocalExt.seedRadius w₁.xL w₁.xR) (LocalExt.seedRadius w₂.xL w₂.xR)) (dU / 2)
  have hr_pos : 0 < r := lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _)) (by linarith)
  have hrw : LocalExt.IsSeedRadius w₁.xL w₁.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr_pos ((min_le_left _ _).trans (min_le_left _ _))
  have hrv : LocalExt.IsSeedRadius w₂.xL w₂.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr_pos ((min_le_left _ _).trans (min_le_right _ _))
  have hfar : ∀ q ∈ U, 5 * r / 8 < ‖value q‖ := fun q hq => by
    have h1 : r ≤ dU / 2 := min_le_right _ _
    have h2 := hdU q hq; linarith
  set Tn : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop LocalExt.localStop_ne_top
  have hTn : ∀ ω, (Tn ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω => WithTop.coe_untop _ _
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    simp only [hTn]
    exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω; rw [← hTn] at this; exact_mod_cast this
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have := LocalExt.localStop_lt hGg hwo hrw hwr hω; rw [← hTn] at this; exact this
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W :=
    fun ω hω => by rw [hTn, LocalExt.localStop_of_mem hω]; rfl
  -- Before hitting `U`, `girsanovProcess B θ_lim = btil k w₁ w₂`!
  have hbt_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (∀ s ≤ t, pt (η ω s) ∉ U) →
      girsanovProcess B θ_lim t ω = btil k w₁ w₂ (X ω).realDriver (B · ω) t := by
    filter_upwards [hgoodP, hae_conv, hθ_lim_ae_eq] with ω ⟨hg, hW0, _, _, _⟩ hconv hlim_eq t ht hTU
    have hE_le := hE_span (a := ⟨X ω, η ω⟩) hg (hXc ω) hW0 ht hTU
    have ht_lt_inf : (t : ℝ≥0∞) < τ_inf ω := hconv.2.2.2.2 t hE_le
    show B t ω + drift θ_lim t ω = B t ω + ∫ s in (0 : ℝ)..t, thetaRaw k w₁ w₂ (X ω).realDriver s
    congr 1
    unfold drift
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hs_lt : (s.toNNReal : ℝ≥0∞) < τ_inf ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht_lt_inf
    rw [hlim_eq s.toNNReal, show θ_inf s.toNNReal ω = sepTheta p k u₁ u₂ (X ω).realDriver s.toNNReal from if_pos hs_lt,
      Real.coe_toNNReal s hs.1, sepTheta_eq_thetaRaw hbot]
  have hsample : ∀ᵐ ω ∂P, (∀ s ≤ Tn ω, pt (η ω s) ∉ U) ∧
      IsSLEPathUpTo k w₂.xL w₂.xR w₂.ρL w₂.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin w₂ X Tn G i t ω) (fun j t => VRin w₂ X Tn G j t ω)
        (fun t => girsanovProcess B θ_lim t ω) (Tn ω) ∧
      Assembly2.GoodWord w₂.ρL w₂.ρR (Assembly2.contWord (Win X Tn G) (VLin w₂ X Tn G)
        (VRin w₂ X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae, hbt_ae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω hbt
    have hTU : ∀ s ≤ Tn ω, pt (η ω s) ∉ U := fun s hs => by
      intro hUmem
      have hK := LocalExt.fwdHull_subset_closedBall_of_le_localStopPath (hXc ω).continuousOn hW0
        hrv.1 ((WithTop.coe_le_coe.2 hs).trans (hTs ω hω)) (lt_of_le_of_lt (by exact_mod_cast hs) (hTl ω hω))
      exact eta_ne_of_far (a := ⟨X ω, η ω⟩) hg (hXc ω) hW0 (lt_of_le_of_lt (by exact_mod_cast hs) (hTl ω hω))
        (by positivity) hK (hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans (hTl ω hω).le)) (hfar _ hUmem) rfl
    obtain ⟨σe, hTσe, hσU⟩ := exists_entry_closed (a := ⟨X ω, η ω⟩) hUc (hηc ω) hTU
    set σ := min (X ω).life σe
    have hσl : σ ≤ (X ω).life := min_le_left _ _
    have hTσ : (Tn ω : ℝ≥0∞) < σ := lt_min (hTl ω hω) hTσe
    have hUσ : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (η ω s) ∉ U := fun s hs => hσU s (hs.trans_le (min_le_right _ _))
    have hgeo := geom_path (hp.isSLEPathUpTo hσl) (hXc ω) (lt_of_le_of_lt bot_le hTσ)
    have hv := vpath_span hkpos hu₁v hu₂ hbot htop hε hεm (a := ⟨X ω, η ω⟩) hg (hXc ω) hW0 hσl hUσ hgeo
      (fun s hs => hsR s (hs.trans_le hσl)) (fun s hs => hsL s (hs.trans_le hσl))
    have hWT : |(X ω).W (Tn ω)| ≤ r / 4 :=
      LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hrv.1.le (hTs ω hω) (hTl ω hω)
    have hpv := path_in (a := ⟨X ω, η ω⟩) hTσ hv fun t ht =>
      hbt t (lt_trans (by exact_mod_cast ht) (hTl ω hω)) fun s hs => hTU s (hs.trans ht.le)
    have hgw := goodWord_of_path hv hready₂.1 hready₂.2 hrv hTσ hWT fun i j =>
      imgL_lt_imgR (continuous_realDriver_of_drive (hXc ω)) hready₂.1 (hT0 ω) i j
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin w₂ X Tn G i t ω) = fun i t => imgL w₂ (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin w₂ X Tn G j t ω) = fun j t => imgR w₂ (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨hTU, by rw [eW, eL, eR]; exact hpv, ?_⟩
    have ec : Assembly2.contWord (Win X Tn G) (VLin w₂ X Tn G) (VRin w₂ X Tn G) Tn ω =
        ((fun i => imgL w₂ (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
         (fun j => imgR w₂ (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
      simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
    rw [ec]; exact hgw
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := w₂.xL) (xR := w₂.xR) (ρL := w₂.ρL) (ρR := w₂.ρR) hkpos hZB hθ_lim_cont
    (measurable_Win hXa hXc hTst hG𝓗 hTl) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hTl i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hTl j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun _ h => h.2.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun _ h => h.2.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hkpos hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, _, hηvc, hgenv⟩ := traceStep hkpos hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  -- Stopped-law identity: `(chordal k w₂).map (·.through U) = Q.map (fun ω => (pathOf ((X ω).killed w₁)).through U)`!
  have hmap_eq : (chordal k w₂).map (fun c : Curve => c.through U) =
      Q.map (fun ω => (pathOf ((X ω).killed w₁)).through U) := by
    have hth := N6_1C.measurable_through hUc
    rw [chordal_eq_of_evolves hkpos hvo hEvV,
      AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable (N2_1.aemeasurable_killed hkpos hEvV),
      AEMeasurable.map_map_of_aemeasurable hth.aemeasurable (measurable_pathOf.comp_aemeasurable (N2_1.aemeasurable_killed hkpos hEvV))]
    refine Measure.map_congr ?_
    filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hQP.ae_le hbt_ae,
      hgenv, hEvV.2.2.2.2.2, ae_driveOf_eq hkpos hEvv] with ω hgP hω hsm hbt hg' hp' hag
    obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
    set Xv := driveOf w₂ _ _ _ _
    have hPair : SpanPair k p u₁ u₂ ε ⟨X ω, η ω⟩ ⟨Xv ω, ηv ω⟩ (B · ω) (girsanovProcess B θ_lim · ω) (Tn ω) :=
      { hg := hg, hg' := hg', hW := hXc ω, hW0 := hW0, hW' := (continuous_driveOf ω).1,
        hη := hηc ω, hη' := hηvc ω, pw := hp, pv := hp', T0 := hT0 ω, Tl := hTl ω hω,
        TU := hsm.1,
        ag := fun t htT ht => by
          obtain ⟨e1, e2, e3⟩ := hag t ht
          refine ⟨?_, fun i => ?_, fun j => ?_⟩
          · show (Xv ω).W t = (X ω).W t; rw [e1]; show concatAt (Tn ω) (fun t => Win X Tn G t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [Win, hω, ↓reduceIte, min_eq_left htT.le]
          · show (Xv ω).left w₂ i t = _; rw [e2 i]; show concatAt (Tn ω) (fun t => VLin w₂ X Tn G i t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [VLin, hω, ↓reduceIte, min_eq_left htT.le]; rfl
          · show (Xv ω).right w₂ j t = _; rw [e3 j]; show concatAt (Tn ω) (fun t => VRin w₂ X Tn G j t ω) _ _ t = _
            rw [concatAt_of_lt htT]; simp only [VRin, hω, ↓reduceIte, min_eq_left htT.le]; rfl
        hb := hbt, sR := hsR, sL := hsL }
    show (pathOf ((Xv ω).killed w₂)).through U = (pathOf ((X ω).killed w₁)).through U
    rw [pathOf_killed (a := ⟨Xv ω, ηv ω⟩) w₂ hg' (continuous_driveOf ω).1 hp'.1,
      pathOf_killed (a := ⟨X ω, η ω⟩) w₁ hg (hXc ω) hW0]
    exact hPair.through_eq hkpos hu₁v hu₂ hready₂ hbot htop hε hεm
  -- Evaluate on any measurable `E ⊆ {c | Disjoint c.trace U}`!
  intro E hEm hEU
  have hpre : (fun c : Curve => c.through U) ⁻¹' E = E := preimage_through_eq_of_subset_disjoint hUc hEU
  have hth := N6_1C.measurable_through hUc
  have hLHS : chordal k w₂ E = Q ((fun ω => pathOf ((X ω).killed w₁)) ⁻¹' E) := by
    have h1 := congrArg (fun ν : Measure Curve => ν E) hmap_eq
    rw [Measure.map_apply hth hEm, hpre, Measure.map_apply (show Measurable (fun ω => (pathOf ((X ω).killed w₁)).through U) from hth.comp hpath_meas) hEm] at h1
    have hpre2 : (fun ω => (pathOf ((X ω).killed w₁)).through U) ⁻¹' E =
        (fun ω => pathOf ((X ω).killed w₁)) ⁻¹' E := by
      ext ω; exact iff_of_eq (congrArg (fun S : Set Curve => pathOf ((X ω).killed w₁) ∈ S) hpre)
    rwa [hpre2] at h1
  rw [hLHS, hQdef, weight, withDensity_apply _ (hpath_meas hEm)]
  -- On `(fun ω => pathOf ((X ω).killed w₁)) ⁻¹' E`, `Z_inf ω = constScale * profileF u₂ / profileF u₁` `P`-a.e.!
  have hZ_on_E : ∀ᵐ ω ∂(P.restrict ((fun ω => pathOf ((X ω).killed w₁)) ⁻¹' E)),
      ENNReal.ofReal (Z_inf ω) =
        ENNReal.ofReal (constScale p k u₁ u₂) *
          ENNReal.ofReal (profileFMeas p k u₂ (pathOf ((X ω).killed w₁)) /
            profileFMeas p k u₁ (pathOf ((X ω).killed w₁))) := by
    refine (ae_restrict_iff' (hpath_meas hEm)).2 ?_
    filter_upwards [hae_conv, hgoodP, hpath_eq_stage, hpath_mid, hlife_top]
      with ω hconv ⟨hg, hW0, _, _, _⟩ hpeq hmid hlife hωE
    have hdisj : Disjoint (⟨X ω, η ω⟩ : Stage).path.trace U := hpeq ▸ hEU hωE
    have hnoU : ∀ s : ℝ≥0, pt (η ω s) ∉ U := fun s hs => by
      have hmem : pt (η ω s) ∈ (⟨X ω, η ω⟩ : Stage).path.trace := by
        have hg' := good_of_generated hg
        rw [path_eq_raw hg', trace_eq_range_rep]
        have hm : matchCost (Curve.ofRaw (raw ⟨X ω, η ω⟩)).rep (raw ⟨X ω, η ω⟩) = 0 :=
          matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (N1_2.ofRaw_rep (N4_3Rep.hasRep (Curve.ofRaw (raw ⟨X ω, η ω⟩)))))
        rw [N61_1.range_rep_eq hm]
        set u : I := ⟨(s : ℝ) / (1 + s), div_nonneg s.2 (by linarith [s.2]),
          (div_le_one (by linarith [s.2])).2 (by linarith)⟩
        refine ⟨u, ?_⟩
        have hu1 : (u : ℝ) < 1 := by show (s : ℝ) / (1 + s) < 1; rw [div_lt_one (by linarith [s.2])]; linarith
        rw [raw_apply, if_pos hg', fromTime_lt _ hu1]
        have hus : ((u : ℝ) / (1 - u)).toNNReal = s := by
          have : (u : ℝ) / (1 - u) = s := by show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s; field_simp; ring
          rw [this, Real.toNNReal_coe]
        rw [hus]
      exact Set.disjoint_left.1 hdisj hmem hs
    have hallE : ∀ t : ℝ≥0, ∫⁻ r in Ioc (0 : ℝ) t, ENNReal.ofReal (thetaRaw k w₁ w₂ (X ω).realDriver r ^ 2) ≤ ENNReal.ofReal E_span :=
      fun t => hE_span (a := ⟨X ω, η ω⟩) hg (hXc ω) hW0 (hlife ▸ ENNReal.coe_lt_top) fun s _ => hnoU s
    have hZeq := (hconv.2.2.2.1 hallE).2
    rw [hZeq, hpeq, profileFMeas_eq_of_isMiddle hu₂ hmid, profileFMeas_eq_of_isMiddle hu₁v hmid,
      ENNReal.ofReal_mul (constScale_pos hu₁v hu₂).le]
  rw [lintegral_congr_ae hZ_on_E]
  rw [lintegral_const_mul (ENNReal.ofReal (constScale p k u₁ u₂))
    (f := fun ω => ENNReal.ofReal (profileFMeas p k u₂ (pathOf ((X ω).killed w₁)) /
      profileFMeas p k u₁ (pathOf ((X ω).killed w₁))))
    (ENNReal.measurable_ofReal.comp ((measurable_profileFMeas p k u₂).div (measurable_profileFMeas p k u₁) |>.comp hpath_meas))]
  rw [Measure.smul_apply, smul_eq_mul, weight, withDensity_apply _ hEm]
  congr 1
  rw [hpath_law]
  have hm_f : Measurable (fun c => ENNReal.ofReal (profileFMeas p k u₂ c / profileFMeas p k u₁ c)) :=
    ENNReal.measurable_ofReal.comp ((measurable_profileFMeas p k u₂).div (measurable_profileFMeas p k u₁))
  have hmap_int : ∫⁻ ω in (fun ω => pathOf ((X ω).killed w₁)) ⁻¹' E,
      ENNReal.ofReal (profileFMeas p k u₂ (pathOf ((X ω).killed w₁)) / profileFMeas p k u₁ (pathOf ((X ω).killed w₁))) ∂P =
      ∫⁻ c in E, ENNReal.ofReal (profileFMeas p k u₂ c / profileFMeas p k u₁ c) ∂(P.map fun ω => pathOf ((X ω).killed w₁)) :=
    (setLIntegral_map hEm hm_f hpath_meas).symm
  rw [hmap_int]
  refine setLIntegral_congr_fun_ae hEm ?_
  filter_upwards [hpath_law ▸ ae_isMiddle_wallWord hk hp hu₁] with c hc _
  rw [profileFMeas_eq_of_isMiddle hu₂ hc, profileFMeas_eq_of_isMiddle hu₁v hc]

/-! ### 6. Monotone exhaustion `ε_m ↓ 0` → `restricted_eq_weight_of_same_ends` -/

/-- **Main Girsanov Radon–Nikodym identity for same-end wall families**:
on `{c | p.avoids c}`, the law `chordal k (wallWord p u₂)` is `constScale p k u₁ u₂` times
`weight (chordal k (wallWord p u₁)) (fun c => profileF p k u₂ c / profileF p k u₁ c)`. -/
theorem restricted_eq_weight_of_same_ends {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (u₁ u₂ : Side → Wall)
    (hu₁ : ∀ s, p.required s → (u₁ s).valid ∧ ∀ r, avoid k ≤ (u₁ s).val r)
    (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hready₂ : (wallWord p u₂).ready)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    (htop : ∀ s, p.required s → (u₁ s).top = (u₂ s).top) :
    ∃ C : ℝ, 0 < C ∧
      (chordal k (wallWord p u₂)).restrict {c | p.avoids c} =
        ENNReal.ofReal C • weight (chordal k (wallWord p u₁))
          (fun c => profileF p k u₂ c / profileF p k u₁ c) := by
  have hu₁v : ∀ s, p.required s → (u₁ s).valid := fun s hs => (hu₁ s hs).1
  refine ⟨constScale p k u₁ u₂, constScale_pos hu₁v hu₂, ?_⟩
  set μ₁ := chordal k (wallWord p u₁)
  set μ₂ := chordal k (wallWord p u₂)
  set ν := ENNReal.ofReal (constScale p k u₁ u₂) •
    weight μ₁ (fun c => profileF p k u₂ c / profileF p k u₁ c)
  have hav_meas : MeasurableSet {c : Curve | p.avoids c} := by
    have heq : {c : Curve | p.avoids c} =
        (Curve.rep ⁻¹' {q : RawCurve | q 1 = pole}) ∩
        ((if p.required .left then {c | Disjoint c.trace Side.left.physicalRay} else univ) ∩
         (if p.required .right then {c | Disjoint c.trace Side.right.physicalRay} else univ)) := by
      ext c
      simp only [Profile.avoids, mem_setOf_eq, mem_inter_iff, mem_preimage]
      have hfin : c.finish = c.rep 1 := by
        unfold Curve.finish; rw [N61_1.run_of_mem unitInterval.one_mem]; rfl
      rw [hfin]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, ?_⟩
        · by_cases hL : p.required .left <;> simp [hL, h2]
        · by_cases hR : p.required .right <;> simp [hR, h2]
      · rintro ⟨h1, hL, hR⟩
        refine ⟨h1, fun s hs => ?_⟩
        cases s
        · simpa [hs] using hL
        · simpa [hs] using hR
    rw [heq]
    have hdisj_ray : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.trace s.physicalRay} := fun s => by
      -- `s.physicalRay = ⋃ n : ℕ, realPt '' Icc (1/(n+1)) (n+1)` (or negated for `.left`)
      let Kn : ℕ → Set Sph := fun n =>
        (fun x : ℝ => realPt (s.sign * x)) '' Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
      have hKn_cl : ∀ n, IsClosed (Kn n) := fun n =>
        (isCompact_Icc.image (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).isClosed
      have hray_eq : s.physicalRay = ⋃ n : ℕ, Kn n := by
        ext q; simp only [Side.physicalRay, mem_image, mem_iUnion, Kn]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hpos : 0 < s.sign * x := hx
          obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hpos
          obtain ⟨n₂, hn₂⟩ := exists_nat_ge (s.sign * x)
          refine ⟨max n₁ n₂, s.sign * x, ⟨?_, ?_⟩, ?_⟩
          · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)).trans hn₁.le
          · exact hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))
          · rw [← mul_assoc, Side.sign_sq, one_mul]
        · rintro ⟨n, y, hy, rfl⟩
          refine ⟨s.sign * y, ?_, rfl⟩
          show 0 < s.sign * (s.sign * y)
          rw [← mul_assoc, Side.sign_sq, one_mul]
          exact lt_of_lt_of_le (by positivity) hy.1
      have hset_eq : {c : Curve | Disjoint c.trace s.physicalRay} = ⋂ n : ℕ, {c : Curve | Disjoint c.trace (Kn n)} := by
        ext c; simp [hray_eq, Set.disjoint_iUnion_right]
      rw [hset_eq]
      exact MeasurableSet.iInter fun n => measurableSet_disjoint_trace (hKn_cl n)
    refine (CurveRepMeasurable.measurable_rep
      ((isClosed_singleton.preimage (continuous_eval_const (1 : I))).measurableSet)).inter
      (MeasurableSet.inter ?_ ?_)
    · split_ifs; exact hdisj_ray .left; exact MeasurableSet.univ
    · split_ifs; exact hdisj_ray .right; exact MeasurableSet.univ
  have hν_restrict : ν.restrict {c | p.avoids c} = ν := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have hav₁ : ∀ᵐ c ∂μ₁, p.avoids c := (ae_isMiddle_wallWord hk hp hu₁).mono fun _ hc => hc.2.2
    have hac : ν ≪ μ₁ := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [show ν s = ENNReal.ofReal (constScale p k u₁ u₂) * weight μ₁ (fun c => profileF p k u₂ c / profileF p k u₁ c) s from rfl,
        weight, withDensity_apply _ hs, setLIntegral_measure_zero _ _ h0, mul_zero]
    exact hac.ae_le hav₁
  rw [← hν_restrict]
  ext S hSm
  rw [Measure.restrict_apply hSm, Measure.restrict_apply hSm]
  let εs : ℕ → ℝ := fun m => epsMax p u₁ u₂ / ((m : ℝ) + 2)
  let B : ℕ → Set Curve := fun m => {c | Disjoint c.trace (spanRegion p u₁ u₂ (εs m))}
  have hBm : ∀ m, MeasurableSet (B m) := fun m => measurableSet_disjoint_trace (isClosed_spanRegion p u₁ u₂ (εs m))
  have hBmono : Monotone B := fun m n hmn c hc =>
    hc.mono_right (spanRegion_mono p u₁ u₂ (div_le_div_of_nonneg_left (epsMax_pos hu₁v hu₂).le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)))
  have hunion : S ∩ {c | p.avoids c} = ⋃ m : ℕ, (S ∩ {c | p.avoids c} ∩ B m) := by
    ext c
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hcS, hcav⟩
      obtain ⟨m, hm⟩ := avoids_exists_disjoint_spanRegion hu₁v hu₂ hcav
      exact ⟨m, ⟨hcS, hcav⟩, hm⟩
    · rintro ⟨_, h, _⟩; exact h
  have hEm_mono : Monotone fun m => S ∩ {c | p.avoids c} ∩ B m := fun m n hmn =>
    inter_subset_inter_right _ (hBmono hmn)
  rw [hunion, hEm_mono.measure_iUnion, hEm_mono.measure_iUnion]
  refine iSup_congr fun m => ?_
  have hεpos : 0 < εs m := div_pos (epsMax_pos hu₁v hu₂) (by positivity)
  have hεlt : εs m < epsMax p u₁ u₂ := by
    dsimp only [εs]; rw [div_lt_iff₀ (by positivity)]; nlinarith [epsMax_pos hu₁v hu₂]
  exact stopped_eq_weight_spanRegion hk hp hu₁ hu₂ hready₂ hbot htop hεpos hεlt
    (S ∩ {c | p.avoids c} ∩ B m) ((hSm.inter hav_meas).inter (hBm m)) inter_subset_right

end IGBlueprint.Lib.N7_2Girsanov
