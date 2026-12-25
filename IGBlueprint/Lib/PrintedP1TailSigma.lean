import IGBlueprint.Lib.PrintedP1TailStop

/-!
# The first hit of a closed set after an exit, as a stopping time of the whole path

The pieces of the whole path agree up to their exits, so the first times at which they meet a
closed set after the exit of `W i₀` fit together to one stopping time of the whole path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.Exhaust

variable {U : Window}

/-- The first time after the exit of `W i₀` at which the whole path is in `C`, or `⊤`. -/
def hitSigma (C : Set ℂ) (W : ℕ → Window) (i₀ : ℕ) (e : Ray) : WithTop ℝ :=
  ⨅ j : ℕ, if i₀ ≤ j ∧ hitStop C (W i₀) (W j) (e j) < (e j).exitTime (W j)
    then (hitStop C (W i₀) (W j) (e j) : WithTop ℝ) else ⊤

/-- What is used of the pieces of one path. -/
structure Pieces (W : ℕ → Window) (e : Ray) : Prop where
  cont : ∀ i, Continuous (e i).η
  read : ∀ i n, i ≤ n → e i = (e n).absolute ((e i).exitTime (W i))
  exit : ∀ i n, i ≤ n → (e i).exitTime (W i) = (e n).exitTime (W i)
  mono : ∀ i n, i ≤ n → (e i).exitTime (W i) ≤ (e n).exitTime (W n)

lemma Pieces.mono_exit {W : ℕ → Window} {e : Ray} (h : Pieces W e) {i n : ℕ} (hin : i ≤ n) :
    (e i).exitTime (W i) ≤ (e n).exitTime (W n) := h.mono i n hin

lemma exit_le_hitStop {C : Set ℂ} (hC : IsClosed C) {a : PlaneRay} (hη : Continuous a.η)
    {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) : t₀ ≤ sInf (hitSet C a t₀ t₁) ∧ sInf (hitSet C a t₀ t₁) ≤ t₁ := by
  refine ⟨le_csInf ⟨t₁, mem_insert _ _⟩ fun s hs => ?_, ?_⟩
  · rcases hs with rfl | hs
    · exact h01
    · exact hs.1
  · exact (hitStop_le_iff hC hη h01).2 (Or.inl le_rfl)

/-- The hit in an earlier piece is the hit in a later one, cut at the earlier exit. -/
lemma Pieces.hit_eq {C : Set ℂ} (hC : IsClosed C) {W : ℕ → Window} {e : Ray} (h : Pieces W e)
    {i₀ i n : ℕ} (h0i : i₀ ≤ i) (hin : i ≤ n) :
    hitStop C (W i₀) (W i) (e i)
      = min (hitStop C (W i₀) (W n) (e n)) ((e i).exitTime (W i)) := by
  have T0i : (e i).exitTime (W i₀) = (e i₀).exitTime (W i₀) := (h.exit i₀ i h0i).symm
  have T0n : (e n).exitTime (W i₀) = (e i₀).exitTime (W i₀) := (h.exit i₀ n (h0i.trans hin)).symm
  have a : (e i₀).exitTime (W i₀) ≤ (e i).exitTime (W i) := h.mono _ _ h0i
  have b : (e i).exitTime (W i) ≤ (e n).exitTime (W n) := h.mono _ _ hin
  have eη : ∀ s ≤ (e i).exitTime (W i), (e i).η s = (e n).η s := fun s hs => by
    have := congrArg (fun z : PlaneRay => z.η s) (h.read i n hin)
    simpa only [PlaneRay.absolute, Function.comp_apply, min_eq_right hs] using this
  have key : ∀ t < (e i).exitTime (W i),
      hitStop C (W i₀) (W i) (e i) ≤ t ↔ hitStop C (W i₀) (W n) (e n) ≤ t := fun t ht => by
    rw [hitStop, hitStop, T0i, T0n, hitStop_le_iff hC (h.cont i) a,
      hitStop_le_iff hC (h.cont n) (a.trans b)]
    refine or_congr ⟨fun hh => absurd hh (not_le.2 ht), fun hh => absurd hh (not_le.2 (ht.trans_le b))⟩
      (exists_congr fun s => and_congr_right fun _ => and_congr_right fun st => ?_)
    rw [eη s (st.trans ht.le)]
  have up : hitStop C (W i₀) (W i) (e i) ≤ (e i).exitTime (W i) := by
    rw [hitStop, T0i]; exact (exit_le_hitStop hC (h.cont i) a).2
  refine le_antisymm (le_min ?_ up) ?_
  · by_contra hh
    rw [not_le] at hh
    exact (not_le.2 hh) ((key _ (hh.trans_le up)).2 le_rfl)
  · by_contra hh
    rw [not_le, lt_min_iff] at hh
    exact (not_le.2 hh.1) ((key _ hh.2).1 le_rfl)

/-- The stop of piece `i`. -/
def stopPiece (C : Set ℂ) (W : ℕ → Window) (i₀ i : ℕ) (a : PlaneRay) : ℝ :=
  if i₀ ≤ i then hitStop C (W i₀) (W i) a else a.exitTime (W i)

/-- **The stop of the whole path at `W i` is the stop of piece `i`.** -/
theorem Pieces.min_hitSigma {C : Set ℂ} (hC : IsClosed C) {W : ℕ → Window} {e : Ray}
    (h : Pieces W e) (i₀ i : ℕ) :
    min (hitSigma C W i₀ e) ((e i).exitTime (W i) : WithTop ℝ)
      = (stopPiece C W i₀ i (e i) : WithTop ℝ) := by
  have bounds : ∀ j, i₀ ≤ j → (e i₀).exitTime (W i₀) ≤ hitStop C (W i₀) (W j) (e j) ∧
      hitStop C (W i₀) (W j) (e j) ≤ (e j).exitTime (W j) := fun j hj => by
    rw [hitStop, (h.exit i₀ j hj).symm]
    exact exit_le_hitStop hC (h.cont j) (h.mono _ _ hj)
  have bd : BddBelow (range fun j : ℕ =>
      if i₀ ≤ j ∧ hitStop C (W i₀) (W j) (e j) < (e j).exitTime (W j)
      then (hitStop C (W i₀) (W j) (e j) : WithTop ℝ) else ⊤) := by
    refine ⟨((e i₀).exitTime (W i₀) : WithTop ℝ), ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with hj
    exacts [WithTop.coe_le_coe.2 (bounds j hj.1).1, le_top]
  unfold hitSigma stopPiece
  split_ifs with h0i
  · have up := (bounds i h0i).2
    refine le_antisymm ?_ (le_min (le_ciInf fun j => ?_) (WithTop.coe_le_coe.2 up))
    · rcases up.lt_or_eq with lt | eq
      · refine (min_le_left _ _).trans ((ciInf_le bd i).trans_eq ?_)
        rw [ite_eq_left ⟨h0i, lt⟩]
      · rw [eq]; exact min_le_right _ _
    · split_ifs with hj
      swap
      · exact le_top
      obtain ⟨h0j, lt⟩ := hj
      refine WithTop.coe_le_coe.2 ?_
      rcases le_total i j with ij | ji
      · rw [h.hit_eq hC h0i ij]; exact min_le_left _ _
      · have e1 := h.hit_eq hC h0j ji
        rw [e1] at lt ⊢
        exact le_of_eq (min_eq_left ((min_lt_iff.1 lt).resolve_right (lt_irrefl _)).le).symm
  · have le : i ≤ i₀ := (not_le.1 h0i).le
    refine min_eq_right (le_ciInf fun j => ?_)
    split_ifs with hj
    swap
    · exact le_top
    exact WithTop.coe_le_coe.2 ((h.mono _ _ le).trans (bounds j hj.1).1)

/-- The pieces of almost every path under the law of the whole path. -/
lemma ae_pieces {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} (hW : Exhausts U W)
    {J : Measure (MaxPair U)} (hJ : PrintedMaximal p m W J) : ∀ᵐ x ∂J, Pieces W x.1 := by
  filter_upwards [hJ.2.1, maximal_adm hJ] with x hc ha
  exact ⟨fun i => (ha i).good.2.1, fun i n h => (read_earlier hW hc ha h).1,
    fun i n h => (read_earlier hW hc ha h).2.1, fun i n h => (read_earlier hW hc ha h).2.2⟩

/-- **The first hit of a closed set after the exit of `W i₀` is a stopping time of the whole
path.** -/
theorem upToBoundary_hitSigma {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} (hW : Exhausts U W)
    {J : Measure (MaxPair U)} (hJ : PrintedMaximal p m W J) {C : Set ℂ} (hC : IsClosed C)
    (i₀ : ℕ) : UpToBoundary W J (hitSigma C W i₀) := by
  intro i
  have := hJ.1
  have h0 : ∀ j, (0 : ℂ) ∈ points (W j) := fun j => (hW.1 j).1.1
  have hsub : ∀ j n, j ≤ n → points (W j) ⊆ points (W n) := fun j n h => exhausts_mono hW h
  have hm : Measurable fun x : MaxPair U => x.1 i := (measurable_pi_apply i).comp measurable_fst
  set Ji : Measure (ExitPair U) := J.map fun x => (x.1 i, x.2) with hJi
  have : IsProbabilityMeasure Ji :=
    (Measure.isProbabilityMeasure_map_iff (measurable_piece i).aemeasurable).2 inferInstance
  have adm : ∀ᵐ y ∂Ji, Adm p (W i) y.1 := (hJ.2.2 i).2.1
  have hfst : Ji.map Prod.fst = J.map (fun x => x.1 i) := by
    rw [hJi, Measure.map_map measurable_fst (measurable_piece i)]; rfl
  have facts : ∀ j ≤ i, ∀ᵐ a ∂J.map (fun x => x.1 i), a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
      (a.η (a.exitTime (W j)) ∉ points (W j) ∧ ∀ s < a.exitTime (W j), a.η s ∈ points (W j)) ∧
      Tendsto a.η atBot (𝓝 0) := by
    intro j hj
    rw [← hfst]
    refine IGBlueprint.Lib.N22_1Fin.ae_map_fst
      (p := fun a : PlaneRay => a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
        (a.η (a.exitTime (W j)) ∉ points (W j) ∧ ∀ s < a.exitTime (W j), a.η s ∈ points (W j)) ∧
        Tendsto a.η atBot (𝓝 0)) (adm.mono fun y h => h.good) (adm.mono fun y hy => ?_)
    exact ⟨⟨⟨hy.good.1, hy.good.2.1⟩, hy.good.2.2⟩, hy.leaves_sub (h0 j) (hsub j i hj),
      hy.tendsto⟩
  refine ⟨stopPiece C W i₀ i, ?_, ?_⟩
  · unfold stopPiece
    split_ifs with h
    · exact recordStop_hitStop hC (h0 i₀) (h0 i) (hsub _ _ h) (facts _ h) (facts i le_rfl)
    · exact IGBlueprint.PrintedIV.UpTo.recordStop_exit_leaves (h0 i) (facts i le_rfl)
  · filter_upwards [ae_pieces hW hJ] with x hx
    exact (hx.min_hitSigma hC i₀ i).symm

end IGBlueprint.PrintedIV.Tail
