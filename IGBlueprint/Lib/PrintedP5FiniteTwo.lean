import IGBlueprint.Lib.PrintedP5Finite
import IGBlueprint.Lib.PrintedP5Rule

/-!
# IG IV, Theorem 1.7: two stopped lines have finitely many exceptional accesses

`ae_finiteExceptions_two`: almost surely, for every pair of positive times, every smooth window `V` which contains both
lines up to these times, and every component `A` of `V` minus the two pasts, all but finitely many boundary points of
`A` which are not on the wall of `V` are reached through a one-sided access of one of the two lines.

The lines are cut as in `CutAt`, so that the pieces that remain show the same points and obey the pair rule. If one
piece is empty, that line is seen on the other one, and this is the case of one line. Otherwise the beginnings of the
two pieces which are hidden by loops are left out, one after the other (`exists_truncation`), and what remains is the
union of finitely many simple parts, each read on a clock of its own (`exceptions_of_pieces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)

variable {p : Seed} {b : Background} {u₁ u₂ w : ℂ} {α : ℝ → ℂ} {V : Window} {A : Set ℂ} {m n : ℕ}

/-- More curves have more accesses, hence no new exceptions. -/
theorem exceptions_mono {c : Fin m → Curve} {d : Fin n → Curve} (h : finiteExceptions c V A) (e : Fin m → Fin n)
    (he : ∀ i, d (e i) = c i) : finiteExceptions d V A := by
  obtain ⟨O, G, hO, hG, hf⟩ := h
  refine ⟨O, G, hO, hG, hf.subset ?_⟩
  rintro x ⟨hx, hfr, hbad⟩
  refine ⟨hx, hfr, ?_⟩
  rintro ⟨i, hi⟩
  exact hbad ⟨e i, by rw [he i]; exact hi⟩

/-- A clock before the time `T`, and the times at which it shows a logarithm. -/
theorem exists_log_clock (T : ℝ) : ∃ θ ι : ℝ → ℝ, Before θ T ∧ ContinuousOn ι (Ioo 0 (Real.exp T)) ∧
    StrictMonoOn ι (Ioo 0 (Real.exp T)) ∧ ∀ x ∈ Ioo 0 (Real.exp T), θ (ι x) = Real.log x := by
  have hpos : ∀ x ∈ Ioo 0 (Real.exp T), 0 < x ∧ 0 < T - Real.log x := fun x hx =>
    ⟨hx.1, sub_pos.2 ((Real.log_lt_iff_lt_exp hx.1).2 hx.2)⟩
  refine ⟨fun s => T - Real.exp (-s), fun x => -Real.log (T - Real.log x),
    ⟨by fun_prop, fun x y hxy => ?_, fun s => sub_lt_self _ (Real.exp_pos _)⟩, ?_, fun x hx y hy hxy => ?_,
    fun x hx => ?_⟩
  · have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    show T - _ < T - _
    linarith
  · have h4 : ContinuousOn Real.log (Ioo 0 (Real.exp T)) :=
      Real.continuousOn_log.mono fun x hx => (hpos x hx).1.ne'
    exact ((continuousOn_const.sub h4).log fun x hx => (hpos x hx).2.ne').neg
  · have h4 := Real.log_lt_log (hpos x hx).1 hxy
    exact neg_lt_neg (Real.log_lt_log (hpos y hy).2 (by linarith))
  · show T - Real.exp (- -Real.log (T - Real.log x)) = _
    rw [neg_neg, Real.exp_log (hpos x hx).2]; ring

/-- **The beginning of a path with early loops is not seen from a component.** It can be left out up to a time `S`, and
`S = 0` occurs only if the path is injective at its start. The set `W` is arbitrary. -/
theorem exists_truncation (hα : Continuous α) (h0 : α 0 = w)
    (hst : (∃ r > 0, InjOn α (Icc 0 r)) ∨ Loops α w) (T : ℝ) {W : Set ℂ} {z : ℂ}
    (hz : z ∈ W \ α '' Icc 0 (Real.exp T)) :
    ∃ S, 0 ≤ S ∧ S < Real.exp T ∧ (S = 0 → ∃ r > 0, InjOn α (Icc 0 r)) ∧
      connectedComponentIn (W \ α '' Icc 0 (Real.exp T)) z =
        connectedComponentIn (W \ α '' Icc S (Real.exp T)) z := by
  rcases hst with hst | hst
  · exact ⟨0, le_rfl, Real.exp_pos _, fun _ => hst, rfl⟩
  have hK : α '' Icc 0 (Real.exp T) = ⋃ _ : Fin 1, insert w ((fun s => α (Real.exp s)) '' Iic T) := by
    rw [iUnion_const]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with h1 | h1
      · exact Or.inl (by rw [← h1]; exact h0)
      · refine Or.inr ⟨Real.log r, (Real.log_le_iff_le_exp h1).2 hr.2, ?_⟩
        show α (Real.exp (Real.log r)) = α r
        rw [Real.exp_log h1]
    · rintro (h1 | ⟨q, hq, rfl⟩)
      · exact ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, h0.trans h1.symm⟩
      · exact ⟨Real.exp q, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 hq⟩, rfl⟩
  have himg : ∀ m n : ℝ, 0 < m → m ≤ n →
      (fun s => α (Real.exp s)) '' Icc (Real.log m) (Real.log n) = α '' Icc m n := fun m n hm hmn => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Real.exp q, ⟨(Real.log_le_iff_le_exp hm).1 hq.1,
        (Real.le_log_iff_exp_le (hm.trans_le hmn)).1 hq.2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : 0 < r := hm.trans_le hr.1
      refine ⟨Real.log r, ⟨Real.log_le_log hm hr.1, Real.log_le_log h1 hr.2⟩, ?_⟩
      show α (Real.exp (Real.log r)) = α r
      rw [Real.exp_log h1]
  have hbot : Tendsto (fun s => α (Real.exp s)) atBot (𝓝 w) := by
    have h1 := (hα.tendsto 0).comp Real.tendsto_exp_atBot
    rw [h0] at h1
    exact h1
  have hloop : ∀ S : ℝ, ∃ m n : ℝ, m < n ∧ n ≤ S ∧ IsJordanCurve ((fun s => α (Real.exp s)) '' Icc m n) ∧
      w ∈ jordanIn ((fun s => α (Real.exp s)) '' Icc m n) := fun S => by
    obtain ⟨m, n, hm, hmn, hn, j1, j2⟩ := hst (Real.exp S) (Real.exp_pos _)
    refine ⟨Real.log m, Real.log n, Real.log_lt_log hm hmn, (Real.log_le_iff_le_exp (hm.trans hmn)).2 hn, ?_, ?_⟩
    · rw [himg m n hm hmn.le]; exact j1
    · rw [himg m n hm hmn.le]; exact j2
  rw [hK] at hz
  obtain ⟨s, hs, hcomp⟩ := N30_1EarlyLoopReduction.exists_compact_truncation (fun _ : Fin 1 => w)
    (fun _ s => α (Real.exp s)) (fun _ => T) (fun _ => hbot) (fun _ => hloop) hz
  have h1 : (⋃ i : Fin 1, (fun s => α (Real.exp s)) '' Icc (s i) T) = α '' Icc (Real.exp (s 0)) (Real.exp T) := by
    have h2 := himg (Real.exp (s 0)) (Real.exp T) (Real.exp_pos _) (Real.exp_le_exp.2 (hs 0).le)
    rw [Real.log_exp, Real.log_exp] at h2
    rw [← h2]
    refine Subset.antisymm (iUnion_subset fun i => ?_)
      (subset_iUnion (fun i : Fin 1 => (fun s => α (Real.exp s)) '' Icc (s i) T) 0)
    have h3 : i = 0 := Subsingleton.elim i 0
    subst h3
    exact Subset.rfl
  rw [h1, ← hK] at hcomp
  exact ⟨Real.exp (s 0), (Real.exp_pos _).le, Real.exp_lt_exp.2 (hs 0), fun h => absurd h (Real.exp_pos _).ne',
    hcomp⟩

/-- **Finitely many pieces of paths have finitely many exceptions.** The path `α i` is stopped at the time `t i` and
read from the time `S i` up to the cut `exp (T i)`. Clocks before the cuts, in logarithmic time, obey the pair rule. -/
theorem exceptions_of_pieces {α : Fin n → ℝ → ℂ} {t T S : Fin n → ℝ} (hα : ∀ i, Continuous (α i))
    (hl : ∀ i, ∀ s > 0, LocArc (α i) s) (hTt : ∀ i, Real.exp (T i) ≤ t i) (hS : ∀ i, 0 ≤ S i)
    (hST : ∀ i, S i < Real.exp (T i)) (h0 : ∀ i, S i = 0 → ∃ r > 0, InjOn (α i) (Icc 0 r))
    (hpair : ∀ θ : Fin n → ℝ → ℝ, (∀ i, Before (θ i) (T i)) → ∀ i j,
      N30_1Fin.PairRule ((fun s => α i (Real.exp s)) ∘ θ i) ((fun s => α j (Real.exp s)) ∘ θ j))
    (hV : smoothBoundary V) (hVc : IsCompact (closure (points V))) (hαV : ∀ i, α i '' Icc 0 (t i) ⊆ points V)
    (hA : IsComp (points V \ ⋃ i, α i '' Icc (S i) (Real.exp (T i))) A) :
    finiteExceptions (fun i => arc (α i) 0 (t i)) V A := by
  have ht : ∀ i, 0 < t i := fun i => (Real.exp_pos _).trans_le (hTt i)
  choose k a c g h1 h2 h3 using fun i : Fin n =>
    exists_simple_parts (T := t i) (hα i) (hl i) (hS i) (hST i) (hTt i) (h0 i)
  choose θ ι hθ hιc hιm hθι using fun i : Fin n => exists_log_clock (T i)
  have hm : ∀ i j, MapsTo (g i j) (Ioo 0 1) (Ioo 0 (Real.exp (T i))) := fun i j r hr =>
    ⟨(hS i).trans_lt ((h3 i j).2.2.1 hr).1, ((h3 i j).2.2.1 hr).2⟩
  have htr : ∀ i, (arc (α i) 0 (t i)).trace ⊆ pt '' (univ : Set ℂ) := fun i => by
    rw [trace_arc (ht i).le (hα i).continuousOn]; exact image_mono (subset_univ _)
  -- one list of all parts
  let e : Fin (∑ i, k i) → Σ i, Fin (k i) := (finSigmaFinEquiv (n := k)).symm
  let d : Fin (∑ i, k i) → Curve := fun j =>
    (arc (α (e j).1) 0 (t (e j).1)).part (a (e j).1 (e j).2) (c (e j).1 (e j).2)
  have hd : ∀ j, (d j).Simple := fun j => (h1 (e j).1 (e j).2).2.2.2
  have hf : ∀ j, (d j).trace ⊆ pt '' (univ : Set ℂ) := fun j =>
    (N30_1Subparts.trace_part_subset (h1 (e j).1 (e j).2).1 (h1 (e j).1 (e j).2).2.1.le
      (h1 (e j).1 (e j).2).2.2.1).trans (htr _)
  have hC : N30_1SurveyGeometry.ContactGeometry d := by
    refine N30_1Fin.goalContact _ d (fun j => (fun s => α (e j).1 (Real.exp s)) ∘ θ (e j).1)
      (fun j => ι (e j).1 ∘ g (e j).1 (e j).2) hd hf
      (fun j => ((hα (e j).1).comp Real.continuous_exp).comp (hθ (e j).1).cont)
      (fun j => (hιc (e j).1).comp (h3 (e j).1 (e j).2).1 (hm (e j).1 (e j).2))
      (fun j => (hιm (e j).1).comp (h3 (e j).1 (e j).2).2.1 (hm (e j).1 (e j).2)) (fun j r hr => ?_)
      fun i j => hpair θ hθ (e i).1 (e j).1
    have hx := hm (e j).1 (e j).2 hr
    show value _ = α (e j).1 (Real.exp (θ (e j).1 (ι (e j).1 (g (e j).1 (e j).2 r))))
    rw [hθι _ _ hx, Real.exp_log hx.1]
    exact (h3 (e j).1 (e j).2).2.2.2 r hr
  have hU : (⋃ j, (d j).finiteTrace) = ⋃ i, α i '' Icc (S i) (Real.exp (T i)) := by
    have h4 := Function.Surjective.iUnion_comp (f := e) (finSigmaFinEquiv (n := k)).symm.surjective
      (fun x : Σ i, Fin (k i) => ((arc (α x.1) 0 (t x.1)).part (a x.1 x.2) (c x.1 x.2)).finiteTrace)
    exact h4.trans ((iUnion_sigma _).trans (iUnion_congr h2))
  refine N30_1SurveyGeometry.finiteExceptions_of_part_geometry hV hVc (fun i => arc (α i) 0 (t i)) htr
    (fun i => ?_) (fun j => (e j).1) (fun j => a (e j).1 (e j).2) (fun j => c (e j).1 (e j).2)
    (fun j => h1 (e j).1 (e j).2) (N30_1Fin.circularFaces_of N30_1Proof.faces hV hVc d hd hf) hC ?_
  · rw [finiteTrace_arc (ht i).le (hα i).continuousOn]; exact hαV i
  · rw [← hU] at hA
    exact hA

/-- A path which at every positive time is at its start or in the closed set `K` lies in `K`. It is injective near every
positive time, so it cannot rest at its start. -/
theorem past_subset_of_shown (hα : Continuous α) (hl : ∀ s > 0, LocArc α s) {t : ℝ} (ht : 0 < t) {K : Set ℂ}
    (hK : IsClosed K) (h : ∀ q ∈ Ioc 0 t, α q = α 0 ∨ α q ∈ K) : α '' Icc 0 t ⊆ K := by
  rintro _ ⟨r, hr, rfl⟩
  by_contra hrK
  have hO : IsOpen (α ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hα
  rw [← closure_Ioo ht.ne] at hr
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hr _ hO hrK
  obtain ⟨d, hd, -, hi⟩ := hl q hq'.1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter (isOpen_Ioo (a := 0) (b := t))) q ⟨hq, hq'⟩
  have hrest : ∀ x ∈ Metric.ball q ε, α x = α 0 := fun x hx =>
    (h x ⟨(hb hx).2.1, (hb hx).2.2.le⟩).resolve_right (hb hx).1
  have hδ : 0 < min ε d / 2 := half_pos (lt_min hε hd)
  have hδε : min ε d / 2 < ε := (half_lt_self (lt_min hε hd)).trans_le (min_le_left _ _)
  have hδd : min ε d / 2 < d := (half_lt_self (lt_min hε hd)).trans_le (min_le_right _ _)
  have hin : q + min ε d / 2 ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδε
  have h1 : α (q + min ε d / 2) = α q := (hrest _ hin).trans (hrest _ (Metric.mem_ball_self hε)).symm
  have h2 : q + min ε d / 2 = q := hi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  linarith

/-- **Two stopped paths have finitely many exceptional accesses**, if they are cut as in `CutAt`, the pieces obey the
pair rule, and each path alone has finitely many exceptions. -/
theorem exceptions_of_two {α₁ α₂ : ℝ → ℂ} {w₁ w₂ : ℂ} {t₁ t₂ : ℝ} {A₁ A₂ : Set ℝ} (hc₁ : Continuous α₁)
    (hc₂ : Continuous α₂) (hl₁ : ∀ s > 0, LocArc α₁ s) (hl₂ : ∀ s > 0, LocArc α₂ s) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h₁ : α₁ 0 = w₁) (h₂ : α₂ 0 = w₂) (hs₁ : (∃ r > 0, InjOn α₁ (Icc 0 r)) ∨ Loops α₁ w₁)
    (hs₂ : (∃ r > 0, InjOn α₂ (Icc 0 r)) ∨ Loops α₂ w₂)
    (hcut : CutAt (fun s => α₁ (Real.exp s)) (fun s => α₂ (Real.exp s)) w₁ w₂ (Real.log t₁) (Real.log t₂) A₁ A₂)
    (hrule : PairRules (fun s => α₁ (Real.exp s)) (fun s => α₂ (Real.exp s)) A₁ A₂) (hV : smoothBoundary V)
    (hVc : IsCompact (closure (points V))) (hV₁ : α₁ '' Icc 0 t₁ ⊆ points V) (hV₂ : α₂ '' Icc 0 t₂ ⊆ points V)
    (f₁ : ∀ B, IsComp (points V \ α₁ '' Icc 0 t₁) B → finiteExceptions (fun _ : Fin 1 => arc α₁ 0 t₁) V B)
    (f₂ : ∀ B, IsComp (points V \ α₂ '' Icc 0 t₂) B → finiteExceptions (fun _ : Fin 1 => arc α₂ 0 t₂) V B)
    (hA : IsComp (points V \ (α₁ '' Icc 0 t₁ ∪ α₂ '' Icc 0 t₂)) A) :
    finiteExceptions ![arc α₁ 0 t₁, arc α₂ 0 t₂] V A := by
  have e₁ : ∀ q ∈ Ioc 0 t₁, α₁ q = α₁ 0 ∨ (∃ s ∈ A₁, α₁ (Real.exp s) = α₁ q) ∨ ∃ s ∈ A₂, α₂ (Real.exp s) = α₁ q :=
    fun q hq => by
      have h := hcut.shown₁ (Real.log q) (Real.log_le_log hq.1 hq.2)
      simpa only [Real.exp_log hq.1, h₁] using h
  have e₂ : ∀ q ∈ Ioc 0 t₂, α₂ q = α₂ 0 ∨ (∃ s ∈ A₁, α₁ (Real.exp s) = α₂ q) ∨ ∃ s ∈ A₂, α₂ (Real.exp s) = α₂ q :=
    fun q hq => by
      have h := hcut.shown₂ (Real.log q) (Real.log_le_log hq.1 hq.2)
      simpa only [Real.exp_log hq.1, h₂] using h
  rcases hcut.fst with hA₁ | ⟨S, hS, hA₁⟩
  · -- the first line is seen on the second
    have hsub : α₁ '' Icc 0 t₁ ⊆ α₂ '' Icc 0 t₂ :=
      past_subset_of_shown hc₁ hl₁ ht₁ (isCompact_Icc.image hc₂).isClosed fun q hq => by
        rcases e₁ q hq with h | ⟨s, hs, -⟩ | ⟨s, hs, h⟩
        · exact Or.inl h
        · rw [hA₁] at hs; exact absurd hs (notMem_empty _)
        · refine Or.inr ⟨Real.exp s, ⟨(Real.exp_pos _).le, ?_⟩, h⟩
          rcases hcut.snd with hA₂ | ⟨T, hT, hA₂⟩
          · rw [hA₂] at hs; exact absurd hs (notMem_empty _)
          · rw [hA₂] at hs; exact (Real.le_log_iff_exp_le ht₂).1 ((mem_Iic.1 hs).trans hT)
    rw [union_eq_self_of_subset_left hsub] at hA
    exact exceptions_mono (f₂ A hA) (fun _ => 1) fun _ => rfl
  have hS' : Real.exp S ≤ t₁ := (Real.le_log_iff_exp_le ht₁).1 hS
  rcases hcut.snd with hA₂ | ⟨T, hT, hA₂⟩
  · -- the second line is seen on the first
    have hsub : α₂ '' Icc 0 t₂ ⊆ α₁ '' Icc 0 t₁ :=
      past_subset_of_shown hc₂ hl₂ ht₂ (isCompact_Icc.image hc₁).isClosed fun q hq => by
        rcases e₂ q hq with h | ⟨s, hs, h⟩ | ⟨s, hs, -⟩
        · exact Or.inl h
        · rw [hA₁] at hs
          exact Or.inr ⟨Real.exp s, ⟨(Real.exp_pos _).le, (Real.exp_le_exp.2 (mem_Iic.1 hs)).trans hS'⟩, h⟩
        · rw [hA₂] at hs; exact absurd hs (notMem_empty _)
    rw [union_eq_self_of_subset_right hsub] at hA
    exact exceptions_mono (f₁ A hA) (fun _ => 0) fun _ => rfl
  have hT' : Real.exp T ≤ t₂ := (Real.le_log_iff_exp_le ht₂).1 hT
  have hSA : S ∈ A₁ := by rw [hA₁]; exact self_mem_Iic
  have hTA : T ∈ A₂ := by rw [hA₂]; exact self_mem_Iic
  -- both pieces are there, and they show both pasts
  have hK : α₁ '' Icc 0 t₁ ∪ α₂ '' Icc 0 t₂ = α₁ '' Icc 0 (Real.exp S) ∪ α₂ '' Icc 0 (Real.exp T) := by
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset_union
      (image_mono (Icc_subset_Icc le_rfl hS')) (image_mono (Icc_subset_Icc le_rfl hT')))
    · rintro _ ⟨q, hq, rfl⟩
      rcases hq.1.eq_or_lt with h | hq0
      · exact Or.inl ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, congrArg α₁ h⟩
      rcases e₁ q ⟨hq0, hq.2⟩ with h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · exact Or.inl ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, h.symm⟩
      · rw [hA₁] at hs; exact Or.inl ⟨_, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (mem_Iic.1 hs)⟩, h⟩
      · rw [hA₂] at hs; exact Or.inr ⟨_, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (mem_Iic.1 hs)⟩, h⟩
    · rintro _ ⟨q, hq, rfl⟩
      rcases hq.1.eq_or_lt with h | hq0
      · exact Or.inr ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, congrArg α₂ h⟩
      rcases e₂ q ⟨hq0, hq.2⟩ with h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · exact Or.inr ⟨0, ⟨le_rfl, (Real.exp_pos _).le⟩, h.symm⟩
      · rw [hA₁] at hs; exact Or.inl ⟨_, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (mem_Iic.1 hs)⟩, h⟩
      · rw [hA₂] at hs; exact Or.inr ⟨_, ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (mem_Iic.1 hs)⟩, h⟩
  rw [hK] at hA
  obtain ⟨z, hz, rfl⟩ := hA
  -- the beginnings are left out, one after the other
  have d₁ : ∀ K L : Set ℂ, points V \ (K ∪ L) = (points V \ L) \ K := fun K L => by
    rw [Set.sdiff_sdiff, union_comm]
  have d₂ : ∀ K L : Set ℂ, points V \ (K ∪ L) = (points V \ K) \ L := fun K L => Set.sdiff_sdiff.symm
  obtain ⟨S₁, hS₁, hSS, hi₁, hcomp₁⟩ := exists_truncation (W := points V \ α₂ '' Icc 0 (Real.exp T)) hc₁ h₁ hs₁ S
    (z := z) ⟨⟨hz.1, fun h => hz.2 (Or.inr h)⟩, fun h => hz.2 (Or.inl h)⟩
  have hsub₁ : α₁ '' Icc S₁ (Real.exp S) ⊆ α₁ '' Icc 0 (Real.exp S) := image_mono (Icc_subset_Icc hS₁ le_rfl)
  obtain ⟨T₁, hT₁, hTT, hi₂, hcomp₂⟩ := exists_truncation (W := points V \ α₁ '' Icc S₁ (Real.exp S)) hc₂ h₂ hs₂ T
    (z := z) ⟨⟨hz.1, fun h => hz.2 (Or.inl (hsub₁ h))⟩, fun h => hz.2 (Or.inr h)⟩
  have hsub₂ : α₂ '' Icc T₁ (Real.exp T) ⊆ α₂ '' Icc 0 (Real.exp T) := image_mono (Icc_subset_Icc hT₁ le_rfl)
  have hU : (⋃ i : Fin 2, (![α₁, α₂] i) '' Icc (![S₁, T₁] i) (Real.exp (![S, T] i))) =
      α₁ '' Icc S₁ (Real.exp S) ∪ α₂ '' Icc T₁ (Real.exp T) := by
    ext x
    refine mem_iUnion.trans (Fin.exists_fin_two.trans ?_)
    exact Iff.rfl
  have hcomp : connectedComponentIn (points V \ (α₁ '' Icc 0 (Real.exp S) ∪ α₂ '' Icc 0 (Real.exp T))) z =
      connectedComponentIn (points V \ ⋃ i : Fin 2, (![α₁, α₂] i) '' Icc (![S₁, T₁] i) (Real.exp (![S, T] i))) z := by
    rw [hU, d₁, hcomp₁, ← d₁, d₂, hcomp₂, ← d₂]
  have hz' : z ∈ points V \ ⋃ i : Fin 2, (![α₁, α₂] i) '' Icc (![S₁, T₁] i) (Real.exp (![S, T] i)) := by
    rw [hU]
    exact ⟨hz.1, fun h => hz.2 (union_subset_union hsub₁ hsub₂ h)⟩
  have key : finiteExceptions (fun i : Fin 2 => arc (![α₁, α₂] i) 0 (![t₁, t₂] i)) V
      (connectedComponentIn (points V \ (α₁ '' Icc 0 (Real.exp S) ∪ α₂ '' Icc 0 (Real.exp T))) z) :=
    exceptions_of_pieces (α := ![α₁, α₂]) (t := ![t₁, t₂]) (T := ![S, T]) (S := ![S₁, T₁])
      (Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩) (Fin.forall_fin_two.2 ⟨hl₁, hl₂⟩) (Fin.forall_fin_two.2 ⟨hS', hT'⟩)
      (Fin.forall_fin_two.2 ⟨hS₁, hT₁⟩) (Fin.forall_fin_two.2 ⟨hSS, hTT⟩) (Fin.forall_fin_two.2 ⟨hi₁, hi₂⟩)
      (fun θ hθ => by
        have k₁ : Before (θ 0) S := hθ 0
        have k₂ : Before (θ 1) T := hθ 1
        have k := hrule.cross S hSA T hTA _ _ k₁ k₂
        exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hrule.fst S hSA _ k₁, k.1⟩,
          Fin.forall_fin_two.2 ⟨k.2, hrule.snd T hTA _ k₂⟩⟩)
      hV hVc (Fin.forall_fin_two.2 ⟨hV₁, hV₂⟩) ⟨z, hz', hcomp⟩
  exact exceptions_mono key id (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- Almost surely, at all positive times, the two lines together have finitely many exceptional accesses. -/
theorem ae_finiteExceptions_two (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (v₁ v₂ : ℝ)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ t₁ > 0, ∀ t₂ > 0, ∀ V : Window, smoothBoundary V → insideCompactly V b.U →
      ((offGraph b p u₁ v₁ h).front t₁).finiteTrace ⊆ points V →
      ((offGraph b p u₂ v₂ h).front t₂).finiteTrace ⊆ points V →
      ∀ A, IsComp (points V \ (((offGraph b p u₁ v₁ h).front t₁).finiteTrace ∪
          ((offGraph b p u₂ v₂ h).front t₂).finiteTrace)) A →
        finiteExceptions ![(offGraph b p u₁ v₁ h).front t₁, (offGraph b p u₂ v₂ h).front t₂] V A := by
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hk
  have hσ : (sd p.q).σ ≠ 0 := N28_2Fin.σ_ne (good hk) hk.2
  filter_upwards [ae_pair_rules hb hp hk v₁ v₂ hu₁ hu₂,
    ae_line (v := v₁) (φ := v₁ / (sd p.q).σ) hb hp hk hG hF (div_mul_cancel₀ _ hσ) hu₁,
    ae_line (v := v₂) (φ := v₂ / (sd p.q).σ) hb hp hk hG hF (div_mul_cancel₀ _ hσ) hu₂,
    ae_finiteExceptions hb hp hk u₁ v₁ hu₁, ae_finiteExceptions hb hp hk u₂ v₂ hu₂]
    with h hr ⟨c₁, g₁, _⟩ ⟨c₂, g₂, _⟩ f₁ f₂ t₁ ht₁ t₂ ht₂ V hV hVU hV₁ hV₂ A hA
  have hc₁ : Continuous (offGraph b p u₁ v₁ h).pos := Complex.continuous_exp.comp c₁.1.1
  have hc₂ : Continuous (offGraph b p u₂ v₂ h).pos := Complex.continuous_exp.comp c₂.1.1
  have e₁ : ((offGraph b p u₁ v₁ h).front t₁).finiteTrace = (offGraph b p u₁ v₁ h).pos '' Icc 0 t₁ :=
    finiteTrace_arc ht₁.le hc₁.continuousOn
  have e₂ : ((offGraph b p u₂ v₂ h).front t₂).finiteTrace = (offGraph b p u₂ v₂ h).pos '' Icc 0 t₂ :=
    finiteTrace_arc ht₂.le hc₂.continuousOn
  obtain ⟨A₁, A₂, hcut, hrule⟩ := hr _ _ rfl rfl (Real.log t₁) (Real.log t₂)
  have f₁' := f₁ t₁ ht₁ V hV hVU hV₁
  have f₂' := f₂ t₂ ht₂ V hV hVU hV₂
  rw [e₁] at hV₁ f₁'
  rw [e₂] at hV₂ f₂'
  rw [e₁, e₂] at hA
  have key := exceptions_of_two hc₁ hc₂ (fun s hs => locArc_of (c₁.1.2.2.2.1 s hs))
    (fun s hs => locArc_of (c₂.1.2.2.2.1 s hs)) ht₁ ht₂ (congrArg Complex.exp (c₁.1.2.1 0 le_rfl))
    (congrArg Complex.exp (c₂.1.2.1 0 le_rfl)) (start_cases (div_mul_cancel₀ _ hσ) g₁ c₁ hu₁)
    (start_cases (div_mul_cancel₀ _ hσ) g₂ c₂ hu₂) hcut hrule hV hVU.1 hV₁ hV₂ f₁' f₂' hA
  exact key

end IGBlueprint.PrintedP5
