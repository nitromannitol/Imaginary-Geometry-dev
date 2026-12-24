import IGBlueprint.Lib.N79_1DlmArc
import IGBlueprint.Lib.N79_1SndStaysSide
import IGBlueprint.Lib.N79_1ConMeetJoin

/-!
# Node 79.1: the direction of line 1 along the inner edge of the grown cut

`edgeRead`: the boundary values of the reading map `Φ` on the inner edge of `J`. `later_near`: on one side of the tip the time of line 1 falls with the
distance from the tip. `wall_down`, `wall_up`: near a height of the inner edge which is read inside the strip of `I` the edge is line 1 (moved by whole
turns), run downwards on the arcs above a tip and upwards on the arcs below a tip.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

/-- The boundary values of `Φ` on the inner edge, with the times of the line `A` up to `T`. -/
structure EdgeRead (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ) : Prop where
  read : Read I.modulus J.modulus (fun w => value (I.logPoint w)) (fun w => value (J.logPoint w)) Φ
  lim : ∀ y : ℝ, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I)))
  per : ∀ (y : ℝ) (n : ℤ), Φc (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = Φc (y * Complex.I) + n * τ
  tip : Φc (J.driver * Complex.I) = value (A.run T)
  notimg : ∀ y : ℝ, Φc (y * Complex.I) ∉ Φ '' strip J.modulus
  off : ∀ (n : ℤ), ∀ v ∈ Icc (0 : ℝ) T, value (A.run v) + n * τ ∉ Φ '' strip J.modulus
  cont : ContinuousOn (fun v => value (A.run v)) (Icc 0 T)
  inj : InjOn (fun v => value (A.run v)) (Icc 0 T)
  base : (value (A.run 0)).re = 0
  nonneg : ∀ v ∈ Icc (0 : ℝ) T, 0 ≤ (value (A.run v)).re
  fin : ∀ v ∈ Icc (0 : ℝ) T, A.run v = pt (value (A.run v))
  maps : MapsTo Φ (strip J.modulus) (strip I.modulus)
  half : ∀ y : ℝ, 0 ≤ (Φc (y * Complex.I)).re

theorem edgeRead {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) : EdgeRead I J A T Φ Φc := by
  have hI := hg.markI
  have hJ := hg.markJ
  have hr := hg.reads
  have h := read_facts I J Φ hI hJ hg.outer hr.1 hr.2.1
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨-, -, hfin, h0, hre, h1, -, htr, -, -⟩ := line_facts I J A T hI hg.line hg.time hg.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have mI : 0 < I.modulus := h.posI
  have mJ : 0 < J.modulus := h.posJ
  have zre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have zmem : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip J.modulus := fun y =>
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  have nb : ∀ y : ℝ, (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)).NeBot := by
    intro y
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun r hr => ?_)
    set x : ℝ := min (r / 2) (J.modulus / 2) with hx
    have hx0 : 0 < x := lt_min (by linarith) (by linarith)
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
    · show ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
      have e2 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      rw [e2]
      exact ⟨hx0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  -- boundary values
  have lim : ∀ y : ℝ, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    exact ((hc.cont _ (zmem y)).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  -- one turn is one turn
  obtain ⟨k0, hk0, hs⟩ := h.shift
  have k1 : k0 = 1 := by
    obtain ⟨M, hM⟩ := hc.near
    by_contra hk
    have w0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    set w : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hw
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
    have wn := add_int_mem w0 (n : ℤ)
    have a1 := hM w (sub w0)
    have a2 := hM _ (sub wn)
    rw [hc.eq w0] at a1
    rw [hc.eq wn, hs w w0, add_int_im] at a2
    have e : (Φ w + ((n : ℤ) : ℂ) * (k0 : ℂ) * τ).im = (Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) := by
      have : ((n : ℤ) : ℂ) * (k0 : ℂ) * τ = (((n : ℤ) * k0 : ℤ) : ℂ) * τ := by push_cast; ring
      rw [this, add_int_im]; push_cast; ring
    rw [e] at a2
    have hk' : (1 : ℝ) ≤ |(k0 : ℝ) - 1| := by
      have : (1 : ℤ) ≤ |k0 - 1| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have d : |(n : ℝ) * ((k0 : ℝ) - 1) * (2 * π)| ≤ 2 * M := by
      have e2 : (n : ℝ) * ((k0 : ℝ) - 1) * (2 * π) =
          ((Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) - (w.im + ((n : ℤ) : ℝ) * (2 * π))) - ((Φ w).im - w.im) := by
        push_cast; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at d
    have : (n : ℝ) ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * 1 * 1 ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]
      linarith
    linarith
  have per : ∀ (y : ℝ) (n : ℤ), Φc (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = Φc (y * Complex.I) + n * τ := by
    intro y n
    have e : ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + n * τ := by
      simp [τ]; ring
    have move : Tendsto (fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝[strip J.modulus] (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => add_int_mem hw n⟩
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have a1 := (lim (y + n * (2 * π))).comp move
    have a2 : Tendsto (Φ ∘ fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝 (Φc (y * Complex.I) + n * τ)) := by
      refine ((lim y).add_const (n * τ)).congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      show Φ w + n * τ = Φ (w + n * τ)
      rw [hs w hw, k1]; push_cast; ring
    have := nb y
    exact tendsto_nhds_unique a1 a2
  have tip : Φc (J.driver * Complex.I) = α 1 := by
    have := nb J.driver
    have : Tendsto Φ (𝓝[strip J.modulus] ((J.driver : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish)) := hr.2.2.2.1
    rw [tendsto_nhds_unique (lim J.driver) this, ← h1]
  -- the boundary values miss the image, and lie on the old inner edge or on the new piece
  have logv : ∀ y : ℝ, J.logPoint (y * Complex.I) ∈ J.stub.trace := fun y => sJ.edge _ (zre y)
  have notimg : ∀ y : ℝ, Φc (y * Complex.I) ∉ Φ '' strip J.modulus := by
    rintro y ⟨w, hw, e⟩
    have e2 : J.logPoint w = J.logPoint (y * Complex.I) := by
      rw [← (hr.2.1 w hw).2, e, hc.comm _ (zmem y)]
    have hmem := sJ.mem w hw
    exact hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 (e2 ▸ logv y)
  have off : ∀ (n : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, α v + n * τ ∉ Φ '' strip J.modulus := by
    rintro n v hv ⟨w, hw, e⟩
    have hzw : J.logPoint w = I.logPoint (α v) := by
      rw [← (hr.2.1 w hw).2, e, sI.per]
    have hmem := sJ.mem w hw
    refine hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨v, hv, rfl⟩
  have tr : (fun u => (A.part 0 T).run u) '' Icc 0 1 = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hg.time.1.le hg.time.2.le
  have old : ∀ v ∈ Icc (0 : ℝ) T, ∃ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = A.run v := fun v hv => by
    have : A.run v ∈ (fun u => (A.part 0 T).run u) '' Icc 0 1 := tr ▸ mem_image_of_mem A.run hv
    exact this
  have fin : ∀ v ∈ Icc (0 : ℝ) T, A.run v = pt (value (A.run v)) := fun v hv => by
    obtain ⟨u, hu, e⟩ := old v hv
    rw [← e]; exact hfin u hu
  have sT : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hg.time.2.le
  have s0 : (A.part 0 T).run 0 = A.run 0 := IGBlueprint.Lib.N1_1J.part_start A 0 T
  have s1 : (A.part 0 T).run 1 = A.run T := IGBlueprint.Lib.N31_6.finish_part A 0 T
  refine ⟨h, lim, per, ?_, notimg, fun n v hv => ?_, ?_, fun u hu v hv e => ?_, ?_, fun v hv => ?_, fin, h.maps, fun y => (hc.maps _ (zmem y)).1⟩
  · rw [tip, ← s1]
  · obtain ⟨u, hu, e⟩ := old v hv
    rw [← e]; exact off n u hu
  · exact (cont_value univ).comp ((IGBlueprint.Root79Back.crun A).mono sT) fun v hv => ⟨_, mem_univ _, (fin v hv).symm⟩
  · exact hg.line.1 (sT hu) (sT hv) (by rw [fin u hu, fin v hv]; exact congrArg pt e)
  · rw [← s0]
    have : value ((A.part 0 T).run 0) = I.driver * Complex.I := h0
    rw [this]; simp
  · obtain ⟨u, hu, e⟩ := old v hv
    rw [← e]; exact (hre u hu).1

/-- **On one side of a tip the time falls with the distance from the tip.** `N` is the number of turns, `J.driver + N * 2π` the height of the tip. -/
theorem EdgeRead.later_near {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (E : EdgeRead I J A T Φ Φc) (N : ℤ) {y y' u u' : ℝ}
    (hy : (J.driver + N * (2 * π) < y ∧ y < y') ∨ (y' < y ∧ y < J.driver + N * (2 * π))) (hu : u ∈ Icc 0 T) (hu' : u' ∈ Ico 0 T)
    (e : Φc (y * Complex.I) = value (A.run u) + N * τ) (e' : Φc (y' * Complex.I) = value (A.run u') + N * τ) : u' ≤ u := by
  by_contra hlt
  rw [not_le] at hlt
  set t : ℝ := J.driver + N * (2 * π) with ht
  have et : Φc ((t : ℂ) * Complex.I) = value (A.run T) + N * τ := by rw [ht, E.per, E.tip]
  set δ : ℝ → ℂ := fun v => value (A.run v) + N * τ with hδ
  have δc : ContinuousOn δ (Icc 0 T) := E.cont.add continuousOn_const
  have δi : InjOn δ (Icc 0 T) := fun a ha b hb h => E.inj ha hb (add_right_cancel h)
  have δr : ∀ v, (δ v).re = (value (A.run v)).re := fun v => add_int_re _ N
  have hT : 0 < T - u' := by linarith [hu'.2]
  -- the start of the line is outside
  set L : Set ℂ := {w | w.re < 0} with hL
  have Lc : IsPreconnected L := ((convex_Iio (0 : ℝ)).linear_preimage reLm).isPreconnected
  have key : ∀ (β : ℝ → ℂ) (U : Set ℂ), β '' Icc 0 1 ⊆ δ '' Icc u' T → Bornology.IsBounded U →
      (∀ S : Set ℂ, IsPreconnected S → Disjoint S (β '' Icc 0 1) → Disjoint S (Φ '' strip J.modulus) → (S ∩ U).Nonempty → S ⊆ U) →
      (δ u ∉ β '' Icc 0 1 → δ u ∈ U) → False := by
    intro β U hβ Ub hS hin
    have sep : ∀ v ∈ Icc 0 u, δ v ∉ δ '' Icc u' T := by
      rintro v hv ⟨w, hw, ew⟩
      have := δi ⟨hu'.1.trans hw.1, hw.2⟩ ⟨hv.1, hv.2.trans hu.2⟩ ew
      linarith [hw.1, hv.2]
    have d0 : (δ 0).re = 0 := by rw [δr, E.base]
    have c1 : IsPreconnected (L ∪ δ '' Icc 0 u) := by
      have c2 : IsPreconnected (L ∪ {δ 0}) := by
        refine Lc.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 ?_))
        rw [hL, Complex.closure_setOfPred_re_lt]
        exact d0.le
      have m0 : δ 0 ∈ δ '' Icc 0 u := ⟨0, ⟨le_rfl, hu.1⟩, rfl⟩
      have e1 : L ∪ δ '' Icc 0 u = (L ∪ {δ 0}) ∪ δ '' Icc 0 u := by
        rw [union_assoc, union_eq_self_of_subset_left (singleton_subset_iff.2 m0)]
      rw [e1]
      exact c2.union (δ 0) (Or.inr rfl) m0 (isPreconnected_Icc.image _ (δc.mono (Icc_subset_Icc le_rfl hu.2)))
    have sub := hS _ c1 (disjoint_left.2 ?_) (disjoint_left.2 ?_)
      ⟨δ u, Or.inr ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, hin fun h => sep u ⟨hu.1, le_rfl⟩ (hβ h)⟩
    · obtain ⟨M, hM⟩ := Ub.exists_norm_le
      have h1 := hM _ (sub (Or.inl (show ((-(|M| + 1) : ℝ) : ℂ).re < 0 by rw [ofReal_re]; linarith [abs_nonneg M])))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self M]
    · rintro z (hz | ⟨v, hv, rfl⟩) hz'
      · obtain ⟨w, hw, rfl⟩ := hβ hz'
        have h1 := E.nonneg w ⟨hu'.1.trans hw.1, hw.2⟩
        rw [← δr] at h1
        exact absurd hz (not_lt.2 h1)
      · exact sep v hv (hβ hz')
    · rintro z (hz | ⟨v, hv, rfl⟩) hz'
      · obtain ⟨w, hw, rfl⟩ := hz'
        exact lt_asymm (E.maps hw).1 hz
      · exact E.off N v ⟨hv.1, hv.2.trans hu.2⟩ hz'
  have uT : ∀ s ∈ Icc (0 : ℝ) 1, u' + (T - u') * s ∈ Icc u' T := fun s hs =>
    ⟨by nlinarith [mul_nonneg hT.le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 hT.le]⟩
  have big : Icc u' T ⊆ Icc 0 T := Icc_subset_Icc hu'.1 le_rfl
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · set β : ℝ → ℂ := fun s => δ (u' + (T - u') * s) with hβ
    have im : β '' Icc 0 1 ⊆ δ '' Icc u' T := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨_, uT s hs, rfl⟩
    obtain ⟨U, Ub, hS, hin⟩ := arc_pinch E.read (h1.trans h2) (φ := fun s => Φc (s * Complex.I)) (fun s _ => E.lim s) (fun s _ => E.notimg s)
      (β := β) (δc.comp (by fun_prop) fun s hs => big (uT s hs))
      (fun a ha b hb h => by
        have := δi (big (uT a ha)) (big (uT b hb)) h
        exact mul_left_cancel₀ hT.ne' (add_left_cancel this))
      (by simp only [hβ, mul_zero, add_zero]; exact e'.symm)
      (by simp only [hβ, mul_one, add_sub_cancel]; exact et.symm)
      (fun s hs => E.off N _ (big (uT s hs)))
    exact key β U im Ub hS fun h => by
      have := hin y ⟨h1, h2⟩ (by rw [e]; exact h)
      rwa [e] at this
  · have uT' : ∀ s ∈ Icc (0 : ℝ) 1, T - (T - u') * s ∈ Icc u' T := fun s hs =>
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hs.2 hT.le], by nlinarith [mul_nonneg hT.le hs.1]⟩
    set β : ℝ → ℂ := fun s => δ (T - (T - u') * s) with hβ
    have im : β '' Icc 0 1 ⊆ δ '' Icc u' T := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨_, uT' s hs, rfl⟩
    obtain ⟨U, Ub, hS, hin⟩ := arc_pinch E.read (h1.trans h2) (φ := fun s => Φc (s * Complex.I)) (fun s _ => E.lim s) (fun s _ => E.notimg s)
      (β := β) (δc.comp (by fun_prop) fun s hs => big (uT' s hs))
      (fun a ha b hb h => by
        have := δi (big (uT' a ha)) (big (uT' b hb)) h
        exact mul_left_cancel₀ hT.ne' (sub_right_injective this))
      (by simp only [hβ, mul_zero, sub_zero]; exact et.symm)
      (by simp only [hβ, mul_one, sub_sub_cancel]; exact e'.symm)
      (fun s hs => E.off N _ (big (uT' s hs)))
    exact key β U im Ub hS fun h => by
      have := hin y ⟨h1, h2⟩ (by rw [e]; exact h)
      rwa [e] at this

/-- Near the height `y₀` the inner edge is the line `A`, `N` turns higher, at the times `v`. -/
structure Wall (A : Curve) (T : ℝ) (Φc : ℂ → ℂ) (N : ℤ) (σ y₀ e : ℝ) (v : ℝ → ℝ) : Prop where
  pos : 0 < e
  cont : ContinuousOn v (Icc (y₀ - e) (y₀ + e))
  mono : StrictMonoOn (fun y => σ * v y) (Icc (y₀ - e) (y₀ + e))
  mem : ∀ y ∈ Icc (y₀ - e) (y₀ + e), v y ∈ Ioo 0 T ∧ Φc (y * Complex.I) = value (A.run (v y)) + N * τ

/-- The common part of `wall_down` and `wall_up`. -/
theorem wall_of {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (N m : ℤ) {lo hi y₀ : ℝ}
    (hlo : J.driver + m * (2 * π) ≤ lo) (hhi : hi ≤ J.driver + m * (2 * π) + 2 * π) (hy : y₀ ∈ Ioo lo hi)
    (hN : J.driver + N * (2 * π) ∈ Icc (J.driver + m * (2 * π)) (J.driver + m * (2 * π) + 2 * π)) (hNo : J.driver + N * (2 * π) ∉ Ioo lo hi)
    (hre : 0 < (Φc (y₀ * Complex.I)).re)
    (harm : ∀ y ∈ Icc lo hi, (Φc (y * Complex.I)).re = 0 ∨ ∃ v ∈ Icc (0 : ℝ) T, Φc (y * Complex.I) = value (A.run v) + N * τ) :
    ∃ e v, Icc (y₀ - e) (y₀ + e) ⊆ Ioo lo hi ∧ Wall A T Φc N (if J.driver + N * (2 * π) ≤ lo then -1 else 1) y₀ e v := by
  have E := edgeRead hg hc
  have hAs : A.Simple := hg.line.1
  have hT := hg.time
  have fc : ContinuousOn (fun y : ℝ => Φc (y * Complex.I)) univ := by
    refine hc.cont.comp (by fun_prop) fun y _ => ?_
    have : ((y : ℂ) * Complex.I).re = 0 := by simp
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    rw [this]; exact ⟨le_rfl, hg.markJ.2.2.2.1.le⟩
  have fcc : Continuous fun y : ℝ => Φc (y * Complex.I) := continuousOn_univ.1 fc
  have near : ∀ᶠ y in 𝓝 y₀, y ∈ Ioo lo hi ∧ 0 < (Φc (y * Complex.I)).re :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hy) ((Complex.continuous_re.comp fcc).continuousAt.eventually (lt_mem_nhds hre))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 near
  set e : ℝ := r / 2 with he
  have e0 : 0 < e := by positivity
  have inb : ∀ y ∈ Icc (y₀ - e) (y₀ + e), y ∈ Ioo lo hi ∧ 0 < (Φc (y * Complex.I)).re := fun y hy => hr' y (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have on : ∀ y ∈ Icc (y₀ - e) (y₀ + e), ∃ v ∈ Icc (0 : ℝ) T, Φc (y * Complex.I) = value (A.run v) + N * τ := fun y hy =>
    (harm y (Ioo_subset_Icc_self (inb y hy).1)).resolve_left (inb y hy).2.ne'
  have per : ∀ y ∈ Icc lo hi, y ∈ Icc (J.driver + m * (2 * π)) (J.driver + m * (2 * π) + 2 * π) := fun y hy => ⟨hlo.trans hy.1, hy.2.trans hhi⟩
  have binj := (base_inj hg hc).1 m
  have back : ∀ y ∈ Icc (y₀ - e) (y₀ + e), y ∈ Icc lo hi := fun y hy => Ioo_subset_Icc_self (inb y hy).1
  obtain ⟨v, vc, vi, vI, ve⟩ := arc_through hAs (f := fun y : ℝ => pt (Φc (y * Complex.I) - N * τ)) (a := y₀ - e) (b := y₀ + e)
    (OnePoint.continuous_coe.comp (fcc.sub continuous_const)).continuousOn
    (fun y hy y' hy' h => binj (per y (back y hy)) (per y' (back y' hy')) (sub_left_injective (OnePoint.coe_injective h)))
    (fun y hy => by
      obtain ⟨w, hw, h⟩ := on y hy
      exact ⟨w, ⟨hw.1, hw.2.trans hT.2.le⟩, by rw [h, add_sub_cancel_right]; exact E.fin w hw⟩)
  have hv : ∀ y ∈ Icc (y₀ - e) (y₀ + e), v y ∈ Icc 0 T ∧ Φc (y * Complex.I) = value (A.run (v y)) + N * τ := fun y hy => by
    obtain ⟨w, hw, h⟩ := on y hy
    have : v y = w := by
      refine hAs (vI hy) ⟨hw.1, hw.2.trans hT.2.le⟩ ((ve y hy).trans ?_)
      show pt (Φc (y * Complex.I) - N * τ) = _
      rw [h, add_sub_cancel_right]; exact (E.fin w hw).symm
    exact this ▸ ⟨hw, h⟩
  have tip : ∀ y ∈ Icc (y₀ - e) (y₀ + e), v y ≠ T := fun y hy h => by
    have h1 := (hv y hy).2
    rw [h, ← E.tip, ← E.per] at h1
    exact hNo (binj (per y (back y hy)) hN h1 ▸ (inb y hy).1)
  have hm : ∀ y ∈ Icc (y₀ - e) (y₀ + e), v y ∈ Ioo 0 T := fun y hy => by
    refine ⟨lt_of_le_of_ne (hv y hy).1.1 fun h => ?_, lt_of_le_of_ne (hv y hy).1.2 (tip y hy)⟩
    have h1 := (inb y hy).2
    rw [(hv y hy).2, add_int_re, ← h, E.base] at h1
    exact lt_irrefl _ h1
  refine ⟨e, v, fun y hy => (inb y hy).1, e0, vc, fun y hy y' hy' hlt => ?_, fun y hy => ⟨hm y hy, (hv y hy).2⟩⟩
  by_cases hs : J.driver + N * (2 * π) ≤ lo
  · have h1 := E.later_near N (Or.inl ⟨hs.trans_lt (inb y hy).1.1, hlt⟩) (hv y hy).1 ⟨(hm y' hy').1.le, (hm y' hy').2⟩ (hv y hy).2 (hv y' hy').2
    have h2 := lt_of_le_of_ne h1 fun h => hlt.ne' (vi hy' hy h)
    simp only [hs, ite_true]; linarith
  · have hs' : hi ≤ J.driver + N * (2 * π) := by
      by_contra h
      exact hNo ⟨not_le.1 hs, not_le.1 h⟩
    have h1 := E.later_near N (Or.inr ⟨hlt, (inb y' hy').1.2.trans_le hs'⟩) (hv y' hy').1 ⟨(hm y hy).1.le, (hm y hy).2⟩ (hv y' hy').2 (hv y hy).2
    have h2 := lt_of_le_of_ne h1 fun h => hlt.ne (vi hy hy' h)
    simp only [hs, ite_false]; linarith

theorem arms {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (n : ℤ) :
    (∀ y ∈ Icc (J.driver + fullTurn * n) (J.force + fullTurn * n), (Φc (y * Complex.I)).re = 0 ∨
      ∃ v ∈ Icc (0 : ℝ) T, Φc (y * Complex.I) = value (A.run v) + n * τ) ∧
    ∀ y ∈ Icc (J.force + fullTurn * n) (J.driver + fullTurn * (n + 1)), (Φc (y * Complex.I)).re = 0 ∨
      ∃ v ∈ Icc (0 : ℝ) T, Φc (y * Complex.I) = value (A.run v) + (n + 1 : ℤ) * τ := by
  have E := edgeRead hg hc
  have hf : fullTurn = 2 * π := rfl
  have tr : (A.part 0 T).run '' Icc 0 1 = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hg.time.1.le hg.time.2.le
  have old : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) T, (A.part 0 T).run u = A.run v := fun u hu => by
    have : (A.part 0 T).run u ∈ A.run '' Icc 0 T := tr ▸ mem_image_of_mem _ hu
    obtain ⟨v, hv, e⟩ := this
    exact ⟨v, hv, e.symm⟩
  have mv : ∀ y : ℝ, Φc (y * Complex.I) = Φc (((y - fullTurn * n : ℝ) : ℂ) * Complex.I) + n * τ := fun y => by
    rw [← E.per]; congr 3; rw [hf]; ring
  obtain ⟨h1, h2⟩ := IGBlueprint.Root79Stays.arm_sets hg hc
  constructor
  · intro y hy
    rw [mv y]
    rcases h1 (y - fullTurn * n) ⟨by linarith [hy.1], by linarith [hy.2]⟩ with ⟨s, -, e⟩ | ⟨u, hu, e⟩
    · left; rw [e, add_int_re]; simp
    · obtain ⟨v, hv, e'⟩ := old u hu
      exact Or.inr ⟨v, hv, by rw [e, e']⟩
  · intro y hy
    rw [mv y]
    rcases h2 (y - fullTurn * n) ⟨by linarith [hy.1], by linarith [hy.2]⟩ with ⟨s, -, e⟩ | ⟨u, hu, e⟩
    · left; rw [e, add_int_re]; simp
    · obtain ⟨v, hv, e'⟩ := old u hu
      exact Or.inr ⟨v, hv, by rw [e, e']; push_cast; ring⟩

/-- **Above a tip and below the next force mark the edge is the line, run downwards.** -/
theorem wall_down {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (n : ℤ) {y₀ : ℝ}
    (hy : y₀ ∈ Ioo (J.driver + fullTurn * n) (J.force + fullTurn * n)) (hre : 0 < (Φc (y₀ * Complex.I)).re) :
    ∃ e v, Wall A T Φc n (-1) y₀ e v := by
  have hf : fullTurn = 2 * π := rfl
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hs := hg.sepJ
  obtain ⟨e, v, -, h⟩ := wall_of hg hc n n (lo := J.driver + fullTurn * n) (hi := J.force + fullTurn * n) (by rw [hf]; linarith)
    (by rw [hf]; linarith [hs.2, hf]) hy ⟨le_rfl, by linarith⟩ (fun h => by rw [hf] at h; linarith [h.1]) hre (arms hg hc n).1
  rw [ite_eq_left (by rw [hf]; linarith)] at h
  exact ⟨e, v, h⟩

/-- **Below a tip and above the last force mark the edge is the line, run upwards.** -/
theorem wall_up {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (n : ℤ) {y₀ : ℝ}
    (hy : y₀ ∈ Ioo (J.force + fullTurn * n) (J.driver + fullTurn * (n + 1))) (hre : 0 < (Φc (y₀ * Complex.I)).re) :
    ∃ e v, Wall A T Φc (n + 1) 1 y₀ e v := by
  have hf : fullTurn = 2 * π := rfl
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hs := hg.sepJ
  have e1 : J.driver + ((n + 1 : ℤ) : ℝ) * (2 * π) = J.driver + fullTurn * (n + 1) := by push_cast; rw [hf]; ring
  obtain ⟨e, v, -, h⟩ := wall_of hg hc (n + 1) n (lo := J.force + fullTurn * n) (hi := J.driver + fullTurn * (n + 1)) (by rw [hf]; linarith [hs.1])
    (by rw [hf]; linarith) hy ⟨by rw [e1, hf]; linarith, by rw [e1, hf]; linarith⟩ (fun h => by rw [e1] at h; linarith [h.2]) hre (arms hg hc n).2
  rw [ite_eq_right (by rw [e1]; have := hs.2; rw [hf] at this ⊢; linarith)] at h
  exact ⟨e, v, h⟩

end IGBlueprint.Lib.N79_1Dlm
