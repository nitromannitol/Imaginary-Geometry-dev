import IGBlueprint.Lib.N12_2FinArc

/-!
# Node 12.2: the record as a middle part of the path

* `Mid c g D s t`: the cuts `g` of the chord `c` are at the times `s < t`, and the ends are beyond `D`.
* `mid_of`: from the last visits at both ends. `mid_middle`, `mid_walk`: for tested middles and walks.
* `closeStep`: the step `CloseStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_5Fin (Par par_rev par_map share Share)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The cuts of a chord on its clock. -/
structure Mid (c : Curve) (g : PairOfCuts) (D : ℝ) (s t : ℝ) : Prop where
  pos : 0 < s
  lt : s < t
  one : t < 1
  low : c.run '' Icc 0 s ⊆ End.bottom.near D
  high : c.run '' Icc t 1 ⊆ End.top.near D
  hs : c.run s ∈ g .bottom
  ht : c.run t ∈ g .top
  ls : ∀ u ∈ I, s < u → c.run u ∉ g .bottom
  lt' : ∀ u ∈ I, u < t → c.run u ∉ g .top
  bot : c.ends g .bottom = c.part 0 s
  top : c.ends g .top = (c.part t 1).rev
  mid : c.betweenCuts g = c.part s t

theorem mid_of {c : Curve} (hc : c.Simple) {g : PairOfCuts} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ e, ∃ τ, 0 < τ ∧ τ < 1 ∧ Lst (e.outward c) (g e) τ ∧ (e.outward c).run '' Icc 0 τ ⊆ e.near D) :
    ∃ s t, Mid c g D s t := by
  obtain ⟨s, s0, s1, hs, hsn⟩ := h .bottom
  obtain ⟨τ, t0, t1, ht, htn⟩ := h .top
  have hs : Lst c (g .bottom) s := hs
  have hsn : c.run '' Icc 0 s ⊆ End.bottom.near D := hsn
  have ht : Lst c.rev (g .top) τ := ht
  have htn : c.rev.run '' Icc 0 τ ⊆ End.top.near D := htn
  obtain ⟨φ, hφ⟩ := par_rev hc
  obtain ⟨q, hq, hqe⟩ := hφ.surj τ ht.mem
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun h => t0.ne' (by rw [← hqe, ← h, hφ.zero])
  have q1 : q < 1 := lt_of_le_of_ne hq.2 fun h => t1.ne (by rw [← hqe, h, hφ.one])
  have rt : c.rev.run τ = c.run (1 - q) := by rw [← hqe]; exact hφ.run q hq
  have hhigh : c.run '' Icc (1 - q) 1 ⊆ End.top.near D := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : 1 - v ∈ I := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h2 := hφ.run _ h1
    simp only [sub_sub_cancel] at h2
    rw [← h2]
    exact htn (mem_image_of_mem _ ⟨(hφ.mem _ h1).1, by
      rw [← hqe]; exact hφ.mono.monotoneOn h1 hq (by linarith [hv.1])⟩)
  have hst : s < 1 - q := by
    by_contra hn
    have h1 : c.run (1 - q) ∈ End.bottom.near D := hsn (mem_image_of_mem _ ⟨by linarith, not_lt.1 hn⟩)
    have h2 : c.run (1 - q) ∈ End.top.near D := hhigh (mem_image_of_mem _ ⟨le_rfl, by linarith⟩)
    exact disjoint_left.1 (near_disj (by linarith)) h1 h2
  have e1 : c.ends g .bottom = c.part 0 s := cut_eq (e := .bottom) hc hs s0 s1
  have e2 : c.ends g .top = (c.part (1 - q) 1).rev := by
    have h1 : c.ends g .top = c.rev.part 0 τ := cut_eq (e := .top) hc ht t0 t1
    have h2 := (rev_parts' hc hφ (s := 1 - q) (by linarith) (by linarith)).1
    rw [sub_sub_cancel, hqe] at h2
    rw [h1, h2]
  refine ⟨s, 1 - q, s0, hst, by linarith, hsn, hhigh, hs.hit, by rw [← rt]; exact ht.hit, hs.last, fun u hu hut hug => ?_, e1, e2, ?_⟩
  · have h1 : 1 - u ∈ I := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 := hφ.run _ h1
    simp only [sub_sub_cancel] at h2
    refine ht.last (φ (1 - u)) (hφ.mem _ h1) ?_ (by rw [h2]; exact hug)
    rw [← hqe]; exact hφ.mono hq h1 (by linarith)
  · show c.part (c.firstTime {(c.ends g .bottom).finish}) (c.firstTime {(c.ends g .top).finish}) = _
    rw [e1, e2, N1_1J.part_finish, N31_6.finish_rev, N1_1J.part_start, N15_1.firstTime_run hc ⟨s0.le, s1.le⟩,
      N15_1.firstTime_run hc ⟨by linarith, by linarith⟩]

variable {k : ℝ} {p : Profile}

/-- The cuts of a tested middle. -/
theorem mid_middle (S : Sys k p) {C : Copy S.A} {D : ℝ} (hD : S.L ≤ D) {out extra : Bool} {x : Curve}
    (hx : x ∈ C.mTest S.L D out extra) : ∃ s t, Mid x (C.mCut S.L D out) (D - S.L) s t := by
  refine mid_of hx.1.2.1 (by linarith) fun e => ?_
  obtain ⟨τ, h1, h2, h3, h4, -⟩ := fits_cut ((S.av e).1 (if out then C.j e else C.i e)) (fun _ => rfl) hx.1.1 hx.1.2.1 (hx.2 e)
  refine ⟨τ, h1, h2, h3, h4.trans (near_anti ?_)⟩
  have : 0 ≤ ((if out then C.y e else C.x e : ℕ) : ℝ) * S.L := mul_nonneg (Nat.cast_nonneg _) (by linarith [S.hL])
  show D - S.L ≤ D + _ - S.L
  split_ifs at this ⊢ <;> linarith

theorem shield_ge (S : Sys k p) (C : Copy S.A) (D : ℝ) (e : End) : D ≤ C.shieldHeight S.L D e := by
  refine le_trans ?_ (le_max_left _ _)
  have : 0 ≤ ((C.x e : ℕ) : ℝ) * S.L := mul_nonneg (Nat.cast_nonneg _) (by linarith [S.hL])
  show D ≤ D + (C.x e : ℕ) * S.L
  linarith

/-- The cuts of tested walks. -/
theorem mid_walk (S : Sys k p) {C : Copy S.A} {D : ℝ} (hD : 40 * S.L ≤ D) {w : Walks} (hw : w ∈ C.wTest p S.L D) (s : Side)
    (first : Bool) : ∃ a b, Mid (walkArc w s first) (C.wCut p S.L D s first) (D - 40 * S.L) a b := by
  refine mid_of (hw.1.2 s first).1 (by linarith) fun e => ?_
  obtain ⟨τ, h1, h2, h3, h4⟩ := arc_cut (S.av e) (by linarith [S.hL]) hw.1 (hw.2 e) s first
  exact ⟨τ, h1, h2, h3, h4.trans (near_anti (by linarith [shield_ge S C D e]))⟩

/-! ### The records are close to the paths -/

theorem near_small {ε : ℝ} (hε : 0 < ε) : ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∀ e : End, ∀ z ∈ e.near D₁, sdist (tip e) z ≤ ε := by
  have hO : IsOpen (sBall (pt 0) ε) := by
    have : sBall (pt 0) ε = (N6_3.outside (pt 0) ε)ᶜ := (compl_compl _).symm
    rw [this]; exact (N6_3.isClosed_outside _ _).isOpen_compl
  have h1 := hO.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 0 (by
    show sdist (pt 0) (pt 0) < ε
    rw [CurveBorel.sdist_self]; exact hε)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, Real.exp (-D) < δ := ⟨-Real.log (δ / 2), by
    rw [neg_neg, Real.exp_log (by positivity)]; linarith⟩
  have key : ∀ z, low (-(max D 0)) z → sdist (pt 0) z ≤ ε := fun z hz => by
    have h3 : z ∈ {z | low (-(max D 0)) z} := hz
    rw [N14_1.low_eq_disk] at h3
    obtain ⟨w, hw, rfl⟩ := h3
    refine le_of_lt (h2 (Metric.ball_subset_ball ?_ hw))
    exact (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))).trans hD.le
  refine ⟨max D 0, le_max_right _ _, fun e z hz => ?_⟩
  cases e
  · exact key z hz
  · have h3 := key (exchange z) hz
    rw [← N6_3.exchange_pole, N6_3.sdist_exchange_pole] at h3
    exact h3

theorem mid_close {c : Curve} {g : PairOfCuts} {D s t ε : ℝ} (h : Mid c g D s t)
    (hD : ∀ e : End, ∀ z ∈ e.near D, sdist (tip e) z ≤ ε / 2) : dist (c.betweenCuts g) c ≤ ε := by
  have h2 : ∀ (e : End) (x y : Sph), x ∈ e.near D → y ∈ e.near D → sdist x y ≤ ε := fun e x y hx hy => by
    have h3 := CurveBorel.sdist_triangle x (tip e) y
    have h4 := hD e x hx
    rw [CurveBorel.sdist_comm] at h4
    linarith [hD e y hy]
  rw [h.mid]
  exact part_close h.pos.le h.lt h.one.le
    (fun u hu => h2 .bottom _ _ (h.low (mem_image_of_mem _ ⟨h.pos.le, le_rfl⟩)) (h.low (mem_image_of_mem _ hu)))
    fun u hu => h2 .top _ _ (h.high (mem_image_of_mem _ ⟨le_rfl, h.one.le⟩)) (h.high (mem_image_of_mem _ hu))

theorem allWalks_arc (w : Walks) : allWalks (walkArc w) = w := by
  obtain ⟨⟨a, b⟩, c, d⟩ := w
  show ((a, b.rev.rev), (c, d.rev.rev)) = _
  rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve]

/-- **The records are close to the whole paths.** -/
theorem closeStep (S : Sys k p) : CloseStep S := by
  intro ε hε
  obtain ⟨D₁, hD₁, h1⟩ := near_small (half_pos hε)
  have hL := S.hL
  refine ⟨D₁ + 40 * S.L, fun D hD C hC u hu => ?_⟩
  have h2 : ∀ {r : ℝ}, D₁ ≤ r → ∀ e : End, ∀ z ∈ e.near r, sdist (tip e) z ≤ ε / 2 := fun hr e z hz => h1 e z (near_anti hr hz)
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨s, t, hm⟩ := mid_middle S (by linarith) u1
  obtain ⟨s', t', hm'⟩ := mid_middle S (by linarith) u3
  have a1 := mid_close hm (h2 (by linarith))
  have a2 := mid_close hm' (h2 (by linarith))
  have a3 : ∀ σ i, dist ((walkArc u.draws σ i).betweenCuts (C.wCut p S.L D σ i)) (walkArc u.draws σ i) ≤ ε := fun σ i => by
    obtain ⟨a, b, hm⟩ := mid_walk S (by linarith) u2 σ i
    exact mid_close hm (h2 (by linarith))
  have a4 : dist (u.draws.record (C.wCut p S.L D)) u.draws ≤ ε := by
    conv_lhs => rw [← allWalks_arc u.draws]
    have r1 := fun σ => (N17_2Rev.dist_rev_le _ _).trans (a3 σ false)
    rw [allWalks_arc u.draws]
    have e1 := allWalks_arc u.draws
    calc dist (u.draws.record (C.wCut p S.L D)) u.draws = dist (u.draws.record (C.wCut p S.L D)) (allWalks (walkArc u.draws)) := by rw [e1]
      _ ≤ ε := max_le (max_le (a3 .left true) (r1 .left)) (max_le (a3 .right true) (r1 .right))
  exact max_le a1 (max_le a4 a2)

end IGBlueprint.Lib.N12_2Fin
