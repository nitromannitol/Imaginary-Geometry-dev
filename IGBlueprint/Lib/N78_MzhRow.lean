import IGBlueprint.Lib.N78_MzhCht
import IGBlueprint.Lib.N78_MypTop
import IGBlueprint.Lib.N78_MypPic
import IGBlueprint.Lib.N78_MyzSam

/-!
# Node 78.1, `WalkStep`, 3: the rows of the table on the edge

`Fr`: the chart `F` of a component of the complement of `T`, whose boundary off the edge `E` is on the closed set `Y` (the stopped line) or on the wall. `ref_pos`, `ref_neg`: next to the edge, on
each side of the tip, there is a wall off the edge with the integer 0. `run_row`, `wall_row`: from it, the values of the table on the runs (with `FarTie`) and on the walls. `rows`: all rows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzh
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzd

attribute [-instance] IGBlueprint.curveTopology

/-- The chart, its removed set and the edge. -/
structure Fr (F : SphereMap) (T : Set ℂ) (z₀ : ℂ) (E Y : Set Sph) (a : ℂ → ℝ) (E₀ : Finset ℝ) : Prop where
  zm : z₀ ∈ H \ T
  ext : Extended F half (pt '' connectedComponentIn (H \ T) z₀)
  Ec : IsClosed E
  Yc : IsClosed Y
  dis : Disjoint Y E
  sub : ∀ z ∈ H, z ∈ T ↔ pt z ∈ E ∪ Y
  pE : pole ∈ E
  tip : F (realPt 0) ∉ E
  out : ∀ t t' : ℝ, realPt t ∈ E → (0 < t ∧ t ≤ t' ∨ t' ≤ t ∧ t < 0) → realPt t' ∈ E
  la : Lift H (localCoord F) a
  off : ∀ x : ℝ, x ≠ 0 → x ∉ E₀ → F (realPt x) ∉ E → (∀ᶠ t : ℝ in 𝓝 x, (localCoord F t).im = 0) → Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)

/-- A wall interval off the edge with the integer 0. -/
structure Ref (F : SphereMap) (E : Set Sph) (a : ℂ → ℝ) (u v : ℝ) : Prop where
  lt : u < v
  fin : ∀ x ∈ Ioo u v, F (realPt x) ≠ pole
  offE : ∀ x ∈ Ioo u v, realPt (localCoord F x).re ∉ E
  wall : ∀ x ∈ Ioo u v, WallPt (localCoord F) a 0 x

variable {F : SphereMap} {T : Set ℂ} {z₀ : ℂ} {E Y : Set Sph} {a : ℂ → ℝ} {E₀ : Finset ℝ} {q : ℝ} {g : ℂ → ℝ}

namespace Fr
variable (P : Fr F T z₀ E Y a E₀)
include P

theorem maps : MapsTo (localCoord F) H (H \ T) := fun z hz => by
  have := (coord_facts P.ext).2.2 ▸ mem_image_of_mem (localCoord F) hz
  exact connectedComponentIn_subset _ _ this
theorem mapsH : MapsTo (localCoord F) H H := fun _ hz => (P.maps hz).1
theorem chart : IsChart T (localCoord F) a := ⟨z₀, P.zm, (coord_facts P.ext).1, (coord_facts P.ext).2.1, (coord_facts P.ext).2.2, P.la⟩
omit P in
theorem pV : pole ∉ pt '' connectedComponentIn (H \ T) z₀ := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
theorem cont {s t : ℝ} (h : ∀ x ∈ Ioo s t, F (realPt x) ≠ pole) : ContinuousOn (localCoord F) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) := coord_cont P.ext pV h

theorem comp : IsComp (half \ (E ∪ Y)) (pt '' connectedComponentIn (H \ T) z₀) := N78_Myp.comp_img (N78_Myp.off_img P.sub) P.zm

theorem in_cl (x : ℝ) : F (realPt x) ∈ closure half :=
  closure_mono ((N78_Myp.comp_sub P.comp).trans sdiff_subset) (N78_Myp.img_cl P.ext (N9_8.realPt_mem_closure_half x))

/-- Off the edge and off `Y` the boundary is on the wall. -/
theorem real_at {x : ℝ} (h1 : F (realPt x) ∉ E) (h2 : F (realPt x) ∉ Y) : ∃ y : ℝ, F (realPt x) = realPt y := by
  have h3 := N78_Myp.bdry sdiff_subset P.comp P.ext (N9_8.realPt_mem_closure_half x) (N78_Myp.real_off x)
  rcases N78_Myp.cl_cases (P.in_cl x) with h | h | h
  · exact absurd ⟨h, fun h' => h'.elim h1 h2⟩ h3
  · exact absurd (h ▸ P.pE) h1
  · exact h

/-- An interval off the edge and off `Y`. -/
theorem ref {u v : ℝ} (huv : u < v) (h0 : (0 : ℝ) ∉ Ioo u v) (h : ∀ x ∈ Ioo u v, F (realPt x) ∉ E ∧ x ∉ E₀ ∧ F (realPt x) ∉ Y) : Ref F E a u v := by
  have hr : ∀ x ∈ Ioo u v, ∃ y : ℝ, F (realPt x) = realPt y := fun x hx => P.real_at (h x hx).1 (h x hx).2.2
  have hv : ∀ x ∈ Ioo u v, F (realPt x) = realPt (localCoord F x).re ∧ (localCoord F x).im = 0 := fun x hx => by
    obtain ⟨y, e⟩ := hr x hx
    have e1 : localCoord F x = (y : ℂ) := by show value (F (realPt x)) = _; rw [e]; rfl
    rw [e1, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨e, rfl⟩
  have hf : ∀ x ∈ Ioo u v, F (realPt x) ≠ pole := fun x hx e => (h x hx).1 (e ▸ P.pE)
  obtain ⟨n, hn⟩ := wall_facts (coord_facts P.ext).1 P.mapsH (coord_facts P.ext).2.1 P.la huv (P.cont hf) fun x hx => (hv x hx).2
  have h1 : n = 0 := by
    have hx : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have h2 := P.off _ (fun e => h0 (e ▸ hx)) (h _ hx).2.1 (h _ hx).1 (by filter_upwards [isOpen_Ioo.mem_nhds hx] with x hx' using (hv x hx').2)
    have := real_ne ((u + v) / 2)
    have h3 := tendsto_nhds_unique (hn _ hx).arg h2
    have h4 : (n : ℝ) = 0 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    exact_mod_cast h4
  exact ⟨huv, hf, fun x hx => (hv x hx).1 ▸ (h x hx).1, fun x hx => h1 ▸ hn x hx⟩

theorem near {x : ℝ} (hx : F (realPt x) ∈ E) : ∀ᶠ y in 𝓝 x, y ∉ {x | F (realPt x) ∈ E} → F (realPt y) ∉ Y := by
  have h1 : F (realPt x) ∉ Y := fun h => disjoint_left.1 P.dis h hx
  exact ((bd_cont P.ext).continuousAt.eventually (P.Yc.isOpen_compl.mem_nhds h1)).mono fun _ h _ => h

theorem Kc : IsClosed {x : ℝ | F (realPt x) ∈ E} := P.Ec.preimage (bd_cont P.ext)

theorem ref_pos {t : ℝ} (ht : F (realPt t) ∈ E) (h : 0 < t) : ∃ u v, Ref F E a u v ∧ v < t := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := beside P.Kc P.tip (fun q hq => P.near hq) E₀ ht h
  exact ⟨u, v, P.ref h2 (fun h => absurd h.1 (not_lt.2 h1)) h4, h3⟩

theorem ref_neg {t : ℝ} (ht : F (realPt t) ∈ E) (h : t < 0) : ∃ u v, Ref F E a u v ∧ t < u := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := beside_neg P.Kc P.tip (fun q hq => P.near hq) E₀ ht h
  exact ⟨u, v, P.ref h2 (fun h => absurd h.2 (not_lt.2 h3)) h4, h1⟩

/-- **The rows of a line.** -/
theorem run_row {c : Curve} {θ : ℝ} {O : ℝ → Prop} (hc : FarTie q T g c θ O) (hO : ∀ y : ℝ, realPt y ∉ E → O y) {t : ℝ} (h0 : t ≠ 0) (ht : F (realPt t) ∈ E) :
    (FwdT (localCoord F) c t → Reach q g F a t (-lam q - θ * chi q + turnF q t)) ∧ (BwdT (localCoord F) c t → Reach q g F a t (lam q - θ * chi q + turnB q t)) := by
  have key : ∀ {u v s s' : ℝ} {τ : ℝ → ℝ}, Ref F E a u v → s < s' → Along (localCoord F) c τ s s' → _ := fun {u v s s' τ} R hs hτ =>
    hc _ a P.chart u v s s' R.lt hs (P.cont R.fin) (P.cont (along_fin P.ext hτ)) 0 (fun x hx => ⟨(R.wall x hx).im, (R.wall x hx).arg⟩) (fun x hx => hO _ (R.offE x hx)) τ hτ
  have res : ∀ {s s' r r' : ℝ} {τ : ℝ → ℝ}, Along (localCoord F) c τ s s' → s ≤ r → r' ≤ s' → Along (localCoord F) c τ r r' := fun {s s' r r' τ} h h1 h2 =>
    ⟨h.1.mono (Ioo_subset_Ioo h1 h2), fun x hx => h.2 x (Ioo_subset_Ioo h1 h2 hx)⟩
  rcases lt_or_gt_of_ne h0 with hn | hp
  · obtain ⟨u, v, R, htu⟩ := P.ref_neg ht hn
    constructor
    · rintro ⟨s, s', hx, τ, h1, h2⟩
      have hx' : t ∈ Ioo s (min s' u) := ⟨hx.1, lt_min hx.2 htu⟩
      have h3 := ((key R (hx'.1.trans hx'.2) (res h1 le_rfl (min_le_left _ _))).1 (h2.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)))).2 (min_le_right _ _) t hx'
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      rw [turnF, ite_eq_left hn]; push_cast; ring
    · rintro ⟨s, s', hx, τ, h1, h2⟩
      have hx' : t ∈ Ioo s (min s' u) := ⟨hx.1, lt_min hx.2 htu⟩
      have h3 := ((key R (hx'.1.trans hx'.2) (res h1 le_rfl (min_le_left _ _))).2 (h2.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)))).2 (min_le_right _ _) t hx'
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      rw [turnB, ite_eq_right (not_lt.2 hn.le)]; push_cast; ring
  · obtain ⟨u, v, R, hvt⟩ := P.ref_pos ht hp
    constructor
    · rintro ⟨s, s', hx, τ, h1, h2⟩
      have hx' : t ∈ Ioo (max s v) s' := ⟨max_lt hx.1 hvt, hx.2⟩
      have h3 := ((key R (hx'.1.trans hx'.2) (res h1 (le_max_left _ _) le_rfl)).1 (h2.mono (Ioo_subset_Ioo (le_max_left _ _) le_rfl))).1 (le_max_right _ _) t hx'
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      rw [turnF, ite_eq_right (not_lt.2 hp.le)]; push_cast; ring
    · rintro ⟨s, s', hx, τ, h1, h2⟩
      have hx' : t ∈ Ioo (max s v) s' := ⟨max_lt hx.1 hvt, hx.2⟩
      have h3 := ((key R (hx'.1.trans hx'.2) (res h1 (le_max_left _ _) le_rfl)).2 (h2.mono (Ioo_subset_Ioo (le_max_left _ _) le_rfl))).1 (le_max_right _ _) t hx'
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      rw [turnB, ite_eq_left hp]; push_cast; ring

/-- The value at a wall point with the integer `n`. -/
theorem wall_val {w : Word} (hT : IsClosed T) (hw : WallValues q w T g) (hfree : ∀ y : ℝ, y ≠ 0 → (∀ᶠ z in 𝓝[H] (y : ℂ), z ∉ T) → (y : ℂ) ∉ T)
    (hmk : ∀ y : ℝ, y ≠ 0 → y ∉ w.marks) {n : ℤ} {t : ℝ} (h : WallPt (localCoord F) a n t) (h0 : (localCoord F t).re ≠ 0) :
    Reach q g F a t (w.heights q (localCoord F t).re - 2 * π * chi q * n) := by
  have h1 : (((localCoord F t).re : ℝ) : ℂ) ∉ T := hfree _ h0 (h.cov.mono fun z ⟨u, hu, e⟩ => e ▸ (P.maps hu).2)
  have h2 := hw _ (by rwa [hT.closure_eq])
  have h3 := (N37_3.mean_spec q w).2.2 _ (hmk _ h0)
  have h4 := ((h2.add h3).comp h.lim).sub (h.arg.const_mul (chi q))
  rw [zero_add, show chi q * (2 * π * (n : ℝ)) = 2 * π * chi q * n by ring] at h4
  refine h4.congr fun z => ?_
  simp only [Function.comp_apply, sub_add_cancel]

/-- **The rows of the walls.** -/
theorem wall_row {w : Word} (hT : IsClosed T) (hw : WallValues q w T g) (hfree : ∀ y : ℝ, y ≠ 0 → (∀ᶠ z in 𝓝[H] (y : ℂ), z ∉ T) → (y : ℂ) ∉ T)
    (hmk : ∀ y : ℝ, y ≠ 0 → y ∉ w.marks) {t : ℝ} (h0 : t ≠ 0) (ht : F (realPt t) ∈ E) (hW : WallAt (localCoord F) t) :
    (0 < (localCoord F t).re → Reach q g F a t (w.heights q (localCoord F t).re + turnF q t)) ∧
    ((localCoord F t).re < 0 → Reach q g F a t (w.heights q (localCoord F t).re + turnB q t)) := by
  by_cases hr : (localCoord F t).re = 0
  · exact ⟨fun h => absurd hr h.ne', fun h => absurd hr h.ne⟩
  have hfin : F (realPt t) ≠ pole := fun e => hr (by show (value (F (realPt t))).re = 0; rw [e]; rfl)
  have h1 : ∀ᶠ x : ℝ in 𝓝 t, (localCoord F x).im = 0 ∧ F (realPt x) ≠ pole :=
    hW.and ((bd_cont P.ext).continuousAt.eventually_ne hfin)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ x ∈ Ioo (t - ε) (t + ε), (localCoord F x).im = 0 ∧ F (realPt x) ≠ pole := fun x hx => h2 (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨n, hn⟩ := wall_facts (coord_facts P.ext).1 P.mapsH (coord_facts P.ext).2.1 P.la (show t - ε < t + ε by linarith) (P.cont fun x hx => (h3 x hx).2) fun x hx => (h3 x hx).1
  have hnt := hn t ⟨by linarith, by linarith⟩
  have hval := P.wall_val hT hw hfree hmk hnt hr
  have e1 : F (realPt t) = realPt (localCoord F t).re := by
    have e2 : pt (localCoord F t) = F (pt t) := coord_eq hfin
    rw [show F (realPt t) = F (pt t) from rfl, ← e2]
    exact congrArg pt (Complex.ext (by simp) (by simp [hnt.im]))
  rw [e1] at ht
  have up : 0 < (localCoord F t).re → ∀ y : ℝ, realPt y ∉ E → y < (localCoord F t).re := fun h y hy => by
    by_contra! h'; exact hy (P.out _ y ht (.inl ⟨h, h'⟩))
  have dn : (localCoord F t).re < 0 → ∀ y : ℝ, realPt y ∉ E → (localCoord F t).re < y := fun h y hy => by
    by_contra! h'; exact hy (P.out _ y ht (.inr ⟨h', h⟩))
  have tw := @two_walls _ a (coord_facts P.ext).1 P.mapsH (coord_facts P.ext).2.1 P.la
  rw [← e1] at ht
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · obtain ⟨u, v, R, htu⟩ := P.ref_neg ht hneg
    obtain ⟨x, hx⟩ := exists_between R.lt
    have h4 := tw (htu.trans hx.1) hnt (R.wall x hx)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h5 := h4.2 (up h _ (R.offE x hx))
      have : (n : ℝ) = -1 := by have : n = -1 := by omega
                                rw [this]; simp
      rw [this] at hval
      rwa [turnF, ite_eq_left hneg, show (2 * π * chi q) = -(2 * π * chi q * -1) by ring, ← sub_eq_add_neg]
    · have h5 := h4.1 (dn h _ (R.offE x hx))
      rw [← h5] at hval
      rw [turnB, ite_eq_right (not_lt.2 hneg.le)]; simpa using hval
  · obtain ⟨u, v, R, hvt⟩ := P.ref_pos ht hpos
    obtain ⟨x, hx⟩ := exists_between R.lt
    have h4 := tw (hx.2.trans hvt) (R.wall x hx) hnt
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h5 := h4.1 (up h _ (R.offE x hx))
      rw [h5] at hval
      rw [turnF, ite_eq_right (not_lt.2 hpos.le)]; simpa using hval
    · have h5 := h4.2 (dn h _ (R.offE x hx))
      rw [h5] at hval
      rw [turnB, ite_eq_left hpos, ← sub_eq_add_neg]; simpa using hval

/-- **All rows of the table.** -/
theorem rows {p : PairParameters} {j σ : Bool} {zm zh : ℂ} {k : Three} {t : ℝ} {O : ℝ → Prop} (hI : ∀ y : ℝ, realPt y ∉ E → O y) (h0 : t ≠ 0) (ht : F (realPt t) ∈ E)
    (hL : FarTie p.q T g (Ray.limitPath hWin zm k.1) 0 O) (hC : FarTie p.q T g k.2.1 0 O)
    (hH : FarTie p.q T g (Ray.limitPath hWin zh k.2.2) (turn p j σ) O) (hT : IsClosed T) (hw : WallValues p.q (movingWord p j) T g)
    (hfree : ∀ y : ℝ, y ≠ 0 → (∀ᶠ z in 𝓝[H] (y : ℂ), z ∉ T) → (y : ℂ) ∉ T) (hmk : ∀ y : ℝ, y ≠ 0 → y ∉ (movingWord p j).marks) {b : ℝ}
    (hb : EdgeTabC p j σ zm zh k (localCoord F) t b) : Reach p.q g F a t b := by
  have r1 := P.run_row hL hI h0 ht
  have r2 := P.run_row hC hI h0 ht
  have r3 := P.run_row hH hI h0 ht
  simp only [zero_mul, sub_zero] at r1 r2
  rcases hb with ⟨h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, h', rfl⟩
  exacts [r1.1 h, r2.1 h, r1.2 h, r2.2 h, r3.1 h, r3.2 h, (P.wall_row hT hw hfree hmk h0 ht h).1 h', (P.wall_row hT hw hfree hmk h0 ht h).2 h']

end Fr

end IGBlueprint.Lib.N78_Mzh
