import IGBlueprint.Lib.N76_5Facts
import IGBlueprint.Lib.SphereTopology

/-! Fact `ExhaustingLoops` of 76.5 for one welding: if bead shore intervals overlap at times
arbitrarily close to the end, then the loops of these beads exhaust the sphere minus the tip.
No probability here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

local instance : LocallyConnectedSpace Sph := IGBlueprint.Lib.SphereTopology.locallyConnectedSpace_sph

/-! ### Winding around a point separates it from the pole -/

/-- A lift of `g - w` through the exponential on `[0,1]` whose increment is `d`. -/
def Winds (g : ℝ → ℂ) (w d : ℂ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = g t - w) ∧ L 1 - L 0 = d

theorem winds_unique {g : ℝ → ℂ} {w d d' : ℂ} (h : Winds g w d) (h' : Winds g w d') : d = d' := by
  obtain ⟨L, hL, he, rfl⟩ := h
  obtain ⟨L', hL', he', rfl⟩ := h'
  have key : ∀ t ∈ Icc (0:ℝ) 1, ∃ n : ℤ, L t - L' t = n * (2 * π * Complex.I) := by
    intro t ht
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, he t ht, he' t ht, div_self]
    rw [← he t ht]
    exact Complex.exp_ne_zero _
  set k : ℝ → ℝ := fun t => (L t - L' t).im / (2 * π) with hk
  have hkc : ContinuousOn k (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn (hL.sub hL')).div_const _
  have hkn : ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℤ, L t - L' t = n * (2 * π * Complex.I) → k t = n := by
    intro t _ n hn
    simp only [hk, hn]
    simp
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨n, hn⟩ := key 0 h0
  obtain ⟨m, hm⟩ := key 1 h1
  have hnm : n = m := by
    by_contra hne
    have hhalf : (min (n:ℝ) m + 1/2) ∈ uIcc (k 0) (k 1) := by
      rw [hkn 0 h0 n hn, hkn 1 h1 m hm, mem_uIcc]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast hlt
        rw [min_eq_left (by linarith)]
        exact Or.inl ⟨by linarith, by linarith⟩
      · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast hlt
        rw [min_eq_right (by linarith)]
        exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, htk⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := k)
      (by rwa [uIcc_of_le zero_le_one]) hhalf
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨j, hj⟩ := key t ht
    rw [hkn t ht j hj] at htk
    have h2 : (2:ℤ) * j = 2 * min n m + 1 := by
      have : (2:ℝ) * j = 2 * min (n:ℝ) m + 1 := by rw [htk]; ring
      exact_mod_cast this
    omega
  have e : L 0 - L' 0 = L 1 - L' 1 := by rw [hn, hm, hnm]
  linear_combination -e

theorem winds_near {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1) {w w' d : ℂ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ‖w' - w‖ < ‖g t - w‖) (h : Winds g w d) : Winds g w' d := by
  obtain ⟨L, hL, he, rfl⟩ := h
  have hne : ∀ t ∈ Icc (0:ℝ) 1, g t - w ≠ 0 := by
    intro t ht h0
    have := hw t ht
    rw [h0, norm_zero] at this
    exact (norm_nonneg (w' - w)).not_gt this
  have hslit : ∀ t ∈ Icc (0:ℝ) 1, (g t - w') / (g t - w) ∈ Complex.slitPlane := by
    intro t ht
    have e : (g t - w') / (g t - w) = 1 + (w - w') / (g t - w) := by
      have := hne t ht
      field_simp
      ring
    rw [e]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne t ht)), norm_sub_rev]
    exact hw t ht
  refine ⟨fun t => L t + Complex.log ((g t - w') / (g t - w)), ?_, ?_, ?_⟩
  · exact hL.add (((hg.sub continuousOn_const).div (hg.sub continuousOn_const) hne).clog hslit)
  · intro t ht
    rw [Complex.exp_add, he t ht, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht))]
    have := hne t ht
    field_simp
  · simp only [h01]; ring

theorem winds_far {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1) {w : ℂ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ < ‖w‖) : Winds g w 0 := by
  have hw0 : w ≠ 0 := by
    intro h
    have := hw 0 ⟨le_rfl, zero_le_one⟩
    rw [h, norm_zero] at this
    exact (norm_nonneg (g 0)).not_gt this
  have hslit : ∀ t ∈ Icc (0:ℝ) 1, 1 - g t / w ∈ Complex.slitPlane := by
    intro t ht
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hw0)]
    exact hw t ht
  refine ⟨fun t => Complex.log (-w) + Complex.log (1 - g t / w), ?_, ?_, ?_⟩
  · exact continuousOn_const.add ((continuousOn_const.sub (hg.div_const _)).clog hslit)
  · intro t ht
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hw0),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht))]
    field_simp
    ring
  · simp only [h01]; ring

theorem pole_notMem_of_winds {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    {d : ℂ} (hd : d ≠ 0) (h : Winds g 0 d) :
    (pole : Sph) ∉ connectedComponentIn (pt '' (g '' Icc 0 1))ᶜ (pt 0) := by
  set K : Set ℂ := g '' Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hg
  have hKne : K.Nonempty := (nonempty_Icc.2 zero_le_one).image _
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  have hpt : ∀ w, (pt w : Sph) ∈ pt '' K ↔ w ∈ K := fun w =>
    ⟨fun ⟨v, hv, e⟩ => by cases OnePoint.coe_injective e; exact hv, fun hw => ⟨w, hw, rfl⟩⟩
  have hdist : ∀ w ∉ K, 0 < Metric.infDist w K ∧
      ∀ t ∈ Icc (0:ℝ) 1, Metric.infDist w K ≤ ‖g t - w‖ := by
    intro w hw
    refine ⟨(hKc.isClosed.notMem_iff_infDist_pos hKne).1 hw, fun t ht => ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem g ht)
  set V0 : Set ℂ := {w | w ∉ K ∧ Winds g w 0} with hV0
  set W0 : Set ℂ := {w | w ∉ K ∧ ¬ Winds g w 0} with hW0
  have hV0o : IsOpen V0 := by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    obtain ⟨hpos, hle⟩ := hdist w hw.1
    refine ⟨Metric.infDist w K / 2, half_pos hpos, fun w' hw' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    refine ⟨fun hK' => ?_, winds_near hg h01 (fun t ht => ?_) hw.2⟩
    · have := Metric.infDist_le_dist_of_mem (x := w) hK'
      rw [dist_comm, dist_eq_norm] at this
      linarith
    · linarith [hle t ht]
  have hW0o : IsOpen W0 := by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    obtain ⟨hpos, hle⟩ := hdist w hw.1
    refine ⟨Metric.infDist w K / 2, half_pos hpos, fun w' hw' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    have hK' : w' ∉ K := by
      intro hK'
      have := Metric.infDist_le_dist_of_mem (x := w) hK'
      rw [dist_comm, dist_eq_norm] at this
      linarith
    refine ⟨hK', fun hwind => hw.2 (winds_near hg h01 (fun t ht => ?_) hwind)⟩
    have h1 := hle t ht
    have h2 : ‖g t - w‖ ≤ ‖g t - w'‖ + ‖w' - w‖ := by
      have := norm_add_le (g t - w') (w' - w)
      simpa using this
    rw [norm_sub_rev w w']
    linarith
  set V : Set Sph := pt '' V0 ∪ {p | p = pole ∨ ∃ w, p = pt w ∧ M < ‖w‖} with hV
  set W : Set Sph := pt '' W0 with hW
  have hpo : IsOpenMap (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap
  have hfarV : ∀ w, M < ‖w‖ → w ∈ V0 := by
    intro w hw
    refine ⟨fun h => (hM w h).not_gt hw, winds_far hg h01 fun t ht => ?_⟩
    exact (hM _ (mem_image_of_mem g ht)).trans_lt hw
  have hVo : IsOpen V := by
    have e : V = pt '' V0 ∪ (pt '' Metric.closedBall 0 M)ᶜ := by
      rw [hV]
      congr 1
      ext p
      induction p using OnePoint.rec with
      | infty =>
        refine iff_of_true (Or.inl rfl) ?_
        rintro ⟨w, _, hw⟩
        exact OnePoint.coe_ne_infty w hw
      | coe v =>
        constructor
        · rintro (h | ⟨w, hw, hMw⟩)
          · exact absurd h (OnePoint.coe_ne_infty v)
          · cases OnePoint.coe_injective hw
            rintro ⟨u, hu, e⟩
            cases OnePoint.coe_injective e
            rw [Metric.mem_closedBall, dist_zero_right] at hu
            exact hu.not_gt hMw
        · intro h
          refine Or.inr ⟨v, rfl, ?_⟩
          by_contra hv
          exact h ⟨v, by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 hv, rfl⟩
    rw [e]
    refine (hpo _ hV0o).union (IsCompact.isClosed ?_).isOpen_compl
    exact (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hWo : IsOpen W := hpo _ hW0o
  have hdisj : Disjoint V W := by
    rw [disjoint_left]
    rintro p hp ⟨w, hw, rfl⟩
    rcases hp with ⟨v, hv, e⟩ | h | ⟨v, e, hv⟩
    · cases OnePoint.coe_injective e
      exact hw.2 hv.2
    · exact OnePoint.coe_ne_infty w h
    · cases OnePoint.coe_injective e
      exact hw.2 (hfarV _ hv).2
  have hsub : connectedComponentIn (pt '' K)ᶜ (pt 0) ⊆ V ∪ W := by
    refine (connectedComponentIn_subset _ _).trans fun p hp => ?_
    induction p using OnePoint.rec with
    | infty => exact Or.inl (Or.inr (Or.inl rfl))
    | coe w =>
      have hw : w ∉ K := fun h => hp ((hpt w).2 h)
      by_cases hwind : Winds g w 0
      · exact Or.inl (Or.inl ⟨w, ⟨hw, hwind⟩, rfl⟩)
      · exact Or.inr ⟨w, ⟨hw, hwind⟩, rfl⟩
  have h0K : (0:ℂ) ∉ K := by
    rintro ⟨t, ht, e⟩
    obtain ⟨L, _, he, _⟩ := h
    have := he t ht
    rw [e, sub_zero] at this
    exact Complex.exp_ne_zero _ this
  have h0W : (pt 0 : Sph) ∈ W :=
    ⟨0, ⟨h0K, fun hw => hd (winds_unique h hw)⟩, rfl⟩
  have h0C : (pt 0 : Sph) ∈ connectedComponentIn (pt '' K)ᶜ (pt 0) :=
    mem_connectedComponentIn fun h => h0K ((hpt 0).1 h)
  rcases isPreconnected_connectedComponentIn.subset_or_subset hVo hWo hdisj hsub with h1 | h1
  · exact absurd h0W (disjoint_left.1 hdisj (h1 h0C))
  · intro hp
    obtain ⟨w, _, e⟩ := h1 hp
    exact OnePoint.coe_ne_infty w e

/-! ### What the geometry of one bead gives -/

/-- The point of the boundary of the strip with shore coordinate `y`. -/
def edge (s : Side) (y : ℝ) : ℂ := if s = .left then -(y:ℂ) + π * Complex.I else y

theorem mem_closure_strip {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ π) : z ∈ closure stripArea := by
  have e : stripArea = univ ×ℂ Ioo 0 π := by
    ext w; simp [stripArea, Complex.mem_reProdIm]
  rw [e, Complex.closure_reProdIm, closure_univ, closure_Ioo Real.pi_pos.ne]
  exact ⟨mem_univ _, h0, h1⟩

theorem edge_mem (s : Side) (y : ℝ) : edge s y ∈ closure stripArea := by
  unfold edge
  split
  · exact mem_closure_strip (by simp [Real.pi_pos.le]) (by simp)
  · exact mem_closure_strip (by simp) (by simp [Real.pi_pos.le])

structure BeadData (B : QuantumBead) (A : Curve) (q : ℂ → ℂ) : Prop where
  comp : B.openDisk ∈ componentsOf A.traceᶜ
  cont : ContinuousOn q (closure stripArea)
  eq : ∀ z ∈ closure stripArea, B.strip (pt z) = beadProjection A (q z)
  lap : ∀ yL yR : ℝ, B.bank .left yL = B.bank .right yR →
    q (edge .left yL) = q (edge .right yR) + fullTurn * Complex.I
  inside : ∀ z ∈ stripArea, B.strip (pt z) ∈ B.openDisk
  mem : ∀ s y, B.bank s y ∈ Ioo (0:ℝ) 1
  contL : Continuous (B.bank .left)
  antiL : StrictAnti (B.bank .left)
  contR : Continuous (B.bank .right)
  monoR : StrictMono (B.bank .right)
  shore : ∀ s y, B.strip (pt (edge s y)) = A.run (B.bank s y)

theorem beadProjection_turn (A : Curve) (w : ℂ) :
    beadProjection A (w + fullTurn * Complex.I) = beadProjection A w := by
  have e : ((fullTurn : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by
    simp [fullTurn]
  unfold beadProjection
  rw [e]
  split
  · rw [neg_add, Complex.exp_add, Complex.exp_neg (2 * π * Complex.I),
      Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · rw [Complex.exp_periodic]

theorem bead_data {B : QuantumBead} {A : Curve} (h : B.geometry A) :
    ∃ q, BeadData B A q := by
  obtain ⟨_, p, a, b, U, F, _, _, hproj, hab, _, _, _, hF, hbij, hcomp, hstrip, hshore⟩ := h
  choose u hu hum hur hbank hF' using hshore
  obtain ⟨⟨⟨⟨_, _, hFbij, _, _⟩, hFc⟩, _, _⟩, _⟩ := hF
  have hurange : ∀ s x, u s x ∈ Ioo (0:ℝ) 1 := by
    intro s x
    have h1 : u s x ∈ Ioo (a s) (b s) := by rw [← hur s]; exact mem_range_self x
    obtain ⟨h2, _, h4⟩ := hab s
    exact ⟨h2.trans h1.1, h1.2.trans h4⟩
  set q : ℂ → ℂ := fun z => value (F (pt (Complex.exp z))) with hq
  have hedge : ∀ (s : Side) (y : ℝ), F (pt (Complex.exp (edge s y))) =
      pt (beadWall p s (u s (if s = .left then -y else y))) := by
    intro s y
    have := hF' s (if s = .left then -y else y)
    have e : edge s y = ((if s = .left then -y else y : ℝ) : ℂ) +
        (if s = .left then (π:ℂ) else 0) * Complex.I := by
      unfold edge
      split <;> push_cast <;> ring
    rw [e]
    convert this using 6
    split <;> simp
  have hbank' : ∀ s y, B.bank s y = u s (if s = .left then -y else y) := hbank
  have hHim : ∀ z : ℂ, z ∈ stripArea → Complex.exp z ∈ H := by
    intro z hz
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have hclos : ∀ z ∈ closure stripArea, pt (Complex.exp z) ∈ closure half := by
    intro z hz
    have h1 : Complex.exp z ∈ closure H := by
      have := image_closure_subset_closure_image (s := stripArea) Complex.continuous_exp
        (mem_image_of_mem Complex.exp hz)
      refine closure_mono ?_ this
      rintro _ ⟨w, hw, rfl⟩
      exact hHim w hw
    exact image_closure_subset_closure_image (s := H) OnePoint.continuous_coe
      (mem_image_of_mem _ h1)
  have hfin : ∀ z ∈ closure stripArea, F (pt (Complex.exp z)) ≠ pole := by
    intro z hz
    have hz' : 0 ≤ z.im ∧ z.im ≤ π := by
      have e : stripArea = univ ×ℂ Ioo 0 π := by
        ext w; simp [stripArea, Complex.mem_reProdIm]
      rw [e, Complex.closure_reProdIm, closure_univ, closure_Ioo Real.pi_pos.ne] at hz
      exact hz.2
    by_cases hin : 0 < z.im ∧ z.im < π
    · obtain ⟨w, _, e⟩ := hFbij.mapsTo (mem_image_of_mem pt (hHim z hin))
      rw [← e]
      exact OnePoint.coe_ne_infty w
    · have : ∃ s y, z = edge s y := by
        rcases eq_or_lt_of_le hz'.1 with h0 | h0
        · refine ⟨.right, z.re, ?_⟩
          apply Complex.ext <;> simp [edge, ← h0]
        · have h1 : z.im = π := le_antisymm hz'.2 (not_lt.1 fun h => hin ⟨h0, h⟩)
          refine ⟨.left, -z.re, ?_⟩
          apply Complex.ext <;> simp [edge, h1]
      obtain ⟨s, y, rfl⟩ := this
      rw [hedge]
      exact OnePoint.coe_ne_infty _
  have hqc : ContinuousOn q (closure stripArea) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => F (pt (Complex.exp w))) (closure stripArea) z := by
      have hc : Continuous (fun v : ℂ => (pt (Complex.exp v) : Sph)) :=
        OnePoint.continuous_coe.comp Complex.continuous_exp
      exact ContinuousWithinAt.comp (f := fun v : ℂ => (pt (Complex.exp v) : Sph)) (x := z)
        (hFc _ (hclos z hz)) hc.continuousWithinAt (fun w hw => hclos w hw)
    have h2 : ContinuousAt value (F (pt (Complex.exp z))) := by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
      rw [← hw]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact Filter.Tendsto.comp h2 h1
  have hrun : ∀ s y, beadProjection A (q (edge s y)) = A.run (B.bank s y) := by
    intro s y
    have e : q (edge s y) = beadWall p s (u s (if s = .left then -y else y)) := by
      simp only [hq, hedge]; rfl
    rw [e, hbank']
    unfold beadWall
    split
    · rw [beadProjection_turn]
      exact hproj _ (hurange _ _)
    · exact hproj _ (hurange _ _)
  have heq : ∀ z ∈ closure stripArea, B.strip (pt z) = beadProjection A (q z) := hstrip
  refine ⟨q, hcomp, hqc, heq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro yL yR he
    rw [hbank', hbank'] at he
    simp only [if_true, reduceCtorEq, if_false] at he
    have e1 : q (edge .left yL) = p (u .left (-yL)) + fullTurn * Complex.I := by
      simp only [hq, hedge]
      simp [beadWall]
      rfl
    have e2 : q (edge .right yR) = p (u .right yR) := by
      simp only [hq, hedge]
      simp [beadWall]
      rfl
    rw [e1, e2, he]
  · intro z hz
    have hz' := subset_closure hz
    rw [heq z hz']
    obtain ⟨w, hwU, e⟩ := hFbij.mapsTo (mem_image_of_mem pt (hHim z hz))
    have : q z = w := by simp only [hq, ← e]; rfl
    rw [this]
    exact hbij.mapsTo hwU
  · intro s y
    rw [hbank']
    exact hurange _ _
  · have e : B.bank .left = fun y => u .left (-y) := by
      funext y; rw [hbank']; simp
    rw [e]; exact (hu _).comp continuous_neg
  · intro x y hxy
    rw [hbank', hbank']
    simpa using hum .left (neg_lt_neg hxy)
  · have e : B.bank .right = u .right := by
      funext y; rw [hbank']; simp
    rw [e]; exact hu _
  · intro x y hxy
    rw [hbank', hbank']
    simpa using hum .right hxy
  · intro s y
    rw [heq _ (edge_mem s y)]
    exact hrun s y

/-! ### A finite measure without atoms takes every intermediate value on half lines -/

theorem exists_Iic_eq (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {v : ℝ} (h0 : 0 < v)
    (h1 : v < μ.real univ) : ∃ y, μ.real (Iic y) = v := by
  have hcont : Continuous fun y => μ.real (Iic y) := by
    have e : (fun y => μ.real (Iic y)) =
        fun y => (∫ _ in (0:ℝ)..y, (1:ℝ) ∂μ) + μ.real (Iic 0) := by
      funext y
      have := intervalIntegral.integral_Iic_sub_Iic (μ := μ) (f := fun _ : ℝ => (1:ℝ))
        (a := 0) (b := y) (integrable_const _).integrableOn (integrable_const _).integrableOn
      simp only [setIntegral_const, smul_eq_mul, mul_one] at this
      linarith
    rw [e]
    exact (intervalIntegral.continuous_primitive
      (fun _ _ => intervalIntegrable_const) 0).add continuous_const
  have hlow : ∃ a : ℝ, μ.real (Iic a) < v := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Iic (-(n:ℝ)))
      (fun _ => measurableSet_Iic.nullMeasurableSet)
      (fun i j hij => Iic_subset_Iic.2 (neg_le_neg (by exact_mod_cast hij)))
      ⟨0, measure_ne_top _ _⟩
    have e : ⋂ n : ℕ, Iic (-(n:ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [e, measure_empty] at h
    obtain ⟨n, hn⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.2 h0)).exists
    exact ⟨_, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn⟩
  have hhigh : ∃ b : ℝ, v < μ.real (Iic b) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)
    exact (h.eventually_const_lt h1).exists
  obtain ⟨a, ha⟩ := hlow
  obtain ⟨b, hb⟩ := hhigh
  exact intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩

theorem real_Iio_eq (μ : Measure ℝ) [NullSingletonClass μ] (y : ℝ) : μ.real (Iio y) = μ.real (Iic y) := by
  simp only [measureReal_def, measure_congr Iio_ae_eq_Iic]

theorem real_Ioi_eq (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (y : ℝ) :
    μ.real (Ioi y) = μ.real univ - μ.real (Iic y) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic]

/-! ### One welding -/

/-- The shore length before the bead `n` on the side `s`. -/
def before (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) : ℝ :=
  (sideMass γ D s (Ioo 0 (D n).1)).toReal

/-- The shore length up to and with the bead `n` on the side `s`. -/
def upTo (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) : ℝ :=
  (sideMass γ D s (Ioc 0 (D n).1)).toReal

/-- The two shore intervals of the bead `n` overlap in more than a point. -/
def Straddles (γ : ℝ) (D : BeadSequence) (n : ℕ) : Prop :=
  max (before γ D .left n) (before γ D .right n) < min (upTo γ D .left n) (upTo γ D .right n)

/-- Overlapping beads occur at times arbitrarily close to `T`. -/
def LateOverlaps (γ : ℝ) (D : BeadSequence) (T : ℝ) : Prop :=
  ∀ t < T, ∃ n, (D n).1 ∈ Ioo 0 T ∧ t < (D n).1 ∧ Straddles γ D n

theorem sideMass_mono (γ : ℝ) (D : BeadSequence) (s : Side) {X Y : Set ℝ} (h : X ⊆ Y) :
    sideMass γ D s X ≤ sideMass γ D s Y := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : (D n).1 ∈ X
  · rw [if_pos hn, if_pos (h hn)]
  · rw [if_neg hn]; exact zero_le

section Welding

variable {γ ℓ T : ℝ} {D : BeadSequence} {A : Curve} {E : ℕ → QuantumBead}
  (hw : weldsWith γ ℓ D T A E) (hA : A ∈ properCurves)
  (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
  (hℓ : 0 < ℓ)

include hw

theorem data {m : ℕ} (hm : (D m).1 ∈ Ioo 0 T) : ∃ q, BeadData (E m) A q :=
  bead_data (hw.1 m hm).2

theorem length_eq {m : ℕ} (hm : (D m).1 ∈ Ioo 0 T) (s : Side) :
    (E m).length γ s = (D m).2.length γ s := by
  have e : (E m).field = (D m).2.field := (hw.1 m hm).1
  unfold QuantumBead.length QuantumBead.shoreField
  rw [e]

theorem bank_meas {m : ℕ} (hm : (D m).1 ∈ Ioo 0 T) (s : Side) : Measurable ((E m).bank s) := by
  obtain ⟨q, h⟩ := data hw hm
  cases s
  · exact h.contL.measurable
  · exact h.contR.measurable

theorem shore_apply (s : Side) {S : Set ℝ} (hS : MeasurableSet S) :
    bridgeShore γ D E T s S =
      ∑' m, if (D m).1 ∈ Ioo 0 T then (D m).2.length γ s ((E m).bank s ⁻¹' S) else 0 := by
  rw [bridgeShore, Measure.sum_apply _ hS]
  refine tsum_congr fun m => ?_
  split
  · next hm => rw [Measure.map_apply (bank_meas hw hm s) hS, length_eq hw hm]
  · rfl

theorem shore_univ (s : Side) : bridgeShore γ D E T s univ = sideMass γ D s (Ioo 0 T) := by
  rw [shore_apply hw s MeasurableSet.univ]
  unfold sideMass
  exact tsum_congr fun m => by simp only [preimage_univ]; split_ifs <;> rfl

theorem shore_eq (s : Side) : bridgeShore γ D E T s = bridgeShore γ D E T .left := by
  cases s
  · rfl
  · exact hw.2.2.1.symm

theorem mass_total (s : Side) : sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ := by
  rw [← shore_univ hw, shore_eq hw]
  exact hw.2.2.2.1

theorem mass_lt_top (s : Side) {X : Set ℝ} (hX : X ⊆ Ioo 0 T) : sideMass γ D s X < ⊤ :=
  (sideMass_mono γ D s hX).trans_lt (by rw [mass_total hw]; exact ENNReal.ofReal_lt_top)

theorem length_finite {m : ℕ} (hm : (D m).1 ∈ Ioo 0 T) (s : Side) :
    IsFiniteMeasure ((D m).2.length γ s) := by
  refine ⟨lt_of_le_of_lt ?_ (mass_lt_top hw s subset_rfl)⟩
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum m)
  rw [if_pos hm]

/-- The welded clock. -/
def clock (γ : ℝ) (D : BeadSequence) (E : ℕ → QuantumBead) (T t : ℝ) : ℝ :=
  (bridgeShore γ D E T .left (Icc 0 t)).toReal

theorem shore_finite : IsFiniteMeasure (bridgeShore γ D E T .left) :=
  ⟨by rw [hw.2.2.2.1]; exact ENNReal.ofReal_lt_top⟩

theorem clock_cont : ContinuousOn (clock γ D E T) unitInterval := hw.2.2.2.2.1
theorem clock_mono : StrictMonoOn (clock γ D E T) unitInterval := hw.2.2.2.2.2.1
theorem clock_one : clock γ D E T 1 = ℓ := hw.2.2.2.2.2.2.2.1
theorem clock_quot : clockQuotient γ D (Ioo 0 T) unitInterval A (clock γ D E T) :=
  hw.2.2.2.2.2.2.2.2.1

theorem shore_atom {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : bridgeShore γ D E T .left {v} = 0 := by
  haveI := shore_finite hw
  set μ := bridgeShore γ D E T .left with hμ
  have key : ∀ v' ∈ Ico (0:ℝ) v, μ.real {v} ≤ clock γ D E T v - clock γ D E T v' := by
    intro v' hv'
    have hd : Disjoint (Icc 0 v') {v} := by
      rw [disjoint_singleton_right]
      exact fun h => h.2.not_gt hv'.2
    have h1 : μ.real (Icc 0 v') + μ.real {v} ≤ μ.real (Icc 0 v) := by
      rw [← measureReal_union hd (measurableSet_singleton v)]
      refine measureReal_mono (union_subset (Icc_subset_Icc_right hv'.2.le) ?_)
      rw [singleton_subset_iff]
      exact ⟨hv.1.le, le_rfl⟩
    show μ.real {v} ≤ μ.real (Icc 0 v) - μ.real (Icc 0 v')
    linarith
  have hlim : Tendsto (fun v' => clock γ D E T v - clock γ D E T v') (𝓝[<] v) (𝓝 0) := by
    have h1 : ContinuousAt (clock γ D E T) v :=
      (clock_cont hw).continuousAt (Icc_mem_nhds hv.1 hv.2)
    have h2 := (tendsto_const_nhds (x := clock γ D E T v)).sub
      (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v)))
    rwa [sub_self] at h2
  have h0 : μ.real {v} ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have : Ico (0:ℝ) v ∈ 𝓝[<] v := Ico_mem_nhdsLT hv.1
    filter_upwards [this] with v' hv' using key v' hv'
  have h1 : μ.real {v} = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1

theorem length_noAtoms {m : ℕ} (hm : (D m).1 ∈ Ioo 0 T) (s : Side) :
    NullSingletonClass ((D m).2.length γ s) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨q, h⟩ := data hw hm
  have h1 : bridgeShore γ D E T s {(E m).bank s y} = 0 := by
    rw [shore_eq hw]; exact shore_atom hw (h.mem s y)
  rw [shore_apply hw s (measurableSet_singleton _)] at h1
  have h2 := ENNReal.tsum_eq_zero.1 h1 m
  rw [if_pos hm] at h2
  refine measure_mono_null ?_ h2
  rw [singleton_subset_iff]
  exact mem_singleton _

theorem bank_lt {m n : ℕ} (hm : (D m).1 ∈ Ioo 0 T) (hn : (D n).1 ∈ Ioo 0 T)
    (h : (D m).1 < (D n).1) (s : Side) (y z : ℝ) : (E m).bank s y < (E n).bank s z :=
  hw.2.1.2 m n hm hn h s y z

include hinj

/-- The clock at the shore point `y` of the bead `n`. -/
theorem clock_bank {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) (s : Side) (y : ℝ) :
    clock γ D E T ((E n).bank s y) = before γ D s n +
      ((D n).2.length γ s).real ((E n).bank s ⁻¹' Icc 0 ((E n).bank s y)) := by
  obtain ⟨q, h⟩ := data hw hn
  haveI := length_finite hw hn s
  have key : bridgeShore γ D E T s (Icc 0 ((E n).bank s y)) =
      sideMass γ D s (Ioo 0 (D n).1) +
        (D n).2.length γ s ((E n).bank s ⁻¹' Icc 0 ((E n).bank s y)) := by
    rw [shore_apply hw s measurableSet_Icc, sideMass,
      ← tsum_ite_eq n (fun _ => (D n).2.length γ s ((E n).bank s ⁻¹' Icc 0 ((E n).bank s y))),
      ← ENNReal.tsum_add]
    refine tsum_congr fun m => ?_
    by_cases hm : (D m).1 ∈ Ioo 0 T
    · rw [if_pos hm]
      obtain ⟨q', h'⟩ := data hw hm
      rcases lt_trichotomy (D m).1 (D n).1 with hlt | he | hlt
      · have e1 : (E m).bank s ⁻¹' Icc 0 ((E n).bank s y) = univ :=
          eq_univ_of_forall fun z => ⟨(h'.mem s z).1.le, (bank_lt hw hm hn hlt s z y).le⟩
        have hne : m ≠ n := fun e => hlt.ne (by rw [e])
        rw [e1, if_pos (show (D m).1 ∈ Ioo 0 (D n).1 from ⟨hm.1, hlt⟩), if_neg hne, add_zero]
      · rw [hinj hm hn he, if_neg (show (D n).1 ∉ Ioo 0 (D n).1 from fun h => lt_irrefl _ h.2), if_pos rfl,
          zero_add]
      · have e1 : (E m).bank s ⁻¹' Icc 0 ((E n).bank s y) = ∅ :=
          eq_empty_of_forall_notMem fun z hz => (bank_lt hw hn hm hlt s y z).not_ge hz.2
        have hne : m ≠ n := fun e => hlt.ne' (by rw [e])
        rw [e1, measure_empty,
          if_neg (show (D m).1 ∉ Ioo 0 (D n).1 from fun h => h.2.not_gt hlt), if_neg hne, add_zero]
    · have hne : m ≠ n := fun e => hm (e ▸ hn)
      rw [if_neg hm, if_neg hne, add_zero, if_neg]
      exact fun h => hm ⟨h.1, h.2.trans hn.2⟩
  have hfin := mass_lt_top hw s (X := Ioo 0 (D n).1) (Ioo_subset_Ioo_right hn.2.le)
  unfold clock before
  rw [← shore_eq hw s, key, ENNReal.toReal_add hfin.ne (measure_ne_top _ _)]
  rfl

theorem upTo_eq {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) (s : Side) :
    upTo γ D s n = before γ D s n + ((D n).2.length γ s).real univ := by
  haveI := length_finite hw hn s
  have key : sideMass γ D s (Ioc 0 (D n).1) =
      sideMass γ D s (Ioo 0 (D n).1) + (D n).2.length γ s univ := by
    rw [sideMass, sideMass, ← tsum_ite_eq n (fun _ => (D n).2.length γ s univ), ← ENNReal.tsum_add]
    refine tsum_congr fun m => ?_
    by_cases hm : m = n
    · subst hm
      have a1 : (D m).1 ∈ Ioc 0 (D m).1 := ⟨hn.1, le_rfl⟩
      have a2 : (D m).1 ∉ Ioo 0 (D m).1 := fun h => lt_irrefl _ h.2
      simp only [a1, a2, eq_self_iff_true, if_true, if_false, zero_add]
    · rw [if_neg hm, add_zero]
      have : (D m).1 ∈ Ioc 0 (D n).1 ↔ (D m).1 ∈ Ioo 0 (D n).1 := by
        refine ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e => hm ?_⟩, fun h => ⟨h.1, h.2.le⟩⟩
        exact hinj (show (D m).1 ∈ Ioo 0 T by rw [e]; exact hn) hn e
      by_cases h : (D m).1 ∈ Ioo 0 (D n).1 <;> simp [this, h]
  have hfin := mass_lt_top hw s (X := Ioo 0 (D n).1) (Ioo_subset_Ioo_right hn.2.le)
  unfold upTo before
  rw [key, ENNReal.toReal_add hfin.ne (measure_ne_top _ _)]
  rfl

/-- A straddling bead has an overlap point strictly inside both shore intervals. -/
theorem exists_overlap {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) (hs : Straddles γ D n) :
    ∃ x yL yR, OverlapAt γ D n x yL yR ∧
      ∀ s, x ∈ Ioo (before γ D s n) (upTo γ D s n) := by
  obtain ⟨x, hx1, hx2⟩ := exists_between hs
  have hx : ∀ s, x ∈ Ioo (before γ D s n) (upTo γ D s n) := by
    intro s
    cases s
    · exact ⟨(le_max_left _ _).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩
    · exact ⟨(le_max_right _ _).trans_lt hx1, hx2.trans_le (min_le_right _ _)⟩
  have hL := upTo_eq hw hinj hn .left
  have hR := upTo_eq hw hinj hn .right
  haveI := length_finite hw hn .left
  haveI := length_finite hw hn .right
  haveI := length_noAtoms hw hn .left
  haveI := length_noAtoms hw hn .right
  obtain ⟨yL, hyL⟩ := exists_Iic_eq ((D n).2.length γ .left) (v := upTo γ D .left n - x)
    (by linarith [(hx .left).2]) (by rw [hL]; linarith [(hx .left).1])
  obtain ⟨yR, hyR⟩ := exists_Iic_eq ((D n).2.length γ .right) (v := x - before γ D .right n)
    (by linarith [(hx .right).1]) (by linarith [(hx .right).2])
  refine ⟨x, yL, yR, ⟨?_, ?_⟩, hx⟩
  · show x = before γ D .left n + ((D n).2.length γ .left).real (Ioi yL)
    rw [real_Ioi_eq, hyL, hL]; ring
  · show x = before γ D .right n + ((D n).2.length γ .right).real (Iio yR)
    rw [real_Iio_eq, hyR]; ring

/-- The two ends of the crosscut of an overlapping bead are one point of the seam. -/
theorem seam_time {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) {x yL yR : ℝ}
    (ho : OverlapAt γ D n x yL yR) :
    (E n).bank .right yR = (E n).bank .left yL ∧ (E n).bank .left yL ∈ Ioo (0:ℝ) 1 ∧
      clock γ D E T ((E n).bank .left yL) = x := by
  obtain ⟨q, h⟩ := data hw hn
  haveI := length_noAtoms hw hn .left
  haveI := length_noAtoms hw hn .right
  have hL : clock γ D E T ((E n).bank .left yL) = x := by
    have e : (E n).bank .left ⁻¹' Icc 0 ((E n).bank .left yL) = Ici yL := by
      ext z
      exact ⟨fun hz => h.antiL.le_iff_ge.1 hz.2,
        fun hz => ⟨(h.mem .left z).1.le, h.antiL.le_iff_ge.2 hz⟩⟩
    have e2 : ((D n).2.length γ .left).real (Ici yL) =
        ((D n).2.length γ .left).real (Ioi yL) := by
      rw [measureReal_def, measureReal_def,
        measure_congr (Ioi_ae_eq_Ici (μ := (D n).2.length γ .left))]
    rw [clock_bank hw hinj hn, e, e2]
    exact ho.1.symm
  have hR : clock γ D E T ((E n).bank .right yR) = x := by
    have e : (E n).bank .right ⁻¹' Icc 0 ((E n).bank .right yR) = Iic yR := by
      ext z
      exact ⟨fun hz => h.monoR.le_iff_le.1 hz.2,
        fun hz => ⟨(h.mem .right z).1.le, h.monoR.le_iff_le.2 hz⟩⟩
    rw [clock_bank hw hinj hn, e, ← real_Iio_eq]
    exact ho.2.symm
  refine ⟨?_, h.mem _ _, hL⟩
  exact (clock_mono hw).injOn (Ioo_subset_Icc_self (h.mem _ _))
    (Ioo_subset_Icc_self (h.mem _ _)) (hR.trans hL.symm)

/-- A point strictly inside both shore intervals of a bead is glued to nothing. -/
theorem seam_simple {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) {x : ℝ}
    (hx : ∀ s, x ∈ Ioo (before γ D s n) (upTo γ D s n)) {a b : ℝ}
    (h : Relation.EqvGen (seamRelation γ D (Ioo 0 T)) a b) : a = x ↔ b = x := by
  have hcorner : ∀ s m, (D m).1 ∈ Ioo 0 T → ∀ v, (v = before γ D s m ∨ v = upTo γ D s m) →
      v ∉ Ioo (before γ D s n) (upTo γ D s n) := by
    intro s m hm v hv hmem
    have hbu : ∀ k, (D k).1 ∈ Ioo 0 T → before γ D s k ≤ upTo γ D s k := by
      intro k hk
      rw [upTo_eq hw hinj hk]
      exact le_add_of_nonneg_right measureReal_nonneg
    have hmono : ∀ i k, (D i).1 ∈ Ioo 0 T → (D k).1 ∈ Ioo 0 T → (D i).1 < (D k).1 →
        upTo γ D s i ≤ before γ D s k := by
      intro i k hi hk hik
      refine ENNReal.toReal_mono (mass_lt_top hw s (Ioo_subset_Ioo_right hk.2.le)).ne ?_
      exact sideMass_mono γ D s fun t ht => ⟨ht.1, ht.2.trans_lt hik⟩
    rcases lt_trichotomy (D m).1 (D n).1 with hlt | he | hlt
    · have h1 := hmono m n hm hn hlt
      have h2 := hbu m hm
      rcases hv with rfl | rfl <;> linarith [hmem.1]
    · cases hinj hm hn he
      rcases hv with rfl | rfl
      · exact lt_irrefl _ hmem.1
      · exact lt_irrefl _ hmem.2
    · have h1 := hmono n m hn hm hlt
      have h2 := hbu m hm
      rcases hv with rfl | rfl <;> linarith [hmem.2]
  have hrel : ∀ a b, seamRelation γ D (Ioo 0 T) a b → a ≠ x ∧ b ≠ x := by
    intro a b hab
    have hopen : ∀ O : Set (ℝ × ℝ), IsOpen O → (a, b) ∈ O →
        (∀ m, (D m).1 ∈ Ioo 0 T → beadTotals γ D (Ioo 0 (D m).1) ∉ O ∧
          beadTotals γ D (Ioc 0 (D m).1) ∉ O) → False := by
      intro O hO hmem hno
      obtain ⟨z, hzO, m, hm, hz⟩ := mem_closure_iff.1 hab O hO hmem
      rcases hz with rfl | rfl
      · exact (hno m hm).1 hzO
      · exact (hno m hm).2 hzO
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · refine hopen (Prod.fst ⁻¹' Ioo (before γ D .left n) (upTo γ D .left n))
        (isOpen_Ioo.preimage continuous_fst) (by rw [mem_preimage, ha]; exact hx _)
        fun m hm => ⟨?_, ?_⟩
      · exact hcorner .left m hm _ (Or.inl rfl)
      · exact hcorner .left m hm _ (Or.inr rfl)
    · refine hopen (Prod.snd ⁻¹' Ioo (before γ D .right n) (upTo γ D .right n))
        (isOpen_Ioo.preimage continuous_snd) (by rw [mem_preimage, hb]; exact hx _)
        fun m hm => ⟨?_, ?_⟩
      · exact hcorner .right m hm _ (Or.inl rfl)
      · exact hcorner .right m hm _ (Or.inr rfl)
  induction h with
  | rel a b h => exact iff_of_false (hrel a b h).1 (hrel a b h).2
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include hA

/-- What the loop of an overlapping bead does. -/
structure LoopFacts (A : Curve) (D : BeadSequence) (E : ℕ → QuantumBead) (T : ℝ) (n : ℕ)
    (τ : ℝ) (L : Set Sph) : Prop where
  pole_out : pole ∉ connectedComponentIn Lᶜ (pt 0)
  zero_out : (pt 0 : Sph) ∉ L
  early : ∀ t ∈ Ico (0:ℝ) τ, A.run t ∈ connectedComponentIn Lᶜ (pt 0)
  late : ∀ t ∈ Ioc τ 1, A.run t ∉ closure (connectedComponentIn Lᶜ (pt 0))
  inner : ∀ m, (D m).1 ∈ Ioo 0 T → (D m).1 < (D n).1 →
    (E m).openDisk ⊆ connectedComponentIn Lᶜ (pt 0)
  outer : ∀ m, (D m).1 ∈ Ioo 0 T → (D n).1 < (D m).1 →
    Disjoint (E m).openDisk (closure (connectedComponentIn Lᶜ (pt 0)))
  points : ∀ p ∈ L, p = A.run τ ∨ p ∈ (E n).openDisk

omit hw hA hinj in
theorem run_continuous (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc (0:ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    split
    · next h => rw [projIcc_of_mem zero_le_one h]
    · next h =>
      split
      · next h0 => rw [projIcc_of_le_left zero_le_one h0.le]; rfl
      · next h0 =>
        have h1 : 1 ≤ t := by
          by_contra h1
          exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact c.rep.continuous.comp continuous_projIcc

theorem loop_facts {n : ℕ} (hn : (D n).1 ∈ Ioo 0 T) {x yL yR : ℝ}
    (ho : OverlapAt γ D n x yL yR) (hx : ∀ s, x ∈ Ioo (before γ D s n) (upTo γ D s n)) :
    LoopFacts A D E T n ((E n).bank .left yL) (overlapLoop (E n) yL yR) := by
  obtain ⟨hτR, hτ, hcτ⟩ := seam_time hw hinj hn ho
  set τ := (E n).bank .left yL with hτdef
  obtain ⟨q, h⟩ := data hw hn
  have hstart : A.start = pt 0 := hA.1
  have hτI : τ ∈ unitInterval := Ioo_subset_Icc_self hτ
  have hsimple : ∀ t ∈ unitInterval, A.run t = A.run τ → t = τ := by
    intro t ht he
    have h1 := (clock_quot hw t ht τ hτI).1 he
    rw [hcτ] at h1
    have h2 := (seam_simple hw hinj hn hx h1).2 rfl
    exact (clock_mono hw).injOn ht hτI (h2.trans hcτ.symm)
  set z : ℝ → ℂ := fun r => (1-(r:ℂ))*(yR:ℂ) + (r:ℂ)*(-(yL:ℂ) + π*Complex.I) with hz
  have hzim : ∀ r, (z r).im = r * π := by
    intro r; simp [hz]
  have hzc : Continuous z := by rw [hz]; fun_prop
  have hzmem : ∀ r ∈ Icc (0:ℝ) 1, z r ∈ closure stripArea := by
    intro r hr
    refine mem_closure_strip ?_ ?_
    · rw [hzim]; exact mul_nonneg hr.1 Real.pi_pos.le
    · rw [hzim]; exact mul_le_of_le_one_left Real.pi_pos.le hr.2
  have hz0 : z 0 = edge .right yR := by simp [hz, edge]
  have hz1 : z 1 = edge .left yL := by simp [hz, edge]
  have hproj : ∀ w, beadProjection A w = pt (Complex.exp w) := by
    intro w
    unfold beadProjection
    rw [if_neg]
    rw [hstart]
    exact OnePoint.coe_ne_infty 0
  set g : ℝ → ℂ := fun r => Complex.exp (q (z r)) with hg
  have hLc : ContinuousOn (fun r => q (z r)) (Icc 0 1) := h.cont.comp hzc.continuousOn hzmem
  have hgc : ContinuousOn g (Icc 0 1) := Complex.continuous_exp.comp_continuousOn hLc
  have hlap : q (z 1) = q (z 0) + fullTurn * Complex.I := by
    rw [hz0, hz1]
    exact h.lap yL yR hτR.symm
  have hturn : ((fullTurn : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by
    simp [fullTurn]
  have h01 : g 0 = g 1 := by
    simp only [hg]
    rw [hlap, hturn, Complex.exp_periodic]
  have hloop : overlapLoop (E n) yL yR = pt '' (g '' Icc 0 1) := by
    rw [image_image]
    refine image_congr fun r hr => ?_
    show (E n).strip (pt (z r)) = pt (g r)
    rw [h.eq _ (hzmem r hr), hproj]
  have hwind : Winds g 0 (fullTurn * Complex.I) := by
    refine ⟨fun r => q (z r), hLc, fun r _ => by simp [hg], ?_⟩
    show q (z 1) - q (z 0) = _
    rw [hlap]; ring
  have hturn0 : ((fullTurn : ℝ) : ℂ) * Complex.I ≠ 0 := by
    rw [hturn]; exact Complex.two_pi_I_ne_zero
  have hends : (E n).strip (pt (z 0)) = A.run τ ∧ (E n).strip (pt (z 1)) = A.run τ := by
    refine ⟨?_, ?_⟩
    · rw [hz0, h.shore, hτR]
    · rw [hz1, h.shore]
  have hpoints : ∀ p ∈ overlapLoop (E n) yL yR, p = A.run τ ∨ p ∈ (E n).openDisk := by
    rintro p ⟨r, hr, rfl⟩
    change (E n).strip (pt (z r)) = A.run τ ∨ (E n).strip (pt (z r)) ∈ (E n).openDisk
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0]; exact Or.inl hends.1
    rcases eq_or_lt_of_le hr.2 with h1 | h1
    · rw [h1]; exact Or.inl hends.2
    · refine Or.inr (h.inside _ ⟨?_, ?_⟩)
      · rw [hzim]; exact mul_pos h0 Real.pi_pos
      · rw [hzim]; exact mul_lt_of_lt_one_left Real.pi_pos h1
  set L := overlapLoop (E n) yL yR with hLdef
  have hLclosed : IsClosed L := by
    rw [hloop]
    exact ((isCompact_Icc.image_of_continuousOn hgc).image OnePoint.continuous_coe).isClosed
  have htrace : ∀ m, (D m).1 ∈ Ioo 0 T → (E m).openDisk ⊆ A.traceᶜ := by
    intro m hm
    obtain ⟨q', h'⟩ := data hw hm
    obtain ⟨w, _, e⟩ := h'.comp
    rw [e]; exact connectedComponentIn_subset _ _
  have hdiskopen : ∀ m, (D m).1 ∈ Ioo 0 T → IsPreconnected (E m).openDisk := by
    intro m hm
    obtain ⟨q', h'⟩ := data hw hm
    obtain ⟨w, _, e⟩ := h'.comp
    rw [e]; exact isPreconnected_connectedComponentIn
  have hrunL : ∀ t ∈ unitInterval, t ≠ τ → A.run t ∉ L := by
    intro t ht hne hL
    rcases hpoints _ hL with he | he
    · exact hne (hsimple t ht he)
    · exact htrace n hn he (mem_image_of_mem _ ht)
  have h0I : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h0L : (pt 0 : Sph) ∉ L := by
    rw [← hstart]
    exact hrunL 0 h0I hτ.1.ne
  have hpoleL : (pole : Sph) ∉ L := by
    rw [hloop]
    rintro ⟨w, _, e⟩
    exact OnePoint.coe_ne_infty w e
  have hpoleU : (pole : Sph) ∉ connectedComponentIn Lᶜ (pt 0) := by
    rw [hloop]
    exact pole_notMem_of_winds hgc h01 hturn0 hwind
  set U := connectedComponentIn Lᶜ (pt 0) with hU
  have hearly : ∀ t ∈ Ico (0:ℝ) τ, A.run t ∈ U := by
    intro t ht
    have hsub : A.run '' Ico 0 τ ⊆ Lᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact hrunL s ⟨hs.1, hs.2.le.trans hτ.2.le⟩ hs.2.ne
    refine (isPreconnected_Ico.image _ (run_continuous A).continuousOn).subset_connectedComponentIn
      ?_ hsub (mem_image_of_mem _ ht)
    exact ⟨0, ⟨le_rfl, hτ.1⟩, hstart⟩
  set V := connectedComponentIn Lᶜ pole with hV
  have hVo : IsOpen V := hLclosed.isOpen_compl.connectedComponentIn
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro p hpU hpV
    refine hpoleU ?_
    have e1 : U = connectedComponentIn Lᶜ p := connectedComponentIn_eq hpU
    have e2 : V = connectedComponentIn Lᶜ p := connectedComponentIn_eq hpV
    rw [e1, ← e2]
    exact mem_connectedComponentIn hpoleL
  have hVcl : Disjoint V (closure U) := (hUV.symm.closure_right hVo)
  have hlateV : ∀ t ∈ Ioc τ 1, A.run t ∈ V := by
    intro t ht
    have hsub : A.run '' Ioc τ 1 ⊆ Lᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact hrunL s ⟨hτ.1.le.trans hs.1.le, hs.2⟩ hs.1.ne'
    refine (isPreconnected_Ioc.image _ (run_continuous A).continuousOn).subset_connectedComponentIn
      ?_ hsub (mem_image_of_mem _ ht)
    exact ⟨1, ⟨hτ.2, le_rfl⟩, hA.2.1⟩
  have hlate : ∀ t ∈ Ioc τ 1, A.run t ∉ closure U := fun t ht =>
    disjoint_left.1 hVcl (hlateV t ht)
  have hdisk : ∀ m, (D m).1 ∈ Ioo 0 T → m ≠ n → ∀ C : Set Sph,
      A.run ((E m).bank .right 0) ∈ C → A.run ((E m).bank .right 0) ∉ L →
      (∀ p ∈ C, C = connectedComponentIn Lᶜ p) → (E m).openDisk ⊆ C := by
    intro m hm hne C hpC hpL hC
    obtain ⟨q', h'⟩ := data hw hm
    set p := A.run ((E m).bank .right 0) with hp
    have hpcl : p ∈ closure (E m).openDisk := by
      have hcont : ContinuousOn (fun w => (E m).strip (pt w)) (closure stripArea) := by
        have e : EqOn (fun w => (E m).strip (pt w)) (fun w => pt (Complex.exp (q' w)))
            (closure stripArea) := fun w hw' => by
          show (E m).strip (pt w) = _
          rw [h'.eq w hw', hproj]
        exact (OnePoint.continuous_coe.comp_continuousOn
          (Complex.continuous_exp.comp_continuousOn h'.cont)).congr e
      have h1 : p = (E m).strip (pt (edge .right 0)) := (h'.shore .right 0).symm
      rw [h1]
      refine closure_mono ?_ ((hcont _ (edge_mem .right 0)).mono subset_closure
        |>.mem_closure_image (edge_mem .right 0))
      rintro _ ⟨w, hw', rfl⟩
      exact h'.inside w hw'
    have hdis : Disjoint (E m).openDisk (E n).openDisk := by
      rw [disjoint_left]
      intro a ha ha'
      obtain ⟨w, _, e⟩ := h'.comp
      obtain ⟨w', _, e'⟩ := h.comp
      refine hne (hw.2.1.1.injOn hm hn ?_)
      show (E m).openDisk = (E n).openDisk
      rw [e] at ha ⊢
      rw [e'] at ha' ⊢
      rw [connectedComponentIn_eq ha, connectedComponentIn_eq ha']
    have hsub : insert p (E m).openDisk ⊆ Lᶜ := by
      refine insert_subset hpL fun a ha hL => ?_
      rcases hpoints a hL with he | he
      · exact htrace m hm ha (he ▸ mem_image_of_mem _ hτI)
      · exact disjoint_left.1 hdis ha he
    have hpre : IsPreconnected (insert p (E m).openDisk) :=
      (hdiskopen m hm).subset_closure (subset_insert _ _)
        (insert_subset hpcl subset_closure)
    rw [hC p hpC]
    exact (subset_insert _ _).trans (hpre.subset_connectedComponentIn (mem_insert _ _) hsub)
  have hinner : ∀ m, (D m).1 ∈ Ioo 0 T → (D m).1 < (D n).1 → (E m).openDisk ⊆ U := by
    intro m hm hlt
    obtain ⟨q', h'⟩ := data hw hm
    have hb : (E m).bank .right 0 < τ := by
      rw [← hτR]; exact bank_lt hw hm hn hlt _ _ _
    have hpU := hearly _ ⟨(h'.mem _ _).1.le, hb⟩
    refine hdisk m hm (fun e => hlt.ne (by rw [e])) U hpU ?_ fun p hp => ?_
    · exact connectedComponentIn_subset _ _ hpU
    · exact connectedComponentIn_eq hp
  have houter : ∀ m, (D m).1 ∈ Ioo 0 T → (D n).1 < (D m).1 →
      Disjoint (E m).openDisk (closure U) := by
    intro m hm hlt
    obtain ⟨q', h'⟩ := data hw hm
    have hb : τ < (E m).bank .right 0 := by
      rw [← hτR]; exact bank_lt hw hn hm hlt _ _ _
    have hpV := hlateV _ ⟨hb, (h'.mem _ _).2.le⟩
    refine hVcl.mono_left (hdisk m hm (fun e => hlt.ne' (by rw [e])) V hpV ?_ fun p hp => ?_)
    · exact connectedComponentIn_subset _ _ hpV
    · exact connectedComponentIn_eq hp
  exact ⟨hpoleU, h0L, hearly, hlate, hinner, houter, hpoints⟩

include hℓ

/-- The conclusion of `ExhaustingLoops` for one welding with late overlaps. -/
theorem loops_of_welding (hT : 0 < T) (hlate : LateOverlaps γ D T) :
    ∃ (n : ℕ → ℕ) (x yL yR : ℕ → ℝ),
      (∀ k, (D (n k)).1 ∈ Ioo 0 T) ∧ StrictMono (fun k => (D (n k)).1) ∧
      Tendsto (fun k => (D (n k)).1) atTop (𝓝 T) ∧
      (∀ k, OverlapAt γ D (n k) (x k) (yL k) (yR k)) ∧
      let U := fun k => connectedComponentIn (overlapLoop (E (n k)) (yL k) (yR k))ᶜ (pt 0)
      (∀ k, closure (U k) ⊆ U (k+1)) ∧ (⋃ k, U k) = {pole}ᶜ ∧
      ∀ k m, (D m).1 ∈ Ioo 0 T →
        ((D m).1 < (D (n k)).1 → (E m).openDisk ⊆ U k) ∧
        ((D (n k)).1 < (D m).1 → Disjoint (E m).openDisk (closure (U k))) := by
  have step : ∀ (k : ℕ) (t : ℝ), t < T → ∃ n, (D n).1 ∈ Ioo 0 T ∧ t < (D n).1 ∧
      (T - 1/((k:ℝ)+1)) < (D n).1 ∧ Straddles γ D n := by
    intro k t ht
    have h1 : T - 1/((k:ℝ)+1) < T := by
      have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      linarith
    obtain ⟨n, hn, h2, h3⟩ := hlate _ (max_lt ht h1)
    exact ⟨n, hn, (le_max_left _ _).trans_lt h2, (le_max_right _ _).trans_lt h2, h3⟩
  choose f hf1 hf2 hf3 hf4 using step
  let N : ℕ → {n // (D n).1 ∈ Ioo 0 T ∧ Straddles γ D n} := fun k =>
    Nat.rec ⟨f 0 0 hT, hf1 _ _ _, hf4 _ _ _⟩
      (fun k p => ⟨f (k+1) (D p.1).1 p.2.1.2, hf1 _ _ _, hf4 _ _ _⟩) k
  set n : ℕ → ℕ := fun k => (N k).1 with hn
  have hmem : ∀ k, (D (n k)).1 ∈ Ioo 0 T := fun k => (N k).2.1
  have hmono : StrictMono fun k => (D (n k)).1 :=
    strictMono_nat_of_lt_succ fun k => hf2 (k+1) (D (N k).1).1 (N k).2.1.2
  have hclose : ∀ k : ℕ, T - 1/((k:ℝ)+1) < (D (n k)).1 := by
    intro k
    cases k with
    | zero => exact hf3 0 0 hT
    | succ k => exact hf3 (k+1) (D (N k).1).1 (N k).2.1.2
  have htend : Tendsto (fun k => (D (n k)).1) atTop (𝓝 T) := by
    have h1 : Tendsto (fun k : ℕ => T - 1/((k:ℝ)+1)) atTop (𝓝 T) := by
      have := (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun k => (hclose k).le) (fun k => (hmem k).2.le)
  have hov := fun k => exists_overlap hw hinj (hmem k) (N k).2.2
  choose x yL yR hO hx using hov
  have F := fun k => loop_facts hw hA hinj (hmem k) (hO k) (hx k)
  set τ : ℕ → ℝ := fun k => (E (n k)).bank .left (yL k) with hτ
  have hτmem : ∀ k, τ k ∈ Ioo (0:ℝ) 1 := fun k => (seam_time hw hinj (hmem k) (hO k)).2.1
  have hτmono : ∀ k, τ k < τ (k+1) := fun k =>
    bank_lt hw (hmem k) (hmem (k+1)) (hmono (Nat.lt_succ_self k)) _ _ _
  refine ⟨n, x, yL, yR, hmem, hmono, htend, hO, ?_⟩
  intro U
  have h0U : ∀ k, (pt 0 : Sph) ∈ U k := fun k => mem_connectedComponentIn (F k).zero_out
  refine ⟨fun k => ?_, ?_, fun k m hm => ⟨(F k).inner m hm, (F k).outer m hm⟩⟩
  · refine (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (h0U k)) fun p hp hL => ?_
    rcases (F (k+1)).points p hL with he | he
    · exact (F k).late (τ (k+1)) ⟨hτmono k, (hτmem (k+1)).2.le⟩ (he ▸ hp)
    · exact disjoint_left.1 ((F k).outer _ (hmem (k+1)) (hmono (Nat.lt_succ_self k))) he hp
  · refine Subset.antisymm (iUnion_subset fun k p hp hpole => ?_) fun p hp => ?_
    · rw [mem_singleton_iff] at hpole
      exact (F k).pole_out (hpole ▸ hp)
    rw [mem_iUnion]
    by_cases htr : p ∈ A.trace
    · obtain ⟨t, ht, rfl⟩ := htr
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hp (by rw [e]; exact hA.2.1)
      have hct : clock γ D E T t < ℓ := by
        rw [← clock_one hw]
        exact clock_mono hw ht ⟨zero_le_one, le_rfl⟩ ht1
      have hmass : Tendsto (fun k => before γ D .left (n k)) atTop (𝓝 ℓ) := by
        set μ : Measure ℝ := Measure.sum fun m => (D m).2.length γ .left univ •
          Measure.dirac (D m).1 with hμ
        have hμa : ∀ S : Set ℝ, MeasurableSet S → μ S = sideMass γ D .left S := by
          intro S hS
          rw [hμ, Measure.sum_apply _ hS]
          refine tsum_congr fun m => ?_
          rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
          by_cases h : (D m).1 ∈ S <;> simp [h]
        have hun : ⋃ k, Ioo 0 (D (n k)).1 = Ioo 0 T := by
          refine Subset.antisymm (iUnion_subset fun k => Ioo_subset_Ioo_right (hmem k).2.le)
            fun v hv => ?_
          obtain ⟨k, hk⟩ := (htend.eventually_const_lt hv.2).exists
          exact mem_iUnion.2 ⟨k, hv.1, hk⟩
        have h1 := tendsto_measure_iUnion_atTop (μ := μ)
          (s := fun k => Ioo 0 (D (n k)).1)
          (fun i j hij => Ioo_subset_Ioo_right (hmono.monotone hij))
        rw [hun, hμa _ measurableSet_Ioo, mass_total hw] at h1
        have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
        rw [ENNReal.toReal_ofReal hℓ.le] at h2
        refine h2.congr fun k => ?_
        show (μ (Ioo 0 (D (n k)).1)).toReal = _
        rw [hμa _ measurableSet_Ioo]
        rfl
      obtain ⟨k, hk⟩ := (hmass.eventually_const_lt hct).exists
      refine ⟨k, (F k).early t ⟨ht.1, ?_⟩⟩
      have h1 : clock γ D E T t < clock γ D E T (τ k) := by
        rw [(seam_time hw hinj (hmem k) (hO k)).2.2]
        exact hk.trans (hx k .left).1
      exact ((clock_mono hw).lt_iff_lt ht (Ioo_subset_Icc_self (hτmem k))).1 h1
    · have hc : connectedComponentIn A.traceᶜ p ∈ componentsOf A.traceᶜ := ⟨p, htr, rfl⟩
      obtain ⟨m, hm, he⟩ := hw.2.1.1.surjOn hc
      obtain ⟨k, hk⟩ := (htend.eventually_const_lt hm.2).exists
      refine ⟨k, (F k).inner m hm hk ?_⟩
      rw [show (E m).openDisk = _ from he]
      exact mem_connectedComponentIn htr

end Welding

end IGBlueprint.N765
