import IGBlueprint.Lib.N14_1FinTrcFwdBrd
import IGBlueprint.Lib.N14_1FinTrcFwdEve
import IGBlueprint.Lib.N14_1FinTrcTrfLowS
import IGBlueprint.Lib.N14_1FinTrcRomRec
import IGBlueprint.Lib.N14_1FinTrcRomChr
import IGBlueprint.Lib.N14_1FinTrcFwdLwc

/-!
# The comparison of the records of two inward chords

`uppC_of_cdr`: `UppC` from one corridor `β` with its two test functions, fixed before the curves (`Cdr`). The bridge gives the chart of the common part of the two
regions beyond the corridor, and the gate lemma `cutLU` the comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The part of the box which contains the crossings. -/
def Mid (E : EndBox) : Region := E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}

/-- **A corridor with its test functions.** The arc `β` goes from the ray of the side `s` to the other ray. -/
structure Cdr (s : Side) (P Q : Tst) (a : ℝ) (β : ℝ → Sph) (b c : ℝ) (u v : ℂ → ℝ) : Prop where
  cont : ContinuousOn β I
  inj : InjOn β I
  b0 : b ∈ s.ray
  beg : β 0 = realPt b
  fin : β 1 ∈ s.opp.physicalRay
  mid : ∀ r ∈ Ioo (0 : ℝ) 1, β r ∈ half
  off : ∀ r ∈ I, β r ∉ P.U
  one : ∀ r ∈ I, ext u (β r) = 1
  zer : ∀ p, p ∈ Q.R ∨ p ∈ Mid Q.E → ext u p = 0
  top : ∀ p, high c p → ext u p = 0
  lev : c ≤ 5 * a
  wal : ∀ r ∈ s.ray, |b| ≤ |r| → ¬ high c (realPt r) → ext v (realPt r) = 1
  box : ∀ p ∈ Mid P.E, ext v p = 0
  rcd : (∀ p ∈ P.R, ext v p = 0) ∨ ∀ p ∈ P.R, ext u p = 0

variable {s : Side} {P Q : Tst} {a b c B r : ℝ} {β : ℝ → Sph} {u v : ℂ → ℝ} {X Z : Curve} {d d' : ChordData} {L : ℕ} {k : ℝ}

/-- The part of a good curve from the line `v` on. -/
theorem good_from (hP : P.ok) (h : P.good X) : ∃ S T : ℝ, 0 ≤ S ∧ S ≤ T ∧ T ≤ 1 ∧ X.run '' Icc S 1 = (P.E.fromV X).trace ∧
    (∀ t ∈ Icc 0 S, X.run t ∈ P.U) ∧ (∀ t ∈ Icc S T, X.run t ∈ Mid P.E) ∧ ∀ t ∈ Icc T 1, X.run t ∈ P.R := by
  obtain ⟨h1, h2⟩ := (good_iff hP).1 h
  obtain ⟨S, T, hc⟩ := cross_of_ext hP.box h1.stop h1.ext.1
  have hz := run_cont X
  have hS : S ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have hT : T ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨-, a2, a3, a4, a5⟩ := hc.pieces hP.box hz le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at a2 a3 a4 a5
  refine ⟨S, T, hc.S0, hc.ST, hc.T1, ?_, fun t ht => h.1.out ?_, fun t ht => h.1.mid ?_, fun t ht => h2.rcd ?_⟩
  · rw [a5, seg_trace hz hS i1, uIcc_of_le hS.2]
  · rw [a3, seg_trace hz i0 hS, uIcc_of_le hS.1]; exact ⟨t, ht, rfl⟩
  · rw [a2, seg_trace hz hS hT, uIcc_of_le hc.ST]; exact ⟨t, ht, rfl⟩
  · rw [a4, seg_trace hz hT i1, uIcc_of_le hT.2]; exact ⟨t, ht, rfl⟩

theorem high_far {r r' : ℝ} (hr : r ≠ 0) (hle : |r| ≤ |r'|) (h : high c (realPt r)) : high c (realPt r') := by
  have hr' : r' ≠ 0 := fun e => by rw [e, abs_zero] at hle; exact hr (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))
  by_contra h1
  exact not_high_real hr' hr hle h1 h

/-- **The cut of the two regions.** -/
theorem cut_of_cdr (hP : P.ok) (hC : Cdr s P Q a β b c u v) {E B₁ ρ : ℝ} (hu : Tfn u E) (hv : Tfn v E) (hv' : ∀ z, ‖fderiv ℝ v z‖ ≤ B₁)
    (hv'' : ∀ z ∈ tsupport v, ‖z‖ ≤ ρ) (h : TwoS (InS s) s P a L B X Z d d') :
    ∃ h e e' U σ, CutU L B E B₁ ρ d d' h e e' u U v σ := by
  have hX := inS_dom h.cur h.ch
  have hZ := inS_dom h.cur' h.ch'
  obtain ⟨S, T, s0, sT, t1, x1, x2, x3, x4⟩ := good_from hP h.pic
  obtain ⟨S', T', s0', sT', t1', x1', x2', -, -⟩ := good_from hP h.pic'
  rw [← h.same] at x1'
  set C := (P.E.fromV X).trace with hCd
  have hCX : C ⊆ X.trace := x1 ▸ image_mono (Icc_subset_Icc_left s0)
  obtain ⟨g, e, e', σ, hB⟩ := bridge hX hZ hC.cont hC.inj hC.b0 hC.beg hC.fin hC.mid (C := C) (τ := S) (τ' := S') ⟨s0, sT.trans t1⟩ ⟨s0', sT'.trans t1'⟩
    x1 x1' (by
      rintro r hr (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
      · rcases le_total t S with h1 | h1
        · exact absurd (e ▸ x2 t ⟨ht.1, h1⟩) (hC.off r hr)
        · rw [← x1, ← e]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩
      · rcases le_total t S' with h1 | h1
        · exact absurd (e ▸ x2' t ⟨ht.1, h1⟩) (hC.off r hr)
        · rw [← x1', ← e]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩)
  -- real points of the two charts
  have hreal : ∀ {m : SphereMap}, Cap m → m pole = pt 0 → pole ∉ m '' closure half → ∀ x : ℝ, 1 ≤ |x| → ∃ y : ℝ, m (realPt x) = realPt y := by
    intro m hm _ hp x hx
    have h1 : m (realPt x) ∈ closure half := hm.cht.maps (real_closed x)
    rcases half_cases h1 with h2 | h2 | h2
    · exact absurd h2 (hm.bank x hx)
    · exact absurd ⟨_, real_closed x, h2⟩ hp
    · exact h2
  have hr1 := hreal hB.cap hB.top hB.goal
  have hr2 := hreal hB.cap' hB.top' hB.goal'
  have nz : ∀ {m : SphereMap}, Cap m → m pole = pt 0 → ∀ {x r : ℝ}, m (realPt x) = realPt r → r ≠ 0 := by
    intro m hm h0 x r e e0
    rw [e0, realPt_zero, ← h0] at e
    exact OnePoint.coe_ne_infty _ (hm.cht.inj (real_closed x) N17_2Chart.pole_mem e)
  -- the side of a point of the wall and of a point of the curve
  have onW : ∀ {Y : Curve} {f : SphereMap}, Dom s Y f → ∀ {y : ℝ}, y ≠ 0 → f (realPt y) ∈ s.physicalRay → y ∈ s.opp.ray := by
    intro Y f hD y hy h1
    rcases ray_or y s with h2 | h2 | h2
    · exact absurd h2 hy
    · exact (hD.ray_not h1 (open_sub Y (hD.crv ▸ ⟨_, ⟨y, h2, rfl⟩, rfl⟩))).elim
    · exact h2
  have onC : ∀ {Y : Curve} {f : SphereMap}, Dom s Y f → ∀ {y : ℝ}, y ≠ 0 → f (realPt y) ∈ Y.trace → y ∈ s.ray := by
    intro Y f hD y hy h1
    rcases ray_or y s with h2 | h2 | h2
    · exact absurd h2 hy
    · exact h2
    · exact (hD.ray_not (hD.ray ▸ ⟨_, ⟨y, h2, rfl⟩, rfl⟩) h1).elim
  have hCZ : C ⊆ Z.trace := x1' ▸ image_mono (Icc_subset_Icc_left s0')
  have u0 : ext u pole = 0 := hC.top _ (.inl rfl)
  -- points which are joined to the start
  have join : ∀ x : ℝ, 1 ≤ |x| → ∀ y : ℝ, e (realPt x) = realPt y → (∀ r ∈ uIcc 0 y, ext u (d.f (realPt r)) = 0) →
      JoinedU (fun p => ext u (g p)) (realPt x) := fun x hx y hy hh => by
    obtain ⟨K, k1, k2, k3, k4, -, k5⟩ := tail hB.cap hB.top hr1 hx hy
    refine ⟨K, k1, k2, k3, k4, fun p hp => ?_⟩
    obtain ⟨r, hr, e1⟩ := k5 p hp
    show ext u (g p) = 0
    rw [← hB.eq p (k2 hp), e1]; exact hh r hr
  -- a high point of the wall
  have joinW : ∀ x : ℝ, 1 ≤ |x| → ∀ r ∈ s.ray, g (realPt x) = realPt r → high c (realPt r) → JoinedU (fun p => ext u (g p)) (realPt x) := by
    intro x hx r hr hg hh
    obtain ⟨y, hy⟩ := hr1 x hx
    have e1 : d.f (realPt y) = realPt r := by rw [← hy, hB.eq _ (real_closed x), hg]
    have hyo := onW hX (nz hB.cap hB.top hy) (e1 ▸ ⟨r, hr, rfl⟩)
    refine join x hx y hy fun r' hr' => ?_
    rcases uIcc_ray hyo hr' with rfl | ⟨h2, h3⟩
    · rw [realPt_zero, hX.f0]; exact u0
    · obtain ⟨r₂, hr₂, e2⟩ : d.f (realPt r') ∈ s.physicalRay := hX.ray ▸ ⟨_, ⟨r', h2, rfl⟩, rfl⟩
      have h4 := hX.wall_order h2 hyo e2.symm e1 h3
      rw [← e2]; exact hC.top _ (high_far (ray_ne hr) h4 hh)
  have sides : ∀ x : ℝ, 1 ≤ |x| → (∃ x' : ℝ, 1 ≤ x' ∧ x = σ * x') ∨ ∃ x' : ℝ, 1 ≤ x' ∧ x = -(σ * x') := fun x hx => by
    rcases le_abs'.1 hx with h1 | h1 <;> rcases hB.sgn with h2 | h2
    · exact .inr ⟨-x, by linarith, by rw [h2]; ring⟩
    · exact .inl ⟨-x, by linarith, by rw [h2]; ring⟩
    · exact .inl ⟨x, h1, by rw [h2]; ring⟩
    · exact .inr ⟨x, h1, by rw [h2]; ring⟩
  -- the marks
  have hmark : ∀ {Y : Curve} {D : ChordData} {m : SphereMap}, Dom s Y D.f → InS s Y D → Far (5 * a) D → Cap m → m pole = pt 0 → pole ∉ m '' closure half →
      (∀ p ∈ closure half, D.f (m p) = g p) → C ⊆ Y.trace → ∀ x : ℝ, 1 ≤ |x| → (m (realPt x) = pole ∨ ∃ μ ∈ D.w.marks, m (realPt x) = realPt μ) →
        JoinedU (fun p => ext u (g p)) (realPt x) := by
    intro Y D m hD hY hF hm h0 hp heq hCY x hx hh
    rcases hh with h1 | ⟨μ, hμ, e1⟩
    · exact (hp ⟨_, real_closed x, h1⟩).elim
    have hμ0 := nz hm h0 e1
    rcases mem_marks hμ with h1 | ⟨i, w, hw, ew⟩
    · exact absurd h1 hμ0
    have e2 : g (realPt x) = D.f (realPt μ) := by rw [← heq _ (real_closed x), e1]
    have hhi : high (5 * a) (D.f (realPt μ)) := by
      rcases hF i w hw with h1 | h1
      · exact absurd (ew.symm.trans h1) hμ0
      · rwa [ew] at h1
    have his : i = s.opp := by
      by_contra hn
      have : i = s := by cases i <;> cases s <;> simp_all [Side.opp]
      rw [this, hY.only] at hw; simp at hw
    subst his
    have hμs : μ ∈ s.opp.ray := by
      have ho := hY.legal.1
      rw [← ew] at hμ0 ⊢
      cases s
      · obtain ⟨j, hj⟩ := List.get_of_mem hw
        have h3 := ho.2.2.2 j
        have h4 : D.w.xR j = w.1 := by show (D.w.right.get j).1 = _; exact congrArg Prod.fst hj
        rw [h4] at h3
        have := lt_of_le_of_ne h3 (Ne.symm hμ0)
        show 0 < (1 : ℝ) * w.1; linarith
      · obtain ⟨j, hj⟩ := List.get_of_mem hw
        have h3 := ho.2.1 j
        have h4 : D.w.xL j = w.1 := by show (D.w.left.get j).1 = _; exact congrArg Prod.fst hj
        rw [h4] at h3
        have := lt_of_le_of_ne h3 hμ0
        show 0 < (-1 : ℝ) * w.1; linarith
    obtain ⟨r, hr, e3⟩ : D.f (realPt μ) ∈ s.physicalRay := hD.ray ▸ ⟨_, ⟨μ, hμs, rfl⟩, rfl⟩
    exact joinW x hx r hr (e2.trans e3.symm) (N10_8Fin.high_mono hC.lev (e3 ▸ hhi))
  have hbey : ∀ {Y : Curve} {D : ChordData} {m : SphereMap}, InS s Y D → Cap m → m pole = pt 0 → (∀ p ∈ closure half, D.f (m p) = g p) → Beyond D g m :=
    fun hY hm h0 heq => ⟨inS_good hY, hY.legal, ⟨hm.cht.cont, hm.cht.inj.mono subset_closure, hm.cht.up, hm.cht.diff⟩, hm.cht.inj, heq, h0, hm.cut, hm.bank⟩
  have hb1 := hbey h.ch hB.cap hB.top hB.eq
  refine ⟨g, e, e', fun p => ext u (g p), σ, hb1, hbey h.ch' hB.cap' hB.top' hB.eq', h.bdd, h.bdd', hu, Rdg.self hb1.semh hu, fun x hx => ?_, hv, hv', hv'',
    hB.sgn, fun x hx => ?_, fun x hx => ?_, hmark hX h.ch h.far hB.cap hB.top hB.goal hB.eq hCX,
    hmark hZ h.ch' h.far' hB.cap' hB.top' hB.goal' hB.eq' hCZ, fun x hx => ?_, .inr ⟨hB.goal, hB.goal'⟩⟩
  · obtain ⟨t, ht, e1⟩ := hB.cut ⟨realPt x, ⟨x, abs_le.1 hx, rfl⟩, rfl⟩
    show ext u (g (realPt x)) = 1
    rw [← e1]; exact hC.one t ht
  · -- the bank on the curves
    have hx1 : 1 ≤ |σ * x| := by rcases hB.sgn with h2 | h2 <;> rw [h2] <;> simp <;> exact hx.le.trans (le_abs_self x)
    have hc := hB.crv x hx.le
    obtain ⟨y, hy⟩ := hr1 _ hx1
    have e1 : d.f (realPt y) = g (realPt (σ * x)) := by rw [← hy, hB.eq _ (real_closed _)]
    have hyo := onC hX (nz hB.cap hB.top hy) (by rw [e1]; exact hCX hc)
    rw [← x1] at hc
    obtain ⟨t, ht, e2⟩ := hc
    rcases le_total t T with h1 | h1
    · left; rw [← e2]; exact hC.box _ (x3 t ⟨ht.1, h1⟩)
    · rcases hC.rcd with h2 | h2
      · left; rw [← e2]; exact h2 _ (x4 t ⟨h1, ht.2⟩)
      · right
        have htI : t ∈ I := ⟨s0.trans ht.1, ht.2⟩
        refine join _ hx1 y hy fun r' hr' => ?_
        rcases uIcc_ray hyo hr' with rfl | ⟨h3, h4⟩
        · rw [realPt_zero, hX.f0]; exact u0
        · obtain ⟨t', ht', e3⟩ := hX.crv_order h3 hyo htI (e1.trans e2.symm) h4
          rw [← e3]; exact h2 _ (x4 t' ⟨h1.trans ht'.1, ht'.2⟩)
  · -- the bank on the wall
    have hx1 : 1 ≤ |-(σ * x)| := by rcases hB.sgn with h2 | h2 <;> rw [h2] <;> simp <;> exact hx.le.trans (le_abs_self x)
    obtain ⟨r, hr, e1, hle⟩ := hB.wall x hx.le
    by_cases h1 : high c (realPt r)
    · exact .inr (joinW _ hx1 r hr e1 h1)
    · left; rw [e1]; exact hC.wal r hr hle h1
  · -- the readings
    obtain ⟨y, hy⟩ := hr1 x hx
    obtain ⟨y', hy'⟩ := hr2 x hx
    have e1 : d.f (realPt y) = g (realPt x) := by rw [← hy, hB.eq _ (real_closed _)]
    have e2 : d'.f (realPt y') = g (realPt x) := by rw [← hy', hB.eq' _ (real_closed _)]
    have n1 := nz hB.cap hB.top hy
    have n2 := nz hB.cap' hB.top' hy'
    refine .inr (.inr ?_)
    rcases sides x hx with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
    · have hc := hB.crv x' hx'
      have y1 := onC hX n1 (e1 ▸ hCX hc)
      have y2 := onC hZ n2 (e2 ▸ hCZ hc)
      refine ⟨s, y, y1, y', y2, hy, hy', ?_⟩
      have z0 : ∀ {Y : Curve} {D : ChordData}, InS s Y D → ∀ r, D.w.cum s r = 0 := fun {Y D} hY r => by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h3 : ∀ y ∈ D.w.atSide s, False := by rw [hY.only]; simp
        exact (h3 _ (List.get_mem (D.w.atSide s) j)).elim
      rw [z0 h.ch, z0 h.ch']
    · obtain ⟨r, hr, e3, -⟩ := hB.wall x' hx'
      have w1 : g (realPt (-(σ * x'))) ∈ s.physicalRay := e3 ▸ ⟨r, hr, rfl⟩
      have y1 := onW hX n1 (e1 ▸ w1)
      have y2 := onW hZ n2 (e2 ▸ w1)
      exact ⟨s.opp, y, y1, y', y2, hy, hy', h.words s.opp y y' y1 y2 (e1.trans e2.symm) (e1 ▸ w1)⟩

/-- **The comparison of the records from a corridor.** -/
theorem uppC_of_cdr (hk : ordinary k) (hB : 0 < B) (hP : P.ok) (hQ : Q.ok) (hC : Cdr s P Q a β b c u v) {E₁ E₂ : ℝ} (hu : Tfn u E₁) (hv : Tfn v E₂) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ UppC s k L B r a P Q M := by
  obtain ⟨B₁, ρ, b1, b2⟩ := N14_1FinTrc.Tfn.bounds hv
  obtain ⟨M, hM, hL⟩ := cutLU hk L B (max E₁ E₂) B₁ ρ hB
  refine ⟨M, hM, fun X Z d d' h _ _ A hA => ?_⟩
  obtain ⟨g, e, e', U, σ, hc⟩ := cut_of_cdr hP hC (N14_1FinTrc.Tfn.mono hu (le_max_left _ _)) (N14_1FinTrc.Tfn.mono hv (le_max_right _ _)) b1 b2 h
  refine hL d d' g e e' u U v σ hc Q.E.v (v_closed hQ.box) {y | RecE Q y ∧ y.rev ∈ A} ((meas_recE hQ).inter (N12_1Fin.measurable_rev hA)) ?_
  rintro y ⟨h1, -⟩
  exact ⟨h1.fin, fun p hp => hC.zer p (rec_off (recV_of hQ h1) hp)⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
