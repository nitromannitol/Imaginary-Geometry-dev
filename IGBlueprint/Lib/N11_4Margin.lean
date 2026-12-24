import IGBlueprint.Lib.N11_4ArcRecord
import IGBlueprint.Lib.N11_4LabelBox
import IGBlueprint.Lib.N10_9FinMod
import IGBlueprint.Lib.N10_9CpFin
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Stop
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N10_9FinBan
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N11_4CupShield
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N8_1FinAct

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! The margin of the middle comparison of 11.4: the arcs of all chords stay at one positive distance
from the paths before the first `v`, by compactness of the sets of central parts. -/

namespace IGBlueprint.Lib.N11_4F

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N11_4

attribute [local instance] sphMetric sph_secondCountable

/-- Matchings of vanishing cost carry points close to points. -/
theorem dist_matching {p : ℕ → RawCurve} {q : RawCurve} {e : ℕ → unitInterval ≃o unitInterval}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (he : ∀ n, mc (p n) q (e n) ≤ r n)
    (u : ℕ → unitInterval) : Tendsto (fun n => dist (p n (u n)) (q (e n (u n)))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_le_sdist _ _).trans ((le_mc _ _ _ _).trans (he n))) hr

/-- Two parametrizations of one curve have the same initial parts. -/
theorem prefix_image {p q : RawCurve} (hm : matchCost p q = 0) (t : unitInterval) :
    ∃ s : unitInterval, p t = q s ∧ p '' Iic t = q '' Iic s := by
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc p q e < 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  obtain ⟨s, φ, hφ, hs⟩ := CompactSpace.tendsto_subseq (fun k => e k t)
  have lim : ∀ (u : ℕ → unitInterval) (ψ : ℕ → ℕ), StrictMono ψ → ∀ a b : unitInterval,
      Tendsto (fun k => u (ψ k)) atTop (𝓝 a) → Tendsto (fun k => e (ψ k) (u (ψ k))) atTop (𝓝 b) →
      p a = q b := by
    intro u ψ hψ a b ha hb
    have hd := (dist_matching (p := fun _ => p) (e := e)
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (he n).le) u).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique ((p.continuous.tendsto a).comp ha)
      (((q.continuous.tendsto b).comp hb).congr_dist (by simpa [dist_comm, Function.comp_def] using hd))
  have h1 : p t = q s := lim (fun _ => t) φ hφ t s tendsto_const_nhds hs
  refine ⟨s, h1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨b, ψ, hψ, hb⟩ := CompactSpace.tendsto_subseq (fun k => e (φ k) v)
    have hbs : b ≤ s := le_of_tendsto_of_tendsto' hb (hs.comp hψ.tendsto_atTop)
      fun k => (e (φ (ψ k))).monotone hv
    exact ⟨b, hbs, (lim (fun _ => v) (φ ∘ ψ) (hφ.comp hψ) v b tendsto_const_nhds hb).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    set u : ℕ → unitInterval := fun k => (e k).symm (min w (e k t)) with hu
    obtain ⟨a, ψ, hψ, ha⟩ := CompactSpace.tendsto_subseq (fun k => u (φ k))
    have hat : a ≤ t := le_of_tendsto' ha fun k => by
      have := (e (φ (ψ k))).symm.monotone (min_le_right w (e (φ (ψ k)) t))
      simpa [hu] using this
    refine ⟨a, hat, lim u (φ ∘ ψ) (hφ.comp hψ) a w ha ?_⟩
    have h2 : Tendsto (fun k => min w (e (φ (ψ k)) t)) atTop (𝓝 (min w s)) :=
      tendsto_const_nhds.min (hs.comp hψ.tendsto_atTop)
    rw [min_eq_left (show w ≤ s from hw)] at h2
    simpa [hu, Function.comp_def] using h2

/-- The points of members of a compact set of curves which come after a visit to a closed set. -/
theorem isClosed_after {K : Set Curve} (hK : compactCurves K) {L : Set Sph} (hL : IsClosed L) :
    IsClosed {p : Sph | ∃ k ∈ K, ∃ τ σ : unitInterval, τ ≤ σ ∧ k.rep τ ∈ L ∧ k.rep σ = p} := by
  refine isSeqClosed_iff_isClosed.mp fun pn p hpn hlim => ?_
  choose k hk τ σ hle hτ hσ using hpn
  obtain ⟨c, hc, u, hu, hl⟩ := Lib.N10_9Fin.compact_lim hK hk
  have hmc : ∀ n, matchCost (k (u n)).rep c.rep = dist (k (u n)) c := by
    intro n
    have h := fd_ofRaw (k (u n)).rep c.rep
    rw [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at h
    exact h.symm
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      mc (k (u n)).rep c.rep e < dist (k (u n)) c + 1 / ((n : ℝ) + 1) := fun n =>
    exists_mc_lt (by rw [hmc]; exact lt_add_of_pos_right _ (by positivity))
  choose e he using hex
  have hr : Tendsto (fun n : ℕ => dist (k (u n)) c + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hl.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨⟨a, b⟩, ψ, hψ, hab⟩ :=
    CompactSpace.tendsto_subseq (fun n => (e n (τ (u n)), e n (σ (u n))))
  have ha : Tendsto (fun n => e (ψ n) (τ (u (ψ n)))) atTop (𝓝 a) := (Prod.tendsto_iff _ _).1 hab |>.1
  have hb : Tendsto (fun n => e (ψ n) (σ (u (ψ n)))) atTop (𝓝 b) := (Prod.tendsto_iff _ _).1 hab |>.2
  have hab' : a ≤ b := le_of_tendsto_of_tendsto' ha hb fun n => (e (ψ n)).monotone (hle _)
  have lim : ∀ (s : ℕ → unitInterval) (x : unitInterval),
      Tendsto (fun n => e (ψ n) (s (u (ψ n)))) atTop (𝓝 x) →
      Tendsto (fun n => (k (u (ψ n))).rep (s (u (ψ n)))) atTop (𝓝 (c.rep x)) := by
    intro s x hx
    have hd := (dist_matching (p := fun n => (k (u n)).rep) hr (fun n => (he n).le)
      (fun n => s (u n))).comp hψ.tendsto_atTop
    exact ((c.rep.continuous.tendsto x).comp hx).congr_dist
      (by simpa [dist_comm, Function.comp_def] using hd)
  refine ⟨c, hc, a, b, hab', hL.mem_of_tendsto (lim τ a ha) (Eventually.of_forall fun n => hτ _), ?_⟩
  have h2 : Tendsto (fun n => pn (u (ψ n))) atTop (𝓝 p) :=
    hlim.comp (hu.tendsto_atTop.comp hψ.tendsto_atTop)
  exact tendsto_nhds_unique (lim σ b hb) (by simpa only [hσ] using h2)

/-- A connected set in the box which misses a gap between two lines stays on one side of it. -/
theorem one_side {B : EndBox} (hB : B.valid) {S : Set Sph} (hS : IsPreconnected S) {a b : ℝ}
    (hab : a ≤ b) (hsub : S ⊆ B.F '' {z ∈ EndBox.frame | z.re ≤ a ∨ b ≤ z.re})
    (hsep : ∀ z ∈ EndBox.frame, z.re = a → z.re = b → B.F z ∉ S) :
    S ⊆ B.F '' {z ∈ EndBox.frame | z.re ≤ a} ∨ S ⊆ B.F '' {z ∈ EndBox.frame | b ≤ z.re} := by
  have hfr : IsCompact EndBox.frame := by
    have : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
      ext z; simp [EndBox.frame, Complex.mem_reProdIm, abs_le]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hcl : ∀ T : Set ℂ, IsClosed T → IsClosed (B.F '' (EndBox.frame ∩ T)) := fun T hT =>
    ((hfr.inter_right hT).image_of_continuousOn (hB.1.mono inter_subset_left)).isClosed
  have h1 : IsClosed (B.F '' {z ∈ EndBox.frame | z.re ≤ a}) :=
    hcl {z | z.re ≤ a} (isClosed_le Complex.continuous_re continuous_const)
  have h2 : IsClosed (B.F '' {z ∈ EndBox.frame | b ≤ z.re}) :=
    hcl {z | b ≤ z.re} (isClosed_le continuous_const Complex.continuous_re)
  have hcov : S ⊆ B.F '' {z ∈ EndBox.frame | z.re ≤ a} ∪ B.F '' {z ∈ EndBox.frame | b ≤ z.re} := by
    intro p hp
    obtain ⟨z, ⟨hz, h | h⟩, rfl⟩ := hsub hp
    · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
  have hdis : S ∩ (B.F '' {z ∈ EndBox.frame | z.re ≤ a} ∩ B.F '' {z ∈ EndBox.frame | b ≤ z.re})
      = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, ⟨z, ⟨hz, h⟩, rfl⟩, ⟨z', ⟨hz', h'⟩, hzz⟩⟩
    rw [hB.2.1 hz' hz hzz] at h'
    exact hsep z hz (le_antisymm h (hab.trans h')) (le_antisymm (h.trans hab) h') hp
  by_contra hcon
  obtain ⟨hn1, hn2⟩ := not_or.1 hcon
  obtain ⟨x, hxS, hx⟩ := not_subset.1 hn1
  obtain ⟨y, hyS, hy⟩ := not_subset.1 hn2
  have := isPreconnected_closed_iff.1 hS _ _ h1 h2 hcov
    ⟨y, hyS, (hcov hyS).resolve_right hy⟩ ⟨x, hxS, (hcov hxS).resolve_left hx⟩
  rw [hdis] at this
  exact not_nonempty_empty this

/-- The part of the box before `re = 3/2` is interior to the box. -/
theorem isOpen_front_box {F : BoxData} (hB : F.box.valid) (hI : N11_4.Inner F) (hg : F.fixed.good) :
    IsOpen (F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) (3/2) ∧ |z.im| < 2}) := by
  obtain ⟨r, hr, -, -, hreg⟩ := hI.fixed
  have hro : IsOpen F.fixed.region := hg.2.1.1.2.1.1
  have hfr : IsCompact EndBox.frame := by
    have : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
      ext z; simp [EndBox.frame, Complex.mem_reProdIm, abs_le]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hcl : IsClosed (F.box.F '' (EndBox.frame ∩ {z | 3/2 ≤ z.re})) :=
    ((hfr.inter_right (isClosed_le continuous_const Complex.continuous_re)).image_of_continuousOn
      (hB.1.mono inter_subset_left)).isClosed
  have hfm : ∀ z : ℂ, -1 < z.re → z.re < r → |z.im| < 2 → z ∈ EndBox.frame := fun z h1 h2 h3 =>
    ⟨⟨by linarith, by linarith [hr.2]⟩, by linarith⟩
  have he : F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) (3/2) ∧ |z.im| < 2} =
      F.fixed.region ∩ (F.box.F '' (EndBox.frame ∩ {z | 3/2 ≤ z.re}))ᶜ := by
    rw [hreg]
    ext p
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have h2r : z.re < r := by linarith [hr.1]
      refine ⟨⟨z, ⟨⟨h1, h2r⟩, h3⟩, rfl⟩, ?_⟩
      rintro ⟨z', ⟨hz', h'⟩, hzz⟩
      rw [hB.2.1 hz' (hfm z h1 h2r h3) hzz] at h'
      exact absurd h2 (not_lt.2 h')
    · rintro ⟨⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩, hn⟩
      refine ⟨z, ⟨⟨h1, ?_⟩, h3⟩, rfl⟩
      by_contra h
      exact hn ⟨z, ⟨hfm z h1 h2 h3, not_lt.1 h⟩, rfl⟩
  rw [he]
  exact hro.inter hcl.isOpen_compl

/-- The margin, for one box: the arcs lie in one closed set and the paths before the first `v` in
another, and the two sets are disjoint. -/
theorem margin_core {B : EndBox} (hB : B.valid) {T : Tube} {e : End} {L : ℝ} (hL : 0 < L)
    {K : Set Curve} (hK : compactCurves K)
    (hU : IsOpen (B.F '' {z : ℂ | z.re ∈ Ioo (-1) (3/2) ∧ |z.im| < 2}))
    (hstart : closure (T.patch 0) ⊆ B.F '' {z ∈ EndBox.frame | |z.im| ≤ 2})
    (hbank : ∀ i < T.n, T.patch i ∩ closure half ⊆ e.near (-(4 * L)))
    (hlast : T.patch (T.n - 1) ∩ closure half ⊆ e.near (7 * L))
    (hstaged : ∀ k ∈ K, Disjoint k.trace (closure (e.near (5 * L))))
    (hoff : ∀ k ∈ K, ∀ i, 1 ≤ i → i + 1 < T.n → Disjoint (closure (T.patch i)) k.trace)
    (hstr : ∀ k ∈ K, N11_4.Straight B k) :
    ∃ M P : Set Sph, IsClosed M ∧ IsClosed P ∧ Disjoint M P ∧
      (∀ y : Curve, T.follows y.rev → B.exterior y → y.trace ∩ closure half ⊆ P) ∧
      ∀ c mu : Curve, N11_4R.Crosses B c → c.finish = mu.start →
        Disjoint mu.trace (interior (B.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})) →
        N11_4.startIn K e (20 * L) (15 * L) (c.join mu) → mu.trace ⊆ M := by
  have hfr : IsCompact EndBox.frame := by
    have : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
      ext z; simp [EndBox.frame, Complex.mem_reProdIm, abs_le]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hcl : ∀ S : Set ℂ, IsClosed S → IsClosed (B.F '' (EndBox.frame ∩ S)) := fun S hS =>
    ((hfr.inter_right hS).image_of_continuousOn (hB.1.mono inter_subset_left)).isClosed
  have hinj := hB.2.1
  have hturn : Continuous e.turn := by
    unfold End.turn
    split
    · exact continuous_id
    · exact Lib.N17_2Rev.continuous_exchange
  have hline : ∀ x : ℝ, IsClosed (B.line x) := fun x =>
    hcl {z | z.re = x} (isClosed_eq Complex.continuous_re continuous_const)
  set Ktr : Set Sph := {p | ∃ k ∈ K, ∃ τ σ : unitInterval, τ ≤ σ ∧ k.rep τ ∈ univ ∧ k.rep σ = p}
    with hKtr
  set M3 : Set Sph := {p | ∃ k ∈ K, ∃ τ σ : unitInterval, τ ≤ σ ∧ k.rep τ ∈ B.line (9/4) ∧
    k.rep σ = p} with hM3
  set far : Set Sph := B.F '' (EndBox.frame ∩ {z | 3/2 ≤ z.re ∧ |z.im| ≤ 1}) with hfar
  set near0 : Set Sph := B.F '' (EndBox.frame ∩ {z | z.re ≤ 1/2 ∧ |z.im| ≤ 2}) with hnear0
  set mids : Set Sph := ⋃ i ∈ {i : ℕ | 1 ≤ i ∧ i + 1 < T.n}, closure (T.patch i) with hmids
  set M1 : Set Sph := {p | ¬ low (15 * L) (e.turn p)} with hM1
  set top : Set Sph := {p | ¬ high (4 * L) (e.turn p)} with htop
  have hmemK : ∀ k ∈ K, ∀ σ : unitInterval, k.rep σ ∈ k.trace := fun k _ σ =>
    ⟨σ, σ.2, N17_2Chart.run_coe _ σ⟩
  have hM1c : IsClosed M1 := by
    have : IsOpen {p : Sph | low (15 * L) p} := by
      have h := Lib.N10_9Fin.isOpen_near .bottom (-(15 * L))
      have e1 : End.bottom.near (-(15 * L)) = {p : Sph | low (15 * L) p} := by
        ext p; rw [Lib.N10_9Fin.near_bot, neg_neg]; rfl
      rwa [e1] at h
    exact (this.preimage hturn).isClosed_compl
  have htopc : IsClosed top := (Lib.N10_9Fin.isClosed_not_high (4 * L)).preimage hturn
  have hmidc : IsClosed mids :=
    Set.Finite.isClosed_biUnion ((finite_lt_nat T.n).subset fun i (hi : 1 ≤ i ∧ i + 1 < T.n) =>
      show i < T.n by omega) fun _ _ => isClosed_closure
  have hnear0c : IsClosed near0 :=
    hcl _ ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  have hfarc : IsClosed far :=
    hcl _ ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  refine ⟨M1 ∪ Ktr ∩ (M3 ∪ far), top ∩ (near0 ∪ mids ∪ closure (e.near (7 * L))),
    hM1c.union ((isClosed_after hK isClosed_univ).inter
      ((isClosed_after hK (hline _)).union hfarc)),
    htopc.inter ((hnear0c.union hmidc).union isClosed_closure), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p hM ⟨ht, hP⟩
    rcases hM with h1 | ⟨⟨k, hk, -, σ, -, -, hσ⟩, h3⟩
    · apply h1
      have ht' : ¬ high (4 * L) (e.turn p) := ht
      unfold high at ht'
      obtain ⟨hp, hl⟩ := not_or.1 ht'
      by_cases h0 : e.turn p = pt 0
      · exact Or.inl h0
      · refine Or.inr ⟨hp, ?_⟩
        have : level (e.turn p) ≤ 4 * L := not_lt.1 fun h => hl ⟨h0, h⟩
        linarith
    · have hkt : p ∈ k.trace := hσ ▸ hmemK k hk σ
      rcases hP with (h0 | hm) | hn
      · rcases h3 with ⟨k', hk', τ', σ', hle, hτ', hσ'⟩ | hf
        · obtain ⟨z, ⟨hz, hzr, hzi⟩, hzp⟩ := h0
          obtain ⟨-, h2⟩ := hstr k' hk'
          refine h2 τ' τ'.2 σ' σ'.2 hle (by rwa [N17_2Chart.run_coe]) ⟨z, ⟨hz, ?_, hzi⟩, ?_⟩
          · exact le_trans hzr (by norm_num)
          · rw [N17_2Chart.run_coe, hσ', hzp]
        · obtain ⟨z, ⟨hz, hzr, -⟩, hzp⟩ := h0
          obtain ⟨z', ⟨hz', hzr', -⟩, hzp'⟩ := hf
          have := hinj hz hz' (hzp.trans hzp'.symm)
          subst this
          have h1 : z.re ≤ 1/2 := hzr
          have h2 : 3/2 ≤ z.re := hzr'
          linarith
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hm
        exact Set.disjoint_left.1 (hoff k hk i hi.1 hi.2) hpi hkt
      · exact Set.disjoint_left.1 (hstaged k hk) hkt
          (closure_mono (Lib.N10_9Fin.near_mono (by linarith)) hn)
  · rintro y hfol ⟨-, hext⟩ q ⟨hqy, hqh⟩
    obtain ⟨a, ⟨ha0, han, hamono⟩, hpart⟩ := hfol
    rw [← Lib.N14_1.trace_rev_eq y] at hqy
    obtain ⟨s, hs, hsq⟩ := hqy
    have hcover : ∀ n ≤ T.n, ∀ s ∈ Icc (0 : ℝ) (a n), 0 < n → ∃ i < n, s ∈ Icc (a i) (a (i+1)) := by
      intro n
      induction n with
      | zero => intro _ _ _ h; omega
      | succ n ih =>
        intro hn s hs _
        by_cases h : a n ≤ s
        · exact ⟨n, by omega, h, hs.2⟩
        · rcases Nat.eq_zero_or_pos n with rfl | hpos
          · exact absurd (ha0 ▸ hs.1) h
          · obtain ⟨i, hi, hi'⟩ := ih (by omega) s ⟨hs.1, (not_le.1 h).le⟩ hpos
            exact ⟨i, by omega, hi'⟩
    have hn0 : 0 < T.n := by
      rcases Nat.eq_zero_or_pos T.n with h | h
      · rw [h, ha0] at han; exact absurd han zero_ne_one
      · exact h
    obtain ⟨i, hi, his⟩ := hcover T.n le_rfl s (by rw [han]; exact hs) hn0
    have hmono : ∀ m ≤ T.n, ∀ j ≤ m, a j ≤ a m := by
      intro m
      induction m with
      | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
      | succ m ih =>
        intro hm j hj
        rcases Nat.of_le_succ hj with h | h
        · exact (ih (by omega) j h).trans (hamono m (by omega))
        · rw [h]
    have h0 : 0 ≤ a i := ha0 ▸ hmono i hi.le 0 (Nat.zero_le _)
    have h1 : a (i+1) ≤ 1 := han ▸ hmono T.n le_rfl (i+1) hi
    have hqp : q ∈ T.patch i := by
      apply hpart i hi
      rw [Lib.N15_1.trace_part _ h0 (hamono i hi) h1]
      exact ⟨s, his, hsq⟩
    have hq4 : low (4 * L) (e.turn q) := by
      have h := hbank i hi ⟨hqp, hqh⟩
      change low (-(-(4 * L))) (e.turn q) at h
      rwa [neg_neg] at h
    refine ⟨?_, ?_⟩
    · change ¬ high (4 * L) (e.turn q)
      unfold high
      rcases hq4 with h | ⟨hp, hl⟩
      · rw [h]
        rintro (h' | ⟨h', -⟩)
        · exact (OnePoint.coe_ne_infty _) h'
        · exact h' rfl
      · rintro (h' | ⟨-, h'⟩)
        · exact hp h'
        · linarith
    · by_cases hi0 : i = 0
      · refine Or.inl (Or.inl ?_)
        obtain ⟨z, ⟨hz, hzi⟩, hzq⟩ := hstart (subset_closure (hi0 ▸ hqp))
        refine ⟨z, ⟨hz, ?_, hzi⟩, hzq⟩
        by_contra h
        have hqy' : q ∈ y.trace := by
          rw [← Lib.N14_1.trace_rev_eq y]; exact ⟨s, hs, hsq⟩
        exact Set.disjoint_left.1 hext hqy' ⟨z, ⟨hz, (not_le.1 h).le, hzi⟩, hzq⟩
      by_cases hil : i + 1 < T.n
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, ⟨Nat.one_le_iff_ne_zero.2 hi0, hil⟩,
          subset_closure hqp⟩))
      · have : i = T.n - 1 := by omega
        exact Or.inr (subset_closure (hlast (this ▸ ⟨hqp, hqh⟩)))
  · intro c mu hc hfin hcen ⟨t, ht, hkK, _, h15⟩ p hp
    obtain ⟨s, hs, rfl⟩ := hp
    set g : RawCurve := ⟨fun u => N1_1J.joinF c mu u,
      (N1_1J.continuous_joinF hfin).comp continuous_subtype_val⟩ with hg
    set j := c.join mu with hj
    have hjg : j = Curve.ofRaw g := by
      rw [hj, N1_1J.join_eq]
      exact N17_2Chart.ofFun_eq fun _ => rfl
    have hm : matchCost g j.rep = 0 := by
      rw [← fd_ofRaw, N17_2Chart.ofRaw_rep, ← hjg]
      exact dist_self j
    have hgmu : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
        g ⟨(1 + x)/2, by constructor <;> linarith [hx.1, hx.2]⟩ = mu.run x := by
      intro x hx
      change N1_1J.joinF c mu ((1 + x)/2) = mu.run x
      unfold N1_1J.joinF
      split_ifs with h
      · have hx0 : x = 0 := le_antisymm (by linarith) hx.1
        subst hx0
        rw [show (2 : ℝ) * ((1 + 0)/2) = 1 by norm_num]
        exact hfin
      · congr 1; ring
    set w : unitInterval := ⟨(1 + s)/2, by constructor <;> linarith [hs.1, hs.2]⟩ with hw
    have hgw : g w = mu.run s := hgmu s hs
    obtain ⟨v, hv, himg⟩ := prefix_image hm w
    by_cases htv : t ≤ v
    · refine Or.inl ?_
      have h := h15 v ⟨htv, v.2.2⟩
      rw [N17_2Chart.run_coe j v, ← hv, hgw] at h
      intro h'
      apply h
      change low (-(-(15 * L))) (e.turn (mu.run s))
      rwa [neg_neg]
    have hvt : (v : ℝ) < t := not_le.1 htv
    have ht0 : 0 < t := lt_of_le_of_lt v.2.1 hvt
    set σ : unitInterval := ⟨v / t, div_nonneg v.2.1 ht0.le, (div_le_one ht0).2 hvt.le⟩ with hσ
    set k := j.part 0 t with hk
    have hrep : ∀ x : unitInterval, k.rep x = j.rep (N1_1.scaleI ⟨t, ht⟩ x) := fun x => by
      rw [hk, N1_1.rep_part j ht]; rfl
    have hσv : N1_1.scaleI ⟨t, ht⟩ σ = v := Subtype.ext (mul_div_cancel₀ _ ht0.ne')
    have hkσ : k.rep σ = mu.run s := by rw [hrep, hσv, ← hv, hgw]
    have hktr : mu.run s ∈ Ktr := ⟨k, hkK, σ, σ, le_rfl, mem_univ _, hkσ⟩
    refine Or.inr ⟨hktr, ?_⟩
    by_cases hhit : ∃ τ ≤ σ, k.rep τ ∈ B.line (9/4)
    · obtain ⟨τ, hτ, hτl⟩ := hhit
      exact Or.inl ⟨k, hkK, τ, σ, hτ, hτl, hkσ⟩
    refine Or.inr ?_
    -- the initial part of `k` up to `σ` is that of the joined path up to `w`
    have hkimg : ∀ x ≤ σ, k.rep x ∈ g '' Iic w := fun x hx => by
      rw [himg, hrep]
      refine ⟨_, ?_, rfl⟩
      rw [← hσv]
      exact show (t : ℝ) * x ≤ t * σ from mul_le_mul_of_nonneg_left hx ht0.le
    have hgk : ∀ y ≤ w, ∃ x ≤ σ, k.rep x = g y := fun y hy => by
      have : g y ∈ j.rep '' Iic v := himg ▸ mem_image_of_mem _ hy
      obtain ⟨u, hu, hug⟩ := this
      have hut : (u : ℝ) ≤ t := le_trans hu hvt.le
      refine ⟨⟨u / t, div_nonneg u.2.1 ht0.le, (div_le_one ht0).2 hut⟩,
        show (u : ℝ) / t ≤ v / t from div_le_div_of_nonneg_right hu ht0.le, ?_⟩
      rw [hrep, ← hug]
      exact congrArg _ (Subtype.ext (mul_div_cancel₀ _ ht0.ne'))
    have hk0 : k.rep 0 = c.start := by
      have h0 : k.rep 0 = j.rep 0 := by
        rw [hrep]
        exact congrArg _ (Subtype.ext (mul_zero _))
      obtain ⟨v0, hv0, himg0⟩ := prefix_image hm 0
      have : j.rep 0 ∈ g '' Iic (0 : unitInterval) := by
        rw [himg0]; exact ⟨0, v0.2.1, rfl⟩
      obtain ⟨y, hy, hyj⟩ := this
      have hy0 : y = 0 := le_antisymm hy y.2.1
      rw [h0, ← hyj, hy0]
      change N1_1J.joinF c mu 0 = c.run 0
      unfold N1_1J.joinF
      rw [ite_eq_left (by norm_num), mul_zero]
    obtain ⟨⟨u0, hu0, h4, hstrip⟩, -⟩ := hstr k hkK
    have hsub0 : Icc (0 : ℝ) u0 ⊆ unitInterval := Icc_subset_Icc le_rfl hu0.2
    have hσu : (σ : ℝ) ≤ u0 := by
      by_contra hlt
      have hlt' : u0 ≤ (σ : ℝ) := (not_le.1 hlt).le
      set S := k.run '' Icc 0 u0 with hS
      have hSpre : IsPreconnected S :=
        isPreconnected_Icc.image _ (N17_2Window.continuous_run k).continuousOn
      have hSsub : S ⊆ B.F '' {z ∈ EndBox.frame | z.re ≤ 9/4 ∨ 9/4 ≤ z.re} := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, ⟨hz, -⟩, hzx⟩ := hstrip x hx
        exact ⟨z, ⟨hz, le_total _ _⟩, hzx⟩
      have hmiss : ∀ z ∈ EndBox.frame, z.re = 9/4 → z.re = 9/4 → B.F z ∉ S := by
        rintro z hz hz9 - ⟨x, hx, hxz⟩
        have hxI : x ∈ unitInterval := hsub0 hx
        refine hhit ⟨⟨x, hxI⟩, show x ≤ (σ : ℝ) from hx.2.trans hlt', ?_⟩
        rw [← N17_2Chart.run_coe]
        exact ⟨z, ⟨hz, hz9⟩, hxz.symm⟩
      rcases one_side hB hSpre le_rfl hSsub hmiss with h | h
      · obtain ⟨z, ⟨hz, hzr⟩, hzu⟩ := h ⟨u0, ⟨hu0.1, le_rfl⟩, rfl⟩
        obtain ⟨z', ⟨hz', hz'4⟩, hz'u⟩ := h4
        have := hinj hz hz' (hzu.trans hz'u.symm)
        rw [this, hz'4] at hzr
        norm_num at hzr
      · obtain ⟨z, ⟨hz, hzr⟩, hz0⟩ := h ⟨0, ⟨le_rfl, hu0.1⟩, rfl⟩
        obtain ⟨z', ⟨hz', hz'0⟩, hz'c⟩ := hc.2.1
        have h00 : k.run 0 = c.start := by
          rw [← hk0]; exact N17_2Chart.run_coe k 0
        have := hinj hz hz' (hz0.trans (h00.trans hz'c.symm))
        rw [this, hz'0] at hzr
        norm_num at hzr
    have hstripg : ∀ y ≤ w, g y ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1} := fun y hy => by
      obtain ⟨x, hx, hxg⟩ := hgk y hy
      rw [← hxg, ← N17_2Chart.run_coe]
      exact hstrip x ⟨x.2.1, le_trans (show (x : ℝ) ≤ σ from hx) hσu⟩
    set S := mu.run '' Icc 0 s with hS
    have hSpre : IsPreconnected S :=
      isPreconnected_Icc.image _ (N17_2Window.continuous_run mu).continuousOn
    have hmem : ∀ x ∈ Icc (0 : ℝ) s, mu.run x ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1} := by
      intro x hx
      have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hs.2⟩
      rw [← hgmu x hx1]
      exact hstripg _ (show (1 + x)/2 ≤ (1 + s)/2 by linarith [hx.2])
    have hSsub : S ⊆ B.F '' {z ∈ EndBox.frame | z.re ≤ -1 ∨ 3/2 ≤ z.re} := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, ⟨hz, hzi⟩, hzx⟩ := hmem x hx
      refine ⟨z, ⟨hz, ?_⟩, hzx⟩
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      have hzU : B.F z ∈ B.F '' {z : ℂ | z.re ∈ Ioo (-1) (3/2) ∧ |z.im| < 2} :=
        ⟨z, ⟨⟨not_le.1 h1, not_le.1 h2⟩, hzi.trans one_lt_two⟩, rfl⟩
      have hUsub : B.F '' {z : ℂ | z.re ∈ Ioo (-1) (3/2) ∧ |z.im| < 2} ⊆
          B.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2} := by
        apply image_mono
        rintro z' ⟨⟨h1', h2'⟩, h3'⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, h2'.le, h3'.le⟩
      exact Set.disjoint_left.1 hcen ⟨x, ⟨hx.1, hx.2.trans hs.2⟩, hzx.symm⟩
        (interior_maximal hUsub hU hzU)
    have hsep : ∀ z ∈ EndBox.frame, z.re = -1 → z.re = 3/2 → B.F z ∉ S := by
      intro z _ h1 h2
      rw [h1] at h2
      norm_num at h2
    have hend : mu.run s ∈ B.F '' {z ∈ EndBox.frame | 3/2 ≤ z.re} := by
      rcases one_side hB hSpre (by norm_num) hSsub hsep with h | h
      · obtain ⟨z, ⟨hz, hzr⟩, hz0⟩ := h ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩
        obtain ⟨z', ⟨hz', hz'2⟩, hz'c⟩ := hc.2.2.1
        have := hinj hz hz' (hz0.trans (hfin.symm.trans hz'c.symm))
        rw [this, hz'2] at hzr
        norm_num at hzr
      · exact h ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
    obtain ⟨z, ⟨hz, hzr⟩, hzp⟩ := hend
    obtain ⟨z', ⟨hz', hzi⟩, hzp'⟩ := hmem s ⟨hs.1, le_rfl⟩
    have := hinj hz hz' (hzp.trans hzp'.symm)
    subst this
    exact ⟨z, ⟨hz, hzr, hzi.le⟩, hzp⟩

/-- What the margin uses of the box of a shape. -/
theorem margin_box_facts {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    N11_4.LabelBox (J.box κ).X J.e J.N J.H (J.box κ).F ∧ N11_4.Inner (J.box κ).F ∧
      (∃ n : ℝ, 8 ≤ n ∧ N11_4.Through (J.box κ).X.broad J.e J.L n) ∧
      compactCurves (J.box κ).K ∧ ∀ c ∈ (J.box κ).K,
        N11_4.OffTube J.e 0 (J.box κ).X.broad 1 c ∧ N11_4.Staged J.e J.L c ∧
          N11_4.Straight (J.box κ).X.B c := by
  have hmid : N11_4.LabelBox J.midPiece.X J.e J.N J.H J.midPiece.F ∧ N11_4.Inner J.midPiece.F ∧
      (∃ n : ℝ, 8 ≤ n ∧ N11_4.Through J.midPiece.X.broad J.e J.L n) ∧
      compactCurves J.midPiece.K ∧ ∀ c ∈ J.midPiece.K,
        N11_4.OffTube J.e 0 J.midPiece.X.broad 1 c ∧ N11_4.Staged J.e J.L c ∧
          N11_4.Straight J.midPiece.X.B c := by
    obtain ⟨hc, hm⟩ := hJ.central.midCompact J.i
    exact ⟨hJ.models.midBox J.i, hJ.models.midInner J.i, ⟨8, le_rfl, (hJ.models.midThrough J.i).1⟩,
      hc, fun c hcK => ⟨(hm c hcK).2.2.1, (hm c hcK).2.2.2.2.1, (hm c hcK).2.2.2.2.2⟩⟩
  cases κ with
  | redraw => exact hmid
  | free => exact hmid
  | walk s =>
    obtain ⟨hc, hm⟩ := hJ.central.edgeCompact J.h s hκ
    exact ⟨hJ.models.edgeBox J.h s hκ, hJ.models.edgeInner J.h s hκ,
      ⟨12, by norm_num, hJ.models.edgeThrough J.h s hκ⟩,
      hc, fun c hcK => ⟨(hm c hcK).2.2.1, (hm c hcK).2.2.2.1, (hm c hcK).2.2.2.2⟩⟩

/-- All arcs of all chords of the middle comparison of 11.4 lie in one closed set, all paths before
the first `v` in another, and the two sets are disjoint. -/
theorem margin_sets {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) {κ : Shape} (hκ : J₀.allows κ)
    (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ M P : Set Sph, IsClosed M ∧ IsClosed P ∧ Disjoint M P ∧
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
        ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace ∩ closure half ⊆ P ∧
        ∀ m, x.Arc J₀ J₁ κ m → (zoomEnd J₀.e (x.height₀ J₀ κ) m).trace ⊆ M := by
  obtain ⟨hlb, hin, ⟨n, hn, hth⟩, hK, hmem⟩ := margin_box_facts hE.ok₀ hκ
  obtain ⟨hB, -, -, -, -, -, -, hcr, hgood, -⟩ := hlb.valid
  have hL := hE.ok₀.pos
  have hout : (J₀.box κ).F.outer = (J₀.box κ).X.broad := hlb.outer
  obtain ⟨M, P, hM, hP, hd, hpast, harc⟩ := margin_core (B := (J₀.box κ).F.box)
    (T := (J₀.box κ).F.outer) (e := J₀.e) (K := (J₀.box κ).K) hB hL hK
    (isOpen_front_box hB hin hgood) hin.start
    (fun i hi => by rw [hout] at hi ⊢; exact hth.banks i hi)
    (hout ▸ (hth.ends.2.2.1.trans (Lib.N10_9Fin.near_mono
      (mul_le_mul_of_nonneg_right (by linarith) hL.le))))
    (fun k hk => (hmem k hk).2.1.1)
    (fun k hk i hi1 hi2 => by
      have h := (hmem k hk).1 i hi1 (hout ▸ hi2)
      have e0 : N11_4.patchAt J₀.e 0 (J₀.box κ).X.broad i = (J₀.box κ).X.broad.patch i := by
        unfold N11_4.patchAt
        rw [mul_zero, Real.exp_zero, show dilation 1 = id from funext Lib.N8_1Fin.dilation_one,
          image_id]
      rw [hout, ← e0]
      exact h)
    (fun k hk => hlb.box ▸ (hmem k hk).2.2)
  refine ⟨M, P, hM, hP, hd, fun x hx => ?_⟩
  obtain ⟨-, -, hcross, hfol, hext⟩ := hx.front
  refine ⟨hpast _ hfol hext, fun m hm => harc (x.cross J₀ κ) _ (hcr _ hcross) ?_ hm.center₀
    hm.central₀⟩
  rw [cross_finish hx]
  unfold zoomEnd moveHeight
  refine ((Lib.N6_3OpeningSegment.map_start
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous m).trans ?_).symm
  rw [hm.start, hx.tip]
  rfl

/-- The margin of the middle comparison of 11.4: one positive distance, for all chords and all their
arcs, between the arc and the path before the first `v`, in the coordinates of the first box. -/
theorem margin {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) {κ : Shape} (hκ : J₀.allows κ)
    (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ ε > 0, ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ κ m →
      ∀ p ∈ (zoomEnd J₀.e (x.height₀ J₀ κ) m).trace,
      ∀ q ∈ ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace ∩ closure half, ε ≤ sdist p q := by
  obtain ⟨M, P, hM, hP, hd, h⟩ := margin_sets hE hκ r₀ r₁ ρ N₀ B₀
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings hM.isCompact hP
  refine ⟨δ, hδ, fun x hx m hm p hp q hq => le_trans ?_ (dist_le_sdist p q)⟩
  by_contra hlt
  have h1 : q ∈ Metric.thickening δ M :=
    Metric.mem_thickening_iff.2 ⟨p, (h x hx).2 m hm hp, by rw [dist_comm]; exact not_le.1 hlt⟩
  exact Set.disjoint_left.1 hdis h1 (Metric.self_subset_thickening hδ P ((h x hx).1 hq))

end IGBlueprint.Lib.N11_4F
