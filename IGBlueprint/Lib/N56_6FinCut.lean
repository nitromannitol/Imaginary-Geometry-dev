import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N56_6FinSht
import IGBlueprint.Lib.N56_4FinAcc
import IGBlueprint.Lib.N38_6FinIn
import IGBlueprint.Lib.N38_6FinBack
import IGBlueprint.Lib.N38_6FinOccB
import IGBlueprint.Lib.N29_7FinChart

/-!
# Node 56.6: the disk at a cut of the ray

`Good.base`: the disk map of the past at the cut `s`, with the later path. `exists_nbh`: a flat neighborhood of a contact in which each sheet is
visited on its own side of the cut. `Nbs.acl`: later visits are approached from the side of the later sheets. `Nbs.iff`: near the access the points
with `j` later visits are the contacts with the translate by `j` turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_4Fin (Nbh Crt Ap lgm)
open IGBlueprint.Lib.N56_2Fin (deck_cont exists_flat)
open IGBlueprint.Lib.N29_5Fin (exp_eq_deck exp_deck)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N38_6Fin (Vis step_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {e : PlaneRay} {u v z : ℂ} {s : ℝ} {S B : Set ℂ} {later : ℤ → Prop} {j : ℕ} {F : ℂ ≃ₜ ℂ} {ε δ : ℝ}

/-- The tip of the reciprocal path at the cut. -/
def tp (e : PlaneRay) (s : ℝ) (t : ℝ≥0) : ℂ := radialTip (e.inward s).W t

/-- **The disk map at the cut `s`.** -/
structure Bs (e : PlaneRay) (s : ℝ) : Prop where
  gen : AllGen (e.inward s).W
  ext : Extended (e.inv s) disc (e.domain s)
  val : ∀ t : ℝ≥0, e.inv s (pt (tp e s t)) = pt (e.η (s + t))
  rim : ∀ ζ ∈ circle, e.inv s (pt ζ) ∈ pt '' e.trace s
  dis : Disjoint (e.domain s) (pt '' e.trace s)
  cmp : ∀ G : Region, IsPreconnected G → G ⊆ (pt '' e.trace s)ᶜ → (G ∩ e.domain s).Nonempty → G ⊆ e.domain s
  cl : ∀ t, tp e s t ∈ closure D

namespace Good
variable (G : Good e)
include G

theorem gen : e.generated := G.fine.gen

theorem base (s : ℝ) : Bs e s := by
  have hf := N29_7Fin.ext_inv G.gen s
  have hsub : e.domain s ⊆ (pt '' e.trace s)ᶜ := connectedComponentIn_subset _ _
  refine ⟨N28_1Fin.inward_allGen G.gen s, hf, fun t => step_eq G.gen s t, fun ζ hζ => ?_, Set.disjoint_left.2 fun y h1 h2 => hsub h1 h2,
    fun W h1 h2 h3 => ?_, fun t => N28_1Fin.tip_closure G.gen s t⟩
  · have hb := ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt hζ)
    by_contra hn
    exact N23_1Fin.frontier_component_subset (N28_1Fin.isClosed_pt_trace G.gen s).isOpen_compl _ hb hn
  · obtain ⟨y, h4, h5⟩ := h3
    have h6 : y ∈ connectedComponentIn (pt '' e.trace s)ᶜ pole := h5
    show W ⊆ connectedComponentIn (pt '' e.trace s)ᶜ pole
    rw [connectedComponentIn_eq h6]
    exact h1.subset_connectedComponentIn h4 h2

theorem closed_half (s : ℝ) : IsClosed (e.tipLog '' Iic s) ∧ IsClosed (e.tipLog '' Ici s) := by
  have hp : IsProperMap e.tipLog := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨G.line.cont, ?_⟩
    have h1 : Tendsto (fun s => ‖e.tipLog s‖) (cocompact ℝ) atTop := by
      rw [_root_.cocompact_eq_atBot_atTop]
      refine Tendsto.sup ?_ ?_
      · exact tendsto_atTop_mono (fun s => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp G.line.lo)
      · exact tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_re_le_norm _)) G.line.hi
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]; exact tendsto_norm_atTop_iff_cobounded.1 h1
  exact ⟨hp.isClosedMap _ isClosed_Iic, hp.isClosedMap _ isClosed_Ici⟩

theorem sheet_at {t : ℝ} (h : e.η t = Complex.exp v) : ∃ k : ℤ, e.tipLog t = deck k v := exp_eq_deck ((G.fine.exp t).trans h)

/-- Only finitely many sheets come near a point. -/
theorem finite_sheets (u : ℂ) : ∃ N : Finset ℤ, ∀ v ∈ ball u 1, ∀ k t, e.tipLog t = deck k v → k ∈ N := by
  obtain ⟨a, ha⟩ := (G.line.lo.eventually_lt_atBot (u.re - 1)).exists_forall_of_atBot
  obtain ⟨b, hb⟩ := (G.line.hi.eventually_gt_atTop (u.re + 1)).exists_forall_of_atTop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (f := fun t => (e.tipLog t).im)
    (Complex.continuous_im.comp G.line.cont).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (C + |u.im| + 1)
  refine ⟨Finset.Icc (-n) n, fun v hv k t ht => ?_⟩
  rw [mem_ball, dist_eq_norm] at hv
  have h1 := (Complex.abs_re_le_norm _).trans_lt hv
  have h2 := (Complex.abs_im_le_norm _).trans_lt hv
  have hre : (e.tipLog t).re = v.re := by rw [ht]; simp [deck]
  have him : (e.tipLog t).im = v.im + 2 * π * k := by rw [ht]; simp [deck, fullTurn]
  rw [Complex.sub_re, abs_lt] at h1
  rw [Complex.sub_im, abs_lt] at h2
  have h3 : t ∈ Icc a b := by
    constructor
    · by_contra hc
      have := ha t (not_le.1 hc).le
      simp only [Function.comp] at this; linarith
    · by_contra hc
      have := hb t (not_le.1 hc).le
      simp only [Function.comp] at this; linarith
  have h4 := hC t h3
  rw [Real.norm_eq_abs, abs_le, him] at h4
  have h5 := abs_le.1 (le_refl |u.im|)
  have hπ := Real.pi_gt_three
  have h6 : |(k:ℝ)| ≤ |2 * π * k| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * π)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have h7 : |2 * π * (k:ℝ)| < n := by rw [abs_lt]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h2.1, h2.2]
  have h8 := abs_lt.1 (h6.trans_lt h7)
  have h9 : -(n:ℤ) < k := by have := h8.1; exact_mod_cast this
  have h10 : k < (n:ℤ) := by have := h8.2; exact_mod_cast this
  exact Finset.mem_Icc.2 ⟨h9.le, h10.le⟩

end Good

/-- A flat neighborhood in which each sheet keeps its side of the cut. -/
structure Nbs (e : PlaneRay) (u : ℂ) (s : ℝ) (S : Set ℂ) (later : ℤ → Prop) (F : ℂ ≃ₜ ℂ) (ε : ℝ) : Prop
    extends Nbh u (range e.tipLog) S (pt '' e.trace s) F ε where
  sht : ∀ v, F v ∈ ball (0:ℂ) ε → ∀ k t, e.tipLog t = deck k v → (later k → s < t) ∧ (¬ later k → t < s)

theorem exists_nbh (G : Good e) (Q : Sd e u s S B later j) : ∃ F ε, Nbs e u s S later F ε := by
  obtain ⟨S', hS⟩ := Q.side
  obtain ⟨F, F0, FL, FS⟩ := exists_flat G.line hS Q.on
  obtain ⟨c1, c2⟩ := G.closed_half s
  obtain ⟨N, hN⟩ := G.finite_sheets u
  have F0' : F.symm 0 = u := by rw [← F0, F.symm_apply_apply]
  have hd : ∀ k : ℤ, Tendsto (fun v => deck k v) (𝓝 u) (𝓝 (deck k u)) := fun k => (deck_cont _).tendsto u
  have h1 : ∀ᶠ v in 𝓝 u, ∀ k ∈ N, (later k → deck k v ∉ e.tipLog '' Iic s) ∧ (¬ later k → deck k v ∉ e.tipLog '' Ici s) := by
    refine (eventually_all_finset N).2 fun k hk => ?_
    by_cases hl : later k
    · filter_upwards [(hd k).eventually_mem (c1.isOpen_compl.mem_nhds fun ⟨t, h1, h2⟩ => absurd (Q.new k t hl h2) (not_lt.2 h1))]
        with v hv using ⟨fun _ => hv, fun h => absurd hl h⟩
    · filter_upwards [(hd k).eventually_mem (c2.isOpen_compl.mem_nhds fun ⟨t, h1, h2⟩ => absurd (Q.pre k t hl h2) (not_lt.2 h1))]
        with v hv using ⟨fun h => absurd h hl, fun _ => hv⟩
  have h2 : ∀ᶠ y in 𝓝 (0:ℂ), F.symm y ∈ ball u 1 ∧ ∀ k ∈ N, (later k → deck k (F.symm y) ∉ e.tipLog '' Iic s) ∧
      (¬ later k → deck k (F.symm y) ∉ e.tipLog '' Ici s) := by
    have : Tendsto F.symm (𝓝 0) (𝓝 u) := by have := F.symm.continuous.tendsto 0; rwa [F0'] at this
    exact this.eventually ((show ∀ᶠ v in 𝓝 u, v ∈ ball u 1 from ball_mem_nhds u one_pos).and h1)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have hN : ∀ v, F v ∈ ball (0:ℂ) ε → v ∈ ball u 1 ∧ ∀ k t, e.tipLog t = deck k v → (later k → s < t) ∧ (¬ later k → t < s) :=
    fun v hv => by
      have h4 := h3 hv
      rw [F.symm_apply_apply] at h4
      refine ⟨h4.1, fun k t ht => ?_⟩
      have h5 := h4.2 k (hN v h4.1 k t ht)
      exact ⟨fun h => not_le.1 fun h' => h5.1 h ⟨t, h', ht⟩, fun h => not_le.1 fun h' => h5.2 h ⟨t, h', ht⟩⟩
  have hreal : ∀ v, v ∈ range e.tipLog ↔ (F v).im = 0 := fun v => by
    constructor
    · intro h
      obtain ⟨x, hx⟩ := FL.subset (mem_image_of_mem F h)
      rw [← hx]; exact Complex.ofReal_im x
    · intro h
      obtain ⟨y, hy, e⟩ := FL.superset (⟨(F v).re, Complex.ext rfl h.symm⟩ : F v ∈ range fun x : ℝ => (x : ℂ))
      exact F.injective e ▸ hy
  refine ⟨F, ε, ⟨hε, F0, hreal, FS, fun v hv => ⟨(hN v hv).1, ?_, fun h => ?_⟩⟩, fun v hv => (hN v hv).2⟩
  · rintro ⟨r, rfl⟩
    have h6 := ((hN _ hv).2 0 r (deck_z _).symm).2 Q.old
    exact ⟨_, .inr ⟨r, h6.le, rfl⟩, by rw [G.fine.exp]⟩
  · rintro ⟨y, h4 | ⟨r, hr, rfl⟩, h5⟩
    · exact Complex.exp_ne_zero v ((OnePoint.coe_injective h5).symm.trans h4)
    · obtain ⟨k, hk⟩ := G.sheet_at (OnePoint.coe_injective h5)
      by_cases hl : later k
      · exact absurd (((hN v hv).2 k r hk).1 hl) (not_lt.2 hr)
      · exact Q.out k r hl (by rwa [hk, deck_nn])

/-- **A later visit is approached from the side.** -/
theorem Nbs.acl (N : Nbs e u s S later F ε) (G : Good e) (Q : Sd e u s S B later j) (hv : F v ∈ ball (0:ℂ) ε)
    {k : ℤ} (hk : later k) {r : ℝ≥0} (hr : 0 < r) (h : e.tipLog (s + r) = deck k v) : tp e s r ∈ closure (Ap (e.inv s) S F ε) := by
  have bs := G.base s
  rw [mem_closure_iff_nhds]
  intro O hO
  have h1 : ContinuousAt (fun q : ℝ => tp e s q.toNNReal) (r:ℝ) := bs.gen.tip0.continuousAt.comp continuous_real_toNNReal.continuousAt
  have h2 : ContinuousAt (fun q : ℝ => F (deck (-k) (e.tipLog (s + q)))) (r:ℝ) :=
    (F.continuous.comp ((deck_cont (-k)).comp (G.line.cont.comp (continuous_const.add continuous_id)))).continuousAt
  have h3 := (h1.eventually_mem (by rw [Real.toNNReal_coe]; exact hO)).and ((h2.eventually_mem (by
    rw [h, deck_nn]; exact isOpen_ball.mem_nhds hv)).and (Ioi_mem_nhds (NNReal.coe_pos.2 hr)))
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have h5 : ∃ q ∈ Ioo (r:ℝ) (r + η), ¬ (0 ≤ q ∧ radialTip (e.inward s).W q.toNNReal ∈ circle) := by
    by_contra hc
    push Not at hc
    have h6 := measure_mono_null (show Ioo (r:ℝ) (r + η) ⊆ _ from fun q hq => hc q hq) (N38_6Fin.occStep _ bs.gen)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h6
    linarith
  obtain ⟨q, hq, h5⟩ := h5
  obtain ⟨h6, h7, h8⟩ := h4 (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  have h8 : 0 < q := h8
  have hD : tp e s q.toNNReal ∈ D := (N28_1Fin.closure_D_cases (bs.cl _)).resolve_right fun h => h5 ⟨h8.le, h⟩
  have h9 := N28_1Fin.notMem_trace_of_tip G.gen hD
  rw [Real.coe_toNNReal _ h8.le] at h9
  have h10 : pt (Complex.exp (deck (-k) (e.tipLog (s + q)))) = pt (e.η (s + q)) := by rw [exp_deck, G.fine.exp]
  refine ⟨_, h6, bs.cl _, deck (-k) (e.tipLog (s + q)), ⟨Q.inn k _ hk fun hc => h9 ?_, h7⟩, ?_⟩
  · obtain ⟨y, hy, he⟩ := (N.near _ h7).2.1 hc
    rw [h10] at he
    exact OnePoint.coe_injective he ▸ hy
  · rw [bs.val, Real.coe_toNNReal _ h8.le]; exact h10

/-- A later visit of a point of the old sheet is on the circle. -/
theorem Nbs.circ (N : Nbs e u s S later F ε) (G : Good e) (hv : F v ∈ ball (0:ℂ) ε) (hvL : v ∈ range e.tipLog)
    {k : ℤ} {r : ℝ≥0} (h : e.tipLog (s + r) = deck k v) : tp e s r ∈ circle ∧ e.inv s (pt (tp e s r)) = pt (Complex.exp v) := by
  have bs := G.base s
  have h1 : e.inv s (pt (tp e s r)) = pt (Complex.exp v) := by rw [bs.val, ← G.fine.exp, h, exp_deck]
  refine ⟨(N28_1Fin.closure_D_cases (bs.cl r)).resolve_left fun hD => ?_, h1⟩
  have h2 := bs.ext.1.2.2.1.mapsTo ⟨_, hD, rfl⟩
  rw [h1] at h2
  exact Set.disjoint_left.1 bs.dis h2 ((N.near v hv).2.1 hvL)

/-- **The chart at a later visit.** -/
theorem Nbs.chart (N : Nbs e u s S later F ε) (G : Good e) (Q : Sd e u s S B later j) {k : ℤ} (hk : later k) {r : ℝ≥0}
    (h : e.tipLog (s + r) = deck k u) : ∃ δ, Crt (e.inv s) u (tp e s r) (range e.tipLog) S F ε δ := by
  have bs := G.base s
  have h0 : F u ∈ ball (0:ℂ) ε := by rw [N.zero]; exact mem_ball_self N.pos
  have hr : 0 < r := by have := Q.new k _ hk h; exact_mod_cast (by linarith : (0:ℝ) < r)
  obtain ⟨h1, h2⟩ := N.circ G h0 Q.on h
  exact N.toNbh.exists_chart bs.ext bs.dis bs.rim bs.cmp h1 h2 (N.acl G Q h0 hk hr h)

/-- **Later visits and contacts.** -/
theorem Nbs.iff (N : Nbs e u s S later F ε) (G : Good e) (Q : Sd e u s S B later j)
    (C : Crt (e.inv s) u z (range e.tipLog) S F ε δ) {ζ : ℂ} (hζ : ζ ∈ circle ∩ ball z δ) :
    ζ ∈ Lv (e.inward s).W j ↔ lgm u (e.inv s (pt ζ)) ∈ B := by
  have bs := G.base s
  have hD : circle ⊆ closure D := by rw [N74_1Full.closure_D]; exact sphere_subset_closedBall
  obtain ⟨h1, h2⟩ := C.val ζ ⟨hD hζ.1, hζ.2⟩
  have h3 := C.out ζ hζ
  set v := lgm u (e.inv s (pt ζ)) with hv
  have h0 : tp e s 0 = cis ((e.inward s).W 0) := N38_6Fin.tip_zero bs.gen
  constructor
  · rintro ⟨-, hs, t, ht, htz⟩
    have hX : ∀ i, e.η (s + t i) = Complex.exp v := fun i => OnePoint.coe_injective (by
      have := bs.val (t i); rw [show tp e s (t i) = ζ from htz i, h1] at this; exact this.symm)
    choose k hk using fun i => G.sheet_at (hX i)
    have hkl : ∀ i, later (k i) := fun i => by
      by_contra h
      have := (N.sht v h2 _ _ (hk i)).2 h
      linarith [(t i).coe_nonneg]
    have hinj : Function.Injective k := fun i i' h => ht.injective (NNReal.coe_injective (by
      have := G.time_eq (hk i) (by rw [hk i', h]); linarith))
    refine Q.many v h3 (Finset.univ.image k) (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]) fun i hi => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨hkl i, _, hk i⟩
  · intro hB
    obtain ⟨A, hA, h4⟩ := Q.less v h3 hB
    have h5 : ∀ k, ∃ r : ℝ≥0, k ∈ A → 0 < r ∧ e.tipLog (s + r) = deck k v := fun k => by
      by_cases hk : k ∈ A
      · obtain ⟨hl, r, hr⟩ := h4 k hk
        have h6 := (N.sht v h2 k r hr).1 hl
        refine ⟨⟨r - s, by linarith⟩, fun _ => ⟨NNReal.coe_pos.1 (show (0:ℝ) < r - s by linarith), ?_⟩⟩
        show e.tipLog (s + (r - s)) = _
        rw [add_sub_cancel]; exact hr
      · exact ⟨0, fun h => absurd h hk⟩
    choose r hr using h5
    have htip : ∀ k ∈ A, tp e s (r k) = ζ := fun k hk => by
      obtain ⟨h6, h7⟩ := N.circ G h2 h3 (hr k hk).2
      exact C.uniq ζ hζ _ h6 (h7.trans h1.symm) (N.acl G Q h2 (h4 k hk).1 (hr k hk).1 (hr k hk).2)
    have hinj : InjOn r A := fun k hk k' hk' h => by
      by_contra hne
      exact Good.time_ne hne (hr k hk).2 (hr k' hk').2 (by rw [h])
    have hcard : (A.image r).card = j := by rw [Finset.card_image_of_injOn hinj, hA]
    refine ⟨hζ.1, fun h => ?_, (A.image r).orderEmbOfFin hcard, ((A.image r).orderEmbOfFin hcard).strictMono, fun i => ?_⟩
    · have h6 := bs.val 0
      rw [h0, ← h, h1, NNReal.coe_zero, add_zero] at h6
      obtain ⟨k, hk⟩ := G.sheet_at (OnePoint.coe_injective h6).symm
      by_cases hl : later k
      · exact lt_irrefl _ ((N.sht v h2 k s hk).1 hl)
      · exact lt_irrefl _ ((N.sht v h2 k s hk).2 hl)
    · obtain ⟨k, hk, h⟩ := Finset.mem_image.1 ((A.image r).orderEmbOfFin_mem hcard i)
      rw [← h]; exact htip k hk

end IGBlueprint.Lib.N56_6Fin
