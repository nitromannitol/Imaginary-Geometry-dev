import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_ArcSample

/-! Node 27.1, piece 13h: countable formulas for the conditions of a trial, stated for a passage
whose positions and lifted arguments are read from the sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace ReadFormulas

/-- The passage `a` around `z` is read by the clocks `T`, the positions `P` and the arguments
`A`. -/
structure Sees (a : Passage) (z : ℂ) (T : ℕ → ℝ) (P : ℝ → ℂ) (A : ℝ → ℝ → ℝ) : Prop where
  live : ∀ t, t ∈ a.I ↔ ∃ m, t ≤ T m
  sample : liveSample a z
  pos : ∀ t ∈ a.I, a.pos t = P t
  arg : ∀ s t, s < t → t ∈ a.I → a.arg s t = A s t

/-- The radius number `k`. -/
def r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem r_pos (k : ℕ) : 0 < r k := by unfold r; positivity

theorem exists_r {e : ℝ} (he : 0 < e) : ∃ k, r k < e :=
  exists_nat_one_div_lt he

variable {a b : Passage} {z w : ℂ} {Ta Tb : ℕ → ℝ} {Pa Pb : ℝ → ℂ} {Aa Ab : ℝ → ℝ → ℝ}

theorem Sees.Iic_sub (h : Sees a z Ta Pa Aa) {t : ℝ} (ht : t ∈ a.I) : Iic t ⊆ a.I :=
  h.sample.2.2.1 t ht

theorem Sees.cont (h : Sees a z Ta Pa Aa) : ContinuousOn a.pos a.I := h.sample.2.2.2.1

theorem Sees.arc (h : Sees a z Ta Pa Aa) {t : ℝ} (ht : t ∈ a.I) : a.localArc t :=
  (h.sample.2.2.2.2.2 t ht).2

/-- A lower bound on rationals pushed into the domain holds on the whole image of the push. -/
theorem clamp_all {g : ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn g S) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hS : ∀ x, φ x ∈ S) {δ : ℝ} (h : ∀ q : ℚ, δ ≤ g (φ q)) (x : ℝ) :
    δ ≤ g (φ x) :=
  Rat.denseRange_cast.induction_on (p := fun x => δ ≤ g (φ x)) x
    (isClosed_le continuous_const (hg.comp_continuous hφ hS)) h

theorem Iic_all {g : ℝ → ℝ} {c : ℝ} (hg : ContinuousOn g (Iic c)) {δ : ℝ}
    (h : ∀ q : ℚ, δ ≤ g (min c q)) {x : ℝ} (hx : x ≤ c) : δ ≤ g x := by
  have := clamp_all (φ := fun y => min c y) hg (continuous_const.min continuous_id)
    (fun _ => mem_Iic.2 (min_le_left _ _)) h x
  simpa [min_eq_right hx] using this

theorem Icc_all {g : ℝ → ℝ} {c e : ℝ} (hg : ContinuousOn g (Icc c e)) {δ : ℝ}
    (h : ∀ q : ℚ, δ ≤ g (max c (min e q))) {x : ℝ} (hx : x ∈ Icc c e) : δ ≤ g x := by
  have hce : c ≤ e := hx.1.trans hx.2
  have := clamp_all (φ := fun y => max c (min e y)) hg
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _, max_le hce (min_le_left _ _)⟩) h x
  simpa [min_eq_right hx.2, max_eq_right hx.1] using this

theorem clamp_mem {c e : ℝ} (h : c ≤ e) (x : ℝ) : max c (min e x) ∈ Icc c e :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Positive distance from a point to the image of a set, pointwise. -/
theorem notMem_closure_image {X : Type*} {f : X → ℂ} {S : Set X} {y : ℂ} :
    y ∉ closure (f '' S) ↔ ∃ k, ∀ x ∈ S, r k ≤ dist y (f x) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨e, he, h⟩ := h
    obtain ⟨k, hk⟩ := exists_r he
    exact ⟨k, fun x hx => hk.le.trans (h _ (mem_image_of_mem f hx))⟩
  · rintro ⟨k, hk⟩ h
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := h (r k) (r_pos k)
    exact absurd (hk x hx) (not_le.2 hlt)

theorem Sees.contP (h : Sees a z Ta Pa Aa) {S : Set ℝ} (hS : S ⊆ a.I) : ContinuousOn Pa S :=
  (h.cont.mono hS).congr fun t ht => (h.pos t (hS ht)).symm

theorem Sees.contDist (h : Sees a z Ta Pa Aa) {S : Set ℝ} (hS : S ⊆ a.I) (y : ℂ) :
    ContinuousOn (fun x => dist y (Pa x)) S :=
  fun x hx => Filter.Tendsto.dist tendsto_const_nhds (h.contP hS x hx)

theorem contOn_dist {α : Type*} [TopologicalSpace α] {f g : α → ℂ} {S : Set α}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => dist (f x) (g x)) S := fun x hx => (hf x hx).dist (hg x hx)

/-! ### Isolation and freshness -/

def IsoF (P : ℝ → ℂ) (T s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, ∀ q : ℚ,
    r K ≤ dist (P s) (P (min (min T (s - r k)) q)) ∧
      (s + r k ≤ T → r K ≤ dist (P s) (P (max (s + r k) (min T q))))

theorem iso_iff (h : Sees a z Ta Pa Aa) {T s : ℝ} (hT : T ∈ a.I) (hs : s < T) :
    a.isolatedIn (a.I ∩ Iic T) s ↔ IsoF Pa T s := by
  have hsI : s ∈ a.I := h.Iic_sub hT hs.le
  have hsub : Iic T ⊆ a.I := h.Iic_sub hT
  have hJ : a.I ∩ Iic T = Iic T := inter_eq_self_of_subset_right hsub
  unfold Passage.isolatedIn
  rw [hJ]
  constructor
  · rintro ⟨-, -, hN⟩ k
    obtain ⟨K, hK⟩ := notMem_closure_image.1 (hN (ball s (r k)) (ball_mem_nhds _ (r_pos k)))
    refine ⟨K, fun q => ?_⟩
    have key : ∀ x ≤ T, r k ≤ |x - s| → r K ≤ dist (Pa s) (Pa x) := by
      intro x hx hxs
      have := hK x ⟨hx, fun hm => by
        rw [Metric.mem_ball, Real.dist_eq] at hm
        exact absurd hxs (not_le.2 hm)⟩
      rwa [h.pos s hsI, h.pos x (hsub hx)] at this
    constructor
    · have hx : min (min T (s - r k)) q ≤ s - r k := (min_le_left _ _).trans (min_le_right _ _)
      refine key _ ((min_le_left _ _).trans (min_le_left _ _)) ?_
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · intro hkT
      refine key _ (max_le hkT (min_le_left _ _)) ?_
      have hx : s + r k ≤ max (s + r k) (min T q) := le_max_left _ _
      exact le_trans (by linarith) (le_abs_self _)
  · intro hF
    refine ⟨h.arc hsI, hs.le, fun N hN => ?_⟩
    obtain ⟨e, he, hsub'⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨k, hk⟩ := exists_r he
    obtain ⟨K, hK⟩ := hF k
    refine notMem_closure_image.2 ⟨K, fun x hx => ?_⟩
    obtain ⟨hxT, hxN⟩ := hx
    have hxT' : x ≤ T := hxT
    rw [h.pos s hsI, h.pos x (hsub hxT')]
    have hfar : r k ≤ |x - s| := by
      by_contra hc
      exact hxN (hsub' (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (not_le.1 hc).trans hk))
    rcases le_abs'.1 hfar with hl | hr
    · have hc : x ≤ min T (s - r k) := le_min hxT' (by linarith)
      exact Iic_all (g := fun y => dist (Pa s) (Pa y))
        (h.contDist ((Iic_subset_Iic.2 (min_le_left _ _)).trans hsub) _) (fun q => (hK q).1) hc
    · have hkT : s + r k ≤ T := by linarith
      exact Icc_all (g := fun y => dist (Pa s) (Pa y)) (h.contDist (fun y hy => hsub hy.2) _)
        (fun q => (hK q).2 hkT) ⟨by linarith, hxT'⟩

def FreshF (P : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, ∀ q : ℚ, r K ≤ dist (P t) (P (min (t - r k) q))

theorem fresh_iff (h : Sees b w Tb Pb Ab) {t : ℝ} (ht : t ∈ b.I) :
    b.fresh t ↔ FreshF Pb t := by
  have hsub : Iic t ⊆ b.I := h.Iic_sub ht
  have hJ : b.I ∩ Iic t = Iic t := inter_eq_self_of_subset_right hsub
  unfold Passage.fresh Passage.isolatedIn
  rw [hJ]
  constructor
  · rintro ⟨-, -, hN⟩ k
    obtain ⟨K, hK⟩ := notMem_closure_image.1 (hN (ball t (r k)) (ball_mem_nhds _ (r_pos k)))
    refine ⟨K, fun q => ?_⟩
    have hr := r_pos k
    have hx : min (t - r k) q ≤ t - r k := min_le_left _ _
    have hxt : min (t - r k) q ≤ t := by linarith
    have := hK _ ⟨hxt, fun hm => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
      linarith [hm.1]⟩
    rwa [h.pos t ht, h.pos _ (hsub hxt)] at this
  · intro hF
    refine ⟨h.arc ht, le_refl t, fun N hN => ?_⟩
    obtain ⟨e, he, hsub'⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨k, hk⟩ := exists_r he
    obtain ⟨K, hK⟩ := hF k
    refine notMem_closure_image.2 ⟨K, fun x hx => ?_⟩
    obtain ⟨hxt, hxN⟩ := hx
    have hxt' : x ≤ t := hxt
    rw [h.pos t ht, h.pos x (hsub hxt')]
    have hfar : x ≤ t - r k := by
      by_contra hc
      exact hxN (hsub' (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [not_le.1 hc], by linarith⟩))
    have hr := r_pos k
    exact Iic_all (g := fun y => dist (Pb t) (Pb y))
      (h.contDist ((Iic_subset_Iic.2 (by linarith)).trans hsub) _) hK hfar

/-! ### The two arcs are disjoint -/

def DisjF (Pa Pb : ℝ → ℂ) (T t : ℝ) : Prop :=
  ∀ n m : ℕ, -(n : ℝ) ≤ t - r m → -(n : ℝ) ≤ T → ∃ K : ℕ, ∀ q q' : ℚ,
    r K ≤ dist (Pb (max (-(n : ℝ)) (min (t - r m) q))) (Pa (max (-(n : ℝ)) (min T q')))

theorem disj_iff (ha : Sees a z Ta Pa Aa) (hb : Sees b w Tb Pb Ab) {T t : ℝ} (hT : T ∈ a.I)
    (ht : t ∈ b.I) :
    Disjoint (b.pos '' (b.I ∩ Iio t)) (a.pos '' (a.I ∩ Iic T)) ↔ DisjF Pa Pb T t := by
  have hsa : Iic T ⊆ a.I := ha.Iic_sub hT
  have hsb : Iic t ⊆ b.I := hb.Iic_sub ht
  have hJa : a.I ∩ Iic T = Iic T := inter_eq_self_of_subset_right hsa
  have hJb : b.I ∩ Iio t = Iio t :=
    inter_eq_self_of_subset_right (Iio_subset_Iic_self.trans hsb)
  rw [hJa, hJb]
  constructor
  · intro hd n m hm hn
    have hr := r_pos m
    set I := Icc (-(n : ℝ)) (t - r m) with hI
    set J := Icc (-(n : ℝ)) T with hJ
    have hIb : I ⊆ b.I := fun x hx => hsb (show x ≤ t by linarith [hx.2])
    have hJa' : J ⊆ a.I := fun x hx => hsa hx.2
    have hcont : ContinuousOn (fun p : ℝ × ℝ => dist (Pb p.1) (Pa p.2)) (I ×ˢ J) :=
      contOn_dist ((hb.contP hIb).comp continuousOn_fst fun p hp => hp.1)
        ((ha.contP hJa').comp continuousOn_snd fun p hp => hp.2)
    have hpos : ∀ p ∈ I ×ˢ J, (0 : ℝ) < dist (Pb p.1) (Pa p.2) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hxt : x < t := by have := hx.2; linarith
      refine dist_pos.2 fun he => ?_
      refine Set.disjoint_left.1 hd (mem_image_of_mem b.pos (show x ∈ Iio t from hxt)) ?_
      refine ⟨y, hy.2, ?_⟩
      rw [ha.pos y (hJa' hy), hb.pos x (hIb hx)]
      exact he.symm
    obtain ⟨e, he, hle⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hcont hpos
    obtain ⟨K, hK⟩ := exists_r he
    exact ⟨K, fun q q' => hK.le.trans (hle (_, _) ⟨clamp_mem hm _, clamp_mem hn _⟩)⟩
  · intro hF
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxt : x < t := hx
    have hyT : y ≤ T := hy
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-x) (-y))
    have hnx : -(n : ℝ) ≤ x := by linarith [le_max_left (-x) (-y)]
    have hny : -(n : ℝ) ≤ y := by linarith [le_max_right (-x) (-y)]
    obtain ⟨m, hm⟩ := exists_r (sub_pos.2 hxt)
    have hxm : x ∈ Icc (-(n : ℝ)) (t - r m) := ⟨hnx, by linarith⟩
    have hyn : y ∈ Icc (-(n : ℝ)) T := ⟨hny, hyT⟩
    obtain ⟨K, hK⟩ := hF n m (hxm.1.trans hxm.2) (hyn.1.trans hyn.2)
    have hr := r_pos m
    have hIb : Icc (-(n : ℝ)) (t - r m) ⊆ b.I := fun x hx => hsb (show x ≤ t by linarith [hx.2])
    have hJa' : Icc (-(n : ℝ)) T ⊆ a.I := fun x hx => hsa hx.2
    have h1 : ∀ q' : ℚ, r K ≤ dist (Pb x) (Pa (max (-(n : ℝ)) (min T q'))) := fun q' =>
      Icc_all (g := fun x => dist (Pb x) (Pa (max (-(n : ℝ)) (min T q'))))
        (contOn_dist (hb.contP hIb) continuousOn_const) (fun q => hK q q') hxm
    have h2 : r K ≤ dist (Pb x) (Pa y) :=
      Icc_all (g := fun y => dist (Pb x) (Pa y)) (ha.contDist hJa' _) h1 hyn
    rw [← hb.pos x (hIb hxm), ← ha.pos y (hJa' hyn), hxy, dist_self] at h2
    exact absurd h2 (not_le.2 (r_pos K))

/-! ### The incoming arc stays in a ball -/

def SubF (P : ℝ → ℂ) (t : ℝ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∃ K : ℕ, ∀ q : ℚ, dist (P (min t q)) c ≤ ρ - r K

theorem sub_iff (hb : Sees b w Tb Pb Ab) {t ρ : ℝ} {c : ℂ} (ht : t ∈ b.I) (hρ : 0 < ρ) :
    b.earlier t ⊆ ball c ρ ↔ SubF Pb t c ρ := by
  have hsb : Iic t ⊆ b.I := hb.Iic_sub ht
  have hJ : b.I ∩ Iic t = Iic t := inter_eq_self_of_subset_right hsb
  unfold Passage.earlier
  rw [hJ]
  constructor
  · intro h
    obtain ⟨r', hr', hsub⟩ := exists_pos_lt_subset_ball hρ isClosed_closure h
    obtain ⟨K, hK⟩ := exists_r (sub_pos.2 hr'.2)
    refine ⟨K, fun q => ?_⟩
    have hx : min t (q : ℝ) ≤ t := min_le_left _ _
    have := hsub (subset_closure (mem_image_of_mem b.pos (show min t (q : ℝ) ∈ Iic t from hx)))
    rw [Metric.mem_ball, hb.pos _ (hsb hx)] at this
    linarith
  · rintro ⟨K, hK⟩
    have hsub : b.pos '' Iic t ⊆ closedBall c (ρ - r K) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxt : x ≤ t := hx
      rw [Metric.mem_closedBall, hb.pos x (hsb hxt)]
      have := Iic_all (g := fun y => -dist (Pb y) c) (c := t) (δ := -(ρ - r K))
        (contOn_dist (hb.contP hsb) continuousOn_const).neg (fun q => neg_le_neg (hK q)) hxt
      linarith
    refine (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball ?_)
    have := r_pos K
    linarith

/-! ### Straightening chart -/

def StraightF (f : Flattening) (P : ℝ → ℂ) (T s : ℝ) : Prop :=
  f.F (P s) = 0 ∧ ∃ k : ℕ, s + r k ≤ T ∧
    (∀ q : ℚ, |(q : ℝ) - s| < r k → (f.F (P q)).im = 0) ∧
    ∀ q q' : ℚ, |(q : ℝ) - s| < r k → |(q' : ℝ) - s| < r k → (q : ℝ) < q' →
      (f.F (P q)).re < (f.F (P q')).re

theorem straight_iff (ha : Sees a z Ta Pa Aa) {f : Flattening} (hf : PairLift univ f.F f.L)
    {T s : ℝ} (hT : T ∈ a.I) (hs : s < T) : f.straight a s ↔ StraightF f Pa T s := by
  have hsI : s ∈ a.I := ha.Iic_sub hT hs.le
  have hmem : ∀ k, s + r k ≤ T → ∀ x : ℝ, |x - s| < r k → x ∈ a.I := by
    intro k hk x hx
    rw [abs_lt] at hx
    exact ha.Iic_sub hT (show x ≤ T by linarith [hx.2])
  unfold Flattening.straight StraightF
  constructor
  · rintro ⟨-, h0, N, hN, hmono, him⟩
    refine ⟨by rwa [← ha.pos s hsI], ?_⟩
    obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨k, hk⟩ := exists_r (lt_min he (sub_pos.2 hs))
    have hkT : s + r k ≤ T := by linarith [min_le_right e (T - s)]
    have hin : ∀ q : ℚ, |(q : ℝ) - s| < r k → (q : ℝ) ∈ N := fun q hq =>
      hsub (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hq.trans (hk.trans_le (min_le_left _ _)))
    refine ⟨k, hkT, fun q hq => ?_, fun q q' hq hq' hlt => ?_⟩
    · rw [← ha.pos _ (hmem k hkT _ hq)]; exact him _ (hin q hq)
    · rw [← ha.pos _ (hmem k hkT _ hq), ← ha.pos _ (hmem k hkT _ hq')]
      exact hmono (hin q hq) (hin q' hq') hlt
  · rintro ⟨h0, k, hkT, him, hmono⟩
    have hr := r_pos k
    refine ⟨hf, by rwa [ha.pos s hsI], Ioo (s - r k) (s + r k),
      Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    set N := Ioo (s - r k) (s + r k) with hNdef
    have habs : ∀ x ∈ N, |x - s| < r k := fun x hx => by
      rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hNI : N ⊆ a.I := fun x hx => hmem k hkT x (habs x hx)
    have hcont : ContinuousOn (fun x => f.F (a.pos x)) N :=
      f.F.continuous.comp_continuousOn (ha.cont.mono hNI)
    have hre : ContinuousOn (fun x => (f.F (a.pos x)).re) N :=
      Complex.continuous_re.comp_continuousOn hcont
    have him' : ContinuousOn (fun x => (f.F (a.pos x)).im) N :=
      Complex.continuous_im.comp_continuousOn hcont
    have hz : ∀ x ∈ N, (f.F (a.pos x)).im = 0 := by
      have heq : EqOn (fun x => (f.F (a.pos x)).im) (fun _ => 0) (N ∩ range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨hx, q, rfl⟩
        show (f.F (a.pos q)).im = 0
        rw [ha.pos _ (hNI hx)]; exact him q (habs _ hx)
      intro x hx
      exact heq.of_subset_closure him' continuousOn_const inter_subset_left
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) hx
    have hrat : ∀ q q' : ℚ, (q : ℝ) ∈ N → (q' : ℝ) ∈ N → (q : ℝ) < q' →
        (f.F (a.pos q)).re < (f.F (a.pos q')).re := fun q q' hq hq' hlt => by
      rw [ha.pos _ (hNI hq), ha.pos _ (hNI hq')]
      exact hmono q q' (habs _ hq) (habs _ hq') hlt
    refine ⟨fun x hx y hy hxy => ?_, hz⟩
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    obtain ⟨q', hqq', hq'y⟩ := exists_rat_btwn hqy
    have hqN : (q : ℝ) ∈ N := ⟨hx.1.trans hxq, hqy.trans hy.2⟩
    have hq'N : (q' : ℝ) ∈ N := ⟨hqN.1.trans hqq', hq'y.trans hy.2⟩
    have h1 : (f.F (a.pos x)).re ≤ (f.F (a.pos q)).re := by
      have hW : Ioo (s - r k) (q : ℝ) ⊆ N := Ioo_subset_Ioo_right hqN.2.le
      haveI := mem_closure_iff_nhdsWithin_neBot.1
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
          (show x ∈ Ioo (s - r k) (q : ℝ) from ⟨hx.1, hxq⟩))
      refine le_of_tendsto ((hre.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (s - r k) (q : ℝ) ∩ range ((↑) : ℚ → ℝ)))) ?_
      refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨hp, p, rfl⟩
      exact (hrat p q (hW hp) hqN hp.2).le
    have h2 : (f.F (a.pos q')).re ≤ (f.F (a.pos y)).re := by
      have hW : Ioo (q' : ℝ) (s + r k) ⊆ N := Ioo_subset_Ioo_left hq'N.1.le
      haveI := mem_closure_iff_nhdsWithin_neBot.1
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
          (show y ∈ Ioo (q' : ℝ) (s + r k) from ⟨hq'y, hy.2⟩))
      refine ge_of_tendsto ((hre.continuousAt (isOpen_Ioo.mem_nhds hy)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (q' : ℝ) (s + r k) ∩ range ((↑) : ℚ → ℝ)))) ?_
      refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨hp, p, rfl⟩
      exact (hrat q' p hq'N (hW hp) hp.1).le
    exact h1.trans_lt ((hrat q q' hqN hq'N hqq').trans_le h2)

/-! ### Conditions just before the meeting time -/

/-- The clamp into the compact interval ending before `t`. -/
def before (t : ℝ) (k m : ℕ) (x : ℝ) : ℝ := max (t - r k) (min (t - r m) x)

theorem before_mem {t : ℝ} {k m : ℕ} (h : r m ≤ r k) (x : ℝ) :
    before t k m x ∈ Icc (t - r k) (t - r m) := clamp_mem (by linarith) x

/-- A property of all times just before `t` as a countable family of compact intervals. -/
theorem eventually_before_iff {t : ℝ} {p : ℝ → Prop}
    (C : ℕ → ℕ → Prop)
    (h1 : ∀ k m, r m ≤ r k → (∀ x ∈ Icc (t - r k) (t - r m), p x) → C k m)
    (h2 : ∀ k m, r m ≤ r k → C k m → ∀ x ∈ Icc (t - r k) (t - r m), p x) :
    (∀ᶠ v in 𝓝[<] t, p v) ↔ ∃ k, ∀ m, r m ≤ r k → C k m := by
  constructor
  · intro h
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    obtain ⟨k, hk⟩ := exists_r (sub_pos.2 (show l < t from hl))
    refine ⟨k, fun m hm => h1 k m hm fun x hx => hsub ?_⟩
    have := r_pos m
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨k, h⟩
    have hr := r_pos k
    filter_upwards [Ioo_mem_nhdsLT (show t - r k < t by linarith)] with x hx
    obtain ⟨m, hm⟩ := exists_r (lt_min hr (sub_pos.2 hx.2))
    have hmk : r m ≤ r k := hm.le.trans (min_le_left _ _)
    refine h2 k m hmk (h m hmk) x ⟨hx.1.le, ?_⟩
    linarith [min_le_right (r k) (t - x)]

def PosF (f : Flattening) (e : Side) (P : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, r m ≤ r k → ∃ K : ℕ, ∀ q : ℚ,
    r K ≤ -e.sign * (f.F (P (before t k m q))).im

theorem pos_iff (hb : Sees b w Tb Pb Ab) (f : Flattening) (e : Side) {t : ℝ} (ht : t ∈ b.I) :
    (∀ᶠ v in 𝓝[<] t, 0 < f.height e b v) ↔ PosF f e Pb t := by
  have hsb : Iic t ⊆ b.I := hb.Iic_sub ht
  have hI : ∀ k m, Icc (t - r k) (t - r m) ⊆ b.I := fun k m x hx =>
    hsb (show x ≤ t by linarith [hx.2, r_pos m])
  have hc : ∀ k m, ContinuousOn (fun x => -e.sign * (f.F (Pb x)).im) (Icc (t - r k) (t - r m)) :=
    fun k m => continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn
        (f.F.continuous.comp_continuousOn (hb.contP (hI k m))))
  refine eventually_before_iff _ (fun k m hmk hp => ?_) (fun k m hmk hC x hx => ?_)
  · have hpos : ∀ x ∈ Icc (t - r k) (t - r m), (0 : ℝ) < -e.sign * (f.F (Pb x)).im := by
      intro x hx
      have := hp x hx
      unfold Flattening.height at this
      rwa [hb.pos x (hI k m hx)] at this
    obtain ⟨d, hd, hle⟩ := isCompact_Icc.exists_forall_le' (hc k m) hpos
    obtain ⟨K, hK⟩ := exists_r hd
    exact ⟨K, fun q => hK.le.trans (hle _ (before_mem hmk _))⟩
  · obtain ⟨K, hK⟩ := hC
    have := Icc_all (g := fun x => -e.sign * (f.F (Pb x)).im) (hc k m) hK hx
    unfold Flattening.height
    rw [hb.pos x (hI k m hx)]
    exact (r_pos K).trans_le this

def AvoidF (Pa Pb : ℝ → ℂ) (T t : ℝ) : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, r m ≤ r k → ∃ K : ℕ, ∀ q q' : ℚ,
    r K ≤ dist (Pb (before t k m q)) (Pa (min T q'))

theorem avoid_iff (ha : Sees a z Ta Pa Aa) (hb : Sees b w Tb Pb Ab) {T t : ℝ} (hT : T ∈ a.I)
    (ht : t ∈ b.I) :
    (∀ᶠ v in 𝓝[<] t, b.pos v ∉ a.earlier T) ↔ AvoidF Pa Pb T t := by
  have hsa : Iic T ⊆ a.I := ha.Iic_sub hT
  have hsb : Iic t ⊆ b.I := hb.Iic_sub ht
  have hJ : a.I ∩ Iic T = Iic T := inter_eq_self_of_subset_right hsa
  have hI : ∀ k m, Icc (t - r k) (t - r m) ⊆ b.I := fun k m x hx =>
    hsb (show x ≤ t by linarith [hx.2, r_pos m])
  unfold Passage.earlier
  rw [hJ]
  refine eventually_before_iff _ (fun k m hmk hp => ?_) (fun k m hmk hC x hx => ?_)
  · set E := closure (a.pos '' Iic T) with hE
    have hEne : E.Nonempty := ⟨a.pos T, subset_closure (mem_image_of_mem _ (le_refl T))⟩
    have hc : ContinuousOn (fun x => infDist (Pb x) E) (Icc (t - r k) (t - r m)) :=
      (continuous_infDist_pt E).comp_continuousOn (hb.contP (hI k m))
    have hpos : ∀ x ∈ Icc (t - r k) (t - r m), (0 : ℝ) < infDist (Pb x) E := by
      intro x hx
      have := hp x hx
      rw [hb.pos x (hI k m hx)] at this
      exact (isClosed_closure.notMem_iff_infDist_pos hEne).1 this
    obtain ⟨d, hd, hle⟩ := isCompact_Icc.exists_forall_le' hc hpos
    obtain ⟨K, hK⟩ := exists_r hd
    refine ⟨K, fun q q' => ?_⟩
    have hq' : min T (q' : ℝ) ≤ T := min_le_left _ _
    refine hK.le.trans ((hle _ (before_mem hmk q)).trans (infDist_le_dist_of_mem ?_))
    rw [← ha.pos _ (hsa hq')]
    exact subset_closure (mem_image_of_mem _ hq')
  · obtain ⟨K, hK⟩ := hC
    refine notMem_closure_image.2 ⟨K, fun y hy => ?_⟩
    have hyT : y ≤ T := hy
    have h1 : ∀ q' : ℚ, r K ≤ dist (Pb x) (Pa (min T q')) := fun q' =>
      Icc_all (g := fun x => dist (Pb x) (Pa (min T q')))
        (contOn_dist (hb.contP (hI k m)) continuousOn_const) (fun q => hK q q') hx
    rw [hb.pos x (hI k m hx), ha.pos y (hsa hyT)]
    exact Iic_all (g := fun y => dist (Pb x) (Pa y)) (ha.contDist hsa _) h1 hyT

/-! ### The two branches -/

theorem Sees.angle_cont (ha : Sees a z Ta Pa Aa) {f : Flattening} (hf : PairLift univ f.F f.L)
    {s : ℝ} (hs : s ∈ a.I) :
    ∃ d > 0, ContinuousOn (fun u => f.angle a s u) (Ioo s (s + d)) ∧
      ContinuousOn (fun u => f.angle a u s) (Ioo (s - d) s) := by
  obtain ⟨d, hd, hsub, hc, hinj, hlift, -⟩ := ha.arc hs
  have hsI : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hL : ∀ (W : Set ℝ), W ⊆ Icc (s - d) (s + d) → (∀ u ∈ W, u ≠ s) →
      ContinuousOn (fun u => f.L (a.pos s) (a.pos u)) W ∧
        ContinuousOn (fun u => f.L (a.pos u) (a.pos s)) W := by
    intro W hW hne
    have hp := hc.mono hW
    have hd' : ∀ u ∈ W, a.pos u ≠ a.pos s := fun u hu he => hne u hu (hinj (hW hu) hsI he)
    constructor
    · exact hf.1.comp (continuousOn_const.prodMk hp) fun u hu =>
        ⟨mem_univ _, mem_univ _, (hd' u hu).symm⟩
    · exact hf.1.comp (hp.prodMk continuousOn_const) fun u hu =>
        ⟨mem_univ _, mem_univ _, hd' u hu⟩
  have h1 : Ioo s (s + d) ⊆ Icc (s - d) (s + d) := fun u hu => ⟨by linarith [hu.1], hu.2.le⟩
  have h2 : Ioo (s - d) s ⊆ Icc (s - d) (s + d) := fun u hu => ⟨hu.1.le, by linarith [hu.2]⟩
  refine ⟨d, hd, ?_, ?_⟩
  · refine ContinuousOn.add ?_ (hL _ h1 fun u hu => hu.1.ne').1
    exact hlift.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hsI, h1 hu, hu.1⟩
  · refine ContinuousOn.add ?_ (hL _ h2 fun u hu => hu.2.ne).2
    exact hlift.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨h2 hu, hsI, hu.2⟩

def BranchAF (f : Flattening) (P : ℝ → ℂ) (A : ℝ → ℝ → ℝ) (T s c : ℝ) : Prop :=
  ∃ k : ℕ, s + r k ≤ T ∧ ∀ q : ℚ, s < (q : ℝ) → (q : ℝ) < s + r k →
    A s q + f.L (P s) (P q) = c

theorem branchA_iff (ha : Sees a z Ta Pa Aa) {f : Flattening} (hf : PairLift univ f.F f.L)
    {T s : ℝ} (hT : T ∈ a.I) (hs : s < T) (c : ℝ) :
    (∀ᶠ u in 𝓝[>] s, f.angle a s u = c) ↔ BranchAF f Pa Aa T s c := by
  have hsI : s ∈ a.I := ha.Iic_sub hT hs.le
  have heq : ∀ u, s < u → u ≤ T → f.angle a s u = Aa s u + f.L (Pa s) (Pa u) := by
    intro u hu huT
    have huI := ha.Iic_sub hT huT
    unfold Flattening.angle
    rw [ha.arg s u hu huI, ha.pos s hsI, ha.pos u huI]
  constructor
  · intro h
    obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    obtain ⟨k, hk⟩ := exists_r (lt_min (sub_pos.2 (show s < l from hl)) (sub_pos.2 hs))
    have hkT : s + r k ≤ T := by linarith [min_le_right (l - s) (T - s)]
    refine ⟨k, hkT, fun q hq hq' => ?_⟩
    have := hsub (show (q : ℝ) ∈ Ioo s l from
      ⟨hq, by linarith [min_le_left (l - s) (T - s)]⟩)
    rw [← heq q hq (by linarith)]
    exact this
  · rintro ⟨k, hkT, h⟩
    obtain ⟨d, hd, hc, -⟩ := ha.angle_cont hf hsI
    have hr := r_pos k
    have hm : 0 < min d (r k) := lt_min hd hr
    set W := Ioo s (s + min d (r k)) with hW
    have hWd : W ⊆ Ioo s (s + d) := Ioo_subset_Ioo_right (by linarith [min_le_left d (r k)])
    have hE : EqOn (fun u => f.angle a s u) (fun _ => c) (W ∩ range ((↑) : ℚ → ℝ)) := by
      rintro _ ⟨hu, q, rfl⟩
      have h1 : (q : ℝ) < s + r k := by linarith [hu.2, min_le_right d (r k)]
      show f.angle a s q = c
      rw [heq q hu.1 (by linarith)]
      exact h q hu.1 h1
    have hE' : EqOn (fun u => f.angle a s u) (fun _ => c) W :=
      hE.of_subset_closure (hc.mono hWd) continuousOn_const inter_subset_left
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
    filter_upwards [Ioo_mem_nhdsGT (show s < s + min d (r k) by linarith)] with u hu
    exact hE' hu

theorem halfArg_cont {e : Side} {g : ℝ → ℂ} {S : Set ℝ} (hg : ContinuousOn g S)
    (him : ∀ x ∈ S, (g x).im ≠ 0) : ContinuousOn (fun x => Flattening.halfArg e (g x)) S := by
  intro x hx
  have h1 : (g x) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (him x hx))
  have h2 : star (g x) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
    simpa using him x hx))
  unfold Flattening.halfArg Side.select
  split_ifs
  · have h3 : ContinuousWithinAt (fun y => star (g y)) S x := (hg x hx).star
    exact (Filter.Tendsto.comp (Complex.continuousAt_arg h2) h3).neg
  · exact (Complex.continuousAt_arg h1).comp_continuousWithinAt (hg x hx)

def BranchBF (f : Flattening) (e : Side) (P : ℝ → ℂ) (A : ℝ → ℝ → ℝ) (t c : ℝ) : Prop :=
  ∃ k : ℕ, ∀ q : ℚ, t - r k < (q : ℝ) → (q : ℝ) < t →
    A q t + f.L (P q) (P t) = Flattening.halfArg e (-f.F (P q)) + c

theorem branchB_iff (hb : Sees b w Tb Pb Ab) {f : Flattening} (hf : PairLift univ f.F f.L)
    (e : Side) {t : ℝ} (ht : t ∈ b.I) (hpos : ∀ᶠ v in 𝓝[<] t, 0 < f.height e b v) (c : ℝ) :
    (∀ᶠ u in 𝓝[<] t, f.angle b u t = Flattening.halfArg e (-f.F (b.pos u)) + c) ↔
      BranchBF f e Pb Ab t c := by
  have hsb : Iic t ⊆ b.I := hb.Iic_sub ht
  have heq : ∀ u, u < t → f.angle b u t = Ab u t + f.L (Pb u) (Pb t) := by
    intro u hu
    unfold Flattening.angle
    rw [hb.arg u t hu ht, hb.pos t ht, hb.pos u (hsb hu.le)]
  constructor
  · intro h
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    obtain ⟨k, hk⟩ := exists_r (sub_pos.2 (show l < t from hl))
    refine ⟨k, fun q hq hq' => ?_⟩
    have := hsub (show (q : ℝ) ∈ Ioo l t from ⟨by linarith, hq'⟩)
    rw [← heq q hq', ← hb.pos q (hsb hq'.le)]
    exact this
  · rintro ⟨k, h⟩
    obtain ⟨d, hd, -, hc⟩ := hb.angle_cont hf ht
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hpos
    have hr := r_pos k
    have hlt : l < t := hl
    have hm : 0 < min (min d (r k)) (t - l) := lt_min (lt_min hd hr) (sub_pos.2 hlt)
    have h1 : min (min d (r k)) (t - l) ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min d (r k)) (t - l) ≤ r k := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min d (r k)) (t - l) ≤ t - l := min_le_right _ _
    set W := Ioo (t - min (min d (r k)) (t - l)) t with hW
    have hWI : W ⊆ b.I := fun u hu => hsb hu.2.le
    have hg : ContinuousOn (fun u => -f.F (b.pos u)) W :=
      (f.F.continuous.comp_continuousOn (hb.cont.mono hWI)).neg
    have him : ∀ u ∈ W, (-f.F (b.pos u)).im ≠ 0 := by
      intro u hu hz
      have hp : 0 < f.height e b u := hsub ⟨by linarith [hu.1], hu.2⟩
      unfold Flattening.height at hp
      rw [Complex.neg_im, neg_eq_zero] at hz
      rw [hz, mul_zero] at hp
      exact lt_irrefl _ hp
    have hE : EqOn (fun u => f.angle b u t)
        (fun u => Flattening.halfArg e (-f.F (b.pos u)) + c) (W ∩ range ((↑) : ℚ → ℝ)) := by
      rintro _ ⟨hu, q, rfl⟩
      show f.angle b q t = Flattening.halfArg e (-f.F (b.pos q)) + c
      rw [heq q hu.2, hb.pos q (hsb hu.2.le)]
      exact h q (by linarith [hu.1]) hu.2
    have hE' := hE.of_subset_closure (hc.mono (Ioo_subset_Ioo_left (by linarith)))
      ((halfArg_cont hg him).add continuousOn_const) inter_subset_left
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
    filter_upwards [Ioo_mem_nhdsLT (show t - min (min d (r k)) (t - l) < t by linarith)] with u hu
    exact hE' hu

/-! ### The formulas are measurable -/

section Meas
variable {X : Type*} [MeasurableSpace X]

/-- A curve read measurably at measurably chosen times. -/
def Reads (P : X → ℝ → ℂ) : Prop :=
  ∀ τ : X → ℝ, Measurable τ → Measurable fun x => P x (τ x)

def Reads₂ (A : X → ℝ → ℝ → ℝ) : Prop :=
  ∀ σ τ : X → ℝ, Measurable σ → Measurable τ → Measurable fun x => A x (σ x) (τ x)

theorem meas_le {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x ≤ g x := measurableSet_setOfPred.1 (measurableSet_le hf hg)

theorem meas_lt {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x < g x := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem meas_eq {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x = g x := measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)

theorem meas_eqC {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x = g x := measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)

variable {P Q : X → ℝ → ℂ} {A : X → ℝ → ℝ → ℝ} {T s t c : X → ℝ}

theorem meas_IsoF (hP : Reads P) (hT : Measurable T) (hs : Measurable s) :
    Measurable fun x => IsoF (P x) (T x) (s x) := by
  unfold IsoF
  refine Measurable.forall fun k => Measurable.exists fun K => Measurable.forall fun q => ?_
  refine (meas_le measurable_const ((hP s hs).dist
    (hP _ ((hT.min (hs.sub_const _)).min measurable_const)))).and ?_
  exact (meas_le (hs.add_const _) hT).imp (meas_le measurable_const
    ((hP s hs).dist (hP _ ((hs.add_const _).max (hT.min measurable_const)))))

theorem meas_FreshF (hP : Reads P) (ht : Measurable t) :
    Measurable fun x => FreshF (P x) (t x) := by
  unfold FreshF
  refine Measurable.forall fun k => Measurable.exists fun K => Measurable.forall fun q => ?_
  exact meas_le measurable_const
    ((hP t ht).dist (hP _ ((ht.sub_const _).min measurable_const)))

theorem meas_DisjF (hP : Reads P) (hQ : Reads Q) (hT : Measurable T) (ht : Measurable t) :
    Measurable fun x => DisjF (P x) (Q x) (T x) (t x) := by
  unfold DisjF
  refine Measurable.forall fun n => Measurable.forall fun m => ?_
  refine (meas_le measurable_const (ht.sub_const _)).imp ((meas_le measurable_const hT).imp ?_)
  refine Measurable.exists fun K => Measurable.forall fun q => Measurable.forall fun q' => ?_
  exact meas_le measurable_const ((hQ _ (measurable_const.max
    ((ht.sub_const _).min measurable_const))).dist
    (hP _ (measurable_const.max (hT.min measurable_const))))

theorem meas_SubF (hP : Reads P) (ht : Measurable t) {z : X → ℂ} (hz : Measurable z) (ρ : ℝ) :
    Measurable fun x => SubF (P x) (t x) (z x) ρ := by
  unfold SubF
  refine Measurable.exists fun K => Measurable.forall fun q => ?_
  exact meas_le ((hP _ (ht.min measurable_const)).dist hz) measurable_const

variable {f : X → Flattening}

theorem meas_StraightF (hF : ∀ g : X → ℂ, Measurable g → Measurable fun x => (f x).F (g x))
    (hP : Reads P) (hT : Measurable T) (hs : Measurable s) :
    Measurable fun x => StraightF (f x) (P x) (T x) (s x) := by
  unfold StraightF
  have h (q : ℚ) : Measurable fun x => (f x).F (P x q) := hF _ (hP _ measurable_const)
  have hnear (k : ℕ) (q : ℚ) : Measurable fun x => |(q : ℝ) - s x| < r k :=
    meas_lt (continuous_abs.measurable.comp (measurable_const.sub hs)) measurable_const
  refine (meas_eqC (hF _ (hP s hs)) measurable_const).and ?_
  refine Measurable.exists fun k => (meas_le (hs.add_const _) hT).and
    (Measurable.and (Measurable.forall fun q => ?_) ?_)
  · exact (hnear k q).imp (meas_eq (Complex.measurable_im.comp (h q)) measurable_const)
  · refine Measurable.forall fun q => Measurable.forall fun q' => ?_
    exact (hnear k q).imp ((hnear k q').imp (measurable_const.imp
      (meas_lt (Complex.measurable_re.comp (h q)) (Complex.measurable_re.comp (h q')))))

theorem meas_before (ht : Measurable t) (k m : ℕ) (q : ℝ) :
    Measurable fun x => before (t x) k m q := by
  unfold before
  exact (ht.sub_const _).max ((ht.sub_const _).min measurable_const)

theorem meas_PosF (hF : ∀ g : X → ℂ, Measurable g → Measurable fun x => (f x).F (g x))
    (e : Side) (hP : Reads P) (ht : Measurable t) :
    Measurable fun x => PosF (f x) e (P x) (t x) := by
  unfold PosF
  refine Measurable.exists fun k => Measurable.forall fun m => measurable_const.imp ?_
  refine Measurable.exists fun K => Measurable.forall fun q => ?_
  exact meas_le measurable_const (measurable_const.mul
    (Complex.measurable_im.comp (hF _ (hP _ (meas_before ht k m q)))))

theorem meas_AvoidF (hP : Reads P) (hQ : Reads Q) (hT : Measurable T) (ht : Measurable t) :
    Measurable fun x => AvoidF (P x) (Q x) (T x) (t x) := by
  unfold AvoidF
  refine Measurable.exists fun k => Measurable.forall fun m => measurable_const.imp ?_
  refine Measurable.exists fun K => Measurable.forall fun q => Measurable.forall fun q' => ?_
  exact meas_le measurable_const ((hQ _ (meas_before ht k m q)).dist
    (hP _ (hT.min measurable_const)))

theorem meas_BranchAF (hL : ∀ g h : X → ℂ, Measurable g → Measurable h →
      Measurable fun x => (f x).L (g x) (h x))
    (hP : Reads P) (hA : Reads₂ A) (hT : Measurable T) (hs : Measurable s) (hc : Measurable c) :
    Measurable fun x => BranchAF (f x) (P x) (A x) (T x) (s x) (c x) := by
  unfold BranchAF
  refine Measurable.exists fun k => (meas_le (hs.add_const _) hT).and
    (Measurable.forall fun q => ?_)
  refine (meas_lt hs measurable_const).imp ((meas_lt measurable_const (hs.add_const _)).imp ?_)
  exact meas_eq ((hA _ _ hs measurable_const).add
    (hL _ _ (hP s hs) (hP _ measurable_const))) hc

theorem meas_halfArg (e : Side) {g : X → ℂ} (hg : Measurable g) :
    Measurable fun x => Flattening.halfArg e (g x) := by
  unfold Flattening.halfArg Side.select
  split_ifs
  · exact (Complex.measurable_arg.comp (continuous_star.measurable.comp hg)).neg
  · exact Complex.measurable_arg.comp hg

theorem meas_BranchBF (hF : ∀ g : X → ℂ, Measurable g → Measurable fun x => (f x).F (g x))
    (hL : ∀ g h : X → ℂ, Measurable g → Measurable h →
      Measurable fun x => (f x).L (g x) (h x))
    (e : Side) (hP : Reads P) (hA : Reads₂ A) (ht : Measurable t) (hc : Measurable c) :
    Measurable fun x => BranchBF (f x) e (P x) (A x) (t x) (c x) := by
  unfold BranchBF
  refine Measurable.exists fun k => Measurable.forall fun q => ?_
  refine (meas_lt (ht.sub_const _) measurable_const).imp ((meas_lt measurable_const ht).imp ?_)
  exact meas_eq ((hA _ _ measurable_const ht).add (hL _ _ (hP _ measurable_const) (hP t ht)))
    ((meas_halfArg e (hF _ (hP _ measurable_const)).neg).add hc)

end Meas

end ReadFormulas
end Items

end IGBlueprint.Lib.N27_1.Q025
