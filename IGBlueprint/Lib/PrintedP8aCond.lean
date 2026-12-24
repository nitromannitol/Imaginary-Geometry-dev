import IGBlueprint.Lib.PrintedP8aItem4b

/-!
# Countable conditions for the vanishing of boundary values

For two sets `A`, `B` in the half plane which depend measurably on a parameter, and for numbers attached to the
rational discs, this file writes "the boundary values vanish near `A`" as countably many measurable conditions.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.LocalSets
open QuantumZipper renaming H → uhp

namespace IGBlueprint.PrintedIV.Record

/-- The discs with rational centre and radius. -/
abbrev Disc := {i : ℚ × ℚ × ℚ // 0 < i.2.2}

def pt (q : ℚ × ℚ) : ℂ := ⟨(q.1 : ℝ), (q.2 : ℝ)⟩

def ctr (i : Disc) : ℂ := pt (i.1.1, i.1.2.1)

def rad (i : Disc) : ℝ := (i.1.2.2 : ℝ)

theorem rad_pos (i : Disc) : 0 < rad i := Rat.cast_pos.2 i.2

theorem dense_pt : DenseRange pt := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous
  have e : (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) = pt := by
    funext q
    apply Complex.ext <;> simp [pt, Complex.equivRealProdCLM_symm_apply]
  rwa [e] at h2

theorem exists_disc {W : Set ℂ} (hW : IsOpen W) {z : ℂ} (hz : z ∈ W) :
    ∃ i : Disc, z ∈ ball (ctr i) (rad i) ∧ closedBall (ctr i) (rad i) ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z hz
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hr0 : (0 : ℚ) < r := by
    have : (0 : ℝ) < r := lt_trans (by positivity) hr1
    exact_mod_cast this
  obtain ⟨q, hq⟩ := dense_pt.exists_dist_lt z (show (0 : ℝ) < ε / 4 by positivity)
  let i : Disc := ⟨(q.1, q.2, r), hr0⟩
  refine ⟨i, ?_, fun w hw => hεW ?_⟩
  · show dist z (pt q) < (r : ℝ)
    exact hq.trans hr1
  · have h1 : dist w (pt q) ≤ (r : ℝ) := hw
    have h2 := dist_triangle w (pt q) z
    rw [dist_comm (pt q) z] at h2
    exact mem_ball.2 (by linarith)

/-- A set meets another one. -/
def Meets (A U : Set ℂ) : Prop := (A ∩ U).Nonempty

theorem measurableSet_meets {α : Type*} [MeasurableSpace α] {A : α → Set ℂ}
    (hA : Measurable[_, hittingSigma] A) {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ uhp) :
    MeasurableSet {a | Meets (A a) U} :=
  hA (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩)

/-- The set `W` lies in the half plane and misses both sets. -/
def Free (A B W : Set ℂ) : Prop := W ⊆ uhp ∧ ¬ Meets A W ∧ ¬ Meets B W

theorem free_iff {A B W : Set ℂ} : Free A B W ↔ W ⊆ uhp \ (A ∪ B) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ z hz
    exact ⟨h1 hz, fun h => h.elim (fun h => h2 ⟨z, h, hz⟩) (fun h => h3 ⟨z, h, hz⟩)⟩
  · intro h
    refine ⟨fun z hz => (h hz).1, ?_, ?_⟩
    · rintro ⟨z, hzA, hz⟩
      exact (h hz).2 (Or.inl hzA)
    · rintro ⟨z, hzB, hz⟩
      exact (h hz).2 (Or.inr hzB)

/-- A rational disc lies off both sets, with room to spare. -/
def DiscIn (A B : Set ℂ) (i : Disc) : Prop := ∃ s : ℚ, rad i < s ∧ Free A B (ball (ctr i) s)

theorem discIn_iff {A B : Set ℂ} (hD : IsOpen (uhp \ (A ∪ B))) (i : Disc) :
    DiscIn A B i ↔ closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) := by
  constructor
  · rintro ⟨s, hs, hf⟩
    exact (closedBall_subset_ball hs).trans (free_iff.1 hf)
  · intro h
    obtain ⟨δ, hδ, hδD⟩ := (isCompact_closedBall (ctr i) (rad i)).exists_thickening_subset_open hD h
    rw [thickening_closedBall hδ (rad_pos i).le] at hδD
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show rad i < δ + rad i by linarith)
    exact ⟨s, hs1, free_iff.2 ((ball_subset_ball hs2.le).trans hδD)⟩

/-- The disc `k` is reached from the disc `p` by `n` steps between meeting discs off both sets. -/
def Steps' (A B : Set ℂ) (p : Disc) : ℕ → Disc → Prop
  | 0, k => k = p ∧ DiscIn A B p
  | n + 1, k => ∃ i, Steps' A B p n i ∧ DiscIn A B k ∧
      (closedBall (ctr i) (rad i) ∩ closedBall (ctr k) (rad k)).Nonempty

def Conn (A B : Set ℂ) (p k : Disc) : Prop := ∃ n, Steps' A B p n k

theorem Conn.self {A B : Set ℂ} {p : Disc} (h : DiscIn A B p) : Conn A B p p := ⟨0, rfl, h⟩

theorem Conn.step {A B : Set ℂ} {p i k : Disc} (h : Conn A B p i) (hk : DiscIn A B k)
    (hm : (closedBall (ctr i) (rad i) ∩ closedBall (ctr k) (rad k)).Nonempty) : Conn A B p k := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, i, hn, hk, hm⟩

theorem conn_subset {A B : Set ℂ} (hD : IsOpen (uhp \ (A ∪ B))) {p k : Disc} (h : Conn A B p k) :
    closedBall (ctr k) (rad k) ⊆ connectedComponentIn (uhp \ (A ∪ B)) (ctr p) := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing k with
  | zero =>
    obtain ⟨rfl, hp⟩ := hn
    exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self (rad_pos _).le) ((discIn_iff hD _).1 hp)
  | succ n ih =>
    obtain ⟨i, hi, hk, w, hwi, hwk⟩ := hn
    have h1 := ih hi hwi
    rw [connectedComponentIn_eq h1]
    exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn hwk ((discIn_iff hD _).1 hk)

theorem conn_of_mem {A B : Set ℂ} (hD : IsOpen (uhp \ (A ∪ B))) {p k : Disc} (hp : DiscIn A B p)
    (hk : DiscIn A B k) (h : ctr k ∈ connectedComponentIn (uhp \ (A ∪ B)) (ctr p)) : Conn A B p k := by
  set C := connectedComponentIn (uhp \ (A ∪ B)) (ctr p) with hC
  have hCo : IsOpen C := hD.connectedComponentIn
  have hpD : ctr p ∈ uhp \ (A ∪ B) := (discIn_iff hD p).1 hp (mem_closedBall_self (rad_pos p).le)
  set U : Set ℂ := ⋃ j ∈ {j | Conn A B p j}, ball (ctr j) (rad j) with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hCU : C ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
      ⟨ctr p, mem_connectedComponentIn hpD, ?_⟩ ?_
    · exact mem_biUnion (Conn.self hp) (mem_ball_self (rad_pos p))
    · rintro z ⟨hzU, hzC⟩
      obtain ⟨j, hzj, hjC⟩ := exists_disc hCo hzC
      obtain ⟨w, hwj, hwU⟩ := mem_closure_iff.1 hzU _ isOpen_ball hzj
      obtain ⟨j', hj', hwj'⟩ := mem_iUnion₂.1 hwU
      refine mem_biUnion (x := j) ?_ hzj
      exact Conn.step hj' ((discIn_iff hD j).2 (hjC.trans (connectedComponentIn_subset _ _)))
        ⟨w, ball_subset_closedBall hwj', ball_subset_closedBall hwj⟩
  obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.1 (hCU h)
  exact Conn.step hj hk ⟨ctr k, ball_subset_closedBall hkj, mem_closedBall_self (rad_pos k).le⟩

section Measurable

variable {α : Type*} [MeasurableSpace α] {A B : α → Set ℂ}
  (hA : Measurable[_, hittingSigma] A) (hB : Measurable[_, hittingSigma] B)

include hA hB

theorem measurableSet_free (W : Set ℂ) (hW : IsOpen W) : MeasurableSet {a | Free (A a) (B a) W} := by
  by_cases h : W ⊆ uhp
  · have e : {a | Free (A a) (B a) W} = {a | Meets (A a) W}ᶜ ∩ {a | Meets (B a) W}ᶜ := by
      ext a
      simp [Free, h]
    rw [e]
    exact (measurableSet_meets hA hW h).compl.inter (measurableSet_meets hB hW h).compl
  · have e : {a | Free (A a) (B a) W} = ∅ := by
      ext a
      simp [Free, h]
    rw [e]
    exact MeasurableSet.empty

theorem measurableSet_discIn (i : Disc) : MeasurableSet {a | DiscIn (A a) (B a) i} := by
  have e : {a | DiscIn (A a) (B a) i} = ⋃ s : ℚ, ⋃ _ : rad i < s, {a | Free (A a) (B a) (ball (ctr i) s)} := by
    ext a
    simp [DiscIn]
  rw [e]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurableSet_free hA hB _ isOpen_ball

theorem measurableSet_conn (p k : Disc) : MeasurableSet {a | Conn (A a) (B a) p k} := by
  have h : ∀ n k, MeasurableSet {a | Steps' (A a) (B a) p n k} := by
    intro n
    induction n with
    | zero =>
      intro k
      exact (MeasurableSet.const (k = p)).inter (measurableSet_discIn hA hB p)
    | succ n ih =>
      intro k
      have e : {a | Steps' (A a) (B a) p (n + 1) k} = ⋃ i, {a | Steps' (A a) (B a) p n i} ∩
          ({a | DiscIn (A a) (B a) k} ∩
            {_a | (closedBall (ctr i) (rad i) ∩ closedBall (ctr k) (rad k)).Nonempty}) := by
        ext a
        simp [Steps']
      rw [e]
      exact MeasurableSet.iUnion fun i => (ih i).inter
        ((measurableSet_discIn hA hB k).inter (MeasurableSet.const _))
  have e : {a | Conn (A a) (B a) p k} = ⋃ n, {a | Steps' (A a) (B a) p n k} := by
    ext a
    simp [Conn]
  rw [e]
  exact MeasurableSet.iUnion fun n => h n k

end Measurable

/-- The part of `B` in the closure of the component of `p` and in the disc `j` is not contained in `A`, written with
rational points. -/
def Escapes (A B : Set ℂ) (p j : Disc) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ, ∃ q : ℚ × ℚ, dist (pt q) (ctr j) < rad j + 1 / (n + 1) ∧ (δ : ℝ) < (pt q).im ∧
    ¬ Meets A (ball (pt q) δ ∩ uhp) ∧ Meets B (ball (pt q) (1 / (n + 1)) ∩ uhp) ∧
    ∃ i, Conn A B p i ∧ dist (ctr i) (pt q) < 1 / (n + 1)

theorem measurableSet_escapes {α : Type*} [MeasurableSpace α] {A B : α → Set ℂ}
    (hA : Measurable[_, hittingSigma] A) (hB : Measurable[_, hittingSigma] B) (p j : Disc) :
    MeasurableSet {a | Escapes (A a) (B a) p j} := by
  have hH : IsOpen uhp := QuantumZipper.isOpen_H
  have e : {a | Escapes (A a) (B a) p j} = ⋃ δ : ℚ, ⋃ _ : 0 < δ, ⋂ n : ℕ, ⋃ q : ℚ × ℚ,
      {_a | dist (pt q) (ctr j) < rad j + 1 / (n + 1)} ∩ ({_a | (δ : ℝ) < (pt q).im} ∩
        ({a | Meets (A a) (ball (pt q) δ ∩ uhp)}ᶜ ∩ ({a | Meets (B a) (ball (pt q) (1 / (n + 1)) ∩ uhp)} ∩
          ⋃ i, {a | Conn (A a) (B a) p i} ∩ {_a | dist (ctr i) (pt q) < 1 / (n + 1)}))) := by
    ext a
    simp [Escapes]
  rw [e]
  refine MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  refine (measurableSet_meets hA (isOpen_ball.inter hH) inter_subset_right).compl.inter
    ((measurableSet_meets hB (isOpen_ball.inter hH) inter_subset_right).inter ?_)
  exact MeasurableSet.iUnion fun i => (measurableSet_conn hA hB p i).inter (MeasurableSet.const _)

theorem escapes_of {A B : Set ℂ} (hA : IsOpen (uhp \ A)) (hB : IsOpen (uhp \ B)) (hBH : B ⊆ uhp)
    {p j : Disc} {b : ℂ} (hbB : b ∈ B)
    (hbV : b ∈ closure (connectedComponentIn (uhp \ (A ∪ B)) (ctr p)))
    (hbj : b ∈ closedBall (ctr j) (rad j)) (hbA : b ∉ A) (hp : DiscIn A B p) : Escapes A B p j := by
  have hD : IsOpen (uhp \ (A ∪ B)) := by
    rw [show uhp \ (A ∪ B) = (uhp \ A) ∩ (uhp \ B) by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto]
    exact hA.inter hB
  have hbH : b ∈ uhp := hBH hbB
  have hbim : 0 < b.im := hbH
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA b ⟨hbH, hbA⟩
  obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (ε / 2) (b.im / 2) from lt_min (by positivity) (by positivity))
  have hδ0 : (0 : ℚ) < δ := by exact_mod_cast hδ1
  have hδε : (δ : ℝ) < ε / 2 := hδ2.trans_le (min_le_left _ _)
  have hδb : (δ : ℝ) < b.im / 2 := hδ2.trans_le (min_le_right _ _)
  refine ⟨δ, hδ0, fun n => ?_⟩
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨q, hq⟩ := dense_pt.exists_dist_lt b (lt_min hδ1 hn)
  have hqδ : dist b (pt q) < δ := hq.trans_le (min_le_left _ _)
  have hqn : dist b (pt q) < 1 / (n + 1) := hq.trans_le (min_le_right _ _)
  have him : (δ : ℝ) < (pt q).im := by
    have h1 : |b.im - (pt q).im| ≤ dist b (pt q) := by
      rw [dist_eq_norm, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h2 := (le_abs_self _).trans h1
    linarith
  refine ⟨q, ?_, him, ?_, ⟨b, hbB, mem_ball.2 hqn, hbH⟩, ?_⟩
  · have h1 := dist_triangle (pt q) b (ctr j)
    rw [dist_comm (pt q) b] at h1
    have h2 : dist b (ctr j) ≤ rad j := hbj
    linarith
  · rintro ⟨w, hwA, hw, -⟩
    have h1 : dist w b < ε := by
      have h2 := dist_triangle w (pt q) b
      rw [dist_comm (pt q) b] at h2
      have h3 : dist w (pt q) < δ := hw
      linarith
    exact (hεA h1).2 hwA
  · obtain ⟨w, hwn, hwV⟩ := mem_closure_iff.1 hbV _ (isOpen_ball (x := pt q) (ε := 1 / (n + 1)))
      (mem_ball.2 hqn)
    obtain ⟨i, -, hiW⟩ := exists_disc (hD.connectedComponentIn.inter isOpen_ball) ⟨hwV, hwn⟩
    have hci := hiW (mem_closedBall_self (rad_pos i).le)
    refine ⟨i, conn_of_mem hD hp ?_ hci.1, hci.2⟩
    exact (discIn_iff hD i).2 (hiW.trans (inter_subset_left.trans (connectedComponentIn_subset _ _)))

theorem of_escapes {A B : Set ℂ} (hA : IsOpen (uhp \ A)) (hB : IsOpen (uhp \ B)) {p j : Disc}
    (h : Escapes A B p j) : ∃ b ∈ B, b ∈ closure (connectedComponentIn (uhp \ (A ∪ B)) (ctr p)) ∧
      b ∈ closedBall (ctr j) (rad j) ∧ b ∉ A := by
  have hD : IsOpen (uhp \ (A ∪ B)) := by
    rw [show uhp \ (A ∪ B) = (uhp \ A) ∩ (uhp \ B) by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto]
    exact hA.inter hB
  obtain ⟨δ, hδ, h⟩ := h
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  choose q hqj hqim hqA hqB i hi hiq using h
  have hmem : ∀ n, pt (q n) ∈ closedBall (ctr j) (rad j + 1) := fun n => by
    refine mem_closedBall.2 ((hqj n).le.trans (add_le_add le_rfl ?_))
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_closedBall (ctr j) (rad j + 1)).tendsto_subseq hmem
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hbim : (δ : ℝ) ≤ b.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto b).comp hlim) (Eventually.of_forall fun n => (hqim _).le)
  have hbH : b ∈ uhp := hδR.trans_le hbim
  have hbj : dist b (ctr j) ≤ rad j := by
    have h1 := le_of_tendsto_of_tendsto' (hlim.dist (tendsto_const_nhds (x := ctr j)))
      (tendsto_const_nhds.add h0) (fun n => (hqj (φ n)).le)
    simpa using h1
  have hbB : b ∈ B := by
    by_contra hbB
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB b ⟨hbH, hbB⟩
    have h1 := (Metric.tendsto_nhds.1 hlim (ε / 2) (by positivity)).and
      (h0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    obtain ⟨n, hn1, hn2⟩ := h1.exists
    obtain ⟨w, hwB, hw, -⟩ := hqB (φ n)
    have h2 : dist w b < ε := by
      have h3 := dist_triangle w (pt (q (φ n))) b
      have h4 : dist w (pt (q (φ n))) < 1 / ((φ n : ℝ) + 1) := hw
      have h5 : dist (pt (q (φ n))) b < ε / 2 := hn1
      linarith
    exact (hεB h2).2 hwB
  have hbA : b ∉ A := by
    intro hbA
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hlim δ hδR).exists
    refine hqA (φ n) ⟨b, hbA, mem_ball.2 ?_, hbH⟩
    rw [dist_comm]
    exact hn
  refine ⟨b, hbB, ?_, hbj, hbA⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 := (Metric.tendsto_nhds.1 hlim (ε / 2) (by positivity)).and
    (h0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨n, hn1, hn2⟩ := h1.exists
  refine ⟨ctr (i (φ n)), conn_subset hD (hi (φ n)) (mem_closedBall_self (rad_pos _).le), ?_⟩
  have h3 := dist_triangle b (pt (q (φ n))) (ctr (i (φ n)))
  rw [dist_comm b (pt (q (φ n))), dist_comm (pt (q (φ n))) (ctr (i (φ n)))] at h3
  have h5 : dist (pt (q (φ n))) b < ε / 2 := hn1
  linarith [hiq (φ n)]

/-- The point `z` is near `A` or near the real line. -/
def Near (A : Set ℂ) (z : ℂ) (k : ℕ) : Prop := Meets A (ball z (1 / (k + 1)) ∩ uhp) ∨ |z.im| < 1 / (k + 1)

theorem near_iff {A : Set ℂ} (hAH : A ⊆ uhp) (z : ℂ) (k : ℕ) :
    Near A z k ↔ infDist z (A ∪ {p : ℂ | p.im = 0}) < 1 / (k + 1) := by
  have hne : (A ∪ {p : ℂ | p.im = 0}).Nonempty := ⟨0, Or.inr Complex.zero_im⟩
  rw [infDist_lt_iff hne]
  constructor
  · rintro (⟨w, hwA, hw, -⟩ | h)
    · exact ⟨w, Or.inl hwA, by rw [dist_comm]; exact hw⟩
    · refine ⟨(z.re : ℂ), Or.inr (Complex.ofReal_im _), ?_⟩
      have e : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact h
  · rintro ⟨w, hw | hw, hd⟩
    · exact Or.inl ⟨w, hw, mem_ball'.2 hd, hAH hw⟩
    · refine Or.inr (lt_of_le_of_lt ?_ hd)
      have h1 := Complex.abs_im_le_norm (z - w)
      rwa [Complex.sub_im, show w.im = 0 from hw, sub_zero, ← dist_eq_norm] at h1

/-- The numbers `val` vanish near `A`, in every component of the complement of the two sets. -/
def Vanish (A B : Set ℂ) (val : Disc → ℝ) : Prop :=
  ∀ p j : Disc, DiscIn A B p → ¬ Escapes A B p j → ∀ n : ℕ, ∃ k : ℕ, ∀ i : Disc,
    Conn A B p i → dist (ctr i) (ctr j) < rad j / 2 → Near A (ctr i) k → |val i| ≤ 1 / (n + 1)

theorem measurableSet_vanish {α : Type*} [MeasurableSpace α] {A B : α → Set ℂ}
    (hA : Measurable[_, hittingSigma] A) (hB : Measurable[_, hittingSigma] B)
    (val : Disc → α → ℝ) (hval : ∀ i, Measurable (val i)) :
    MeasurableSet {a | Vanish (A a) (B a) (fun i => val i a)} := by
  have hH : IsOpen uhp := QuantumZipper.isOpen_H
  have hnear : ∀ (z : ℂ) (k : ℕ), MeasurableSet {a | Near (A a) z k} := fun z k =>
    (measurableSet_meets hA (isOpen_ball.inter hH) inter_subset_right).union (MeasurableSet.const _)
  have e : {a | Vanish (A a) (B a) (fun i => val i a)} = ⋂ p, ⋂ j, {a | DiscIn (A a) (B a) p}ᶜ ∪
      ({a | Escapes (A a) (B a) p j} ∪ ⋂ n : ℕ, ⋃ k : ℕ, ⋂ i, {a | Conn (A a) (B a) p i}ᶜ ∪
        ({_a | dist (ctr i) (ctr j) < rad j / 2}ᶜ ∪ ({a | Near (A a) (ctr i) k}ᶜ ∪
          {a | |val i a| ≤ 1 / (n + 1)}))) := by
    ext a
    simp only [Vanish, mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion]
    refine forall_congr' fun p => forall_congr' fun j => ?_
    simp only [imp_iff_not_or, not_not]
  rw [e]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun j =>
    (measurableSet_discIn hA hB p).compl.union ((measurableSet_escapes hA hB p j).union
      (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun i =>
        (measurableSet_conn hA hB p i).compl.union ((MeasurableSet.const _).compl.union
          ((hnear _ _).compl.union ?_))))
  exact measurableSet_le (hval i).abs measurable_const

/-- Vanishing boundary values give the countable conditions. -/
theorem vanish_of_boundaryZero {A B : Set ℂ} (hA : IsOpen (uhp \ A)) (hB : IsOpen (uhp \ B))
    (hAH : A ⊆ uhp) (hBH : B ⊆ uhp) (w : ℂ → ℝ) (val : Disc → ℝ)
    (hval : ∀ i, closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) → val i = w (ctr i))
    (hz : ∀ z₀ ∈ uhp \ (A ∪ B), BoundaryZero A B (connectedComponentIn (uhp \ (A ∪ B)) z₀) w) :
    Vanish A B val := by
  have hD : IsOpen (uhp \ (A ∪ B)) := by
    rw [show uhp \ (A ∪ B) = (uhp \ A) ∩ (uhp \ B) by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto]
    exact hA.inter hB
  intro p j hp hesc n
  have hpD : ctr p ∈ uhp \ (A ∪ B) := (discIn_iff hD p).1 hp (mem_closedBall_self (rad_pos p).le)
  have hsub : B ∩ closure (connectedComponentIn (uhp \ (A ∪ B)) (ctr p)) ∩ closedBall (ctr j) (rad j) ⊆ A := by
    rintro b ⟨⟨hbB, hbV⟩, hbj⟩
    by_contra hbA
    exact hesc (escapes_of hA hB hBH hbB hbV hbj hbA hp)
  obtain ⟨δ, hδ, h⟩ := hz (ctr p) hpD (ctr j) (rad j) (rad_pos j) hsub (1 / (n + 1)) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun i hi hij hnear => ?_⟩
  have hiV := conn_subset hD hi
  have hc : ctr i ∈ closedBall (ctr i) (rad i) := mem_closedBall_self (rad_pos i).le
  rw [hval i (hiV.trans (connectedComponentIn_subset _ _))]
  exact (h (ctr i) (hiV hc) (mem_closedBall.2 hij.le)
    (((near_iff hAH _ _).1 hnear).trans hk)).le

/-- The countable conditions for two sets of numbers give vanishing boundary values of a continuous function which
is bounded by their sizes at the rational discs. -/
theorem boundaryZero_of_vanish {A B : Set ℂ} (hA : IsOpen (uhp \ A)) (hB : IsOpen (uhp \ B))
    (hAH : A ⊆ uhp) (w : ℂ → ℝ) (hw : ContinuousOn w (uhp \ (A ∪ B))) (val val' : Disc → ℝ)
    (hval : ∀ i, closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) → |w (ctr i)| ≤ |val i| + |val' i|)
    (h1 : Vanish A B val) (h2 : Vanish A B val') {z₀ : ℂ} (hz₀ : z₀ ∈ uhp \ (A ∪ B)) :
    BoundaryZero A B (connectedComponentIn (uhp \ (A ∪ B)) z₀) w := by
  have hD : IsOpen (uhp \ (A ∪ B)) := by
    rw [show uhp \ (A ∪ B) = (uhp \ A) ∩ (uhp \ B) by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto]
    exact hA.inter hB
  intro c ρ hρ hsub ε hε
  obtain ⟨p, hzp, hpV⟩ := exists_disc (hD.connectedComponentIn (x := z₀)) (mem_connectedComponentIn hz₀)
  have hp : DiscIn A B p := (discIn_iff hD p).2 (hpV.trans (connectedComponentIn_subset _ _))
  have hV : connectedComponentIn (uhp \ (A ∪ B)) z₀ = connectedComponentIn (uhp \ (A ∪ B)) (ctr p) :=
    connectedComponentIn_eq (hpV (mem_closedBall_self (rad_pos p).le))
  have hj : ∀ x ∈ closedBall c (ρ / 2), ∃ j : Disc, x ∈ ball (ctr j) (rad j / 2) ∧
      closedBall (ctr j) (rad j) ⊆ closedBall c ρ := by
    intro x hx
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ρ / 5 < ρ / 4 by linarith)
    have hr0 : (0 : ℚ) < r := by
      have : (0 : ℝ) < r := lt_trans (by positivity) hr1
      exact_mod_cast this
    obtain ⟨q, hq⟩ := dense_pt.exists_dist_lt x (show (0 : ℝ) < ρ / 10 by positivity)
    refine ⟨⟨(q.1, q.2, r), hr0⟩, ?_, fun y hy => ?_⟩
    · show dist x (pt q) < (r : ℝ) / 2
      linarith
    · have h3 : dist y (pt q) ≤ (r : ℝ) := hy
      have h4 := dist_triangle y (pt q) c
      have h5 := dist_triangle (pt q) x c
      rw [dist_comm (pt q) x] at h5
      have h6 : dist x c ≤ ρ / 2 := hx
      exact mem_closedBall.2 (by linarith)
  choose j hjx hjsub using hj
  obtain ⟨t, ht⟩ := (isCompact_closedBall c (ρ / 2)).elim_finite_subcover
    (fun x : closedBall c (ρ / 2) => ball (ctr (j x.1 x.2)) (rad (j x.1 x.2) / 2)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hjx x hx⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
  have hk : ∀ x : closedBall c (ρ / 2), ∃ k : ℕ, ∀ i : Disc, Conn A B p i →
      dist (ctr i) (ctr (j x.1 x.2)) < rad (j x.1 x.2) / 2 → Near A (ctr i) k →
      |val i| ≤ 1 / (n + 1) ∧ |val' i| ≤ 1 / (n + 1) := by
    intro x
    have hesc : ¬ Escapes A B p (j x.1 x.2) := by
      intro he
      obtain ⟨b, hbB, hbV, hbj, hbA⟩ := of_escapes hA hB he
      rw [← hV] at hbV
      exact hbA (hsub ⟨⟨hbB, hbV⟩, hjsub x.1 x.2 hbj⟩)
    obtain ⟨k1, hk1⟩ := h1 p _ hp hesc n
    obtain ⟨k2, hk2⟩ := h2 p _ hp hesc n
    refine ⟨max k1 k2, fun i hi hij hnear => ?_⟩
    have hmono : ∀ k ≤ max k1 k2, Near A (ctr i) k := by
      intro k hk
      have h3 : (1 : ℝ) / ((max k1 k2 : ℕ) + 1) ≤ 1 / (k + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      exact (near_iff hAH _ _).2 (((near_iff hAH _ _).1 hnear).trans_le h3)
    exact ⟨hk1 i hi hij (hmono _ (le_max_left _ _)), hk2 i hi hij (hmono _ (le_max_right _ _))⟩
  choose k hk using hk
  refine ⟨1 / ((t.sup k : ℕ) + 1), by positivity, fun z hzV hzc hzd => ?_⟩
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hzc)
  set O : Set ℂ := connectedComponentIn (uhp \ (A ∪ B)) z₀ ∩ (ball (ctr (j x.1 x.2)) (rad (j x.1 x.2) / 2) ∩
    {y | infDist y (A ∪ {p : ℂ | p.im = 0}) < 1 / ((t.sup k : ℕ) + 1)}) with hO
  have hOo : IsOpen O := hD.connectedComponentIn.inter
    (isOpen_ball.inter (isOpen_lt (continuous_infDist_pt _) continuous_const))
  have hzO : z ∈ O := ⟨hzV, hzx, hzd⟩
  have hzD : z ∈ uhp \ (A ∪ B) := connectedComponentIn_subset _ _ hzV
  have hle : |w z| ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    by_contra hlt
    rw [not_le] at hlt
    have hwz : ContinuousAt w z := hw.continuousAt (hD.mem_nhds hzD)
    have h3 : ∀ᶠ y in 𝓝 z, 2 * (1 / ((n : ℝ) + 1)) < |w y| := hwz.abs.eventually (lt_mem_nhds hlt)
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 h3
    obtain ⟨i, -, hi⟩ := exists_disc (hOo.inter hWo) ⟨hzO, hzW⟩
    have hci := hi (mem_closedBall_self (rad_pos i).le)
    have hiD : closedBall (ctr i) (rad i) ⊆ uhp \ (A ∪ B) :=
      hi.trans (inter_subset_left.trans (inter_subset_left.trans (connectedComponentIn_subset _ _)))
    have hconn : Conn A B p i := conn_of_mem hD hp ((discIn_iff hD i).2 hiD) (hV ▸ hci.1.1)
    have hnear : Near A (ctr i) (k x) := by
      have h4 : (1 : ℝ) / ((t.sup k : ℕ) + 1) ≤ 1 / (k x + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (Finset.le_sup (f := k) hxt))
      exact (near_iff hAH _ _).2 (hci.1.2.2.trans_le h4)
    obtain ⟨h5, h6⟩ := hk x i hconn hci.1.2.1 hnear
    have h7 := hval i hiD
    have h8 : 2 * (1 / ((n : ℝ) + 1)) < |w (ctr i)| := hW hci.2
    linarith
  linarith

end IGBlueprint.PrintedIV.Record
