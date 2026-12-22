import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 36.3: a finite set of probes for a space filling curve with blocks

For a curve filling the closed half plane, with blocks and unique visits to dense probes, every
remaining component of large diameter contains one of finitely many probes (`probe_net`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem probe_net (z : SeedList) (F : Curve) (hz : inHalf z) (ht : F.trace = closure half)
    (hb : F.blocks half) (hd : F.denseVisits z) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Finset ℕ, ∀ s ∈ unitInterval, ∀ V, IsComp (F.remaining half s) V →
      ε ≤ Metric.diam (toDisk '' V) → ∃ q ∈ N, pt (z q) ∈ V := by
  have hrun : MapsTo F.run I (closure half) := fun t h => ht ▸ ⟨t, h, rfl⟩
  have hg : ContinuousOn (fun t => toDisk (F.run t)) I :=
    continuousOn_toDisk.comp (N1_2.continuousOn_run F) hrun
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε/3) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < η/4 by positivity)
  have hn1 : (0 : ℝ) < n+1 := by positivity
  have hgrid : ∀ k : ℕ, k ≤ n+1 → ∃ q : ℕ,
      dist ((k : ℝ)/(n+1)) (F.firstTime {pt (z q)}) < η/4 := by
    intro k hk
    have hk' : (k : ℝ)/(n+1) ∈ I := by
      refine ⟨by positivity, (div_le_one hn1).2 ?_⟩
      exact_mod_cast hk
    obtain ⟨_, ⟨q, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (hd.2 hk') (η/4) (by positivity)
    exact ⟨q, h⟩
  choose! q hq using hgrid
  refine ⟨(Finset.range (n+2)).image q, fun s hs V hV hlarge => ?_⟩
  obtain ⟨⟨u0, hu0⟩, hcl, htr⟩ := (hb s hs V hV).1
  set a := F.firstIn V with ha
  set b := F.lastIn V with hbb
  have hsubI : F.inRegion V ⊆ I := fun t h => h.1
  have hIcc : Icc a b ⊆ I := hcl ▸ isClosed_Icc.closure_subset_iff.2 hsubI
  have hab : a ≤ b := by
    have h := hcl ▸ subset_closure (s := F.inRegion V) hu0
    exact h.1.trans h.2
  have ha0 : 0 ≤ a := (hIcc (left_mem_Icc.2 hab)).1
  have hb1 : b ≤ 1 := (hIcc (right_mem_Icc.2 hab)).2
  have htr' : closure V = F.run '' Icc a b := by
    rw [← htr]
    exact N15_1.trace_part F ha0 hab hb1
  obtain ⟨v, hv, hVv⟩ := hV
  have hVsub : V ⊆ F.remaining half s := hVv ▸ connectedComponentIn_subset _ _
  have hVhalf : V ⊆ half := hVsub.trans diff_subset
  have hlen : η ≤ b - a := by
    by_contra hshort
    push Not at hshort
    have hle : Metric.diam (toDisk '' closure V) ≤ ε/3 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rw [htr', image_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine (hu x (hIcc hx) y (hIcc hy) ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hmono : Metric.diam (toDisk '' V) ≤ Metric.diam (toDisk '' closure V) :=
      Metric.diam_mono (image_mono subset_closure) (isBounded_toDisk (closure_mono hVhalf))
    linarith
  obtain ⟨k, hk, hkm⟩ : ∃ k : ℕ, k ≤ n+1 ∧ |(k:ℝ)/(n+1) - (a+b)/2| < η/4 := by
    have hm0 : 0 ≤ (a+b)/2 * (n+1) := mul_nonneg (by linarith) hn1.le
    refine ⟨⌊(a+b)/2 * (n+1)⌋₊, ?_, ?_⟩
    · refine Nat.floor_le_of_le ?_
      push_cast
      exact mul_le_of_le_one_left hn1.le (by linarith)
    · have h1 := Nat.floor_le hm0
      have h2 := Nat.lt_floor_add_one ((a+b)/2 * (n+1))
      have h3 : (⌊(a+b)/2 * (n+1)⌋₊ : ℝ)/(n+1) ≤ (a+b)/2 := (div_le_iff₀ hn1).2 h1
      have h4 : (a+b)/2 < (⌊(a+b)/2 * (n+1)⌋₊ : ℝ)/(n+1) + 1/(n+1) := by
        rw [← add_div]
        exact (lt_div_iff₀ hn1).2 h2
      rw [abs_lt]
      constructor <;> linarith
  refine ⟨q k, Finset.mem_image_of_mem q (Finset.mem_range.2 (by omega)), ?_⟩
  set j := q k with hj
  set T := F.firstTime {pt (z j)} with hT
  have hTm : T ∈ Ioo a b := by
    have h1 := hq k hk
    rw [Real.dist_eq, ← hj, ← hT] at h1
    rw [abs_lt] at h1 hkm
    constructor <;> linarith
  obtain ⟨t0, ht0, huniq⟩ := hd.1 j
  have hTt : T = t0 := by
    have e : {t ∈ I | F.run t ∈ ({pt (z j)} : Set Sph)} = {t0} := by
      ext t
      constructor
      · exact fun h => huniq t h
      · rintro rfl
        exact ht0
    rw [hT]
    show sInf (insert 1 {t ∈ I | F.run t ∈ ({pt (z j)} : Set Sph)}) = t0
    rw [e, csInf_pair]
    exact inf_eq_right.2 ht0.1.2
  have hrT : F.run T = pt (z j) := hTt ▸ ht0.2
  have hzc : pt (z j) ∈ closure V := by
    rw [htr', ← hrT]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hTm)
  have hs1 : s ≤ 1 := hs.2
  have htrace : (F.part 0 s).trace = F.run '' Icc 0 s :=
    N15_1.trace_part F le_rfl hs.1 hs1
  have hsa : s ≤ a := by
    refine le_csInf ⟨u0, hu0⟩ fun t h => ?_
    by_contra hlt
    exact (hVsub h.2).2 (htrace ▸ ⟨t, ⟨h.1.1, (not_le.1 hlt).le⟩, rfl⟩)
  have hzB : pt (z j) ∉ (F.part 0 s).trace := by
    rw [htrace]
    rintro ⟨t, hts, e⟩
    have : t = t0 := huniq t ⟨⟨hts.1, hts.2.trans hs1⟩, e⟩
    linarith [hTm.1, hts.2]
  have hzH : z j ∈ H := hz.1.1 (mem_range_self _)
  have hclosed : IsClosed (F.part 0 s).trace := by
    rw [htrace]
    exact (isCompact_Icc.image_of_continuousOn
      ((N1_2.continuousOn_run F).mono (Icc_subset_Icc le_rfl hs1))).isClosed
  have hO : IsOpen {w : ℂ | w ∈ H ∧ pt w ∉ (F.part 0 s).trace} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (hclosed.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO (z j) ⟨hzH, hzB⟩
  set W := pt '' Metric.ball (z j) r with hW
  have hWo : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hWc : IsPreconnected W :=
    (convex_ball (z j) r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hWsub : W ⊆ F.remaining half s := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem _ (hball hw).1, (hball hw).2⟩
  obtain ⟨p, hpW, hpV⟩ := mem_closure_iff.1 hzc W hWo
    (mem_image_of_mem _ (Metric.mem_ball_self hr))
  have hVc : IsPreconnected V := hVv ▸ isPreconnected_connectedComponentIn
  have hUc : IsPreconnected (V ∪ W) := hVc.union p hpV hpW hWc
  have hvV : v ∈ V := hVv ▸ mem_connectedComponentIn hv
  have := hUc.subset_connectedComponentIn (Or.inl hvV) (union_subset hVsub hWsub)
  rw [← hVv] at this
  exact this (Or.inr (mem_image_of_mem _ (Metric.mem_ball_self hr)))

end IGBlueprint.Lib.N36_3
