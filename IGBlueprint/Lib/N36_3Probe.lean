import IGBlueprint.Lib.N36_3Agree

/-!
# Node 36.3: one probe of a birth domain

Components of the complement of the past of a branch, the pieces of the branch, and the time change
between two probes that are not yet cut off from each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

/-- The past of the branch of probe `n`. -/
def rdTr (n : ℕ) (s : ℝ≥0) : Set Sph := pos K w h (z n) '' Icc 0 s

/-- A component of the complement of that past. -/
def rdCmp (n : ℕ) (s : ℝ≥0) (y : Sph) : Set Sph :=
  connectedComponentIn (half \ rdTr K w z h n s) y

/-- The probe `m` is not yet cut off from the probe `n` at time `t` of `n`. -/
def rdConn (n m : ℕ) (t : ℝ≥0) : Prop := pt (z m) ∈ rdCmp K w z h n t (pt (z n))

/-- The piece of the branch of probe `n` between two times. -/
def rdPc (n : ℕ) (x y : ℝ≥0) : Curve :=
  Curve.ofFun fun e => pos K w h (z n) (x + (y - x) * e.toNNReal)

def rdEnds (n : ℕ) (s : ℝ≥0) : Prop :=
  gapAt (radialTarget K w (z n) h) i s = 0 ∨ gapAt (radialTarget K w (z n) h) i s = fullTurn

def rdMid (n : ℕ) (s : ℝ≥0) : Prop :=
  gapAt (radialTarget K w (z n) h) i s ∈ Ioo 0 fullTurn

theorem rd_not_mid {n : ℕ} {s : ℝ≥0} (he : rdEnds K w i z h n s) :
    ¬ rdMid K w i z h n s := by
  rintro ⟨h1, h2⟩
  rcases he with e | e
  · exact h1.ne' e
  · exact h2.ne e

/-- What is used of the branch of one probe. -/
def RdOk (n : ℕ) : Prop :=
  (radialTarget K w (z n) h).life = ⊤ ∧ (radialTarget K w (z n) h).valid ∧
    Tendsto (radialTarget K w (z n) h).tip atTop (𝓝 0)

section
variable (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
include hz hr

theorem rd_memH (n : ℕ) : z n ∈ H := hz.1.1 (mem_range_self _)

theorem rd_cont (n : ℕ) : Continuous (pos K w h (z n)) :=
  continuous_branch (rd_memH K w z h hz hr n) (hr n).1 (hr n).2.1

theorem rd_trClosed (n : ℕ) (s : ℝ≥0) : IsClosed (rdTr K w z h n s) :=
  (isCompact_Icc.image (rd_cont K w z h hz hr n)).isClosed

theorem rd_open (n : ℕ) (s : ℝ≥0) : IsOpen (half \ rdTr K w z h n s) :=
  N1_1.isOpen_half.sdiff (rd_trClosed K w z h hz hr n s)

theorem rd_target (n : ℕ) (s : ℝ≥0) : pt (z n) ∈ half \ rdTr K w z h n s := by
  have huH := rd_memH K w z h hz hr n
  have hg : diskGenerated (radialTarget K w (z n) h).W s :=
    (hr n).2.1.2 _ (by rw [(hr n).1]; exact ENNReal.coe_lt_top)
  refine ⟨mem_image_of_mem _ huH, ?_⟩
  rintro ⟨x, hx, e⟩
  have e3 : diskToHalf (z n) (pt 0) = pt (z n) := by
    show (if (0 : ℂ) = 1 then pole else pt ((z n - 0*star (z n))/(1-0))) = pt (z n)
    simp
  have h0 := diskToHalf_pt_injective huH (e.trans e3.symm)
  have h1 := zero_mem_radialDomain hg
  rw [hg.2.2.2.2.2] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨x, hx, h0⟩

theorem rd_birthDom (n : ℕ) (s t : ℝ≥0) :
    birthDom K w z h ⟨n, s, t⟩ = rdCmp K w z h n s (pt (z n)) := by
  show connectedComponentIn (half \ (pieceAt K w z h ⟨n, s, t⟩ 0 s).trace) (pt (z n)) = _
  rw [pieceAt_trace K w z h hz ⟨n, s, t⟩ ⟨(hr n).1, (hr n).2.1⟩ (show (0 : ℝ≥0) ≤ _ from bot_le)]
  rfl

theorem rd_pcTrace (n : ℕ) {x y : ℝ≥0} (hxy : x ≤ y) :
    (rdPc K w z h n x y).trace = pos K w h (z n) '' Icc x y :=
  pieceAt_trace K w z h hz ⟨n, x, y⟩ ⟨(hr n).1, (hr n).2.1⟩ hxy

theorem rd_past (n : ℕ) {s x : ℝ≥0} (hx : s ≤ x) :
    pos K w h (z n) x ∈ closure (rdCmp K w z h n s (pt (z n))) := by
  rw [← rd_birthDom K w z h hz hr n s s]
  exact tip_mem_birthDom K w z h hz ⟨n, s, s⟩ ⟨(hr n).1, (hr n).2.1⟩ hx

/-- A branch does not stay in its past. -/
theorem rd_new (n : ℕ) {s v : ℝ≥0} (hsv : s < v) :
    ∃ x ∈ Icc s v, pos K w h (z n) x ∈ rdCmp K w z h n s (pt (z n)) := by
  have hu := rd_memH K w z h hz hr n
  set r := radialTarget K w (z n) h with hr'
  have hg : ∀ x : ℝ≥0, diskGenerated r.W x := fun x =>
    (hr n).2.1.2 x (by rw [(hr n).1]; exact ENNReal.coe_lt_top)
  have hw : ∃ x ∈ Icc s v, r.tip x ∈ D \ r.tip '' Icc 0 s := by
    by_contra hne
    push Not at hne
    refine radialDomain_ne (hg s) (hg v) hsv ?_
    rw [(hg v).2.2.2.2.2, (hg s).2.2.2.2.2]
    congr 1
    refine Subset.antisymm
      (diff_subset_diff_right (image_mono (Icc_subset_Icc le_rfl hsv.le))) ?_
    rintro y ⟨hy, hyn⟩
    refine ⟨hy, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rcases le_total x s with hxs | hxs
    · exact hyn ⟨x, ⟨hx.1, hxs⟩, rfl⟩
    · refine hyn ?_
      by_contra hn
      exact hne x ⟨hxs, hx.2⟩ ⟨hy, hn⟩
  obtain ⟨x, hx, hxD, hxn⟩ := hw
  have hxF : pos K w h (z n) x ∈ half \ rdTr K w z h n s := by
    refine ⟨diskToHalf_mem_half hu (mem_ball_zero_iff.1 hxD), ?_⟩
    rintro ⟨y, hy, e⟩
    exact hxn ⟨y, hy, diskToHalf_pt_injective hu e⟩
  refine ⟨x, hx, ?_⟩
  unfold rdCmp
  rw [component_eq_of_mem_closure (rd_open K w z h hz hr n s) hxF
    (rd_past K w z h hz hr n hx.1)]
  exact mem_connectedComponentIn hxF

theorem rd_pcInj (n : ℕ) {x y : ℝ≥0} (e : rdPc K w z h n 0 x = rdPc K w z h n 0 y) : x = y := by
  have key : ∀ x y : ℝ≥0, x < y → rdPc K w z h n 0 x ≠ rdPc K w z h n 0 y := by
    intro x y hxy e
    have h1 := congrArg Curve.trace e
    rw [rd_pcTrace K w z h hz hr n (show (0 : ℝ≥0) ≤ _ from bot_le), rd_pcTrace K w z h hz hr n (show (0 : ℝ≥0) ≤ _ from bot_le)] at h1
    obtain ⟨c, hc, hm⟩ := rd_new K w z h hz hr n hxy
    have h2 : pos K w h (z n) c ∈ pos K w h (z n) '' Icc 0 x :=
      h1 ▸ mem_image_of_mem _ ⟨bot_le, hc.2⟩
    exact (connectedComponentIn_subset _ _ hm).2 h2
  rcases lt_trichotomy x y with c | c | c
  · exact absurd e (key x y c)
  · exact c
  · exact absurd e.symm (key y x c)

theorem rd_pcPrefix (n : ℕ) {x y y' : ℝ≥0} (hxy : x ≤ y) (hyy : y ≤ y') :
    (rdPc K w z h n x y).Prefix (rdPc K w z h n x y') := by
  set F : ℝ → Sph := fun e => pos K w h (z n) (x + (y' - x) * e.toNNReal) with hF
  have hFc : ContinuousOn F unitInterval :=
    ((rd_cont K w z h hz hr n).comp (continuous_const.add
      (continuous_const.mul continuous_real_toNNReal))).continuousOn
  set c : ℝ≥0 := (y - x) / (y' - x) with hc
  have hcI : (c : ℝ) ∈ unitInterval := ⟨c.2, by
    exact_mod_cast div_le_one_of_le₀ (tsub_le_tsub_right hyy x) zero_le'⟩
  have e1 : (y' - x) * c = y - x := by
    rcases eq_or_ne (y' - x) 0 with h0 | h0
    · have h1 := tsub_le_tsub_right hyy x
      rw [h0] at h1
      rw [h0, zero_mul]
      exact (le_antisymm h1 bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have e2 : rdPc K w z h n x y = Curve.ofFun (fun e => F ((c : ℝ) * e)) := by
    refine N1_2.ofFun_congr fun e _ => ?_
    show pos K w h (z n) (x + (y - x) * e.toNNReal) =
      pos K w h (z n) (x + (y' - x) * ((c : ℝ) * e).toNNReal)
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe, ← mul_assoc, e1]
  rw [e2]
  exact prefix_ofFun hFc hcI

theorem rd_pcNontrivial (n : ℕ) {x y : ℝ≥0} (hxy : x < y) :
    (rdPc K w z h n x y).Nontrivial := by
  show (rdPc K w z h n x y).trace.Nontrivial
  rw [rd_pcTrace K w z h hz hr n hxy.le]
  obtain ⟨c, hc, hm⟩ := rd_new K w z h hz hr n hxy
  refine ⟨_, mem_image_of_mem _ ⟨le_rfl, hxy.le⟩, _, mem_image_of_mem _ hc, fun e => ?_⟩
  exact (connectedComponentIn_subset _ _ hm).2 (e ▸ ⟨x, ⟨bot_le, le_rfl⟩, rfl⟩)

theorem rd_connAnti (n m : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (hc : rdConn K w z h n m t) :
    rdConn K w z h n m s :=
  connectedComponentIn_mono _ (diff_subset_diff_right (image_mono (Icc_subset_Icc le_rfl hst))) hc

theorem rd_connOpen (n m : ℕ) {t : ℝ≥0} (hc : rdConn K w z h n m t) :
    ∃ t', t < t' ∧ rdConn K w z h n m t' := by
  set C := rdCmp K w z h n t (pt (z n)) with hC
  have hCo : IsOpen C := (rd_open K w z h hz hr n t).connectedComponentIn
  have hsub : C ⊆ half \ rdTr K w z h n t := connectedComponentIn_subset _ _
  have hzn : pt (z n) ∈ C := mem_connectedComponentIn (rd_target K w z h hz hr n t)
  set P : Set ℂ := pt ⁻¹' C with hP
  have hPo : IsOpen P := hCo.preimage OnePoint.continuous_coe
  have himg : pt '' P = C := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    obtain ⟨v, -, e⟩ := (hsub hy).1
    exact ⟨v, e⟩
  have hPc : IsConnected P := by
    refine ⟨⟨z n, hzn⟩, ?_⟩
    have h1 : IsPreconnected (pt '' P) := himg ▸ isPreconnected_connectedComponentIn
    exact OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 h1
  have hj := (hPo.isConnected_iff_isPathConnected.1 hPc).joinedIn (z n) hzn (z m) hc
  set γ := hj.somePath with hγ
  set Q : Set Sph := range fun x => pt (γ x) with hQ
  have hQc : IsCompact Q := isCompact_range (OnePoint.continuous_coe.comp γ.continuous)
  have hQC : Q ⊆ C := by
    rintro _ ⟨x, rfl⟩
    exact hj.somePath_mem x
  have hQp : IsPreconnected Q :=
    isPreconnected_range (OnePoint.continuous_coe.comp γ.continuous)
  have hU : (pos K w h (z n)) ⁻¹' Qᶜ ∈ 𝓝 t :=
    (hQc.isClosed.isOpen_compl.preimage (rd_cont K w z h hz hr n)).mem_nhds
      fun hm => (hsub (hQC hm)).2 ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  obtain ⟨u, hu, hsubU⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, lt_add_one t⟩
  obtain ⟨t', ht1, ht2⟩ := exists_between hu
  refine ⟨t', ht1, ?_⟩
  have hQF : Q ⊆ half \ rdTr K w z h n t' := by
    intro y hy
    refine ⟨(hsub (hQC hy)).1, ?_⟩
    rintro ⟨x, hx, e⟩
    rcases le_total x t with c | c
    · exact (hsub (hQC hy)).2 ⟨x, ⟨hx.1, c⟩, e⟩
    · exact hsubU ⟨c, hx.2.trans_lt ht2⟩ (show pos K w h (z n) x ∈ Q from e.symm ▸ hy)
  refine hQp.subset_connectedComponentIn (x := pt (z n)) ?_ hQF ?_
  · exact ⟨0, by simp [γ.source]⟩
  · exact ⟨1, by simp [γ.target]⟩

end

section
variable (hQ : ∀ n m, z n ≠ z m → PairAgree K w i h (z n) (z m))
variable (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
include hz hr hQ

/-- The time change between two probes that are not yet cut off. -/
theorem rd_match (n m : ℕ) {t : ℝ≥0} (hc : rdConn K w z h n m t) :
    ∃ σ : ℝ≥0 → ℝ≥0, σ 0 = 0 ∧ (∀ x y, x ≤ y → y ≤ t → σ x ≤ σ y) ∧
      (∀ x y, x ≤ y → y ≤ t → ∀ c ∈ Icc (σ x) (σ y), ∃ s ∈ Icc x y, σ s = c) ∧
      (∀ x y, x ≤ y → y ≤ t →
        pos K w h (z m) '' Icc (σ x) (σ y) = pos K w h (z n) '' Icc x y) ∧
      (∀ x y, x ≤ y → y ≤ t → rdPc K w z h m (σ x) (σ y) = rdPc K w z h n x y) ∧
      ∀ s ≤ t, (rdEnds K w i z h n s ↔ rdEnds K w i z h m (σ s)) ∧
        (rdMid K w i z h n s ↔ rdMid K w i z h m (σ s)) := by
  have hPA : PairAgree K w i h (z n) (z m) := by
    rcases eq_or_ne (z n) (z m) with e | e
    · exact e ▸ pairAgree_self K w i h (z n)
    · exact hQ n m e
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := hPA t hc
  have mono : ∀ x y, x ≤ y → y ≤ t → σ x ≤ σ y := fun x y hxy hyt =>
    hσm ⟨bot_le, hxy.trans hyt⟩ ⟨bot_le, hyt⟩ hxy
  have ivt : ∀ x y, x ≤ y → y ≤ t → ∀ c ∈ Icc (σ x) (σ y), ∃ s ∈ Icc x y, σ s = c :=
    fun x y hxy hyt c hcc => intermediate_value_Icc hxy
      (hσc.mono (Icc_subset_Icc bot_le hyt)) hcc
  refine ⟨σ, hσ0, mono, ivt, fun x y hxy hyt => ?_, fun x y hxy hyt => ?_, fun s hs => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, hcc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := ivt x y hxy hyt c hcc
      exact ⟨s, hs, (hσ s (hs.2.trans hyt)).1⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨σ s, ⟨mono x s hs.1 (hs.2.trans hyt), mono s y hs.2 hyt⟩,
        (hσ s (hs.2.trans hyt)).1.symm⟩
  · exact ofFun_timeChange (rd_cont K w z h hz hr m) hσc hσm (fun s hs => (hσ s hs).1) hxy hyt
  · obtain ⟨-, h0, h1, h2⟩ := hσ s hs
    exact ⟨or_congr h0 h1, h2⟩

/-- A probe not yet cut off has the same past at the matched time. -/
theorem rd_matchPast (n m : ℕ) {t : ℝ≥0} (hc : rdConn K w z h n m t) :
    ∃ c : ℝ≥0, rdTr K w z h m c = rdTr K w z h n t := by
  obtain ⟨σ, hσ0, -, -, himg, -, -⟩ := rd_match K w i z h hQ hz hr n m hc
  have h1 := himg 0 t bot_le le_rfl
  rw [hσ0] at h1
  exact ⟨σ t, h1⟩

end

end IGBlueprint.Lib.N36_3
