import IGBlueprint.Lib.N11_4SqhBsr
import IGBlueprint.Lib.N7_4FinBC

/-! # Node 11.4, the middle of a walk: the stroke in the chart of the chord, and `KeepStep`

`Rn d σ Q`: `Q` is the stroke `σ` in the chart of `d`. `thin_of`: the line after a part of the stroke has no piece on the rest. `keepStep`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqc (Nice)

variable {d : ChordData} {σ τ y : Curve} {Q P T : Set Sph} {Z : SphereMap} {u : Word} {a : Stage} {t : ℝ≥0}

/-- The stroke in the chart of the chord. -/
structure Rn (d : ChordData) (σ : Curve) (Q : Set Sph) : Prop where
  sub : Q ⊆ closure half
  clos : IsClosed Q
  zero : pt 0 ∈ Q
  inj : InjOn d.f Q
  tr : σ.trace = d.f '' Q
  con : ∀ C ⊆ σ.trace, IsPreconnected C → Disjoint C d.region → C.Subsingleton

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem const_trace (p : Sph) : (Curve.const p).trace = {p} := by
  unfold Curve.const
  rw [N5_2.trace_ofFun continuousOn_const]
  exact (Set.nonempty_of_mem (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)).image_const p

/-- A path in the half plane with a simple picture: the picture is run through once. -/
theorem run_inj (hd : d.good) (hy : y.trace ⊆ closure half) (hs : y.Simple) (h : (y.map d.f).Simple) : InjOn (d.f ∘ y.run) unitInterval := by
  have hF : ContinuousOn (d.f ∘ y.run) unitInterval := hd.2.1.2.comp (run_cont y).continuousOn fun s hs => hy ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := N17_3Fin.clocked_fun hF
  have key : ∀ r ∈ unitInterval, ∀ s ∈ unitInterval, r ≤ s → d.f (y.run r) = d.f (y.run s) → r = s := by
    intro r hr s hs' hrs e
    have e1 : κ r = κ s := h (hκ.maps hr) (hκ.maps hs') (by
      show (Curve.ofFun (d.f ∘ y.run)).run _ = (Curve.ofFun (d.f ∘ y.run)).run _
      rw [hκ.run r hr, hκ.run s hs']; exact e)
    have h1 := fibre_subsingleton hd.2.1 hd.2.2 (p := d.f (y.run r)) (isPreconnected_Icc.image y.run (run_cont y).continuousOn) (T := y.run '' Icc r s)
      (by rintro _ ⟨q, hq, rfl⟩; exact hy ⟨q, ⟨hr.1.trans hq.1, hq.2.trans hs'.2⟩, rfl⟩) (by
        rintro _ ⟨q, hq, rfl⟩
        have hq' : q ∈ unitInterval := ⟨hr.1.trans hq.1, hq.2.trans hs'.2⟩
        have e2 : κ q = κ r := le_antisymm ((hκ.mono hq' hs' hq.2).trans e1.ge) (hκ.mono hr hq' hq.1)
        have h2 := hκ.run q hq'
        rw [e2, hκ.run r hr] at h2
        exact h2.symm)
    exact hs hr hs' (h1 ⟨r, ⟨le_rfl, hrs⟩, rfl⟩ ⟨s, ⟨hrs, le_rfl⟩, rfl⟩)
  intro r hr s hs' e
  rcases le_total r s with k | k
  · exact key r hr s hs' k e
  · exact (key s hs' r hr k e.symm).symm

theorem rn_nice (hd : d.good) (n : Nice y) (h : (y.map d.f).Simple) : Rn d (y.map d.f) y.trace := by
  have hy := N11_4Sqc.trace_shut n
  have hi := run_inj hd hy n.simple h
  have tr := N19_2.trace_map_eq hy hd.2.1.2
  refine ⟨hy, trace_cl y, ⟨0, ⟨le_rfl, zero_le_one⟩, n.start⟩, ?_, tr, fun C hC hc hdis => ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ e
    rw [hi hr hs e]
  · set F : unitInterval → Sph := fun s => d.f (y.run s) with hF
    have cF : Continuous F := by
      have h1 : ContinuousOn (d.f ∘ y.run) unitInterval := hd.2.1.2.comp (run_cont y).continuousOn fun s hs => hy ⟨s, hs, rfl⟩
      exact continuousOn_iff_continuous_restrict.1 h1
    have iF : Function.Injective F := fun r s e => Subtype.ext (hi r.2 s.2 e)
    have hr : C ⊆ range F := fun c hcC => by
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := tr.subset (hC hcC)
      exact ⟨⟨s, hs⟩, e⟩
    have hA := (hc.preimage_of_isClosedMap iF cF.isClosedMap hr).ordConnected
    have key : ∀ r s : unitInterval, F r ∈ C → F s ∈ C → ¬ r < s := by
      intro r s h1 h2 hl
      obtain ⟨q, hq, hq'⟩ := n.thin r s r.2.1 hl s.2.2
      have hqI : q ∈ unitInterval := ⟨r.2.1.trans hq.1, hq.2.trans s.2.2⟩
      have h3 : F ⟨q, hqI⟩ ∈ C := hA.out h1 h2 (show (⟨q, hqI⟩ : unitInterval) ∈ Icc r s from ⟨hq.1, hq.2⟩)
      exact disjoint_left.1 hdis h3 ⟨y.run q, by rw [← N11_4Sqc.pt_pth n.fin hqI]; exact ⟨_, hq', rfl⟩, rfl⟩
    intro c hc c' hc'
    obtain ⟨r, rfl⟩ := hr hc
    obtain ⟨s, rfl⟩ := hr hc'
    rcases lt_trichotomy r s with k | k | k
    · exact absurd k (key r s hc hc')
    · rw [k]
    · exact absurd k (key s r hc' hc)

theorem rn_of (hd : d.good) (hσ : Run d σ) : ∃ Q, Rn d σ Q := by
  rcases hσ with rfl | ⟨s1, -, a, t, ha, h0, ht, rfl⟩
  · refine ⟨{pt 0}, ⟨by rintro _ rfl; exact N11_4.zero_mem_closure_half, isClosed_singleton, rfl, injOn_singleton _ _, by rw [const_trace, image_singleton]; rfl, fun C hC _ _ => ?_⟩⟩
    rw [const_trace] at hC
    exact subsingleton_singleton.anti hC
  · exact ⟨_, rn_nice hd (N11_4Sqc.nice_of_fine ha h0 ht (N11_4Sqc.simple_of_map ha h0 ht hd.2.1.2 hd.2.1.1.2.2.1.injOn s1)) s1⟩

/-- The points of a nice path in the half plane are dense in it. -/
theorem nice_dense (n : Nice y) : y.trace ⊆ closure (y.trace ∩ half) := by
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_closure_iff]
  intro O hO hsO
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (run_cont y)) s hsO
  have key : ∀ r q : ℝ, 0 ≤ r → r < q → q ≤ 1 → s - ε/2 ≤ r → q ≤ s + ε/2 → (O ∩ (y.trace ∩ half)).Nonempty := by
    intro r q h0 h1 h2 h3 h4
    obtain ⟨v, hv, hv'⟩ := n.thin r q h0 h1 h2
    have hvI : v ∈ unitInterval := ⟨h0.trans hv.1, hv.2.trans h2⟩
    exact ⟨y.run v, hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]), ⟨v, hvI, rfl⟩,
      by rw [← N11_4Sqc.pt_pth n.fin hvI]; exact ⟨_, hv', rfl⟩⟩
  rcases hs.2.eq_or_lt with h | h
  · exact key (max 0 (s - ε/2)) s (le_max_left _ _) (max_lt (by linarith) (by linarith)) hs.2 (le_max_right _ _) (by linarith)
  · exact key s (min 1 (s + ε/2)) hs.1 (lt_min h (by linarith)) (min_le_left _ _) (by linarith) (min_le_right _ _)

namespace Rn
variable (R : Rn d σ Q) (hd : d.good)
include R hd

/-- Points of the half plane over the stroke are on it. -/
theorem on_it {p : Sph} (hp : p ∈ half) (h : d.f p ∈ σ.trace) : p ∈ Q := by
  obtain ⟨q, hq, e⟩ := R.tr.subset h
  have hq' : q ∈ half := by
    by_contra k
    exact N11_4Sqd.bdry_out hd.2.1 hd.2.2 (R.sub hq) k (e ▸ ⟨p, hp, rfl⟩)
  rwa [← hd.2.1.1.2.2.1.injOn hq' hp e]

theorem part (n : Nice y) (h : (y.map d.f).trace ⊆ σ.trace) : y.trace ⊆ Q := by
  refine (nice_dense n).trans (closure_minimal ?_ R.clos)
  rintro p ⟨h1, h2⟩
  refine R.on_it hd h2 (h ?_)
  rw [N19_2.trace_map_eq (N11_4Sqc.trace_shut n) hd.2.1.2]; exact ⟨p, h1, rfl⟩

variable (S : Stg d.w P Z u) (hP : P ⊆ Q) (hT : T ⊆ σ.trace) (hm : ∀ p ∈ P, d.f p ∈ T → d.f p = d.f (Z (pt 0)))
include S hP hm

omit hd in
theorem tip_of {p : Sph} (hp : p ∈ closure half) (h : Z p ∈ P) (h' : d.f (Z p) ∈ T) : p = pt 0 :=
  S.tip1 p hp (R.inj (hP h) (hP S.tip) (hm _ h h'))

include hT

/-- **The line after a part of the stroke has no piece on the rest.** -/
theorem thin_of : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, (d.f ∘ Z) (realPt z) ∉ T := by
  intro x y hxy
  by_contra k
  push Not at k
  obtain ⟨x', y', h1, h2, h3, h4⟩ : ∃ x' y' : ℝ, x' < y' ∧ x < x' ∧ y' < y ∧ (0 : ℝ) ∉ Icc x' y' := by
    by_cases h0 : 0 < y
    · have h5 : max x 0 < y := max_lt hxy h0
      have h6 := le_max_left x 0
      have h7 := le_max_right x 0
      exact ⟨(2 * max x 0 + y) / 3, (max x 0 + 2 * y) / 3, by linarith, by linarith, by linarith, fun h => by linarith [h.1]⟩
    · exact ⟨(2 * x + y) / 3, (x + 2 * y) / 3, by linarith, by linarith, by linarith, fun h => by linarith [h.2]⟩
  have hI : ∀ v ∈ Icc x' y', v ∈ Ioo x y := fun v hv => ⟨h2.trans_le hv.1, hv.2.trans_lt h3⟩
  have ext := comp_ext hd.2.1 hd.2.2 S.ext S.upH
  have r1 : (d.f ∘ Z) '' half ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact hd.2.2 ⟨_, S.maps hp, rfl⟩
  have hc : IsPreconnected ((d.f ∘ Z) '' (realPt '' Icc x' y')) := by
    refine (isPreconnected_Icc.image _ rp_emb.continuous.continuousOn).image _ (ext.2.mono ?_)
    rintro _ ⟨v, -, rfl⟩; exact real_cl v
  have hs := R.con _ (by rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact hT (k v (hI v hv))) hc (by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ hr
    have v0 : v ≠ 0 := fun e => h4 (e ▸ hv)
    by_cases hh : Z (realPt v) ∈ half
    · have hp : Z (realPt v) ∈ P := by
        by_contra hp
        obtain ⟨s, hs⟩ := ray_or v0
        obtain ⟨r, -, er, -⟩ := S.rd s v hs hp
        exact N7_3Fin.realPt_not_half r (er ▸ hh)
      exact v0 (rp_inj ((R.tip_of S hP hm (real_cl v) hp (k v (hI v hv))).trans zero_real))
    · exact N11_4Sqd.bdry_out hd.2.1 hd.2.2 (S.clm (real_cl v)) hh hr)
  have h5 := fibre_subsingleton ext r1 (p := (d.f ∘ Z) (realPt x')) (isPreconnected_Icc.image realPt rp_emb.continuous.continuousOn) (T := realPt '' Icc x' y')
    (by rintro _ ⟨v, -, rfl⟩; exact real_cl v) (by
      rintro _ ⟨v, hv, rfl⟩
      exact hs ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨_, ⟨x', ⟨le_rfl, h1.le⟩, rfl⟩, rfl⟩)
  exact h1.ne (rp_inj (h5 ⟨x', ⟨le_rfl, h1.le⟩, rfl⟩ ⟨y', ⟨h1.le, le_rfl⟩, rfl⟩))

/-- **How the rest touches the line.** -/
theorem tc (hf : Firm d σ) (hc : IsClosed T) : Tc d P Z T := by
  have ext := comp_ext hd.2.1 hd.2.2 S.ext S.upH
  have val : ∀ x : ℝ, realPt x ∈ closure (half ∩ (d.f ∘ Z) ⁻¹' T) → d.f (Z (realPt x)) ∈ T := fun x hx => by
    have h1 := ((ext.2 _ (real_cl x)).mono (inter_subset_left.trans subset_closure)).mem_closure_image hx
    exact closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact hp.2) hc h1
  refine ⟨R.thin_of hd S hP hT hm, fun x hx hx' => rp_inj ((R.tip_of S hP hm (real_cl x) hx' (val x hx)).trans zero_real), fun x hx _ s y hy hm' ey => ?_⟩
  have h1 := val x hx
  rw [ey] at h1
  refine hf s y hy hm' (hT h1) fun e => ?_
  have h2 : Z (realPt x) ∈ Q := by
    have h3 := ((S.ext.2 _ (real_cl x)).mono (inter_subset_left.trans subset_closure)).mem_closure_image hx
    exact closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact R.on_it hd (S.maps hp.1) (hT hp.2)) R.clos h3
  rw [ey] at h2
  exact ray_ne hy (rp_inj ((R.inj h2 R.zero e).trans zero_real))

end Rn

/-! ### Parts -/

theorem pre_trace (c : Curve) {r : ℝ} (hr : r ∈ unitInterval) : (c.part 0 r).trace ⊆ c.run '' Icc 0 r := by
  rintro _ ⟨s, hs, rfl⟩
  rw [N17_1Fin.part_run c hr hs]
  exact ⟨r * s, ⟨mul_nonneg hr.1 hs.1, mul_le_of_le_one_right hr.1 hs.2⟩, rfl⟩

theorem join_left {b c : Curve} (h : b.finish = c.start) (hs : (b.join c).Simple) (hb : ¬ b.trace.Subsingleton) : b.Simple := by
  have cb : ∃ x ∈ unitInterval, b.run x ≠ b.run 0 := by
    by_contra k
    push Not at k
    refine hb ?_
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    rw [k r hr, k s hs]
  by_cases cc : ∃ x ∈ unitInterval, c.run x ≠ c.run 0
  · obtain ⟨θ, h0, h1, e, -⟩ := N1_1J.join_parts h cb (N10_7.start_ne_finish_of_join_simple h hs cc)
    rw [← e]; exact N43_4Fin.part_simple hs h0 h1.le
  · push Not at cc
    have e : c = Curve.const b.finish := by
      rw [h]
      refine (N42_1Fin.ofFun_run c).symm.trans (N6_3.ofFun_congr fun s hs => cc s hs)
    rw [e, N8_4Fin.join_const] at hs
    exact hs

/-- The picture of a path of a stage is not a point. -/
theorem seg_moves (hd : d.good) {w : Word} (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) : ¬ ((a.segment t).map d.f).trace.Subsingleton := by
  intro h
  obtain ⟨b', hb', -, he, -, hs', -⟩ := exists_long ha h0 ht
  have e1 : (a.segment t).trace = pt '' (a.η '' Icc 0 t) := by
    rw [← hs', StrongMarkov.trace_segment hb'.good h0]
    exact congrArg (image pt) (image_congr fun u hu => he u hu.2)
  have hcl : (a.segment t).trace ⊆ closure half := by
    rw [e1]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact N4_5.pt_mem_closure_half (ha.traced.generated.2.1 _ ((ENNReal.coe_le_coe.2 hs.2).trans ht))
  rw [N19_2.trace_map_eq hcl hd.2.1.2] at h
  have m0 : pt (a.η 0) ∈ (a.segment t).trace := e1 ▸ ⟨_, ⟨0, ⟨le_rfl, h0.le⟩, rfl⟩, rfl⟩
  have h2 : t / 2 < t := half_lt_self h0
  have m1 : pt (a.η (t/2)) ∈ (a.segment t).trace := e1 ▸ ⟨_, ⟨t/2, ⟨zero_le, h2.le⟩, rfl⟩, rfl⟩
  have h1 := fibre_subsingleton hd.2.1 hd.2.2 (p := d.f (pt (a.η 0))) (N11_4Sqc.trace_conn (a.segment t)) hcl fun v hv => h ⟨v, hv, rfl⟩ ⟨_, m0, rfl⟩
  have h3 := ha.simple.1 (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h0) ht) (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h2) ht) (OnePoint.coe_injective (h1 m0 m1))
  exact (half_pos h0).ne h3

/-- **A part of a stroke is simple.** -/
theorem part_facts (hd : d.good) (hσ : Run d σ) {w : Word} (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (h : ((a.segment t).map d.f).Prefix σ ∨ ∃ τ, ((a.segment t).map d.f).finish = τ.start ∧ σ = ((a.segment t).map d.f).join τ) :
    ((a.segment t).map d.f).Simple ∧ ((a.segment t).map d.f).trace ⊆ σ.trace ∧ σ.Simple := by
  have hn := seg_moves hd ha h0 ht
  have hs : ((a.segment t).map d.f).trace ⊆ σ.trace := by
    rcases h with ⟨r, hr, e⟩ | ⟨τ, e, rfl⟩
    · rw [← e]
      exact (pre_trace σ hr).trans (image_mono fun s hs => ⟨hs.1, hs.2.trans hr.2⟩)
    · rw [N7_3Fin.trace_join e]; exact subset_union_left
  have hσs : σ.Simple := by
    rcases hσ with rfl | h'
    · rw [const_trace] at hs; exact absurd (subsingleton_singleton.anti hs) hn
    · exact h'.1
  refine ⟨?_, hs, hσs⟩
  rcases h with ⟨r, hr, e⟩ | ⟨τ, e, rfl⟩
  · rcases hr.1.eq_or_lt with k | k
    · exfalso
      refine hn ?_
      have h1 := pre_trace σ hr
      rw [e, ← k, Icc_self, image_singleton] at h1
      exact subsingleton_singleton.anti h1
    · rw [← e]; exact N43_4Fin.part_simple hσs k hr.2
  · exact join_left e hσs hn

/-- What is left of a chord. -/
theorem kept_of (hd : d.good) (S : Stg d.w P Z u) (ht : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, (d.f ∘ Z) (realPt z) ∉ T) : Kept d ⟨u, d.f ∘ Z⟩ T := by
  have r1 : (d.f ∘ Z) '' half ⊆ d.region := by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, S.maps hp, rfl⟩
  have ext := comp_ext hd.2.1 hd.2.2 S.ext S.upH
  exact ⟨ext, r1.trans hd.2.2, r1, ht⟩

theorem thin_empty (f : SphereMap) : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, f (realPt z) ∉ (∅ : Set Sph) := fun x y h => by
  obtain ⟨z, h1, h2⟩ := exists_between h; exact ⟨z, ⟨h1, h2⟩, notMem_empty _⟩

theorem keepStep : KeepStep := by
  intro d σ hd hσ
  obtain ⟨Q, R⟩ := rn_of hd hσ
  have S0 := stg_id hd.1.1
  have m0 : ({pt 0} : Set Sph) ⊆ Q := singleton_subset_iff.2 R.zero
  constructor
  · rintro a (rfl | ⟨a, t, ha, h0, ht, hp, rfl⟩)
    · exact kept_of hd S0 (thin_empty _)
    · obtain ⟨h1, -, -⟩ := part_facts hd hσ ha h0 ht (.inl hp)
      have h2 := N11_4Sqc.simple_of_map ha h0 ht hd.2.1.2 hd.2.1.1.2.2.1.injOn h1
      exact kept_of hd (stg_fine hd.1.1 ha h0 ht h2).1 (thin_empty _)
  · rintro a τ (⟨rfl, rfl⟩ | ⟨a, t, ha, h0, ht, e, rfl, rfl⟩)
    · exact ⟨Subset.rfl, kept_of hd S0 (R.thin_of hd S0 m0 Subset.rfl (by rintro _ rfl _; rfl))⟩
    · obtain ⟨h1, h3, h4⟩ := part_facts hd hσ ha h0 ht (.inr ⟨τ, e, rfl⟩)
      have h2 := N11_4Sqc.simple_of_map ha h0 ht hd.2.1.2 hd.2.1.1.2.2.1.injOn h1
      obtain ⟨S, tip⟩ := stg_fine hd.1.1 ha h0 ht h2
      have hs : τ.trace ⊆ (((a.segment t).map d.f).join τ).trace := by rw [N7_3Fin.trace_join e]; exact subset_union_right
      refine ⟨hs, kept_of hd S (R.thin_of hd S (R.part hd (N11_4Sqc.nice_of_fine ha h0 ht h2) h3) hs fun p hp hpT => ?_)⟩
      rw [tip, ← N62_6Fin.finish_map' (hd.2.1.2.mono S.sub), e]
      exact N7_4Fin.join_meet e h4 (by rw [N19_2.trace_map_eq S.sub hd.2.1.2]; exact ⟨p, hp, rfl⟩) hpT

end IGBlueprint.Lib.N11_4Sqh
