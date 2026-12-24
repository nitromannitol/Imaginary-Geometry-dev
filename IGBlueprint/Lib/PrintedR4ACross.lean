import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Meetings
import IGBlueprint.Traversals
import IGBlueprint.RegularStarts
import IGBlueprint.RayFamilies
import IGBlueprint.S29OffData
import IGBlueprint.S29Off
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N28_3Rank

/-!
# Crossing bounds for every singular line, on stretches off the real line

First the crossing bounds for a curve which runs along the lines from countably many regular points,
for a field with any harmonic mean (the statements for step data, with the mean made a variable).
Then `singular_line_crossings`, where the mean is `mirrorMean` and `GoesOn` says that the continued
line runs along such lines.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

/-- The piece of `B` on `[s, t]` is a piece of the line `C`. -/
def RunsAlong (B C : Passage) (s t : ℝ) : Prop :=
  s < t ∧ Icc s t ⊆ B.I ∧ ContinuousOn B.pos (Icc s t) ∧
    ∃ s' t' : ℝ, s' < t' ∧ Icc s' t' ⊆ C.I ∧ B.piece s t = C.piece s' t'

private lemma encard_le_of_finset {X : Type*} {s : Set X} {n : ℕ}
    (h : ∀ T : Finset X, ↑T ⊆ s → T.card ≤ n) : s.encard ≤ (n : ℕ∞) := by
  by_contra hc
  rw [not_le] at hc
  have h1 : ((n+1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hc
  obtain ⟨u, hus, hu⟩ := Set.exists_subset_encard_eq h1
  have huf : u.Finite := Set.finite_of_encard_eq_coe hu
  have h2 := h huf.toFinset (by simpa using hus)
  rw [huf.encard_eq_coe_toFinset_card] at hu
  have h3 : huf.toFinset.card = n+1 := by exact_mod_cast hu
  omega

/-- A curve at matching cost zero from a curve which is constant on no interval is read from it
through a continuous increasing change of parameter. -/
private lemma exists_mono_of_matchCost {p q : RawCurve} (h : matchCost p q = 0)
    (hq : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, q t = q a) :
    ∃ φ : unitInterval → unitInterval, Monotone φ ∧ Continuous φ ∧ ∀ u, q (φ u) = p u := by
  have he (n : ℕ) : ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (p u) (q (e u)) < 1 / ((n:ℝ)+1) :=
    IGBlueprint.Lib.N1_2.exists_match h (by positivity)
  choose e he using he
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFt : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (f : ℕ → unitInterval) : ∃ x, Tendsto f F (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (F.map f) (by simp)
    exact ⟨x, hx⟩
  choose φ hφ using fun u => hlim (fun n => e n u)
  choose ψ hψ using fun v => hlim (fun n => (e n).symm v)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hFt
  have hsd (f g : ℕ → unitInterval) (x y : unitInterval) (hf : Tendsto f F (𝓝 x))
      (hg : Tendsto g F (𝓝 y)) (hb : ∀ n, sdist (p (f n)) (q (g n)) < 1 / ((n:ℝ)+1)) :
      q y = p x :=
    IGBlueprint.Lib.N27_1.Q025.Items.Transfer.eq_of_close
      ((p.continuous.tendsto x).comp hf) ((q.continuous.tendsto y).comp hg)
      (squeeze_zero (fun n => IGBlueprint.Lib.N17_2Far.sdist_nonneg _ _) (fun n => (hb n).le) h0)
  have hqφ (u) : q (φ u) = p u :=
    hsd (fun _ => u) (fun n => e n u) u (φ u) tendsto_const_nhds (hφ u) (fun n => he n u)
  have hpψ (v) : q v = p (ψ v) :=
    hsd (fun n => (e n).symm v) (fun _ => v) (ψ v) v (hψ v) tendsto_const_nhds
      (fun n => by
        have h1 := he n ((e n).symm v)
        rwa [(e n).apply_symm_apply] at h1)
  have hφm : Monotone φ := fun u u' huu =>
    le_of_tendsto_of_tendsto' (hφ u) (hφ u') fun n => (e n).monotone huu
  have hψm : Monotone ψ := fun v v' hvv =>
    le_of_tendsto_of_tendsto' (hψ v) (hψ v') fun n => (e n).symm.monotone hvv
  have hψs : StrictMono ψ := by
    intro v v' hvv
    refine lt_of_le_of_ne (hψm hvv.le) fun heq => hq v v' hvv fun t ht => ?_
    have h1 : ψ t = ψ v := le_antisymm (heq ▸ hψm ht.2) (hψm ht.1)
    rw [hpψ t, h1, ← hpψ v]
  have hinv (v) : φ (ψ v) = v := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun v' hv => ?_
      refine le_of_tendsto (hφ (ψ v)) ?_
      filter_upwards [(hψ v').eventually (lt_mem_nhds (hψs hv))] with n hn
      have h1 := (e n).monotone hn.le
      rwa [(e n).apply_symm_apply] at h1
    · refine le_of_forall_lt_imp_le_of_dense fun v' hv => ?_
      refine ge_of_tendsto (hφ (ψ v)) ?_
      filter_upwards [(hψ v').eventually (gt_mem_nhds (hψs hv))] with n hn
      have h1 := (e n).monotone hn.le
      rwa [(e n).apply_symm_apply] at h1
  exact ⟨φ, hφm, hφm.continuous_of_surjective fun v => ⟨ψ v, hinv v⟩, hqφ⟩

/-- On a stretch on which `B` runs along `C`, the times of `B` are carried to times of `C` by a
continuous increasing map which keeps positions. -/
private lemma exists_reparam {B C : Passage} {s t : ℝ} (hR : RunsAlong B C s t)
    (hC : ∀ r ∈ C.I, C.localArc r) :
    ∃ τ : ℝ → ℝ, Monotone τ ∧ Continuous τ ∧ (∀ r, τ r ∈ C.I) ∧
      ∀ r ∈ Icc s t, C.pos (τ r) = B.pos r := by
  obtain ⟨hst, -, hc, s', t', hst', hsub', he⟩ := hR
  have hc' : ContinuousOn C.pos (Icc s' t') := fun r hr => by
    obtain ⟨d, hd, -, hcd, -, -⟩ := hC r (hsub' hr)
    exact (hcd.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  obtain ⟨p, hp, hpe⟩ := IGBlueprint.Lib.N27_3.piece_eq_ofRaw hst.le hc
  obtain ⟨q, hq, hqe⟩ := IGBlueprint.Lib.N27_3.piece_eq_ofRaw hst'.le hc'
  have hm : matchCost p q = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (by rw [← hpe, ← hqe, he])
  have hnc : ∀ a b : unitInterval, a < b → ¬ ∀ x ∈ Icc a b, q x = q a := by
    intro a b hab hcon
    have hr : IGBlueprint.Lib.N27_3.seg s' t' a ∈ Icc s' t' :=
      IGBlueprint.Lib.N27_3.seg_mem hst'.le a
    obtain ⟨d, hd, -, -, hinj, -⟩ := hC _ (hsub' hr)
    have hcont : Tendsto (IGBlueprint.Lib.N27_3.seg s' t') (𝓝[>] a)
        (𝓝 (IGBlueprint.Lib.N27_3.seg s' t' a)) :=
      (IGBlueprint.Lib.N27_3.continuous_seg _ _).continuousAt.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ x in 𝓝[>] a, IGBlueprint.Lib.N27_3.seg s' t' x ∈
        Icc (IGBlueprint.Lib.N27_3.seg s' t' a - d) (IGBlueprint.Lib.N27_3.seg s' t' a + d) :=
      hcont (Icc_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ x in 𝓝[>] a, x ∈ Ioc a b := Ioc_mem_nhdsGT hab
    have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    have h3 := hcon x ⟨hx2.1.le, hx2.2⟩
    rw [hq, hq] at h3
    have h5 := hinj hx1 ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h3)
    exact hx2.1.ne' ((IGBlueprint.Lib.N27_3.seg_strictMono hst').injective h5)
  obtain ⟨φ, hφm, hφc, hφ⟩ := exists_mono_of_matchCost hm hnc
  have hunit : Monotone (IGBlueprint.Lib.N27_3.unit s t) := fun x y hxy =>
    monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨fun r => IGBlueprint.Lib.N27_3.seg s' t' (φ (IGBlueprint.Lib.N27_3.unit s t r)),
    (IGBlueprint.Lib.N27_3.seg_strictMono hst').monotone.comp (hφm.comp hunit),
    (IGBlueprint.Lib.N27_3.continuous_seg _ _).comp
      (hφc.comp (IGBlueprint.Lib.N27_3.continuous_unit _ _)),
    fun r => hsub' (IGBlueprint.Lib.N27_3.seg_mem hst'.le _), fun r hr => ?_⟩
  have h1 := hφ (IGBlueprint.Lib.N27_3.unit s t r)
  rw [hq, hp, IGBlueprint.Lib.N27_3.seg_unit hst hr] at h1
  exact OnePoint.coe_injective h1

/-- Crossings at times inside the stretch are crossings of the line `C`. -/
private lemma stretch_le {a B C : Passage} {s t : ℝ} (hR : RunsAlong B C s t)
    (hC : ∀ r ∈ C.I, C.localArc r) :
    {q ∈ a.crossPairs B | q.2 ∈ Ioo s t}.encard ≤ (a.crossPairs C).encard ∧
      {q ∈ B.selfCrossings | q.1 ∈ Ioo s t ∧ q.2 ∈ Ioo s t}.encard
        ≤ C.selfCrossings.encard := by
  obtain ⟨τ, hτm, hτc, hτI, hτ⟩ := exists_reparam hR hC
  have hτ' : ∀ r ∈ Ioo s t, C.pos (τ r) = B.pos r := fun r hr => hτ r (Ioo_subset_Icc_self hr)
  -- near a time at which `B` is a simple arc the change of time is strictly increasing
  have hstrict : ∀ r ∈ Ioo s t, B.localArc r → ∃ δ : ℝ, 0 < δ ∧
      Icc (r-δ) (r+δ) ⊆ Ioo s t ∧ StrictMonoOn τ (Icc (r-δ) (r+δ)) := by
    intro r hr hl
    obtain ⟨d, hd, -, -, hinj, -⟩ := hl
    have h0 : 0 < min d (min (r-s) (t-r)) :=
      lt_min hd (lt_min (sub_pos.2 hr.1) (sub_pos.2 hr.2))
    set δ := min d (min (r-s) (t-r)) / 2 with hδ
    have h1 : δ < d := by have := min_le_left d (min (r-s) (t-r)); linarith
    have h2 : δ < r - s := by
      have := (min_le_right d (min (r-s) (t-r))).trans (min_le_left _ _); linarith
    have h3 : δ < t - r := by
      have := (min_le_right d (min (r-s) (t-r))).trans (min_le_right _ _); linarith
    have hδ0 : 0 < δ := by linarith
    have hsub : Icc (r-δ) (r+δ) ⊆ Ioo s t := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub' : Icc (r-δ) (r+δ) ⊆ Icc (r-d) (r+d) := Icc_subset_Icc (by linarith) (by linarith)
    refine ⟨δ, hδ0, hsub, fun x hx y hy hxy => lt_of_le_of_ne (hτm hxy.le) fun heq => hxy.ne ?_⟩
    exact hinj (hsub' hx) (hsub' hy)
      (by rw [← hτ' x (hsub hx), ← hτ' y (hsub hy), heq])
  have hinjτ : ∀ x ∈ Ioo s t, B.localArc x → ∀ y ∈ Ioo s t, B.localArc y →
      τ x = τ y → x = y := by
    have key : ∀ x ∈ Ioo s t, B.localArc x → ∀ y, x < y → τ x ≠ τ y := by
      intro x hx hl y hxy heq
      obtain ⟨δ, hδ, -, hm⟩ := hstrict x hx hl
      have h1 : x < min y (x+δ) := lt_min hxy (by linarith)
      have h2 := hm ⟨by linarith, by linarith⟩ ⟨by linarith, min_le_right y (x+δ)⟩ h1
      have h3 := hτm (min_le_left y (x+δ))
      rw [← heq] at h3
      exact absurd (h2.trans_le h3) (lt_irrefl _)
    intro x hx hlx y hy hly heq
    rcases lt_trichotomy x y with h | h | h
    · exact absurd heq (key x hx hlx y h)
    · exact h
    · exact absurd heq.symm (key y hy hly x h)
  have hswitch : ∀ (f : Flattening) (e : Side), ∀ r ∈ Ioo s t, B.localArc r →
      f.switched e B r → f.switched e C (τ r) := by
    intro f e r hr hl hsw
    obtain ⟨δ, hδ, -, hm⟩ := hstrict r hr hl
    have hr0 : r ∈ Icc (r-δ) (r+δ) := ⟨by linarith, by linarith⟩
    have hnhds : ∀ᶠ x in 𝓝 r, x ∈ Icc (r-δ) (r+δ) := Icc_mem_nhds (by linarith) (by linarith)
    have hIoo : ∀ᶠ x in 𝓝 r, x ∈ Ioo s t := Ioo_mem_nhds hr.1 hr.2
    have hlt : Tendsto τ (𝓝[<] r) (𝓝[<] (τ r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hτc.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with x hx hxr
      exact hm hx hr0 hxr
    have hgt : Tendsto τ (𝓝[>] r) (𝓝[>] (τ r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hτc.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with x hx hxr
      exact hm hr0 hx hxr
    have hh : ∀ (e' : Side), ∀ x ∈ Ioo s t, f.height e' C (τ x) = f.height e' B x := by
      intro e' x hx
      unfold Flattening.height
      rw [hτ' x hx]
    refine ⟨hlt.frequently ?_, hgt.frequently ?_⟩
    · refine (hsw.1.and_eventually (nhdsWithin_le_nhds hIoo)).mono fun x hx => ?_
      rw [hh e x hx.2]; exact hx.1
    · refine (hsw.2.and_eventually (nhdsWithin_le_nhds hIoo)).mono fun x hx => ?_
      rw [hh e.opp x hx.2]; exact hx.1
  have hstraight : ∀ (f : Flattening), ∀ r ∈ Ioo s t, B.localArc r →
      f.straight B r → f.straight C (τ r) := by
    intro f r hr hl hf
    obtain ⟨hL, h0, N, hN, hmono, him⟩ := hf
    obtain ⟨δ, hδ, hsub, hm⟩ := hstrict r hr hl
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    set η := min δ (ε/2) with hη
    have hη0 : 0 < η := lt_min hδ (by linarith)
    have hηδ : η ≤ δ := min_le_left _ _
    have hηε : η ≤ ε/2 := min_le_right _ _
    have hJ : Icc (r-η) (r+η) ⊆ Icc (r-δ) (r+δ) := Icc_subset_Icc (by linarith) (by linarith)
    have hJN : Icc (r-η) (r+η) ⊆ N := fun x hx => hεN (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hl0 : r - η ∈ Icc (r-η) (r+η) := ⟨le_refl _, by linarith⟩
    have hr0 : r ∈ Icc (r-η) (r+η) := ⟨by linarith, by linarith⟩
    have hu0 : r + η ∈ Icc (r-η) (r+η) := ⟨by linarith, le_refl _⟩
    have hpos : ∀ x ∈ Icc (r-η) (r+η), C.pos (τ x) = B.pos x := fun x hx => hτ' x (hsub (hJ hx))
    have hord : ∀ x y : ℝ, τ x < τ y → x < y := fun x y h =>
      lt_of_not_ge fun hyx => absurd (hτm hyx) (not_le.2 h)
    have hN' : τ '' Icc (r-η) (r+η) ∈ 𝓝 (τ r) := by
      refine mem_of_superset (Icc_mem_nhds (hm (hJ hl0) (hJ hr0) (by linarith))
        (hm (hJ hr0) (hJ hu0) (by linarith))) ?_
      exact intermediate_value_Icc (by linarith : r - η ≤ r + η) hτc.continuousOn
    refine ⟨hL, by rw [hpos r hr0]; exact h0, τ '' Icc (r-η) (r+η), hN', ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      show (f.F (C.pos (τ x))).re < (f.F (C.pos (τ y))).re
      rw [hpos x hx, hpos y hy]
      exact hmono (hJN hx) (hJN hy) (hord x y hxy)
    · rintro _ ⟨x, hx, rfl⟩
      rw [hpos x hx]
      exact him x (hJN hx)
  constructor
  · refine Set.encard_le_encard_of_injOn (f := fun q : ℝ × ℝ => (q.1, τ q.2)) ?_ ?_
    · rintro q ⟨⟨e, ⟨ha, hb, hab⟩, f, hf, hsw⟩, hq⟩
      exact ⟨e, ⟨ha, hC _ (hτI _), by rw [hτ' q.2 hq]; exact hab⟩, f, hf,
        hswitch f e q.2 hq hb hsw⟩
    · rintro q ⟨⟨e, ⟨-, hb, -⟩, -⟩, hq⟩ q' ⟨⟨e', ⟨-, hb', -⟩, -⟩, hq'⟩ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext h1 (hinjτ q.2 hq hb q'.2 hq' hb' h2)
  · refine Set.encard_le_encard_of_injOn (f := fun q : ℝ × ℝ => (τ q.1, τ q.2)) ?_ ?_
    · rintro q ⟨⟨⟨e, ⟨ha, hb, hab⟩, f, hf, hsw⟩, hlt⟩, hq1, hq2⟩
      refine ⟨⟨e, ⟨hC _ (hτI _), hC _ (hτI _), by rw [hτ' q.1 hq1, hτ' q.2 hq2]; exact hab⟩, f,
        hstraight f q.1 hq1 ha hf, hswitch f e q.2 hq2 hb hsw⟩, ?_⟩
      exact lt_of_le_of_ne (hτm hlt.le) fun h =>
        hlt.ne (hinjτ q.1 hq1 ha q.2 hq2 hb h)
    · rintro q ⟨⟨⟨e, ⟨ha, hb, -⟩, -⟩, -⟩, hq1, hq2⟩ q' ⟨⟨⟨e', ⟨ha', hb', -⟩, -⟩, -⟩, hq1', hq2'⟩ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (hinjτ q.1 hq1 ha q'.1 hq1' ha' h1) (hinjτ q.2 hq2 hb q'.2 hq2' hb' h2)

/-- Finitely many times inside `S` lie in one stretch with ends in `S`. -/
private lemma exists_window {S : Set ℝ} (F : Finset ℝ) (hF : F.Nonempty)
    (hFS : ∀ x ∈ F, x ∈ interior S) :
    ∃ s ∈ S, ∃ t ∈ S, s < t ∧ ∀ x ∈ F, x ∈ Ioo s t := by
  obtain ⟨l, u, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (mem_interior_iff_mem_nhds.1 (hFS _ (F.min'_mem hF)))
  obtain ⟨l', u', h3, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (mem_interior_iff_mem_nhds.1 (hFS _ (F.max'_mem hF)))
  have hmM : F.min' hF ≤ F.max' hF := F.min'_le _ (F.max'_mem hF)
  refine ⟨(l + F.min' hF) / 2, h2 ⟨by linarith [h1.1], by linarith [h1.1, h1.2]⟩,
    (F.max' hF + u') / 2, h4 ⟨by linarith [h3.1, h3.2], by linarith [h3.2]⟩,
    by linarith [h1.1, h3.2], fun x hx => ?_⟩
  have := F.min'_le x hx
  have := F.le_max' x hx
  exact ⟨by linarith [h1.1], by linarith [h3.2]⟩

/-- **Crossings on a stretch.** `γ` does not cross itself, and on every time interval `(s, t)` on which `B` runs along one of the
lines `C i`: `γ` crosses `B` a bounded number of times, and `B` crosses itself a bounded number of
times. The bounds do not depend on the interval, on `B` or on `i`. -/
theorem stretch_crossings {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (m : ℂ → ℝ) (hm : Harmonic (points hWin) m)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin m))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin m) (.flow k α β) P z θ h γ)
    (u : ℕ → ℂ) (v : ℕ → ℝ) (hu : ∀ i, Complex.exp (u i) ∈ points (around hWin z)) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => m (w + z))
    ∀ᵐ x ∂P,
      let a := Passage.fromRay V 0 (γ x) p θ
      let C := fun i => (offGraph moved p (u i) (v i) (moveField V z 0 (h x))).passage
      a.selfCrossings = ∅ ∧
      ∀ (B : Passage) (i : ℕ) (s t : ℝ), RunsAlong B (C i) s t →
        {q ∈ a.crossPairs B | q.2 ∈ Ioo s t}.encard
            ≤ ((2 + ⌈period k / p.r⌉₊ : ℕ) : ℕ∞) ∧
          {q ∈ B.selfCrossings | q.1 ∈ Ioo s t ∧ q.2 ∈ Ioo s t}.encard
            ≤ (crossingBound k α : ℕ∞) := by
  intro p V moved
  have hz : z ∈ points hWin := hγ.1
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits p := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have hmaps : MapsTo (fun w : ℂ => w + z) (points V) (points hWin) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hw
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz)
  set h' : Ω → Fld V := fun x => moveField V z 0 (h x) with hh'
  have hmeas : Measurable (moveField (U := hWin) V z 0) :=
    IGBlueprint.Lib.N25_1.measurable_moveField z 0 hmaps
  have hlaw' : HasLawOn P h' moved.law := by
    refine ⟨hmeas.comp_aemeasurable hlaw.1, ?_⟩
    have h1 : moved.law = gffLaw V (fun w => m (w + z)) := by
      unfold Background.law
      exact ite_eq_right hU.2.2.2.1
    have h2 : P.map h' = (P.map h).map (moveField (U := hWin) V z 0) :=
      (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlaw.1).symm
    have h3 := IGBlueprint.Lib.N28_2Fin.moveField_law (U := hWin) (z := z) (c := 0)
      (m := m) IGBlueprint.Lib.N6_4Fin.greenian_hWin
      (fun x hx => (hm x hx).1.continuousAt.continuousWithinAt)
    refine (h2.trans ?_).trans h1.symm
    rw [hlaw.2]
    refine h3.trans ?_
    congr 1
    funext w
    exact add_zero _
  have hVV : ∀ w ∈ points V, w + 0 ∈ points V := fun w hw => by rwa [add_zero]
  have hmove : ∀ (c : ℝ) (g : Fld hWin),
      moveField V 0 c (moveField V z 0 g) = moveField V z c g := by
    intro c g
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    have hbk : IGBlueprint.Lib.N28_2Fin.bk 0 hVV φ = φ := by
      refine DFunLike.ext _ _ fun y => ?_
      rw [IGBlueprint.Lib.N28_2Fin.bk_apply, sub_zero]
    rw [IGBlueprint.Lib.N28_2Fin.moveField_apply hVV, hbk,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hmaps,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hmaps, zero_mul, add_zero]
  have hsample : RaySample moved p P 0 θ h' γ := by
    refine ⟨h0, hγ.2.1, ?_⟩
    have h3 := hγ.2.2
    dsimp only at h3
    rw [ite_eq_right (show (Background.proper hWin m).U ≠ ⊤ from
      IGBlueprint.Lib.N25_6Fin.hWin_ne_top)] at h3
    have key : ∀ W : Window, W = V →
        HasLawOn P (fun x => (γ x, moveField W 0 (θ * p.σ) (h' x)))
          (IGBlueprint.maximal p W (fun w => m (w + 0 + z) + θ * p.σ)) := by
      intro W hW
      subst hW
      have e1 : (fun x => (γ x, moveField V 0 (θ * p.σ) (h' x))) =
          fun x => (γ x, moveField V z (θ * p.σ) (h x)) :=
        funext fun x => by rw [hmove]
      have e2 : (fun w : ℂ => m (w + 0 + z) + θ * p.σ) =
          fun w => m (w + z) + θ * p.σ :=
        funext fun w => by rw [add_zero]
      rw [e1, e2]
      exact h3
    dsimp only
    rw [ite_eq_right (show moved.U ≠ ⊤ from hU.2.2.2.1)]
    exact key _ (IGBlueprint.Lib.N25_6Fin.around_zero V)
  have hgood : p.good := IGBlueprint.Lib.N28_3.flow_good k α β hk hα
  have hall : ∀ᵐ x ∂P, ∀ i,
      let a := Passage.fromRay V 0 (γ x) p θ
      let C := (offGraph moved p (u i) (v i) (h' x)).passage
      a.selfCrossings = ∅ ∧
        (a.crossPairs C).encard ≤ ((2 + ⌈period k / p.r⌉₊ : ℕ) : ℕ∞) ∧
        C.selfCrossings.encard ≤ (crossingBound k α : ℕ∞) ∧ ∀ r ∈ C.I, C.localArc r := by
    rw [ae_all_iff]
    intro i
    obtain ⟨hOG, -, h12⟩ := IGBlueprint.n29_12 moved p (u i) (v i) hgood hk.2 hfit h0 (hu i)
    have h12' := h12 P h' θ γ inferInstance hlaw' hsample
    have h13 := IGBlueprint.n29_13 k α hk hα β moved (u i) (v i) hfit h0 (hu i)
    rw [← hlaw'.2] at h13
    have hloc := hOG.2
    rw [← hlaw'.2] at hloc
    filter_upwards [h12', ae_of_ae_map hlaw'.1 h13, ae_of_ae_map hlaw'.1 hloc] with x h1 h2 h3
    exact ⟨h1.1, h1.2, h2, fun r hr => h3.1.1.2.2.2.1 r hr⟩
  filter_upwards [hall] with x hx
  intro a C
  refine ⟨(hx 0).1, fun B i s t hR => ?_⟩
  have h1 := stretch_le (a := a) hR (hx i).2.2.2
  exact ⟨h1.1.trans (hx i).2.1, h1.2.trans (hx i).2.2.1⟩

/-- **Crossings of a whole curve.** `S` is an interval of times of `B` whose every compact
subinterval runs along one of the lines `C i`. Then the same constants bound the crossings at times
inside `S`. A curve which never returns to the real line after its start and never meets `z` is the
intended case, `S` being all its positive times; that such a curve runs along the lines is assumed. -/
theorem covered_crossings {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (m : ℂ → ℝ) (hm : Harmonic (points hWin) m)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin m))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin m) (.flow k α β) P z θ h γ)
    (u : ℕ → ℂ) (v : ℕ → ℝ) (hu : ∀ i, Complex.exp (u i) ∈ points (around hWin z)) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => m (w + z))
    ∀ᵐ x ∂P,
      let a := Passage.fromRay V 0 (γ x) p θ
      let C := fun i => (offGraph moved p (u i) (v i) (moveField V z 0 (h x))).passage
      a.selfCrossings = ∅ ∧
      ∀ (B : Passage) (S : Set ℝ), S.OrdConnected →
        (∀ s ∈ S, ∀ t ∈ S, s < t → ∃ i, RunsAlong B (C i) s t) →
        {q ∈ a.crossPairs B | q.2 ∈ interior S}.encard
            ≤ ((2 + ⌈period k / p.r⌉₊ : ℕ) : ℕ∞) ∧
          {q ∈ B.selfCrossings | q.1 ∈ interior S ∧ q.2 ∈ interior S}.encard
            ≤ (crossingBound k α : ℕ∞) := by
  intro p V moved
  filter_upwards [stretch_crossings P k α β θ z hk hα m hm h hlaw γ hγ u v hu] with x hx
  intro a C
  refine ⟨hx.1, fun B S _ hS => ⟨?_, ?_⟩⟩
  · refine encard_le_of_finset fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨s, hs, t, ht, hst, hw⟩ := exists_window (S := S) (T.image Prod.snd) (hne.image _)
      (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        exact (hT hq).2)
    obtain ⟨i, hi⟩ := hS s hs t ht hst
    have h1 := (hx.2 B i s t hi).1
    have h2 : (T : Set (ℝ × ℝ)) ⊆ {q ∈ a.crossPairs B | q.2 ∈ Ioo s t} := fun q hq =>
      ⟨(hT hq).1, hw _ (Finset.mem_image_of_mem _ hq)⟩
    have h3 := (Set.encard_le_encard h2).trans h1
    rw [Set.encard_coe_eq_coe_finsetCard] at h3
    exact_mod_cast h3
  · refine encard_le_of_finset fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨s, hs, t, ht, hst, hw⟩ :=
      exists_window (S := S) (T.image Prod.fst ∪ T.image Prod.snd)
        ((hne.image _).mono Finset.subset_union_left)
        (fun y hy => by
          rcases Finset.mem_union.1 hy with hy | hy
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
            exact (hT hq).2.1
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
            exact (hT hq).2.2)
    obtain ⟨i, hi⟩ := hS s hs t ht hst
    have h1 := (hx.2 B i s t hi).2
    have h2 : (T : Set (ℝ × ℝ)) ⊆
        {q ∈ B.selfCrossings | q.1 ∈ Ioo s t ∧ q.2 ∈ Ioo s t} := fun q hq =>
      ⟨(hT hq).1, hw _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)),
        hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))⟩
    have h3 := (Set.encard_le_encard h2).trans h1
    rw [Set.encard_coe_eq_coe_finsetCard] at h3
    exact_mod_cast h3

end IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.PrintedIV

/-- The mean of the regular field is harmonic on the upper half plane. -/
theorem harmonic_mirrorMean {b : Steps} (hb : b.valid) (α β : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Harmonic (points hWin) (mirrorMean b α β z) := by
  have hm : Harmonic (points hWin) b.mean := (IGBlueprint.Lib.N25_6Fin.mean_spec hb).1
  intro w hw
  have hw' : 0 < (w - conj z).im := by
    have : 0 < w.im := hw
    simp only [Complex.sub_im, Complex.conj_im]; linarith
  have han : AnalyticAt ℂ
      (fun v : ℂ => ((β : ℂ) + α * Complex.I) * Complex.log (v - conj z)) w :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).clog
      (Complex.mem_slitPlane_iff.2 (Or.inr hw'.ne')))
  have hp : InnerProductSpace.HarmonicAt (mirrorPart α β z) w := by
    have he : mirrorPart α β z = fun v =>
        (((β : ℂ) + α * Complex.I) * Complex.log (v - conj z)).re := by
      funext v
      simp only [mirrorPart, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_re,
        Complex.log_im]
      ring
    rw [he]
    exact han.harmonicAt_re
  exact (hm w hw).add hp

/-- **Crossing bounds, on stretches off the real line**, for the continued line. `γ` is the line from
`z` of the same field, of any angle `θ'`. `S` is an interval of times of the continued line at which it
is off the real line. The bounds do not depend on `S`. -/
theorem singular_line_crossings {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β x θ θ' : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (hη : SingularLine k α β b x θ z P h η ζ)
    (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞) (hξ : GoesOn k α β b θ z P h η ζ ξ T) :
    let p := Seed.flow k α β
    ∀ᵐ ω ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) p θ'
      ∀ (B : Passage) (S : Set ℝ), S.OrdConnected → S ⊆ B.I →
        (∀ q ∈ S, 0 < q ∧ ENNReal.ofReal q < T ω ∧ 0 < (ξ ω q.toNNReal).im ∧
          B.pos q = ξ ω q.toNNReal - z) →
        {q ∈ a.crossPairs B | q.2 ∈ interior S}.encard
            ≤ ((2 + ⌈period k / p.r⌉₊ : ℕ) : ℕ∞) ∧
          {q ∈ B.selfCrossings | q.1 ∈ interior S ∧ q.2 ∈ interior S}.encard
            ≤ (crossingBound k α : ℕ∞) := by
  intro p
  obtain ⟨hpath, u, hu, hcov⟩ := hξ
  have h1 := R4A.covered_crossings P k α β θ' z hk hα _ (harmonic_mirrorMean hb α β hz) h hlaw γ hγ
    u (fun _ => θ * chi k) hu
  filter_upwards [hpath, hcov, h1] with ω hp hc h2
  intro a B S hS hSI hoff
  refine h2.2 B S hS fun s hs t ht hst => ?_
  have hsub : Icc s t ⊆ S := hS.out hs ht
  have hB : Icc s t ⊆ B.I := hsub.trans hSI
  have htT := (hoff t ht).2.1
  have hcont : ContinuousOn B.pos (Icc s t) := by
    have hmap : MapsTo Real.toNNReal (Icc s t) {r : ℝ≥0 | (r : ℝ≥0∞) < T ω} := fun q hq =>
      (ENNReal.ofReal_le_ofReal hq.2).trans_lt htT
    refine ((hp.2.2.1.comp continuous_real_toNNReal.continuousOn hmap).sub
      (continuousOn_const (c := z))).congr fun q hq => ?_
    exact (hoff q (hsub hq)).2.2.2
  obtain ⟨i, s', t', hst', hI, hpiece⟩ := hc B s t (hoff s hs).1 hst htT
    (fun q hq => (hoff q (hsub hq)).2.2.1) hB (fun q hq => (hoff q (hsub hq)).2.2.2)
  exact ⟨i, hst, hB, hcont, s', t', hst', hI, hpiece⟩

end IGBlueprint.PrintedIV

