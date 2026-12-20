import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N6_4Retime

/-! Node 6.4, the deterministic part of the locality of flow lines. A simple
curve, read through an injective chart, equals a second simple curve with the
same ends as soon as some proper prefixes agree and every agreement of proper
prefixes extends to a longer agreement. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- **Growth of agreeing prefixes.** Agreement past every positive common
prefix, in prefix form, extends to the entire simple path. -/
theorem eq_of_prefix_growth {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (h0 : c.start = d.start) (h1 : c.finish = d.finish)
    (hstart : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s)
    (hnext : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s →
      ∃ b e, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧ c.part 0 b = d.part 0 e) :
    c = d := by
  let J := Icc (0 : ℝ) 1
  let E := {z : ℝ × ℝ | z.1 ∈ J ∧ z.2 ∈ J ∧ c.part 0 z.1 = d.part 0 z.2}
  have hcont (f : Curve) : Continuous (fun t : ℝ => f.part 0 t) := by
    have h : Continuous (fun t : ℝ => Curve.ofRaw (CurveMeas.partOf f.rep 0 t)) :=
      CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    simpa only [← CurveMeas.part_eq_partOf] using h
  have hE : IsCompact E := by
    let A := {z : ℝ × ℝ | c.part 0 z.1 = d.part 0 z.2}
    have hA : IsClosed A :=
      isClosed_eq ((hcont c).comp continuous_fst) ((hcont d).comp continuous_snd)
    have he : E = (J ×ˢ J) ∩ A := by
      ext z; simp only [E, A, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hA
  obtain ⟨t₀, ht₀, s₀, hs₀, hinit⟩ := hstart
  have hmem₀ : (t₀, s₀) ∈ E := ⟨Ioo_subset_Icc_self ht₀, Ioo_subset_Icc_self hs₀, hinit⟩
  obtain ⟨z, hz, hmax⟩ := hE.exists_isMaxOn ⟨_, hmem₀⟩ continuous_fst.continuousOn
  obtain ⟨t, s⟩ := z
  obtain ⟨ht, hs, hpre⟩ := hz
  have ht0 : 0 < t := ht₀.1.trans_le (hmax hmem₀)
  have hend := congrArg Curve.finish hpre
  rw [N1_1J.part_finish, N1_1J.part_finish] at hend
  have hs0 : 0 < s := by
    by_contra hn
    have he : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    rw [he] at hend
    change c.run t = d.start at hend
    rw [← h0] at hend
    exact ht0.ne' (hc ht ⟨le_rfl, zero_le_one⟩ hend)
  by_cases ht1 : t = 1
  · have hs1 : s = 1 := by
      rw [ht1] at hend
      change c.finish = d.run s at hend
      rw [h1] at hend
      exact (hd ⟨zero_le_one, le_rfl⟩ hs hend).symm
    simpa only [ht1, hs1, N1_1.part_zero_one] using hpre
  by_cases hs1 : s = 1
  · rw [hs1] at hend
    change c.run t = d.finish at hend
    rw [← h1] at hend
    exact False.elim (ht1 (hc ht ⟨zero_le_one, le_rfl⟩ hend))
  obtain ⟨b, e, htb, hb, hse, he, hlong⟩ := hnext t ⟨ht0, lt_of_le_of_ne ht.2 ht1⟩
    s ⟨hs0, lt_of_le_of_ne hs.2 hs1⟩ hpre
  have hmem : (b, e) ∈ E := ⟨⟨ht0.le.trans htb.le, hb⟩, ⟨hs0.le.trans hse.le, he⟩, hlong⟩
  exact False.elim ((not_lt_of_ge (hmax hmem)) htb)

/-- The canonical clock of an injectively read curve, as an existence
statement. -/
theorem exists_map_clock {c : Curve} {F : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hF : ContinuousOn F K)
    (hFi : InjOn F K) (hne : ¬ c.trace.Subsingleton) :
    ∃ φ : I → I, StrictMono φ ∧ Continuous φ ∧ Function.Surjective φ ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ u : I, (c.map F).run (φ u) = F (c.run u)) ∧
      (∀ u : I, (c.part 0 u).map F = (c.map F).part 0 (φ u)) :=
  ⟨_, N5_4.mapped_prefix_clock hK hc hF hFi hne⟩

theorem not_subsingleton_of_simple {c : Curve} (hc : c.Simple) : ¬ c.trace.Subsingleton := by
  intro h
  have h01 : c.run 0 = c.run 1 :=
    h ⟨0, unitInterval.zero_mem, rfl⟩ ⟨1, unitInterval.one_mem, rfl⟩
  exact zero_ne_one (hc unitInterval.zero_mem unitInterval.one_mem h01)

/-- A simple curve read through a chart injective on a compact set containing
its trace is simple, with the images of its ends as ends. -/
theorem map_simple_ends {c : Curve} {F : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hcK : c.trace ⊆ K) (hF : ContinuousOn F K) (hFi : InjOn F K)
    (hc : c.Simple) :
    (c.map F).Simple ∧ (c.map F).start = F c.start ∧ (c.map F).finish = F c.finish := by
  obtain ⟨φ, hφm, -, hφs, hφ0, hφ1, hrun, -⟩ :=
    exists_map_clock hK hcK hF hFi (not_subsingleton_of_simple hc)
  have hmem (u : I) : c.run u ∈ K := hcK ⟨u, u.2, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨a', ha'⟩ := hφs ⟨a, ha⟩
    obtain ⟨b', hb'⟩ := hφs ⟨b, hb⟩
    have ea : (c.map F).run a = F (c.run a') := by rw [← hrun a', ha']
    have eb : (c.map F).run b = F (c.run b') := by rw [← hrun b', hb']
    rw [ea, eb] at hab
    have e := hc a'.2 b'.2 (hFi (hmem a') (hmem b') hab)
    have e' : a' = b' := Subtype.ext e
    have := congrArg Subtype.val (ha'.symm.trans ((congrArg φ e').trans hb'))
    exact this
  · have h := hrun 0
    rw [hφ0] at h
    exact h
  · have h := hrun 1
    rw [hφ1] at h
    exact h

/-- **Locality, deterministic part.** If proper prefixes of a simple curve,
read through an injective chart, agree with prefixes of a second simple curve
with the corresponding ends, and every such agreement extends, then the read
curve is the second curve. -/
theorem map_eq_of_prefix_growth {X Y : Curve} {Φ : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hXK : X.trace ⊆ K) (hΦ : ContinuousOn Φ K) (hΦi : InjOn Φ K)
    (hX : X.Simple) (hY : Y.Simple) (h0 : Φ X.start = Y.start) (h1 : Φ X.finish = Y.finish)
    (hstart : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, (X.part 0 t).map Φ = Y.part 0 s)
    (hnext : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, (X.part 0 t).map Φ = Y.part 0 s →
      ∃ b e, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧ (X.part 0 b).map Φ = Y.part 0 e) :
    X.map Φ = Y := by
  obtain ⟨φ, hφm, -, hφs, hφ0, hφ1, -, hpart⟩ :=
    exists_map_clock hK hXK hΦ hΦi (not_subsingleton_of_simple hX)
  obtain ⟨hcs, hc0, hc1⟩ := map_simple_ends hK hXK hΦ hΦi hX
  have hIoo (u : I) (hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1) : ((φ u : I) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have hu0 : (0 : I) < u := hu.1
    have hu1 : u < (1 : I) := hu.2
    have a := hφm hu0
    have b := hφm hu1
    rw [hφ0] at a
    rw [hφ1] at b
    exact ⟨a, b⟩
  have hback (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ u : I, (φ u : ℝ) = t ∧ (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨u, hu⟩ := hφs ⟨t, Ioo_subset_Icc_self ht⟩
    have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
    refine ⟨u, hu', ?_, ?_⟩
    · by_contra hn
      have he : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) u.2.1)
      rw [he, hφ0] at hu'
      exact ht.1.ne hu'
    · by_contra hn
      have he : u = 1 := Subtype.ext (le_antisymm u.2.2 (le_of_not_gt hn))
      rw [he, hφ1] at hu'
      exact ht.2.ne' hu'
  refine eq_of_prefix_growth hcs hY (hc0.trans h0) (hc1.trans h1) ?_ ?_
  · obtain ⟨t, ht, s, hs, he⟩ := hstart
    let u : I := ⟨t, Ioo_subset_Icc_self ht⟩
    refine ⟨φ u, hIoo u ht, s, hs, ?_⟩
    rw [← hpart u]
    exact he
  · intro t ht s hs he
    obtain ⟨u, hu, huI⟩ := hback t ht
    have he' : (X.part 0 u).map Φ = Y.part 0 s := by rw [hpart u, hu]; exact he
    obtain ⟨b, e, hub, hb1, hse, he1, hbe⟩ := hnext u huI s hs he'
    let b' : I := ⟨b, (huI.1.trans hub).le, hb1⟩
    have hlt : u < b' := hub
    refine ⟨φ b', e, ?_, (φ b').2.2, hse, he1, ?_⟩
    · rw [← hu]
      exact hφm hlt
    · rw [← hpart b']
      exact hbe

end IGBlueprint.Lib.N6_4
