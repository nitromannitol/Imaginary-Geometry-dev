import IGBlueprint.Lib.N47_4FinRng

/-!
# Node 47.4: the strict programs from the target are dense in the radial path

`Site.trace_eq`: the trace of the radial path is the closed union of the reached strict programs from the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_3Fin (cut_common run_part_one run_part_zero trace_part trace_zero_part image_glue Continues)

local notation "𝕀" => unitInterval

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {B : Set Candidate} {g : HField}

theorem aim_head {p : HitProgram} {θ : ℝ} {i : HitName} (h : p.tests.head? = some (θ,i)) : p.aim D 0 = pt '' D.tests i := by
  obtain ⟨l, hl⟩ : ∃ l, p.tests = (θ,i) :: l := by
    rcases ht : p.tests with _ | ⟨a, l⟩
    · rw [ht] at h; simp at h
    · rw [ht] at h; simp only [List.head?_cons, Option.some.injEq] at h; exact ⟨l, by rw [h]⟩
  unfold HitProgram.aim; rw [hl]; rfl

theorem Site.trace_eq (S : Site D K w u B g) (E : Dense D K w u B g) :
    (radialPath K w u g).trace = ranges D (fun p => fromCenter D K w u p g) := by
  refine Subset.antisymm (fun x hx => ?_) (closure_minimal (iUnion₂_subset fun p hp => iUnion_subset fun _ => S.path_sub E hp) (isClosed_trace _))
  set R := ranges D (fun p => fromCenter D K w u p g) with eR
  have hRc : IsClosed R := isClosed_closure
  have hRsub : ∀ p ∈ HitProgram.dictionary D, reached D (fromCenter D K w u p g) p.tests → (fromCenter D K w u p g).trace ⊆ R := fun p hp hr =>
    subset_closure.trans' ((subset_iUnion (fun _ : reached D (fromCenter D K w u p g) p.tests => (fromCenter D K w u p g).trace) hr).trans
      (subset_iUnion₂_of_subset p hp Subset.rfl))
  have d0 : (⟨[], some 3⟩ : HitProgram) ∈ HitProgram.dictionary D :=
    ⟨⟨by simp [HitProgram.letters], fun θ h => by simp only [HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h; exact h ▸ three_mem⟩,
      rfl, fun i l h => by simp at h⟩
  set X₀ := fromCenter D K w u ⟨[], some 3⟩ g with eX₀
  have l0 := S.lim _ (pool_of_dictionary d0)
  have X₀0 : X₀.run 0 = pt 0 := l0.1
  have X₀s : X₀.Simple := l0.2.1
  by_cases h0 : x = pt 0
  · refine hRsub _ d0 trivial ?_
    rw [h0, ← X₀0]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  by_contra hxR
  obtain ⟨V₀, hV₀, hVx⟩ := exists_late_nhd S.whole hx h0
  obtain ⟨O', O, hO', hO, hxO', h0O, hdis⟩ := t2_separation h0
  -- a small open neighbourhood of the target
  obtain ⟨V, hVs, hVo, hV0⟩ := mem_nhds_iff.1 (inter_mem hV₀ (inter_mem (hO.mem_nhds h0O) disc_nhds0))
  -- a point of the ray in it
  obtain ⟨t, ht, htV⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, X₀.run t ∈ V := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), X₀.run t ∈ V :=
      (N17_2Window.continuous_run X₀).continuousAt.eventually_mem (hVo.mem_nhds (by rw [X₀0]; exact hV0))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have hm : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    refine ⟨min (ε / 2) (1 / 2), ⟨hm, (min_le_right _ _).trans_lt (by norm_num)⟩, h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hm]; linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  set y := X₀.run t with ey
  have hy0 : y ≠ pt 0 := fun e => ht.1.ne' (X₀s ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [← ey, e, X₀0]))
  obtain ⟨z, hzD, hz⟩ := (hVs htV).2.2
  -- a rational ball around this point
  obtain ⟨q, hq1, hq2⟩ := exists_ball D hzD (hVo.inter (isOpen_compl_singleton (x := pt 0))) (by
    rw [show pt z = y from hz]; exact ⟨htV, hy0⟩)
  set A := pt '' D.tests (.inl q) with eA
  have hA : IsClosed A := isClosed_test D _
  have hyA : y ∈ A := ⟨z, hq1, hz⟩
  have hA0 : pt 0 ∉ A := fun h => (hq2 h).2 rfl
  set p₁ : HitProgram := ⟨[(3,.inl q)], none⟩ with ep₁
  have hp₁r : p₁.rational := ⟨by simp [ep₁, HitProgram.letters], fun θ h => by
    simp only [ep₁, HitProgram.letters, List.map_cons, List.map_nil, Option.toList_none, List.append_nil, List.mem_singleton] at h
    exact h ▸ three_mem⟩
  have hp₁ : p₁ ∈ pool D := ⟨fun i l h => by
    simp only [ep₁, List.cons.injEq] at h
    rw [← h.1]; exact hA0, Or.inl hp₁r⟩
  have hA₁ : p₁.aim D 0 = A := aim_head rfl
  have l1 := S.lim _ hp₁
  -- a late candidate
  obtain ⟨N₁, hN₁, j1⟩ := S.joined hp₁ (hVo.mem_nhds hV0)
  obtain ⟨N₀, hN₀, j0⟩ := S.joined (pool_of_dictionary d0) (isOpen_compl_singleton.mem_nhds (Ne.symm hy0) : ({y}ᶜ : Set Sph) ∈ 𝓝 (pt 0))
  obtain ⟨v, -, d, hd, hr, hdN, -⟩ := S.late _ (inter_mem hN₁ (inter_mem hN₀ (hA.isOpen_compl.mem_nhds hA0))) 0
  have hyd : y ∈ ((⟨[], some 3⟩ : HitProgram).path D K w u g d).trace :=
    mem_of_joined (j0 d hd hr.1 hdN.2.1) ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ fun h => h rfl
  obtain ⟨k1, k2, k3⟩ := E.stop 3 three_mem q hA0 d hd hr.1 hdN.2.2 ⟨y, hyd, hyA⟩
  -- the radial path up to the hit
  have hpre : (cut d K w u g).Prefix (radialTarget K w u g).path := by
    obtain ⟨τ, hτ, e⟩ := S.whole.arc_path v
    exact ⟨τ, hτ, by rw [← hr.2, e]⟩
  obtain ⟨-, m2, -, m4⟩ := (S.ret p₁ hp₁ d hd hr.1).2 (strict_of_rational hp₁r) hpre _ k1 k2
  have m5 := hVx _ (hVs (hq2 k3).1).1 m2
  have m6 := E.dense 3 three_mem (.inl q) hA0 d hd hr.1 k1 k2 hdN.2.2 (m4.subst (motive := fun c : Curve => x ∈ c.trace) m5)
  obtain ⟨x', hx'O, hx'⟩ := mem_closure_iff.1 m6 (O' ∩ Rᶜ) (hO'.inter hRc.isOpen_compl) ⟨hxO', hxR⟩
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨p, ⟨hp, hph⟩, hpr, hpx⟩ := hx'
  -- the program from the target
  have hAp : p.aim D 0 = A := aim_head hph
  have lp := S.lim p (pool_of_dictionary hp)
  have j1d := j1 d hd hr.1 hdN.1
  rw [hA₁] at j1d
  have P₁s := S.simple hp₁ hd hr.1 (nt_of_joined j1d l1.2.1)
  have simp_of : ∀ {d'}, d' ∈ B → d'.available K w g → (p₁.path D K w u g d').Nontrivial → (p.path D K w u g d').Simple := fun {d'} hd' ha hn => by
    refine S.simple (pool_of_dictionary hp) hd' ha ?_
    obtain ⟨τ, hτ, e⟩ := E.head p hp 3 _ hph d' hd' ha
    have h1 : (p₁.path D K w u g d').trace ⊆ (p.path D K w u g d').trace := by
      rw [← show _ = p₁.path D K w u g d' from e, trace_part _ le_rfl hτ.1 hτ.2]; exact image_mono (Icc_subset_Icc_right hτ.2)
    exact hn.mono h1
  have Ps := simp_of hd hr.1 (nt_of_joined j1d l1.2.1)
  obtain ⟨s, hs, c, hc, n1, n2, n3⟩ := join_uniform (U := disc) hA hVo (fun x hx => (hVs hx).2.2) l1.2.1 l1.1 P₁s Ps lp.2.1
    (E.head p hp 3 _ hph d hd hr.1) j1d fun V' hV' => by
      obtain ⟨N₂, hN₂, j2⟩ := S.joined hp₁ hV'
      obtain ⟨N₃, hN₃, j3⟩ := S.joined (pool_of_dictionary hp) hV'
      obtain ⟨v', -, d', hd', hr', hd'N, -⟩ := S.late _ (inter_mem hN₂ hN₃) 0
      have j2d := j2 d' hd' hr'.1 hd'N.1
      have j3d := j3 d' hd' hr'.1 hd'N.2
      rw [hA₁] at j2d
      rw [hAp] at j3d
      have hn := nt_of_joined j2d l1.2.1
      exact ⟨_, _, E.head p hp 3 _ hph d' hd' hr'.1, S.simple hp₁ hd' hr'.1 hn, simp_of hd' hr'.1 hn, j2d, j3d,
        by have := E.cont p hp d hd d' hd' hr.1 hr'.1; rwa [hAp] at this⟩
  rw [trace_zero_part _ hs] at n1
  rw [trace_zero_part _ hc, disjoint_left] at n2
  -- the point `x'` lies on the program from the target
  have hreach : reached D (fromCenter D K w u p g) p.tests := by
    have hhead : ∀ i l', p.tests = i :: l' → pt '' D.tests i.2 = A := fun i l' h => by
      rw [h] at hph; simp only [List.head?_cons, Option.some.injEq] at hph; rw [hph]
    refine reached_of_tail lp.2.1 Ps ⟨hc.1.le, hc.2⟩ ⟨hs.1.le, hs.2⟩ n3 (fun i l' h x hx => ?_) (fun i l' h x hx => ?_) hpr
    · rw [hhead i l' h]; exact n2 ⟨x, hx, rfl⟩
    · rw [hhead i l' h]; exact (n1 ⟨x, hx, rfl⟩).2
  obtain ⟨a, ha, rfl⟩ := hpx
  rcases le_or_gt a s with h1 | h1
  · exact disjoint_left.1 hdis hx'O.1 (hVs (n1 ⟨a, ⟨ha.1, h1⟩, rfl⟩).1).2.1
  · refine hx'O.2 (hRsub p hp hreach ?_)
    have h2 : (p.path D K w u g d).run a ∈ ((p.path D K w u g d).part s 1).trace := by
      rw [trace_part _ hs.1.le hs.2.le le_rfl]; exact ⟨a, ⟨h1.le, ha.2⟩, rfl⟩
    rw [← n3, trace_part _ hc.1.le hc.2.le le_rfl] at h2
    exact image_mono (Icc_subset_Icc_left hc.1.le) h2

end IGBlueprint.Lib.N47_4Fin
