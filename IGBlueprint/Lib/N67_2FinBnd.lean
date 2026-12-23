import IGBlueprint.Lib.N67_2FinDefs
import IGBlueprint.Lib.N67_2FinCel
import IGBlueprint.Lib.N64_5FinGap
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N64_8FinSur
import IGBlueprint.Lib.N57_2FinFld

/-!
# Node 67.2: the index of a band (`bandStep`)

`F` maps the closed band into the plane, is holomorphic and injective on the disks. The arguments of `F - z` along the two walks agree at the contacts up to
full turns. The difference is constant on the contacts, except across the disk which contains a preimage of `z`, where it grows by one turn (`cell_arg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem edge_times edge_free across_sub across_open open_sub disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of disk_open)
open IGBlueprint.Lib.N64_5Fin (Weak weak_of)

local notation "I" => unitInterval

/-- A function on a closed set with values in the full turns, equal at the two ends of each gap, has the same value at the two ends. -/
theorem jump_free {S : Set ℝ} (hS : IsClosed S) {D : ℝ → ℝ} (hD : ContinuousOn D S) (hn : ∀ t ∈ S, ∃ n : ℤ, D t = n * fullTurn) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≤ b) (hg : ∀ p ∈ S, ∀ q ∈ S, a ≤ p → p < q → q ≤ b → (∀ t ∈ Ioo p q, t ∉ S) → D p = D q) : D a = D b := by
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set T : Set ℝ := {t ∈ S ∩ Icc a b | D t = D a} with hT
  have hTc : IsClosed T := by
    have h1 : ContinuousOn D (S ∩ Icc a b) := hD.mono inter_subset_left
    exact h1.preimage_isClosed_of_isClosed (hS.inter isClosed_Icc) isClosed_singleton
  have hTn : T.Nonempty := ⟨a, ⟨ha, le_rfl, hab⟩, rfl⟩
  have hTb : BddAbove T := ⟨b, fun t ht => ht.1.2.2⟩
  obtain ⟨⟨hmS, hm⟩, hmD⟩ := hTc.csSup_mem hTn hTb
  set m := sSup T with hmdef
  rcases hm.2.eq_or_lt with h | h
  · rw [← h]; exact hmD.symm
  exfalso
  have hlt : ∀ t ∈ S, m < t → t ≤ b → D t ≠ D a := fun t ht h1 h2 h3 =>
    h1.not_ge (le_csSup hTb ⟨⟨ht, hm.1.trans h1.le, h2⟩, h3⟩)
  -- near `m` the function is constant on `S`
  have hnear : ∃ ε > 0, ∀ t ∈ S, |t - m| < ε → D t = D a := by
    have h1 := Metric.continuousWithinAt_iff.1 (hD m hmS) fullTurn hpi
    obtain ⟨ε, hε, h2⟩ := h1
    refine ⟨ε, hε, fun t ht h3 => ?_⟩
    have h4 := h2 ht h3
    rw [Real.dist_eq, hmD] at h4
    obtain ⟨n, hn1⟩ := hn t ht
    obtain ⟨k, hk⟩ := hn a ha
    rw [hn1, hk, ← sub_mul, abs_mul, abs_of_pos hpi] at h4
    have h5 : |(n : ℝ) - k| < 1 := by
      by_contra h6; push Not at h6; nlinarith
    have h6 : n = k := by
      have : |n - k| < 1 := by exact_mod_cast h5
      have := Int.abs_lt_one_iff.1 this; omega
    rw [hn1, hk, h6]
  obtain ⟨ε, hε, hnear⟩ := hnear
  -- the next point of `S`
  set Q : Set ℝ := S ∩ Icc m b ∩ Ici (min b (m + ε)) with hQ
  have hQc : IsClosed Q := (hS.inter isClosed_Icc).inter isClosed_Ici
  have hQn : Q.Nonempty := ⟨b, ⟨hb, h.le, le_rfl⟩, show min b (m + ε) ≤ b from min_le_left _ _⟩
  have hQb : BddBelow Q := ⟨m, fun t ht => ht.1.2.1⟩
  obtain ⟨⟨hqS, hqm⟩, hqε⟩ := hQc.csInf_mem hQn hQb
  set q := sInf Q
  have hmq : m < q := (lt_min h (by linarith)).trans_le hqε
  refine hlt q hqS hmq hqm.2 ?_
  rw [← hmD]
  refine (hg m hmS q hqS hm.1 hmq hqm.2 fun t ht htS => ?_).symm
  have h1 : t < min b (m + ε) := not_le.1 fun h2 => ht.2.not_ge (csInf_le hQb ⟨⟨htS, ht.1.le, ht.2.le.trans hqm.2⟩, h2⟩)
  exact hlt t htS ht.1 (ht.2.le.trans hqm.2) (hnear t htS (by rw [abs_of_pos (by linarith [ht.1])]; linarith [min_le_right b (m + ε)]))

variable {Z : BankPair} {F : SphereMap} {z : ℂ} {a : Side → ℝ → ℝ} {C : Chamber}

/-- **The two sides of one disk.** -/
theorem disk_turn (h : Weak Z) (hc : ContinuousOn F Z.closed) (hp : ∀ x ∈ Z.closed, F x ≠ pole)
    (hd : ∀ v : ℂ, pt v ∈ Z.occupied → DifferentiableAt ℂ (localCoord F) v) (hpo : pole ∉ Z.occupied) (hi : InjOn F Z.occupied)
    (hz : pt z ∉ F '' Z.rim) (ha : ∀ s, ContinuousOn (a s) I ∧ ∀ t ∈ I, ArgOf (a s t) (value (F ((Z s).run t)) - z)) (hC : C ∈ Z.disks) :
    ∃ l e : Side → ℝ, ∀ s, l s ∈ I ∧ e s ∈ I ∧ l s < e s ∧ (Z s).run (l s) = C.leave ∧ (Z s).run (e s) = C.enter ∧
      (Z.across C s).openTrace = (Z s).run '' Ioo (l s) (e s) ∧
      a .right (e .right) - a .right (l .right) - (a .left (e .left) - a .left (l .left)) = if pt z ∈ F '' C.U then fullTurn else 0 := by
  choose l hl e he hle e1 e2 e3 using fun s => edge_times (h.simple s) hC
  refine ⟨l, e, fun s => ⟨hl s, he s, hle s, e1 s, e2 s, e3 s, ?_⟩⟩
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  have hfu : BijOn f half C.U := hf.1.1.1.2.2.1
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hfi : InjOn f (closure half) := hf.2
  have hf0 : f (pt 0) = C.leave := hf.1.2.1
  have hf1 : f pole = C.enter := hf.1.2.2
  have hUo : C.U ⊆ Z.occupied := fun x hx => mem_biUnion hC hx
  have hUc : closure C.U ⊆ Z.closed := disk_closed hC
  have hfm : MapsTo f (closure half) (closure C.U) := fun x hx =>
    closure_mono hfu.image_eq.subset (hfc.image_closure ⟨x, hx, rfl⟩)
  have hrim : ∀ s, ∀ t ∈ I, F ((Z s).run t) ≠ pt z := fun s t ht e' => hz ⟨_, rim_of (run_mem _ ht), e'⟩
  -- the values of the edges in the chart
  have hedge : ∀ s, ∀ t ∈ Icc (l s) (e s), ∃ x ∈ closure s.physicalRay, f x = (Z s).run t := fun s t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · exact ⟨pt 0, N5_2Fin.pt_zero_closure s, by rw [← h1, e1, hf0]⟩
    rcases ht.2.eq_or_lt with h2 | h2
    · exact ⟨pole, N5_2Fin.pole_closure s, by rw [h2, e2, hf1]⟩
    have h3 : (Z s).run t ∈ bank f s := by rw [hfb s, e3 s]; exact ⟨t, ⟨h1, h2⟩, rfl⟩
    obtain ⟨x, hx, h4⟩ := h3
    exact ⟨x, subset_closure hx, h4⟩
  have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
  set k := InverseOn f (closure half) with hk
  have hkc : ContinuousOn k (f '' closure half) := N14_1.continuousOn_inverseOn hcomp hfc hfi
  have hkf : ∀ x ∈ closure half, k (f x) = x := fun x hx => N6_4Fin.inverseOn_eq hfi hx
  have hFf : ContinuousOn (F ∘ f) (closure half) := hc.comp hfc fun x hx => hUc (hfm hx)
  obtain ⟨A, a1, a2, a3⟩ := cell_arg (G := F ∘ f) (z := z) hFf (fun x hx => hp _ (hUc (hfm hx))) (fun v hv => by
      have hv' : pt v ∈ half := ⟨v, hv, rfl⟩
      have h1 : f (pt v) ∈ Z.occupied := hUo (hfu.mapsTo hv')
      have h2 : f (pt v) ≠ pole := fun h => hpo (h ▸ h1)
      have h3 := hf.1.1.1.2.2.2.2 v hv' h2
      have h4 : pt (localCoord f v) = f (pt v) := by
        show pt (value (f (pt v))) = f (pt v)
        generalize f (pt v) = y at h2
        induction y using OnePoint.rec with
        | infty => exact absurd rfl h2
        | coe w => rfl
      have h5 := (hd (localCoord f v) (h4 ▸ h1)).comp v h3
      refine (h5.congr_of_eventuallyEq ?_).differentiableWithinAt
      have h6 : ∀ᶠ y in 𝓝 v, y ∈ H := QuantumZipper.isOpen_H.mem_nhds hv
      filter_upwards [h6] with y hy
      have h7 : f (pt y) ≠ pole := fun h => hpo (h ▸ hUo (hfu.mapsTo ⟨y, hy, rfl⟩))
      show value (F (f (pt y))) = value (F (pt (value (f (pt y)))))
      congr 2
      generalize f (pt y) = q at h7
      induction q using OnePoint.rec with
      | infty => exact absurd rfl h7
      | coe w => rfl)
    (fun x hx y hy hxy => hfu.injOn hx hy (hi (hUo (hfu.mapsTo hx)) (hUo (hfu.mapsTo hy)) hxy))
    fun x hx hxz => by
      have h1 : f x ∈ frontier C.U := by rw [(N38_1Fin.frontier_strip hf).1]; exact ⟨x, hx, rfl⟩
      exact hz ⟨_, N47_2Fin.front_rim hC h1, hxz⟩
  have key : ∀ s, a s (e s) - a s (l s) = A s pole - A s (pt 0) := fun s => by
    have hsub : Icc (l s) (e s) ⊆ I := fun t ht => ⟨(hl s).1.trans ht.1, ht.2.trans (he s).2⟩
    have hk' : ∀ t ∈ Icc (l s) (e s), k ((Z s).run t) ∈ closure s.physicalRay ∧ f (k ((Z s).run t)) = (Z s).run t := fun t ht => by
      obtain ⟨x, hx, h1⟩ := hedge s t ht
      rw [← h1, hkf x (N5_2Fin.ray_closure_half s hx)]; exact ⟨hx, rfl⟩
    have hcont : ContinuousOn (fun t => A s (k ((Z s).run t))) (Icc (l s) (e s)) := by
      refine (a1 s).comp (hkc.comp (N17_2Window.continuous_run _).continuousOn fun t ht => ?_) fun t ht => (hk' t ht).1
      exact ⟨_, N5_2Fin.ray_closure_half s (hk' t ht).1, (hk' t ht).2⟩
    obtain ⟨n, hn⟩ := N29_13Fin.lift_const (B := fun t => value (F ((Z s).run t)) - z) isPreconnected_Icc ⟨l s, le_rfl, (hle s).le⟩
      ((ha s).1.mono hsub) hcont (fun t ht => (ha s).2 t (hsub ht)) fun t ht => by
        have h1 := a2 s _ (hk' t ht).1
        rwa [Function.comp_apply, (hk' t ht).2] at h1
    have h1 := hn (e s) ⟨(hle s).le, le_rfl⟩
    have h2 := hn (l s) ⟨le_rfl, (hle s).le⟩
    have cl0 : pt 0 ∈ closure half := N5_2Fin.ray_closure_half s (N5_2Fin.pt_zero_closure s)
    have clp : pole ∈ closure half := N5_2Fin.ray_closure_half s (N5_2Fin.pole_closure s)
    simp only [e1, e2, ← hf0, ← hf1, hkf _ cl0, hkf _ clp] at h1 h2
    linarith
  rw [key, key, a3]
  congr 1
  rw [image_comp, hfu.image_eq]

/-- **The index of a band.** -/
theorem band_index (h : Weak Z) (hc : ContinuousOn F Z.closed) (hp : ∀ x ∈ Z.closed, F x ≠ pole)
    (hd : ∀ v : ℂ, pt v ∈ Z.occupied → DifferentiableAt ℂ (localCoord F) v) (hpo : pole ∉ Z.occupied) (hi : InjOn F Z.occupied)
    (hz : pt z ∉ F '' Z.rim) (ha : ∀ s, ContinuousOn (a s) I ∧ ∀ t ∈ I, ArgOf (a s t) (value (F ((Z s).run t)) - z)) :
    a .right 1 - a .right 0 - (a .left 1 - a .left 0) = if pt z ∈ F '' Z.occupied then fullTurn else 0 := by
  set S : Set ℝ := {t ∈ I | (Z .left).run t ∈ Z.contacts} with hS
  have hSc : IsClosed S := isClosed_Icc.inter
    (((N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)).preimage (N17_2Window.continuous_run _))
  have hex : ∀ t : ℝ, ∃ u : I, t ∈ S → (Z .right).run u = (Z .left).run t := fun t => by
    by_cases ht : t ∈ S
    · obtain ⟨u, hu, e⟩ := ht.2.2
      exact ⟨⟨u, hu⟩, fun _ => e⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ρ hρ using hex
  have hrs := h.simple .right
  have hls := h.simple .left
  have hφc : Continuous fun u : I => (Z .right).run u := (N17_2Window.continuous_run _).comp continuous_subtype_val
  have hφ : IsClosedEmbedding fun u : I => (Z .right).run u := hφc.isClosedEmbedding fun u v huv => Subtype.ext (hrs u.2 v.2 huv)
  have hρc : ContinuousOn ρ S := by
    rw [hφ.isInducing.continuousOn_iff]
    exact (N17_2Window.continuous_run (Z .left)).continuousOn.congr fun t ht => hρ t ht
  have hρu : ∀ t ∈ S, ∀ u ∈ I, (Z .right).run u = (Z .left).run t → (ρ t : ℝ) = u := fun t ht u hu e =>
    hrs (ρ t).2 hu ((hρ t ht).trans e.symm)
  set D : ℝ → ℝ := fun t => a .right (ρ t) - a .left t with hD
  have hDc : ContinuousOn D S := by
    refine ContinuousOn.sub ?_ ((ha .left).1.mono fun t ht => ht.1)
    exact (ha .right).1.comp (continuous_subtype_val.comp_continuousOn hρc) fun t _ => (ρ t).2
  have hDn : ∀ t ∈ S, ∃ n : ℤ, D t = n * fullTurn := fun t ht => by
    have h1 := (ha .right).2 _ (ρ t).2
    rw [hρ t ht] at h1
    exact ArcTurn.argOf_sub h1 ((ha .left).2 t ht.1)
  have hS0 : (0 : ℝ) ∈ S := ⟨mem0, h.start_con⟩
  have hS1 : (1 : ℝ) ∈ S := ⟨mem1, h.finish_con⟩
  have hρ0 : (ρ 0 : ℝ) = 0 := hρu 0 hS0 0 mem0 (h.start .right)
  have hρ1 : (ρ 1 : ℝ) = 1 := hρu 1 hS1 1 mem1 (h.finish .right)
  have hgoal : a .right 1 - a .right 0 - (a .left 1 - a .left 0) = D 1 - D 0 := by simp only [hD, hρ0, hρ1]; ring
  -- the difference across a disk
  have hdisk : ∀ C ∈ Z.disks, ∃ l ∈ S, ∃ e ∈ S, l < e ∧ (Z .left).run l = C.leave ∧ (Z .left).run e = C.enter ∧
      (Z.across C .left).openTrace = (Z .left).run '' Ioo l e ∧ D e - D l = if pt z ∈ F '' C.U then fullTurn else 0 := fun C hC => by
    obtain ⟨l, e, H⟩ := disk_turn h hc hp hd hpo hi hz ha hC
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := H .left
    obtain ⟨q1, q2, q3, q4, q5, -, -⟩ := H .right
    have s1 : l .left ∈ S := ⟨p1, p4 ▸ hC.2.1⟩
    have s2 : e .left ∈ S := ⟨p2, p5 ▸ hC.1⟩
    refine ⟨_, s1, _, s2, p3, p4, p5, p6, ?_⟩
    rw [← p7]
    simp only [hD, hρu _ s1 _ q1 (q4.trans p4.symm), hρu _ s2 _ q2 (q5.trans p5.symm)]
    ring
  -- a gap of the contacts is an edge
  have hgap : ∀ p ∈ S, ∀ q ∈ S, p < q → (∀ t ∈ Ioo p q, t ∉ S) → ∃ C ∈ Z.disks, (Z .left).run p = C.leave ∧
      D q - D p = if pt z ∈ F '' C.U then fullTurn else 0 := fun p hp' q hq hpq hfree => by
    obtain ⟨t, ht⟩ := exists_between hpq
    have htI : t ∈ I := ⟨hp'.1.1.trans ht.1.le, ht.2.le.trans hq.1.2⟩
    have htn : (Z .left).run t ∉ Z.contacts := fun h1 => hfree t ht ⟨htI, h1⟩
    obtain ⟨C, hC, h1⟩ := h.edge .left t htI htn
    obtain ⟨l, hl, e, he, hle, e1, e2, e3, e4⟩ := hdisk C hC
    rw [e3] at h1
    obtain ⟨t', ht', e5⟩ := h1
    obtain rfl := hls ⟨hl.1.1.trans ht'.1.le, ht'.2.le.trans he.1.2⟩ htI e5
    have hno : ∀ r ∈ S, r ∉ Ioo l e := fun r hr h2 =>
      edge_free (s := .left) h.simple h.order hC (by rw [e3]; exact ⟨r, h2, rfl⟩) hr.2
    have hlp : l = p := le_antisymm (not_lt.1 fun h2 => hfree l ⟨h2, ht'.1.trans ht.2⟩ hl) (not_lt.1 fun h2 => hno p hp' ⟨h2, ht.1.trans ht'.2⟩)
    have heq : e = q := le_antisymm (not_lt.1 fun h2 => hno q hq ⟨ht'.1.trans ht.2, h2⟩) (not_lt.1 fun h2 => hfree e ⟨ht.1.trans ht'.2, h2⟩ he)
    subst hlp heq
    exact ⟨C, hC, e1, e4⟩
  rw [hgoal]
  by_cases hin : pt z ∈ F '' Z.occupied
  · rw [ite_eq_left hin]
    obtain ⟨x, hx, hxz⟩ := hin
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨l, hl, e, he, hle, e1, e2, e3, e4⟩ := hdisk C hC
    rw [ite_eq_left ⟨x, hxC, hxz⟩] at e4
    have hother : ∀ B ∈ Z.disks, B ≠ C → pt z ∉ F '' B.U := fun B hB hne ⟨y, hy, hyz⟩ => by
      have h1 := hi (mem_biUnion hB hy) hx (hyz.trans hxz.symm)
      exact disjoint_left.1 (h.apart hB hC hne) hy (h1 ▸ hxC)
    have k1 : D 0 = D l := jump_free hSc hDc hDn hS0 hl hl.1.1 fun p hp' q hq _ hpq hql hfree => by
      obtain ⟨B, hB, b1, b2⟩ := hgap p hp' q hq hpq hfree
      rw [ite_eq_right (hother B hB fun hBC => (hpq.trans_le hql).ne (hls hp'.1 hl.1 (by rw [b1, e1, hBC])))] at b2
      linarith
    have k2 : D e = D 1 := jump_free hSc hDc hDn he hS1 he.1.2 fun p hp' q hq hep hpq _ hfree => by
      obtain ⟨B, hB, b1, b2⟩ := hgap p hp' q hq hpq hfree
      rw [ite_eq_right (hother B hB fun hBC => (hle.trans_le hep).ne (hls hl.1 hp'.1 (by rw [b1, e1, hBC])))] at b2
      linarith
    linarith
  · rw [ite_eq_right hin]
    have k1 : D 0 = D 1 := jump_free hSc hDc hDn hS0 hS1 zero_le_one fun p hp' q hq _ hpq _ hfree => by
      obtain ⟨B, hB, b1, b2⟩ := hgap p hp' q hq hpq hfree
      rw [ite_eq_right fun ⟨y, hy, hyz⟩ => hin ⟨y, mem_biUnion hB hy, hyz⟩] at b2
      linarith
    linarith

/-- The projection is holomorphic in the half-plane. -/
theorem coverIn_diff {u : ℂ} (hu : u ∈ H) {v : ℂ} (hv : v ∈ H) : DifferentiableAt ℂ (localCoord (coverIn u)) v := by
  have h1 := (N57_2Fin.gi_diff hu).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hv)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hv] with y hy
  show value (coverIn u (pt y)) = _
  rw [N57_2Fin.coverIn_pt hy]; rfl

/-- What the band of the lifted path satisfies. -/
theorem occ_facts {X : Curve} {u : ℂ} (hu : u ∈ H) (h : Z.occupiedAt u X) : Z.occupied ⊆ half ∧ ContinuousOn (coverIn u) Z.closed ∧
    InjOn (coverIn u) Z.occupied := by
  obtain ⟨⟨-, -, -, h4⟩, h5, h6, -⟩ := h
  have h1 : Z.occupied ⊆ half := iUnion₂_subset h4
  refine ⟨h1, (N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn h5, fun x hx y hy hxy => h6 hx hy ?_⟩
  exact N47_2Fin.injOn_dth hu (subset_closure (N57_2Fin.cov_disc u (h1 hx))) (subset_closure (N57_2Fin.cov_disc u (h1 hy))) hxy

/-- **The index of the band of the lifted path.** -/
theorem bandStep : BandStep := by
  intro Z X u z hu h hp hz a ha
  obtain ⟨h1, h2, h3⟩ := occ_facts hu h
  refine band_index (weak_of h.1.1) h2 (fun x hx => ?_) (fun v hv => ?_) (fun hx => N17_2Comp.pole_not_mem_half (h1 hx)) h3 hz ha
  · rcases hx with hx | hx
    · exact fun e => N17_2Comp.pole_not_mem_half (e ▸ N64_8Fin.P_half hu (h1 hx))
    · exact fun e => hp ⟨x, hx, e⟩
  · obtain ⟨y, hy, e⟩ := h1 hv
    rw [← OnePoint.coe_injective e]; exact coverIn_diff hu hy

end IGBlueprint.Lib.N67_2Fin
