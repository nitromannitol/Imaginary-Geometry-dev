import IGBlueprint.Lib.N68_3FinZer
import IGBlueprint.Lib.N67_2FinBnd
import IGBlueprint.Lib.N64_5FinHal
import IGBlueprint.Lib.N64_5FinImg

/-!
# Node 68.3: a gap between a curve and the real line

`R` is a ray of the real line from `0` to infinity, `c` a simple curve in the closed half-plane which leaves `R` at the time `p` and comes back at the time `q`,
further out. The region between them has a chart with the two pieces as its banks (`gap_chart`). For a map `G` which is holomorphic in the half-plane the
arguments along the two pieces differ by a number `n ≥ 0` of full turns (`gap_turn`); `G` need not be injective.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N64_5Fin (Trk Loop two_sides strip_sides side_agree side_front half_chart lower lower_conn south_lower lower_off lower_or)
open IGBlueprint.Lib.N57_2Fin (south_out)

local notation "I" => unitInterval

/-- A function on a closed set with values in the full turns which does not decrease over the gaps does not decrease. -/
theorem jump_mono {S : Set ℝ} (hS : IsClosed S) {D : ℝ → ℝ} (hD : ContinuousOn D S) (hn : ∀ t ∈ S, ∃ n : ℤ, D t = n * fullTurn) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≤ b) (hg : ∀ p ∈ S, ∀ q ∈ S, a ≤ p → p < q → q ≤ b → (∀ t ∈ Ioo p q, t ∉ S) → D p ≤ D q) : D a ≤ D b := by
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set T : Set ℝ := {t ∈ S ∩ Icc a b | D a ≤ D t} with hT
  have hTc : IsClosed T := by
    have h1 : ContinuousOn D (S ∩ Icc a b) := hD.mono inter_subset_left
    exact h1.preimage_isClosed_of_isClosed (hS.inter isClosed_Icc) isClosed_Ici
  have hTn : T.Nonempty := ⟨a, ⟨ha, le_rfl, hab⟩, le_rfl⟩
  have hTb : BddAbove T := ⟨b, fun t ht => ht.1.2.2⟩
  obtain ⟨⟨hmS, hm⟩, hmD⟩ := hTc.csSup_mem hTn hTb
  set m := sSup T with hmdef
  rcases hm.2.eq_or_lt with h | h
  · rw [← h]; exact hmD
  exfalso
  have hlt : ∀ t ∈ S, m < t → t ≤ b → ¬ D a ≤ D t := fun t ht h1 h2 h3 =>
    h1.not_ge (le_csSup hTb ⟨⟨ht, hm.1.trans h1.le, h2⟩, h3⟩)
  have hnear : ∃ ε > 0, ∀ t ∈ S, |t - m| < ε → D t = D m := by
    obtain ⟨ε, hε, h2⟩ := Metric.continuousWithinAt_iff.1 (hD m hmS) fullTurn hpi
    refine ⟨ε, hε, fun t ht h3 => ?_⟩
    have h4 := h2 ht h3
    rw [Real.dist_eq] at h4
    obtain ⟨n, hn1⟩ := hn t ht
    obtain ⟨k, hk⟩ := hn m hmS
    rw [hn1, hk, ← sub_mul, abs_mul, abs_of_pos hpi] at h4
    have h5 : |(n : ℝ) - k| < 1 := by
      by_contra h6; push Not at h6; nlinarith
    have h6 : n = k := by
      have : |n - k| < 1 := by exact_mod_cast h5
      have := Int.abs_lt_one_iff.1 this; omega
    rw [hn1, hk, h6]
  obtain ⟨ε, hε, hnear⟩ := hnear
  set Q : Set ℝ := S ∩ Icc m b ∩ Ici (min b (m + ε)) with hQ
  have hQc : IsClosed Q := (hS.inter isClosed_Icc).inter isClosed_Ici
  have hQn : Q.Nonempty := ⟨b, ⟨hb, h.le, le_rfl⟩, show min b (m + ε) ≤ b from min_le_left _ _⟩
  have hQb : BddBelow Q := ⟨m, fun t ht => ht.1.2.1⟩
  obtain ⟨⟨hqS, hqm⟩, hqε⟩ := hQc.csInf_mem hQn hQb
  set q := sInf Q
  have hmq : m < q := (lt_min h (by linarith)).trans_le hqε
  refine hlt q hqS hmq hqm.2 (hmD.trans ?_)
  refine hg m hmS q hqS hm.1 hmq hqm.2 fun t ht htS => ?_
  have h1 : t < min b (m + ε) := not_le.1 fun h2 => ht.2.not_ge (csInf_le hQb ⟨⟨htS, ht.1.le, ht.2.le.trans hqm.2⟩, h2⟩)
  exact hlt t htS ht.1 (ht.2.le.trans hqm.2)
    (by rw [hnear t htS (by rw [abs_of_pos (by linarith [ht.1])]; linarith [min_le_right b (m + ε)])]; exact hmD)

/-- A ray of the real line as a curve. -/
structure Ray' (σ : Side) (R : Curve) : Prop where
  simple : R.Simple
  start : R.start = pt 0
  finish : R.finish = pole
  ray : R.openTrace = σ.physicalRay

theorem Ray'.front {σ : Side} {R : Curve} (h : Ray' σ R) : R.trace ⊆ frontier half := by
  rintro _ ⟨t, ht, rfl⟩
  have hf : pt 0 ∈ frontier half := N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0
  have hp : pole ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1]; exact (show R.run 0 = pt 0 from h.start).symm ▸ hf
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2]; exact (show R.run 1 = pole from h.finish).symm ▸ hp
  · have : R.run t ∈ R.openTrace := ⟨t, ⟨h1, h2⟩, rfl⟩
    rw [h.ray] at this
    obtain ⟨x, -, e⟩ := this
    rw [← e]; exact N47_2Fin.realPt_front x

/-- The curve `c` leaves the ray at the time `p`, at its time `r`, and comes back at the time `q`, at its time `r'`. -/
structure Gp (σ : Side) (R c : Curve) (p q r r' : ℝ) : Prop where
  ray : Ray' σ R
  simple : c.Simple
  sub : c.trace ⊆ closure half
  hp : p ∈ I
  hq : q ∈ I
  hpq : p < q
  hr : r ∈ I
  hr' : r' ∈ I
  hrr : r < r'
  left : c.run p = R.run r
  right : c.run q = R.run r'
  free : ∀ t ∈ Ioo p q, c.run t ∉ R.trace

variable {σ : Side} {R c : Curve} {p q r r' : ℝ}

/-- **The region of a gap.** -/
theorem gap_chart (h : Gp σ R c p q r r') : ∃ (U : Region) (f : SphereMap), StripChart f U (c.run p) (c.run q) ∧ U ⊆ half ∧
    frontier U = c.run '' Icc p q ∪ R.run '' Icc r r' ∧ bank f σ = R.run '' Ioo r r' ∧ bank f σ.opp = c.run '' Ioo p q := by
  obtain ⟨ψ, P⟩ := Trk.of_part h.ray.simple h.hr h.hr' h.hrr
  obtain ⟨ψ', P'⟩ := Trk.of_part h.simple h.hp h.hq h.hpq
  have tr : ∀ {c d : Curve} {u v : ℝ} {ψ : ℝ → ℝ}, Trk id c u v d 0 1 ψ → d.trace = c.run '' Icc u v ∧ d.openTrace = c.run '' Ioo u v := fun P => by
    have a := P.imageC; have b := P.image
    rw [image_id] at a b; exact ⟨a, b⟩
  obtain ⟨ta, oa⟩ := tr P
  obtain ⟨tb, ob⟩ := tr P'
  have hloop : Loop (R.part r r') (c.part p q) := by
    refine ⟨N4_5B.simple_part h.ray.simple h.hr.1 h.hrr h.hr'.2, N4_5B.simple_part h.simple h.hp.1 h.hpq h.hq.2, ?_, ?_, ?_⟩
    · rw [N60_4Fin.part_start, N60_4Fin.part_start, h.left]
    · rw [N60_4Fin.part_finish, N60_4Fin.part_finish, h.right]
    · rw [oa, ob, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
      exact h.free u hu (e ▸ run_mem _ ⟨h.hr.1.trans ht.1.le, ht.2.le.trans h.hr'.2⟩)
  have Ja : (R.part r r').trace ⊆ closure half := by
    rw [ta]; rintro _ ⟨t, ht, rfl⟩
    exact frontier_subset_closure (h.ray.front (run_mem _ ⟨h.hr.1.trans ht.1, ht.2.trans h.hr'.2⟩))
  have Jb : (c.part p q).trace ⊆ closure half := by
    rw [tb]; rintro _ ⟨t, ht, rfl⟩; exact h.sub (run_mem _ ⟨h.hp.1.trans ht.1, ht.2.trans h.hq.2⟩)
  obtain ⟨U, V, hU, hV, hd, hsV, hun⟩ := two_sides hloop (fun h1 => south_out (Ja h1)) (fun h1 => south_out (Jb h1))
  have hlow : N64_5Fin.lower ⊆ V := by
    refine lower_conn.subset_right_of_subset_union hU.1 hV.1 hd ?_ ⟨_, south_lower, hsV⟩
    rw [hun]; exact fun x hx h1 => disjoint_left.1 lower_off hx (h1.elim (fun h2 => Ja h2) fun h2 => Jb h2)
  have hUh : U ⊆ half := N57_2Fin.open_half hU.1 fun x hx => (lower_or x).resolve_left fun h1 => disjoint_left.1 hd hx (hlow h1)
  have hoffU : Disjoint U ((R.part r r').trace ∪ (c.part p q).trace) := disjoint_left.2 fun x hx h1 => by
    have h2 : x ∈ U ∪ V := Or.inl hx
    rw [hun] at h2; exact h2 h1
  obtain ⟨hfr, f, hf, hb⟩ := strip_sides hloop hU (side_front hU.1 hV.1 hd hun) hoffU (fun h1 => south_out (subset_closure (hUh h1)))
    (fun h1 => south_out (Ja h1)) (fun h1 => south_out (Jb h1))
  have hf0 := hf
  rw [N60_4Fin.part_start, N60_4Fin.part_finish] at hf
  have hbank : ∀ s, bank f s = (R.part r r').openTrace → s = σ := fun s hs' => by
    have x1 : (2 * r + r') / 3 ∈ Icc r r' := ⟨by linarith [h.hrr], by linarith [h.hrr]⟩
    have x2 : (r + 2 * r') / 3 ∈ Icc r r' := ⟨by linarith [h.hrr], by linarith [h.hrr]⟩
    have T := P.sub x1 x2 (by linarith [h.hrr])
    have m1 := P.mapsO (t := (2 * r + r') / 3) ⟨by linarith [h.hrr], by linarith [h.hrr]⟩
    have m2 := P.mapsO (t := (r + 2 * r') / 3) ⟨by linarith [h.hrr], by linarith [h.hrr]⟩
    obtain ⟨χ', T'⟩ := T.inv
    exact side_agree hloop.sa h.ray.simple (f := f) (h := id) hf0 hs' (by rw [h.ray.start, h.ray.finish]; exact half_chart.1)
      (by rw [half_chart.2, h.ray.ray]) hUh N17_2Comp.pole_not_mem_half T' m1.1 m2.2 (by linarith [h.hrr, h.hr.1]) (by linarith [h.hrr, h.hr'.2])
  refine ⟨U, f, by rw [h.left, h.right]; exact hf, hUh, ?_, ?_⟩
  · rw [hfr, ta, tb, union_comm]
  · rw [← oa, ← ob]
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hbank _ h1; subst this; exact ⟨h1, h2⟩
    · have := hbank _ h2; subst this; exact ⟨h2, h1⟩

/-- **The arguments along a bank of a chart** and along the curve which runs through it. -/
theorem edge_turn {f G : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) {s : Side} {d : Curve} {l e : ℝ} (hle : l < e)
    (hx : d.run l = x) (hy : d.run e = y) (hb : bank f s = d.run '' Ioo l e) {z : ℂ} {a : ℝ → ℝ} (ha : ContinuousOn a (Icc l e))
    (ha' : ∀ t ∈ Icc l e, ArgOf (a t) (value (G (d.run t)) - z)) {A : Sph → ℝ} (hA : ContinuousOn A (closure s.physicalRay))
    (hA' : ∀ v ∈ closure s.physicalRay, ArgOf (A v) (value (G (f v)) - z)) : a e - a l = A pole - A (pt 0) := by
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hfi : InjOn f (closure half) := hf.2
  have hf0 : f (pt 0) = x := hf.1.2.1
  have hf1 : f pole = y := hf.1.2.2
  have hedge : ∀ t ∈ Icc l e, ∃ v ∈ closure s.physicalRay, f v = d.run t := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · exact ⟨pt 0, N5_2Fin.pt_zero_closure s, by rw [← h1, hx, hf0]⟩
    rcases ht.2.eq_or_lt with h2 | h2
    · exact ⟨pole, N5_2Fin.pole_closure s, by rw [h2, hy, hf1]⟩
    have h3 : d.run t ∈ bank f s := by rw [hb]; exact ⟨t, ⟨h1, h2⟩, rfl⟩
    obtain ⟨v, hv, h4⟩ := h3
    exact ⟨v, subset_closure hv, h4⟩
  set k := InverseOn f (closure half) with hk
  have hkc : ContinuousOn k (f '' closure half) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hfc hfi
  have hkf : ∀ v ∈ closure half, k (f v) = v := fun v hv => N6_4Fin.inverseOn_eq hfi hv
  have hk' : ∀ t ∈ Icc l e, k (d.run t) ∈ closure s.physicalRay ∧ f (k (d.run t)) = d.run t := fun t ht => by
    obtain ⟨v, hv, h1⟩ := hedge t ht
    rw [← h1, hkf v (N5_2Fin.ray_closure_half s hv)]; exact ⟨hv, rfl⟩
  have hcont : ContinuousOn (fun t => A (k (d.run t))) (Icc l e) := by
    refine hA.comp (hkc.comp (N17_2Window.continuous_run _).continuousOn fun t ht => ?_) fun t ht => (hk' t ht).1
    exact ⟨_, N5_2Fin.ray_closure_half s (hk' t ht).1, (hk' t ht).2⟩
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (B := fun t => value (G (d.run t)) - z) isPreconnected_Icc ⟨l, le_rfl, hle.le⟩ ha hcont ha' fun t ht => by
    have h1 := hA' _ (hk' t ht).1
    rwa [(hk' t ht).2] at h1
  have h1 := hn e ⟨hle.le, le_rfl⟩
  have h2 := hn l ⟨le_rfl, hle.le⟩
  have cl0 : pt 0 ∈ closure half := N5_2Fin.ray_closure_half s (N5_2Fin.pt_zero_closure s)
  have clp : pole ∈ closure half := N5_2Fin.ray_closure_half s (N5_2Fin.pole_closure s)
  simp only [hx, hy, ← hf0, ← hf1, hkf _ cl0, hkf _ clp] at h1 h2
  linarith

/-- **The turn over a gap.** -/
theorem gap_turn (h : Gp σ R c p q r r') {G : SphereMap} {z : ℂ} (gc : ContinuousOn G (half ∪ (c.run '' Icc p q ∪ R.run '' Icc r r')))
    (gp : ∀ x ∈ half ∪ (c.run '' Icc p q ∪ R.run '' Icc r r'), G x ≠ pole) (gd : ∀ v ∈ H, DifferentiableAt ℂ (localCoord G) v)
    (gz : ∀ x ∈ c.run '' Icc p q ∪ R.run '' Icc r r', G x ≠ pt z) {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc p q))
    (ha' : ∀ t ∈ Icc p q, ArgOf (a t) (value (G (c.run t)) - z)) (hb : ContinuousOn b (Icc r r'))
    (hb' : ∀ t ∈ Icc r r', ArgOf (b t) (value (G (R.run t)) - z)) : ∃ n : ℕ, σ.sign * ((b r' - b r) - (a q - a p)) = n * fullTurn := by
  obtain ⟨U, f, hf, hU, hfr, h1, h2⟩ := gap_chart h
  have hfu : BijOn f half U := hf.1.1.1.2.2.1
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hUo : IsOpen U := hf.1.1.1.2.1.1
  have hcl : closure U ⊆ half ∪ (c.run '' Icc p q ∪ R.run '' Icc r r') := fun x hx => by
    by_cases h3 : x ∈ U
    · exact Or.inl (hU h3)
    · exact Or.inr (hfr ▸ (hUo.frontier_eq ▸ ⟨hx, h3⟩ : x ∈ frontier U))
  have hfm : MapsTo f (closure half) (closure U) := fun x hx => closure_mono hfu.image_eq.subset (hfc.image_closure ⟨x, hx, rfl⟩)
  obtain ⟨n, A, a1, a2, a3⟩ := zeros_arg (G := G ∘ f) (z := z) (gc.comp hfc fun x hx => hcl (hfm hx)) (fun x hx => gp _ (hcl (hfm hx)))
    (fun v hv => by
      have hv' : pt v ∈ half := ⟨v, hv, rfl⟩
      have k1 : f (pt v) ∈ half := hU (hfu.mapsTo hv')
      obtain ⟨y, hy, k2⟩ := k1
      have k3 := hf.1.1.1.2.2.2.2 v hv' fun h' => N17_2Comp.pole_not_mem_half (h' ▸ (⟨y, hy, k2⟩ : f (pt v) ∈ half))
      have k4 : localCoord f v = y := by show value (f (pt v)) = y; rw [← k2]; rfl
      refine (((gd _ (k4 ▸ hy)).comp v k3).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hv] with t ht
      obtain ⟨y', -, k5⟩ := hU (hfu.mapsTo (⟨t, ht, rfl⟩ : pt t ∈ half))
      show value (G (f (pt t))) = value (G (pt (value (f (pt t)))))
      rw [← k5]; rfl)
    fun x hx hxz => by
      have k1 : f x ∈ frontier U := by rw [(N38_1Fin.frontier_strip hf).1]; exact ⟨x, hx, rfl⟩
      exact gz _ (hfr ▸ k1) hxz
  have k1 := edge_turn hf h.hrr h.left.symm h.right.symm h1 hb hb' (a1 σ) (a2 σ)
  have k2 := edge_turn hf h.hpq rfl rfl h2 ha ha' (a1 σ.opp) (a2 σ.opp)
  refine ⟨n, ?_⟩
  rw [k1, k2, ← a3]
  cases σ <;> simp [Side.sign, Side.opp]

end IGBlueprint.Lib.N68_3Fin

