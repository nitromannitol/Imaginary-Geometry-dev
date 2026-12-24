import IGBlueprint.Lib.N79_1RulRayDet
import IGBlueprint.Lib.N79_2EdgeArg

/-!
# `RayStep`, assembly: one line and one ray

`level_of_ray`: if the line runs along a ray whose two sides have heights in `gR`, and `gA` has the values of `gR` at the common walls, then
`gA` has the heights of the line, moved by one whole number of turns. No probability here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {A R : Curve} {s : Bool} {u v u' v' M : ℝ} {W : ℂ} {τ : ℝ → ℝ} {gA gR : ℂ → ℝ}

theorem shift_arg {x : ℝ} {z : ℂ} (h : ArgOf x z) (k : ℤ) : ArgOf (x - k * fullTurn) z := by
  refine ⟨h.1, ?_⟩
  have h1 : cis (x - k * fullTurn) = cis x := by
    unfold cis fullTurn
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  rw [h1]; exact h.2

/-- Two turns of the secants of one piece differ by one whole number of turns. -/
theorem one_number (G : Graph M A W) (hu : 0 ≤ u) (hv : v ≤ 1) (hA : Along I A R u v τ) (h1 : u < u') (h2 : u' < v') (h3 : v' < v)
    {S : ℝ → ℝ → ℝ} (hS : liftedSecants (Ioo (τ u') (τ v')) (fun t => value (R.run t)) S) :
    ∃ k : ℤ, ∀ x ∈ Ioo u' v', ∀ y ∈ Ioo u' v', x < y → logSecants univ (ext A) x y - k * fullTurn = S (τ x) (τ y) := by
  have hsub : Ioo u' v' ⊆ Ioo u v := Ioo_subset_Ioo h1.le h3.le
  have hu' : u' ∈ Ioo u v := ⟨h1, h2.trans h3⟩
  have hv' : v' ∈ Ioo u v := ⟨h1.trans h2, h3⟩
  obtain ⟨-, hτc, hτm, hrun, -⟩ := id hA
  obtain ⟨⟨hSc, hSa⟩, -⟩ := N29_1.logSecants_spec G.proper
  have hτi : ∀ x ∈ Ioo u' v', τ x ∈ Ioo (τ u') (τ v') := fun x hx => ⟨hτm hu' (hsub hx) hx.1, hτm (hsub hx) hv' hx.2⟩
  have hval : ∀ x ∈ Ioo u' v', ext A x = value (R.run (τ x)) := fun x hx => by
    have h4 := hsub hx
    rw [Graph.ext_mid ⟨hu.trans h4.1.le, h4.2.le.trans hv⟩, (hrun x h4).2]
  let d : ℝ × ℝ → ℝ := fun z => logSecants univ (ext A) z.1 z.2 - S (τ z.1) (τ z.2)
  have hmap : MapsTo (fun z : ℝ × ℝ => (τ z.1, τ z.2)) (secantDomain (Ioo u' v')) (secantDomain (Ioo (τ u') (τ v'))) :=
    fun z hz => ⟨hτi _ hz.1, hτi _ hz.2.1, hτm (hsub hz.1) (hsub hz.2.1) hz.2.2⟩
  have hdc : ContinuousOn d (secantDomain (Ioo u' v')) := by
    refine (hSc.mono fun z hz => ⟨mem_univ _, mem_univ _, hz.2.2⟩).sub (hS.1.comp ?_ hmap)
    exact (hτc.comp continuousOn_fst fun z hz => hsub hz.1).prodMk (hτc.comp continuousOn_snd fun z hz => hsub hz.2.1)
  have hdi : ∀ z ∈ secantDomain (Ioo u' v'), ∃ j : ℤ, d z = j * fullTurn := fun z hz => by
    have h4 := hSa z ⟨mem_univ _, mem_univ _, hz.2.2⟩
    have h5 := hS.2 _ (hmap hz)
    rw [hval _ hz.1, hval _ hz.2.1] at h4
    obtain ⟨n, hn⟩ := N79_2.argOf_sub h4 h5
    exact ⟨n, hn⟩
  have hc : IsPreconnected (secantDomain (Ioo u' v')) := (N28_2Fin.convex_secant (convex_Ioo _ _)).isPreconnected
  have h0 : (u' + (v' - u') / 3, u' + 2 * (v' - u') / 3) ∈ secantDomain (Ioo u' v') :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith⟩
  obtain ⟨k, hk⟩ := hdi _ h0
  refine ⟨k, fun x hx y hy hxy => ?_⟩
  have h6 := N29_1.connected_turn_constant hc hdc hdi (x := (x, y)) ⟨hx, hy, hxy⟩ h0
  rw [hk] at h6
  have h7 : logSecants univ (ext A) x y - S (τ x) (τ y) = k * fullTurn := h6
  linarith

/-- **One line and one ray.** -/
theorem level_of_ray (hI : I.marked) (G : Graph M A W) (hu : 0 ≤ u) (hv : v ≤ 1) (hA : Along I A R u v τ)
    (h1 : u < u') (h2 : u' < v') (h3 : v' < v) (hR : Sides p I s R gR) (hC : Carries (off I A) (off I R) gA gR) :
    ∃ n : ℤ, Level p I s A gA u' v' n := by
  have hsub : Ioo u' v' ⊆ Ioo u v := Ioo_subset_Ioo h1.le h3.le
  have hu' : u' ∈ Ioo u v := ⟨h1, h2.trans h3⟩
  have hv' : v' ∈ Ioo u v := ⟨h1.trans h2, h3⟩
  obtain ⟨hRs, hτc, hτm, hrun, honly⟩ := id hA
  have hτi : ∀ x ∈ Ioo u' v', τ x ∈ Ioo (τ u') (τ v') := fun x hx => ⟨hτm hu' (hsub hx) hx.1, hτm (hsub hx) hv' hx.2⟩
  have h01 : ∀ x ∈ Ioo u v, x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
  have hinjA : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, value (A.run x) = value (A.run y) → x = y := fun x hx y hy e => by
    have h4 := h01 x hx; have h5 := h01 y hy
    refine G.proper.inj ?_
    rw [Graph.ext_mid ⟨h4.1.le, h4.2.le⟩, Graph.ext_mid ⟨h5.1.le, h5.2.le⟩, e]
  have hsurj := clock_surj hA h1 h2 h3
  have hstA : ∀ x ∈ Ioo u v, value (A.run x) ∈ I.openStrip := fun x hx => by
    have h4 := (hrun x hx).1
    rw [(hrun x hx).2]; exact (of_strip (hRs ⟨_, ⟨h4.1.le, h4.2.le⟩, rfl⟩)).1
  obtain ⟨S, hS, hlev⟩ := hR (τ u') (τ v') (hrun u' hu').1.1.le (hτm hu' hv' h2) (hrun v' hv').1.2.le (by
    intro x hx y hy e
    obtain ⟨x', hx', rfl⟩ := hsurj hx
    obtain ⟨y', hy', rfl⟩ := hsurj hy
    have e' : value (R.run (τ x')) = value (R.run (τ y')) := e
    rw [← (hrun x' (hsub hx')).2, ← (hrun y' (hsub hy')).2] at e'
    rw [hinjA x' (hsub hx') y' (hsub hy') e'])
  obtain ⟨k, hk⟩ := one_number G hu hv hA h1 h2 h3 hS
  refine ⟨-k, fun e r f T α b F => ?_⟩
  have hr := b.1
  obtain ⟨s₀, hs₀, hf0⟩ := b.2.2.2.2.2.1 0 ⟨by linarith, hr.le⟩
  obtain ⟨ε, hε, n1, n2, n3⟩ := near hI hA h1 h3 hs₀
  rw [← hf0] at n1 n2 n3
  -- a smaller half disk
  have h0c : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem hr ⟨by linarith, hr.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (b.2.1 _ h0c) ε hε
  set r' := min r (δ / 2) with hr'
  have hr0 : 0 < r' := lt_min hr (by linarith)
  have hle : r' ≤ r := min_le_left _ _
  have hI' : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hle
  have hcl : closure (halfDisk r') ⊆ closure (halfDisk r) := closure_mono (half_mono hle)
  have b' : Bank I A e u' v' r' f := b.shrink hr0 hle fun x hx => b.2.2.2.2.2.1 x (hI' hx)
  have F' := F.shrink hle
  have hin : MapsTo f (closure (halfDisk r')) (Metric.ball (f ((0 : ℝ) : ℂ)) ε) := fun z hz => by
    refine hball (hcl hz) ?_
    have h4 := (N27_6Fin.clHalf_sub hz).2
    rw [Complex.ofReal_zero, dist_zero_right]
    linarith [min_le_right r (δ / 2)]
  have hτA : ∀ x ∈ Icc (-r') r', ∀ t ∈ Ioo (τ u') (τ v'), f (x : ℝ) = value (R.run t) →
      ∃ t' ∈ Ioo u' v', t = τ t' ∧ f (x : ℝ) = value (A.run t') := fun x hx t ht e' => by
    obtain ⟨t', ht', rfl⟩ := hsurj ht
    exact ⟨t', ht', rfl, by rw [e', (hrun t' (hsub ht')).2]⟩
  have hclear : MapsTo f (halfDisk r') (clear I R) := fun z hz => by
    have h4 := b'.2.2.2.2.1 hz
    refine ⟨h4.1, mem_off hI hRs h4.1 fun t ht e' => ?_⟩
    obtain ⟨t', ht', rfl⟩ := n3 _ (hin (subset_closure hz)) t ht e'
    have h5 := h01 t' (hsub ht')
    refine notMem_off hI (C := A) (t := t') ⟨h5.1.le, h5.2.le⟩ (hstA t' (hsub ht')) ?_
    rw [(hrun t' (hsub ht')).2, ← e']; exact h4.2
  have hrim : Rim I R e (τ u') (τ v') r' f := by
    refine ⟨hr0, b'.2.1, b'.2.2.1, b'.2.2.2.1, hclear, fun x hx => ?_, fun x hx y hy hxy t ht t₁ ht₁ e1 e2 => ?_⟩
    · obtain ⟨t', ht', e'⟩ := b'.2.2.2.2.2.1 x hx
      exact ⟨τ t', hτi t' ht', by rw [e', (hrun t' (hsub ht')).2]⟩
    · obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
      obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
      have h4 := b'.2.2.2.2.2.2 x hx y hy hxy x' (h01 _ (hsub hx')) y' (h01 _ (hsub hy')) e1' e2'
      cases e
      · exact hτm (hsub hx') (hsub hy') h4
      · exact hτm (hsub hy') (hsub hx') h4
  have hturns : Turns R e (τ u') (τ v') r' f S (fun z w => T z w - k * fullTurn) (fun z => α z - k * fullTurn) := by
    refine ⟨⟨F'.1.1.sub continuousOn_const, fun z hz w hw hzw => ⟨shift_arg (F'.1.2 z hz w hw hzw).1 k, by
      simp only [(F'.1.2 z hz w hw hzw).2]⟩⟩, fun z hz => (F'.2.1 z hz).sub_const _, fun x hx y hy t ht t₁ ht₁ e1 e2 h12 => ?_⟩
    obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
    obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
    have h4 : x' < y' := (hτm.lt_iff_lt (hsub hx') (hsub hy')).1 h12
    have h5 := F'.2.2 x hx y hy x' (h01 _ (hsub hx')) y' (h01 _ (hsub hy')) e1' e2' h4
    have h6 : logSecants univ (ext A) x' y' = T (x : ℝ) (y : ℝ) + e.select 0 π := h5
    rw [← hk x' hx' y' hy' h4, h6]; ring
  -- the two limits
  have L1 := hlev e r' f _ _ hrim hturns
  have hFc : ContinuousOn (fun z => look I (f z)) (closure (halfDisk r')) :=
    (look_cont hI).comp b'.2.1 fun z hz => n1 (hin hz)
  have hFi : InjOn (fun z => look I (f z)) (closure (halfDisk r')) := fun z hz w hw e' =>
    b'.2.2.1 hz hw (n2 (hin hz) (hin hw) e')
  have hFd : DifferentiableOn ℂ (fun z => look I (f z)) (halfDisk r') :=
    ((N79_1PosSta.map_facts hI).1).comp b'.2.2.2.1 fun z hz => n1 (hin (subset_closure hz))
  have L2 := hC r' (fun z => look I (f z))
    ⟨hr0, hFc, hFi, hFd, fun z hz => (b'.2.2.2.2.1 hz).2, fun x hx => by
      obtain ⟨t', ht', e'⟩ := b'.2.2.2.2.2.1 x hx
      have h5 := h01 t' (hsub ht')
      simp only [e']
      exact notMem_off hI ⟨h5.1.le, h5.2.le⟩ (hstA t' (hsub ht'))⟩
    ⟨hr0, hFc, hFi, hFd, fun z hz => (hclear hz).2, fun x hx => by
      obtain ⟨t', ht', e'⟩ := hrim.2.2.2.2.2.1 x hx
      have h5 := (hrun u' hu').1.1.trans ht'.1
      have h6 := ht'.2.trans (hrun v' hv').1.2
      simp only [e']
      exact notMem_off hI ⟨h5.le, h6.le⟩ (of_strip (hRs ⟨t', ⟨h5.le, h6.le⟩, rfl⟩)).1⟩
  have L3 := (L1.add L2).sub_const (chi p.q * (k * fullTurn))
  refine (L3.congr fun w => ?_).trans_eq ?_
  · unfold turned; ring
  · congr 1; push_cast; ring

end IGBlueprint.Lib.N79_1Rul.Ray
