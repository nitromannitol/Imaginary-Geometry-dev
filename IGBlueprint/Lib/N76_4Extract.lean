import IGBlueprint.Lib.N76_4LChart

/-! Node 76.4: the chart of a welded wedge, from the curve and the bead geometry of node 76.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4Rigid
open IGBlueprint.Lib.SphereTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Two continuous logarithms of one function on `(0,1)` differ by a constant. -/
theorem sub_const_of_exp_eq {g h : ℝ → ℂ} (hg : ContinuousOn g (Ioo 0 1))
    (hh : ContinuousOn h (Ioo 0 1))
    (e : ∀ t ∈ Ioo (0:ℝ) 1, Complex.exp (g t) = Complex.exp (h t)) {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) : g t - h t = g s - h s := by
  set k : ℝ → ℝ := fun t => (g t - h t).im / (2*π) with hk
  have hint : ∀ r ∈ Ioo (0:ℝ) 1, ∃ m : ℤ, g r - h r = m * (2*π*Complex.I) ∧ k r = m := by
    intro r hr
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e r hr)
    have h1 : g r - h r = m * (2*π*Complex.I) := by rw [hm]; ring
    refine ⟨m, h1, ?_⟩
    have h2 : (g r - h r).im = m * (2*π) := by
      rw [h1]
      simp [Complex.mul_im, Complex.mul_re]
    simp only [hk, h2]
    field_simp
  have hkc : ContinuousOn k (Ioo 0 1) :=
    (Complex.continuous_im.comp_continuousOn (hg.sub hh)).div_const _
  have key : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, ¬ k x < k y := by
    intro x hx y hy hxy
    obtain ⟨m, _, hm⟩ := hint x hx
    obtain ⟨m', _, hm'⟩ := hint y hy
    have h1 : (m:ℝ) + 1 ≤ m' := by
      rw [hm, hm'] at hxy
      exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hxy)
    have h2 : (m:ℝ) + 1/2 ∈ k '' Ioo (0:ℝ) 1 := by
      refine (isPreconnected_Ioo.image k hkc).ordConnected.out (mem_image_of_mem k hx)
        (mem_image_of_mem k hy) ⟨?_, ?_⟩
      · rw [hm]; linarith
      · rw [hm']; linarith
    obtain ⟨r, hr, hrk⟩ := h2
    obtain ⟨n, _, hn⟩ := hint r hr
    rw [hn] at hrk
    have h3 : (2:ℝ) * n = 2 * m + 1 := by linarith
    have h4 : (2:ℤ) * n = 2 * m + 1 := by exact_mod_cast h3
    omega
  have hks : k t = k s :=
    le_antisymm (not_lt.1 (key s hs t ht)) (not_lt.1 (key t ht s hs))
  obtain ⟨m, hm, hmk⟩ := hint s hs
  obtain ⟨n, hn, hnk⟩ := hint t ht
  have : n = m := by
    rw [hmk, hnk] at hks
    exact_mod_cast hks
  rw [hm, hn, this]

/-- A removable set stays removable with the origin added. -/
theorem locRem_insert_zero {S : Set ℂ} (h : LocRem S) : LocRem (insert 0 S) := by
  intro O f hO hc hi ha
  have h1 : DifferentiableOn ℂ f (O ∩ {0}ᶜ) := by
    have hO' : IsOpen (O ∩ {0}ᶜ) := hO.inter isOpen_compl_singleton
    refine h _ f hO' (hc.mono inter_subset_left) (hi.mono inter_subset_left) fun z hz hzS => ?_
    exact ha z hz.1 fun h' => h'.elim (fun h0 => hz.2 h0) hzS
  refine LocRem.singleton 0 O f hO hc hi fun z hz hz0 => ?_
  exact h1.analyticAt ((hO.inter isOpen_compl_singleton).mem_nhds ⟨hz, hz0⟩)

/-- The disc of a bead in the sphere of the chart seam: `ι` is the identity or the inversion. -/
theorem chartData {A : Curve} {ι : Sph ≃ₜ Sph} {B : QuantumBead} (hB : B.geometry A)
    (hproj : ∀ w, beadProjection A w = ι (pt (Complex.exp w))) (hι : ∀ q, ι (ι q) = q) :
    ∃ (F : SphereMap) (a b : Side → ℝ) (u : Side → ℝ → ℝ) (p : ℝ → ℂ),
      ContinuousOn p (Ioo 0 1) ∧ InjOn p (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, pt (Complex.exp (p t)) = ι (A.run t)) ∧
      (∀ s, 0 < a s ∧ a s < b s ∧ b s < 1) ∧
      p (a .right) = p (a .left) + 2*π*Complex.I ∧ p (b .right) = p (b .left) + 2*π*Complex.I ∧
      ContinuousOn (N76_4Rigid.disc F) (closure half) ∧ InjOn (N76_4Rigid.disc F) half ∧
      N76_4Rigid.disc F '' half = ι '' B.openDisk ∧ B.openDisk ∈ componentsOf A.traceᶜ ∧
      (∀ s, Continuous (u s)) ∧ (∀ s, StrictMono (u s)) ∧ (∀ s, range (u s) = Ioo (a s) (b s)) ∧
      (∀ s y, B.bank s y = u s (sgn s y)) ∧
      (∀ s x, N76_4Rigid.disc F (pt (edge s x)) = ι (A.run (u s x))) ∧
      (∀ s, N76_4Rigid.disc F (pt 0) = ι (A.run (a s))) ∧ N76_4Rigid.disc F pole = ι (A.run (b .right)) ∧
      DifferentiableOn ℂ (fun w => Complex.exp (value (F (pt w)))) QuantumZipper.H := by
  obtain ⟨_, p, a, b, U, F, hpc, hpi, hp, hab, hR⟩ := hB
  obtain ⟨hL, hL', _, hchart, hbij, hcomp, _, hwall⟩ := hR
  obtain ⟨⟨⟨⟨_, _, hFbij, _, hFd⟩, hFc⟩, h0, hinf⟩, hFinj⟩ := hchart
  choose u huc hum hur hub huw using hwall
  have hmem : ∀ s x, u s x ∈ Ioo (a s) (b s) := fun s x => (hur s) ▸ mem_range_self x
  have h01 : ∀ s x, u s x ∈ Ioo (0 : ℝ) 1 := fun s x =>
    ⟨(hab s).1.trans (hmem s x).1, (hmem s x).2.trans (hab s).2.2⟩
  have hper : ∀ s t, Complex.exp (beadWall p s t) = Complex.exp (p t) := by
    intro s t
    unfold beadWall
    split
    · rw [Complex.exp_add]
      have : Complex.exp (fullTurn * Complex.I) = 1 := by
        unfold fullTurn
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    · rfl
  have hwr : ∀ t, beadWall p .right t = p t := fun t => by
    unfold beadWall
    rw [if_neg (by decide)]
  have hwl : ∀ t, beadWall p .left t = p t + 2*π*Complex.I := fun t => by
    unfold beadWall fullTurn
    rw [if_pos rfl]
    push_cast
    ring
  have hpp : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (p t)) = ι (A.run t) := by
    intro t ht
    rw [← hp t ht, hproj, hι]
  have hwp : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → pt (Complex.exp (beadWall p s t)) = ι (A.run t) := by
    intro s t ht
    rw [hper]
    exact hpp t ht
  have hedge : ∀ s x, F (pt (edge s x)) = pt (beadWall p s (u s x)) := by
    intro s x
    have h := huw s x
    have e : Complex.exp ((x : ℂ) + (if s = .left then π else 0) * Complex.I) = (edge s x : ℂ) := by
      unfold edge sgn
      rw [Complex.exp_add]
      split
      · rw [Complex.exp_pi_mul_I]
        push_cast
        ring
      · push_cast
        simp
    rwa [e] at h
  have hwall' : ∀ s x, N76_4Rigid.disc F (pt (edge s x)) = ι (A.run (u s x)) := by
    intro s x
    unfold N76_4Rigid.disc
    rw [hedge, value_pt]
    exact hwp s _ (h01 s x)
  have ha01 : ∀ s, a s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(hab s).1, (hab s).2.1.trans (hab s).2.2⟩
  have hfin : ∀ q ∈ closure half, ∃ w : ℂ, F q = pt w := by
    intro q hq
    by_cases hqh : q ∈ half
    · obtain ⟨w, _, hw⟩ := hFbij.mapsTo hqh
      exact ⟨w, hw.symm⟩
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact ⟨_, hinf⟩
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .left (u .left (Real.log (-x)))))⟩
      have e : edge .left (Real.log (-x)) = x := by
        unfold edge sgn
        rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
      rw [← hedge, e]
    · subst hx
      exact ⟨_, h0⟩
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .right (u .right (Real.log x))))⟩
      have e : edge .right (Real.log x) = x := by
        unfold edge sgn
        rw [if_neg (by decide), Real.exp_log hx]
      rw [← hedge, e]
  have hdisc_half : ∀ q ∈ half, ∃ w ∈ U, F q = pt w ∧ ι (N76_4Rigid.disc F q) = beadProjection A w := by
    intro q hq
    obtain ⟨w, hw, e⟩ := hFbij.mapsTo hq
    refine ⟨w, hw, e.symm, ?_⟩
    unfold N76_4Rigid.disc
    rw [← e, value_pt, hproj]
  refine ⟨F, a, b, u, p, hpc, hpi, hpp, hab, ?_, ?_, ?_, ?_, ?_, hcomp, huc, hum, hur, hub,
    hwall', ?_, ?_, ?_⟩
  · rw [← hwr, ← hwl]
    exact hL
  · rw [← hwr, ← hwl]
    exact hL'
  · have hv : ContinuousOn value (range (pt : ℂ → Sph)) := by
      rintro _ ⟨z, rfl⟩
      exact ((OnePoint.continuousAt_coe (f := value) (x := z)).2
        (show ContinuousAt (value ∘ OnePoint.some) z from continuousAt_id)).continuousWithinAt
    have h1 : ContinuousOn (fun q => value (F q)) (closure half) :=
      hv.comp hFc fun q hq => by
        obtain ⟨w, hw⟩ := hfin q hq
        exact ⟨w, hw.symm⟩
    exact pt_continuous.comp_continuousOn (Complex.continuous_exp.comp_continuousOn h1)
  · intro q hq r hr e
    obtain ⟨w, hw, eq, hq'⟩ := hdisc_half q hq
    obtain ⟨w', hw', er, hr'⟩ := hdisc_half r hr
    have e' : beadProjection A w = beadProjection A w' := by rw [← hq', ← hr', e]
    have := hbij.injOn hw hw' e'
    subst this
    exact hFinj (subset_closure hq) (subset_closure hr) (eq.trans er.symm)
  · ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, _, e⟩ := hdisc_half q hq
      exact ⟨_, hbij.mapsTo hw, by rw [← e, hι]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hy
      obtain ⟨q, hq, e⟩ := hFbij.surjOn (mem_image_of_mem pt hw)
      refine ⟨q, hq, ?_⟩
      unfold N76_4Rigid.disc
      rw [e, value_pt, hproj, hι]
  · intro s
    unfold N76_4Rigid.disc
    rw [h0, value_pt]
    cases s
    · rw [hL]
      exact hwp _ _ (ha01 _)
    · exact hwp _ _ (ha01 _)
  · unfold N76_4Rigid.disc
    rw [hinf, value_pt]
    exact hwp _ _ ⟨(hab _).1.trans (hab _).2.1, (hab _).2.2⟩
  · intro w hw
    have hq : pt w ∈ half := pt_half.2 hw
    obtain ⟨v, _, e⟩ := hFbij.mapsTo hq
    have hd : DifferentiableAt ℂ (localCoord F) w :=
      hFd w hq (by rw [← e]; exact pt_ne_pole v)
    exact (Complex.differentiable_exp.differentiableAt.comp w hd).differentiableWithinAt

/-- `weldedSeam` and the bead geometry do not fix the orientation: `A` runs from `0` to `∞` or back
(`beadProjection` then uses `-w`). The seam `α` of the chart runs from `0` in both cases: it is `A`
or `A` inverted, and `pt (exp (p t))` on `(0,1)` for the lifted path `p` of the geometry. -/
theorem wedge_chart (γ : ℝ) (D : BeadSequence) (A : Curve) (hw : weldedSeam γ D A)
    (hgeo : ∀ n, (D n).2.geometry A) (hd : WedgeData γ D) (hloc : LocRem (pt ⁻¹' A.trace)) :
    ∃ (α : unitInterval → Sph) (c : ℝ → ℝ) (G : ℕ → Sph → Sph),
      WedgeChart γ D α c G ∧ LocRem (pt ⁻¹' range α) := by
  classical
  obtain ⟨hclk, heq, hord, hquot⟩ := hw
  obtain ⟨ι, hι, hproj, hstart, hfinish, hrem⟩ : ∃ ι : Sph ≃ₜ Sph, (∀ q, ι (ι q) = q) ∧
      (∀ w, beadProjection A w = ι (pt (Complex.exp w))) ∧ ι (A.run 0) = pt 0 ∧
      ι (A.run 1) = pole ∧ LocRem (pt ⁻¹' (ι '' A.trace)) := by
    rcases (hgeo 0).1 with ⟨hs, hf⟩ | ⟨hs, hf⟩
    · refine ⟨Homeomorph.refl Sph, fun _ => rfl, fun w => ?_, hs, hf, ?_⟩
      · unfold beadProjection
        rw [if_neg (by rw [hs]; exact pt_ne_pole 0)]
        rfl
      · have e : (Homeomorph.refl Sph) '' A.trace = A.trace := image_id _
        rwa [e]
    · refine ⟨invertHomeo, invert_invert, fun w => ?_, ?_, ?_, ?_⟩
      · unfold beadProjection
        rw [if_pos hs, Complex.exp_neg]
        exact (invert_pt_of_ne (Complex.exp_ne_zero w)).symm
      · show invert A.start = pt 0
        rw [hs]
        exact invert_pole
      · show invert A.finish = pole
        rw [hf]
        exact invert_pt_zero
      · have h1 := hloc.image (V := {0}ᶜ) isOpen_compl_singleton (φ := fun z => z⁻¹)
          differentiableOn_inv inv_injective.injOn
        refine LocRem.mono (locRem_insert_zero h1) fun z hz => ?_
        by_cases hz0 : z = 0
        · exact Or.inl hz0
        refine Or.inr ⟨z⁻¹, ⟨?_, inv_ne_zero hz0⟩, inv_inv z⟩
        obtain ⟨y, hy, e⟩ := hz
        have e' : y = pt z⁻¹ := by
          rw [← invert_pt_of_ne hz0, ← e]
          exact (invert_invert y).symm
        show pt z⁻¹ ∈ A.trace
        rwa [← e']
  have data := fun n => chartData (hgeo n) hproj hι
  choose F a b u p hpc hpi hpp hlt hpa hpb hGc hGi hGim hcomp huc hum hur hub hwall hzero htop
    hholo using data
  have hrun : ∀ t : unitInterval, A.run t = A.rep t := fun t => by
    unfold Curve.run
    rw [dif_pos t.2]
  have htrace : A.trace = range A.rep := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hrun ⟨t, ht⟩).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, hrun t⟩
  have hopen : IsOpen A.traceᶜ := by
    rw [htrace]
    exact (isCompact_range A.rep.continuous).isClosed.isOpen_compl
  set α : unitInterval → Sph := fun t => ι (A.rep t) with hα
  have hαc : Continuous α := ι.continuous.comp A.rep.continuous
  have hαr : ∀ t : unitInterval, α t = ι (A.run t) := fun t => by rw [hrun]
  have hrange : range α = ι '' A.trace := by
    rw [htrace, ← range_comp]
    rfl
  have hmem : ∀ n s x, u n s x ∈ Ioo (a n s) (b n s) := fun n s x => (hur n s) ▸ mem_range_self x
  have h01 : ∀ n s x, u n s x ∈ Ioo (0 : ℝ) 1 := fun n s x =>
    ⟨(hlt n s).1.trans (hmem n s x).1, (hmem n s x).2.trans (hlt n s).2.2⟩
  have ha01 : ∀ n s, a n s ∈ Ioo (0 : ℝ) 1 := fun n s =>
    ⟨(hlt n s).1, (hlt n s).2.1.trans (hlt n s).2.2⟩
  have hb01 : ∀ n s, b n s ∈ Ioo (0 : ℝ) 1 := fun n s =>
    ⟨(hlt n s).1.trans (hlt n s).2.1, (hlt n s).2.2⟩
  have hβ : ∀ t ∈ Icc (0 : ℝ) 1, ι (A.run t) ∈ range α := fun t ht => ⟨⟨t, ht⟩, hαr ⟨t, ht⟩⟩
  have hbelow : ∀ n k, (D n).1 < (D k).1 → ∀ s x y, u n s x < u k s y := by
    intro n k hnk s x y
    have := hord.2 n k (hd.pos n) (hd.pos k) hnk s (sgn s x) (sgn s y)
    rwa [hub n, hub k, sgn_sgn, sgn_sgn] at this
  have htime : ∀ n k, n ≠ k → (D n).1 < (D k).1 ∨ (D k).1 < (D n).1 := fun n k hne =>
    lt_or_gt_of_ne fun e => hne (hd.times e)
  have hbdry : ∀ n, ∀ q ∈ closure half, q ∉ half → ∃ t ∈ Icc (0 : ℝ) 1,
      N76_4Rigid.disc (F n) q = ι (A.run t) ∧
      (q = pole ∧ t = b n .right ∨
        ∃ s, t ∈ Ico (a n s) (b n s) ∧ N76_4Rigid.disc (F n) (pt 0) = ι (A.run (a n s))) := by
    intro n q hq hqh
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact ⟨_, Ioo_subset_Icc_self (hb01 n _), htop n, Or.inl ⟨rfl, rfl⟩⟩
    have key : ∀ s y, x = edge s y → ∃ t ∈ Icc (0 : ℝ) 1, N76_4Rigid.disc (F n) (pt x) = ι (A.run t) ∧
        (pt (x : ℂ) = pole ∧ t = b n .right ∨
          ∃ s, t ∈ Ico (a n s) (b n s) ∧ N76_4Rigid.disc (F n) (pt 0) = ι (A.run (a n s))) := by
      intro s y e
      refine ⟨u n s y, Ioo_subset_Icc_self (h01 n s y), ?_, Or.inr ⟨s,
        Ioo_subset_Ico_self (hmem n s y), hzero n s⟩⟩
      rw [e]
      exact hwall n s y
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine key .left (Real.log (-x)) ?_
      unfold edge sgn
      rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
    · subst hx
      refine ⟨_, Ioo_subset_Icc_self (ha01 n .right), ?_,
        Or.inr ⟨.right, ⟨le_rfl, (hlt n _).2.1⟩, hzero n _⟩⟩
      simpa using hzero n .right
    · refine key .right (Real.log x) ?_
      unfold edge sgn
      rw [if_neg (by decide), Real.exp_log hx]
  have hlong : ∀ (s : Side) (δ : ℝ), 0 < δ → {n | δ ≤ b n s - a n s}.Finite := by
    intro s δ hδ
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨t, ht, htN⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hdisj : Set.PairwiseDisjoint (↑t) fun n => Ioo (a n s) (b n s) := by
      intro n _ k _ hne
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      change v ∈ Ioo (a n s) (b n s) at hv
      change v ∈ Ioo (a k s) (b k s) at hv'
      rw [← hur n] at hv
      rw [← hur k] at hv'
      obtain ⟨x, hx⟩ := hv
      obtain ⟨y, hy⟩ := hv'
      rcases htime n k hne with hl | hl
      · exact absurd (hbelow n k hl s x y) (by rw [hx, hy]; exact lt_irrefl _)
      · exact absurd (hbelow k n hl s y x) (by rw [hx, hy]; exact lt_irrefl _)
    have h1 : volume (⋃ n ∈ t, Ioo (a n s) (b n s)) ≤ 1 := by
      refine (measure_mono (iUnion₂_subset fun n _ => ?_ : _ ⊆ Ioo (0 : ℝ) 1)).trans (by simp)
      exact Ioo_subset_Ioo (hlt n s).1.le (hlt n s).2.2.le
    rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo] at h1
    have h2 : (N : ℝ≥0∞) * ENNReal.ofReal δ ≤ 1 := by
      refine le_trans ?_ h1
      rw [← htN, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (ht hn)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_le_one] at h2
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have P : Pearls α {n | 0 < (D n).1} (fun n => N76_4Rigid.disc (F n)) := by
    refine ⟨hαc, fun n _ => hGc n, fun n _ => hGi n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n _ q hq hqh
      obtain ⟨t, ht, e, _⟩ := hbdry n q hq hqh
      rw [e]
      exact hβ t ht
    · intro n _ q hq hr
      have h1 : N76_4Rigid.disc (F n) q ∈ ι '' (D n).2.openDisk := hGim n ▸ mem_image_of_mem _ hq
      rw [hrange] at hr
      obtain ⟨y, hy, e⟩ := h1
      obtain ⟨y', hy', e'⟩ := hr
      have hyy : y' = y := ι.injective (e'.trans e.symm)
      obtain ⟨z, _, eD⟩ := hcomp n
      rw [eD] at hy
      exact connectedComponentIn_subset _ _ hy (hyy ▸ hy')
    · intro n _
      rw [hGim n]
      obtain ⟨z, _, e⟩ := hcomp n
      rw [e]
      exact ι.isOpenMap _ hopen.connectedComponentIn
    · intro n _ k _ ⟨z, h1, h2⟩
      rw [hGim n] at h1
      rw [hGim k] at h2
      obtain ⟨y, hy, e⟩ := h1
      obtain ⟨y', hy', e'⟩ := h2
      have hyy : y' = y := ι.injective (e'.trans e.symm)
      rw [hyy] at hy'
      refine hord.1.injOn (hd.pos n) (hd.pos k) ?_
      show (D n).2.openDisk = (D k).2.openDisk
      obtain ⟨x, _, eD⟩ := hcomp n
      obtain ⟨x', _, eD'⟩ := hcomp k
      rw [eD] at hy ⊢
      rw [eD'] at hy' ⊢
      exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    · intro z hz
      have hz' : ι z ∈ A.traceᶜ := fun h => hz (hrange ▸ ⟨ι z, h, hι z⟩)
      obtain ⟨n, hn, e⟩ := hord.1.surjOn (show connectedComponentIn A.traceᶜ (ι z) ∈
        componentsOf A.traceᶜ from ⟨ι z, hz', rfl⟩)
      refine ⟨n, hn, ?_⟩
      rw [hGim n]
      have e' : (D n).2.openDisk = connectedComponentIn A.traceᶜ (ι z) := e
      rw [e']
      exact ⟨ι z, mem_connectedComponentIn hz', hι z⟩
    · intro ε hε
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous hαc) (ε / 3) (by linarith)
      have hrunu : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ →
          dist (ι (A.run x)) (ι (A.run y)) < ε / 3 := by
        intro x hx y hy hxy
        rw [← hαr ⟨x, hx⟩, ← hαr ⟨y, hy⟩]
        exact hu (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (by rwa [Subtype.dist_eq, Real.dist_eq])
      refine ((hlong .left δ hδ).union (hlong .right δ hδ)).subset fun n hn => ?_
      obtain ⟨_, q, hq, q', hq', hbig⟩ := hn
      by_contra hcon
      have hshort : ∀ s, b n s - a n s < δ := by
        intro s
        by_contra hc
        cases s
        · exact hcon (Or.inl (not_lt.1 hc))
        · exact hcon (Or.inr (not_lt.1 hc))
      have near : ∀ q ∈ closure half, q ∉ half →
          dist (N76_4Rigid.disc (F n) q) (N76_4Rigid.disc (F n) (pt 0)) < ε / 3 := by
        intro q hq hqh
        obtain ⟨t, ht, e, h⟩ := hbdry n q hq hqh
        rcases h with ⟨_, rfl⟩ | ⟨s, hts, h0⟩
        · rw [e, hzero n .right]
          refine hrunu _ ht _ (Ioo_subset_Icc_self (ha01 n _)) ?_
          rw [abs_of_nonneg (sub_nonneg.2 (hlt n _).2.1.le)]
          exact hshort _
        · rw [e, h0]
          refine hrunu _ ht _ (Ioo_subset_Icc_self (ha01 n _)) ?_
          rw [abs_of_nonneg (sub_nonneg.2 hts.1)]
          exact lt_trans (by linarith [hts.2]) (hshort s)
      have h1 := near q hq.1 hq.2
      have h2 := near q' hq'.1 hq'.2
      have h3 := dist_triangle_right (N76_4Rigid.disc (F n) q) (N76_4Rigid.disc (F n) q') (N76_4Rigid.disc (F n) (pt 0))
      linarith
  have hbm : ∀ k s, Measurable ((D k).2.bank s) := by
    intro k s
    have e : (D k).2.bank s = fun y => u k s (sgn s y) := funext (hub k s)
    rw [e]
    exact ((huc k s).comp (sgn_continuous s)).measurable
  have h0 : ∀ k s y, 0 ≤ (D k).2.bank s y := fun k s y => by
    rw [hub k]
    exact (h01 k _ _).1.le
  have halong : ∀ s t, alongShore γ (fun n => (D n).2) s (Icc 0 t) =
      ∑' k, (D k).2.length γ s ((D k).2.bank s ⁻¹' Icc 0 t) := by
    intro s t
    unfold alongShore
    rw [Measure.sum_apply _ measurableSet_Icc]
    exact tsum_congr fun k => Measure.map_apply (hbm k s) measurableSet_Icc
  -- the clock at a point of a shore
  have hclock : ∀ n s x, alongShore γ (fun n => (D n).2) s (Icc 0 (u n s x)) =
      massOn γ D (Ioi 0) n s x := by
    intro n s x
    rw [halong]
    unfold massOn
    refine tsum_congr fun k => ?_
    rw [if_pos (show (D k).1 ∈ Ioi 0 from hd.pos k)]
    congr 1
    have hx : (D n).2.bank s (sgn s x) = u n s x := by rw [hub n, sgn_sgn]
    split
    · rename_i hkn
      subst hkn
      ext y
      simp only [mem_preimage, mem_Icc, mem_setOf_eq]
      rw [and_iff_right (h0 _ _ y), hub k, (hum k s).le_iff_le]
    rename_i hkn
    split
    · rename_i hl
      refine eq_univ_of_forall fun y => ⟨h0 _ _ y, ?_⟩
      rw [← hx]
      exact (hord.2 k n (hd.pos k) (hd.pos n) hl s _ _).le
    · rename_i hl
      have hl' : (D n).1 < (D k).1 := (htime k n hkn).resolve_left hl
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 := hord.2 n k (hd.pos n) (hd.pos k) hl' s (sgn s x) y
      rw [hx] at h1
      exact absurd hy.2 (not_le.2 h1)
  have hin : ∀ n s, ∀ z ∈ Ioo (a n s) (b n s), ∃ x, u n s x = z := fun n s z hz => by
    rw [← hur n s] at hz
    exact hz
  -- the clock where a bead is entered and left
  have henter : ∀ n s, alongShore γ (fun n => (D n).2) s (Icc 0 (a n s)) =
      sideMass γ D s (Ioo 0 (D n).1) := by
    intro n s
    rw [halong]
    unfold sideMass
    refine tsum_congr fun k => ?_
    by_cases hk : (D k).1 < (D n).1
    · rw [if_pos (show (D k).1 ∈ Ioo 0 (D n).1 from ⟨hd.pos k, hk⟩)]
      congr 1
      refine eq_univ_of_forall fun y => ⟨h0 _ _ y, ?_⟩
      rw [hub k]
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hcon (hlt n s).2.1)
      obtain ⟨x, hx⟩ := hin n s z ⟨hz1, hz2.trans_le (min_le_right _ _)⟩
      have h1 := hbelow k n hk s (sgn s y) x
      rw [hx] at h1
      exact absurd (hz2.trans_le (min_le_left _ _)) (not_lt.2 h1.le)
    · rw [if_neg (show (D k).1 ∉ Ioo 0 (D n).1 from fun h => hk h.2)]
      have e : (D k).2.bank s ⁻¹' Icc 0 (a n s) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have hy' := hy.2
        rw [hub k] at hy'
        by_cases hkn : k = n
        · subst hkn
          exact absurd hy' (not_le.2 (hmem k s _).1)
        have hl : (D n).1 < (D k).1 := (htime k n hkn).resolve_left hk
        exact absurd hy' (not_le.2 ((hmem n s 0).1.trans (hbelow n k hl s 0 _)))
      rw [e, measure_empty]
  have hleave : ∀ n s, alongShore γ (fun n => (D n).2) s (Icc 0 (b n s)) =
      sideMass γ D s (Ioc 0 (D n).1) := by
    intro n s
    rw [halong]
    unfold sideMass
    refine tsum_congr fun k => ?_
    by_cases hk : (D k).1 ≤ (D n).1
    · rw [if_pos (show (D k).1 ∈ Ioc 0 (D n).1 from ⟨hd.pos k, hk⟩)]
      congr 1
      refine eq_univ_of_forall fun y => ⟨h0 _ _ y, ?_⟩
      rw [hub k]
      rcases hk.lt_or_eq with hk' | hk'
      · exact ((hbelow k n hk' s _ 0).trans (hmem n s 0).2).le
      · rw [hd.times hk']
        exact (hmem n s _).2.le
    · rw [if_neg (show (D k).1 ∉ Ioc 0 (D n).1 from fun h => hk h.2)]
      have hl : (D n).1 < (D k).1 := not_le.1 hk
      have hge : ∀ z, b n s ≤ u k s z := fun z => by
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hcon (hlt n s).2.1)
        obtain ⟨x, hx⟩ := hin n s w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩
        have h1 := hbelow n k hl s x z
        rw [hx] at h1
        exact absurd ((le_max_left _ _).trans_lt hw1) (not_lt.2 h1.le)
      have e : (D k).2.bank s ⁻¹' Icc 0 (b n s) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have hy' := hy.2
        rw [hub k] at hy'
        have h1 := (hge (sgn s y - 1)).trans_lt (hum k s (sub_one_lt (sgn s y)))
        exact absurd hy' (not_le.2 h1)
      rw [e, measure_empty]
  -- one lifted path serves all beads
  have hhalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hshift : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, p n t - p 0 t = p n (1/2) - p 0 (1/2) := by
    intro n t ht
    refine sub_const_of_exp_eq (hpc n) (hpc 0) (fun r hr => ?_) hhalf ht
    exact pt_injective ((hpp n r hr).trans (hpp 0 r hr).symm)
  have hturn : ∀ n, ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      p n t = p n s + 2*π*Complex.I → p 0 t = p 0 s + 2*π*Complex.I := by
    intro n s hs t ht h
    linear_combination h - (hshift n t ht) + (hshift n s hs)
  set c : ℝ → ℝ := shoreClock γ D .left with hc
  have hcs : ∀ s, ∀ t ∈ Ico (0:ℝ) 1,
      c t = (alongShore γ (fun n => (D n).2) s (Icc 0 t)).toReal := by
    intro s t ht
    cases s
    · rfl
    · exact heq ht
  have hcm : StrictMonoOn c (Ico 0 1) := (hclk .left).2.1
  refine ⟨α, c, fun n => N76_4Rigid.disc (F n), ?_, hrange ▸ hrem⟩
  refine
    { pearls := P
      holo := fun n => ⟨_, hholo n, fun w _ => rfl⟩
      start := ?_
      finish := ?_
      clock_cont := (hclk .left).1
      clock_mono := hcm
      clock_zero := (hclk .left).2.2.1
      clock_top := (hclk .left).2.2.2.2
      quot := ?_
      bdry := ?_
      lift := ?_ }
  · rw [hαr]
    exact hstart
  · intro t
    constructor
    · intro ht
      by_contra h1
      have h2 : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
      rcases t.2.1.lt_or_eq with h3 | h3
      · rw [hαr, ← hpp 0 _ ⟨h3, h2⟩] at ht
        exact pt_ne_pole _ ht
      · rw [hαr, ← h3, hstart] at ht
        exact pt_ne_pole _ ht
    · rintro rfl
      rw [hαr]
      exact hfinish
  · intro s t hs ht
    have h1 := hquot s ⟨s.2.1, hs⟩ t ⟨t.2.1, ht⟩
    rw [hrun, hrun] at h1
    exact ι.injective.eq_iff.trans h1
  · intro n s x
    have hv : u n s x ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self (h01 n s x)
    refine ⟨⟨u n s x, Ioo_subset_Icc_self (h01 n s x)⟩, (h01 n s x).2, ?_, ?_⟩
    · rw [hαr]
      exact hwall n s x
    · show c (u n s x) = _
      rw [hcs s _ hv, hclock]
  · refine ⟨p 0, hpc 0, hpi 0, fun t ht => ?_, ?_⟩
    · rw [hαr, hpp 0 _ ht]
    intro n K hK s hs t ht hcs1 hcs2
    have hs' : s ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self hs
    have ht' : t ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self ht
    have inj : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, c x = c y → x = y := fun x hx y hy h =>
      hcm.injOn hx (Ioo_subset_Ico_self hy) h
    rcases hK with rfl | rfl
    · have e1 : s = a n .left := by
        refine inj s hs' _ (ha01 n _) ?_
        rw [hcs1, hcs .left _ (Ioo_subset_Ico_self (ha01 n _)), henter]
        rfl
      have e2 : t = a n .right := by
        refine inj t ht' _ (ha01 n _) ?_
        rw [hcs2, hcs .right _ (Ioo_subset_Ico_self (ha01 n _)), henter]
        rfl
      rw [e1, e2]
      exact hturn n _ (ha01 n _) _ (ha01 n _) (hpa n)
    · have e1 : s = b n .left := by
        refine inj s hs' _ (hb01 n _) ?_
        rw [hcs1, hcs .left _ (Ioo_subset_Ico_self (hb01 n _)), hleave]
        rfl
      have e2 : t = b n .right := by
        refine inj t ht' _ (hb01 n _) ?_
        rw [hcs2, hcs .right _ (Ioo_subset_Ico_self (hb01 n _)), hleave]
        rfl
      rw [e1, e2]
      exact hturn n _ (hb01 n _) _ (hb01 n _) (hpb n)

end IGBlueprint.Lib.N76_4
